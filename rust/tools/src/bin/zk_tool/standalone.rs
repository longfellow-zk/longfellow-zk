// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Exact checks of the standalone (one-field) certificates.
//!
//! The standalone proof has one GF(2^128) participant. Its Lean endpoints
//! (`LfzkV2.Standalone.Extraction`, `LfzkV2.Standalone.ZeroKnowledge`) hold
//! for every `LfzkV2.Standalone.CertifiedProfile`: a rate-7 catalog profile
//! with an active and a binary agreement cutoff, a certified list cap at each,
//! and one-field budgets of at most 2/(2^128-1). The manifest's `standalone`
//! rows record these choices for every `RATE7_PROFILES` entry; this module
//! checks every budget exactly, and `certify-hahn` binds each row to its Lean
//! certificate.
use std::collections::BTreeSet;

use longfellow_zk::runtime::v2::proto::polygero::PolygeroConfig;
use num_bigint::BigInt;
use num_traits::One;
use serde_json::Value;

use crate::{
    catalog::RATE7_PROFILES,
    exact::{choose, pow2, Q},
    profiles::{check_hahn, hahn_cap, integer, small},
    require, root, Result,
};

/// The manifest's standalone rows.
pub(crate) fn manifest() -> Result<Vec<Value>> {
    let value: Value = serde_json::from_slice(&std::fs::read(
        root().join("src/bin/zk_tool/parameters/hahn/profiles.json"),
    )?)?;
    Ok(value["standalone"]
        .as_array()
        .ok_or("missing standalone profiles")?
        .clone())
}

/// The Johnson count: `w`-subsets of `n` points meeting pairwise in at most
/// `lambda` number at most `n(w-lambda)/(w^2-n*lambda)` when the denominator
/// is positive (`CodingTheory.InterleavedJohnson.listBound`).
fn johnson(n: usize, w: usize, lambda: usize) -> Result<BigInt> {
    require(
        lambda < w && w <= n && w * w > n * lambda,
        "Johnson denominator is not positive",
    )?;
    Ok(BigInt::from(n * (w - lambda)) / BigInt::from(w * w - n * lambda))
}

/// The list cap a row's certificate gives at cutoff `w` and overlap `lambda`:
/// the Johnson count, a universal Hahn manifest row of the same geometry, or
/// Hahn weights reconstructed here.
fn list_cap(
    certificate: &Value,
    n: usize,
    w: usize,
    lambda: usize,
    universal: &[Value],
) -> Result<BigInt> {
    match certificate {
        Value::String(kind) if kind == "johnson" => johnson(n, w, lambda),
        Value::String(name) => {
            let row = universal
                .iter()
                .find(|row| row["name"] == name.as_str())
                .ok_or_else(|| format!("unknown Hahn manifest {name}"))?;
            let p = check_hahn(row)?;
            require(
                p.n == n
                    && small(row, "cutoff")? == w
                    && p.k + 2 * p.s - 1 == lambda
                    && row.get("certificate_weight").is_none(),
                format!("Hahn manifest {name} has a different geometry"),
            )?;
            integer(&row["count"])
        }
        Value::Object(_) => hahn_cap(certificate, n, w, lambda),
        _ => Err("invalid list certificate".into()),
    }
}

/// Check one standalone row: its profile is a rate-7 catalog entry, both list
/// caps are certified, the one-field budgets of
/// `LfzkV2.Standalone.CertifiedProfile` hold, and so do the ZK endpoint's
/// public premises `2t-1 <= k` and `t(ceil(log2 n)+1) <= 2^32-1`.
pub(crate) fn check(row: &Value, universal: &[Value]) -> Result<PolygeroConfig> {
    let p = PolygeroConfig {
        k: small(row, "k")?,
        s: small(row, "s")?,
        n: small(row, "n")?,
        t: small(row, "t")?,
    };
    let PolygeroConfig { k, s, n, t } = p;
    require(
        RATE7_PROFILES.contains(&(k, s, t)) && n == 7 * k,
        "standalone profile is not a rate-7 catalog entry",
    )?;
    let active = small(row, "active_cutoff")?;
    let binary = small(row, "binary_cutoff")?;
    let active_list = integer(&row["active_list"])?;
    let binary_list = integer(&row["binary_list"])?;
    let q = pow2(128);
    require(
        (k + 2 * s + 1).max(2 * k + s) <= active && active <= n && k <= binary && binary <= n,
        "invalid standalone cutoffs",
    )?;
    require(
        active_list >= BigInt::one() && active_list <= q && binary_list >= BigInt::one(),
        "invalid standalone list caps",
    )?;
    require(
        list_cap(
            &row["active_certificate"],
            n,
            active,
            k + 2 * s - 1,
            universal,
        )? <= active_list,
        "active list cap is not certified",
    )?;
    require(
        list_cap(&row["binary_certificate"], n, binary, k - 1, universal)? <= binary_list,
        "binary list cap is not certified",
    )?;
    let tail = |columns| Q::new(choose(columns, t), choose(n, t));
    let theta = tail(active - 1);
    require(
        Q::new(active_list.clone(), 2.into()).mul(&tail(k + 2 * s - 1)) <= theta,
        "active threshold condition failed",
    )?;
    require(theta < Q::int(1), "active threshold is not below one")?;
    let rank = Q::new(choose(n, k + 2 * s + 1), q.pow((s + 1) as u32));
    let field = Q::new(BigInt::one(), q.clone());
    require(
        rank.add(&field) < Q::int(1),
        "binary rank charge is not below one",
    )?;
    let ordinary = Q::new(2.into(), &q - 1);
    let mass = Q::int(1).add(&Q::int(&active_list - 1).mul(&theta));
    require(
        rank.add(&field.mul(&mass)) <= ordinary,
        "standalone parent budget failed",
    )?;
    require(
        theta.add(&tail(binary + s - 1)) <= ordinary,
        "standalone opening budget failed",
    )?;
    require(
        Q::new(
            &binary_list * (&binary_list - 1),
            BigInt::from(2) * q.pow(2),
        ) <= ordinary,
        "standalone fingerprint budget failed",
    )?;
    let frontier = n.next_power_of_two().ilog2() as usize + 1;
    require(
        2 * t - 1 <= k && t * frontier <= u32::MAX as usize,
        "standalone ZK premises failed",
    )?;
    Ok(p)
}

/// Check every standalone row against the universal Hahn manifest; each
/// profile and each Lean certificate appears once, and every rate-7 catalog
/// profile has a row.
pub(crate) fn audit(universal: &[Value]) -> Result<Vec<Value>> {
    let rows = manifest()?;
    let mut profiles = BTreeSet::new();
    let mut certificates = BTreeSet::new();
    for row in &rows {
        let p = check(row, universal)
            .map_err(|e| format!("{}: {e}", row["name"].as_str().unwrap_or("standalone")))?;
        let certificate = row["certificate"]
            .as_str()
            .ok_or("missing standalone certificate")?;
        require(
            certificate.starts_with("LfzkV2.Standalone.FixedRate.Rate7.profile"),
            "unexpected standalone certificate reference",
        )?;
        require(
            profiles.insert(p) && certificates.insert(certificate.to_owned()),
            "duplicate standalone profile",
        )?;
    }
    require(
        profiles.len() == RATE7_PROFILES.len(),
        "a rate-7 catalog profile has no standalone certificate",
    )?;
    Ok(rows)
}

#[cfg(test)]
mod tests;

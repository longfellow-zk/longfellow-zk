// Copyright 2026 Google LLC. SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::profiles;

fn universal() -> Vec<Value> {
    profiles::manifest().unwrap()
}
/// Whether the manifest row of dimension `k`, after `change`, fails the check.
fn rejects(k: usize, change: impl FnOnce(&mut Value)) -> bool {
    let mut row = manifest()
        .unwrap()
        .into_iter()
        .find(|row| small(row, "k").unwrap() == k)
        .unwrap();
    change(&mut row);
    check(&row, &universal()).is_err()
}

#[test]
fn manifest_checks_and_covers_the_catalog() {
    let rows = audit(&universal()).unwrap();
    let ks: Vec<_> = rows.iter().map(|row| small(row, "k").unwrap()).collect();
    let catalog: Vec<_> = RATE7_PROFILES.iter().map(|p| p.0).collect();
    assert_eq!(ks, catalog);
}
#[test]
fn hahn_lists_of_small_profiles_check() {
    // Both lists of k = 192 carry Hahn weights; the binary list of k = 416
    // has its own certificate next to the universal `Signature` one.
    for k in [192, 416] {
        assert!(!rejects(k, |_| ()));
        assert!(rejects(k, |r| r["binary_list"] = Value::from(2)));
    }
}
#[test]
fn johnson_matches_the_lean_list_bound() {
    // n(w-lambda)/(w^2-n*lambda) at the k = 768 active cutoff.
    assert_eq!(johnson(5376, 2099, 819).unwrap(), BigInt::from(2408));
    assert!(johnson(5376, 2098, 819).is_err());
}
#[test]
fn profiles_outside_the_catalog_reject() {
    assert!(rejects(1024, |r| r["t"] = Value::from(93)));
}
#[test]
fn larger_binary_cutoff_fails_the_opening_budget() {
    // The Johnson cap 10 holds at cutoff 4400; the opening tail is ~2^-121.
    assert!(rejects(1536, |r| {
        r["binary_cutoff"] = Value::from(4400);
        r["binary_list"] = Value::from(10);
    }));
}
#[test]
fn uncertified_list_caps_reject() {
    assert!(rejects(768, |r| r["active_list"] = Value::from(2407)));
    assert!(rejects(512, |r| r["binary_list"] = Value::from(1371807133724_u64)));
    assert!(rejects(512, |r| r["active_certificate"] = Value::from("Signature")));
    assert!(rejects(512, |r| r["binary_certificate"]["coefficients"]
        [1] = Value::from(-1)));
}
#[test]
fn below_johnson_needs_a_hahn_certificate() {
    assert!(rejects(896, |r| r["active_cutoff"] = Value::from(2449)));
}

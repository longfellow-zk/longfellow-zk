import LfzkV2.Standalone.ConcreteSetup
import LfzkV2.Standalone.TaggedFormat
import LfzkV2.Standalone.Protocol.Setup

/-! The concrete public data of a standalone proof (`Current.MdocRuntime`,
`Current.Mdoc.Runtime` and `Current.MdocDefaults` for one field): the trusted
circuit and its plan, the field's evaluation nodes and scalar codec, the
certified profile and the statement constants. The scalar representation is
the field implementation's canonical encoding; sample projections, row counts
and logical backend coordinates are constructed, rather than supplied as
verifier hooks. No witness, sampling law or execution certificate is stored. -/
noncomputable section
namespace LfzkV2.Standalone
open LfzkV2.Current
open Standalone.ApplicationSetup SumcheckV2
open Current.Application (FieldBackend)
open scoped Classical

namespace Runtime

/-- The scalar codec belongs to the trusted field implementation. -/
structure Scalars (B : Type) where
  binary : TranscriptV2.Framing.FieldCodec B
  binaryWidth : binary.width = 16

def representations {B : Type} (scalars : Scalars B) : ProofBodyCodec.Representations B :=
  ⟨scalars.binary,scalars.binaryWidth⟩

variable {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable {c : Standalone.CertifiedProfile} (ht : c.t < c.k)
variable (binary : BinaryPublic B) (plan : FrontendSchedule.Plan B binary.circuit)

def geometry := ConcreteSetup.geometry ht binary plan.frontend

def binaryCapacity := max binary.degree plan.capacity

variable (nodes : Fin (c.k+c.n) ↪ B)

abbrev backend := ConcreteSetup.backend ht nodes binary.cells

abbrev Answer := IdealRuntime.Answer binary (backend ht binary nodes)
  ((geometry ht binary plan).affineRows) (binaryCapacity binary plan)

include ht in
theorem openings_le : c.t ≤ c.n := by
  have := ConcreteSetup.columns_bound (c := c)
  omega

/-- A value for branches outside a valid prefix. Its coordinates never
replace a queried answer on a successfully decoded proof. -/
def fallback : Answer ht binary plan nodes
  | .binary => fun _ => 0
  | .binaryNonzero => ⟨1,one_ne_zero⟩
  | .fingerprints => (fun _ => 0,fun _ => 0)
  | .batching => fun _ => 0
  | .opening => ⟨Fin.castLE (openings_le ht),Fin.castLE_injective (openings_le ht)⟩

variable (scalars : Scalars B)
variable (privateFits : binary.nPrivate < 2^64) (degreeFits : binary.degree < 2^64)
variable (responseFits : c.k+c.s < 2^64) (productFits : 2*c.k < 2^64)

def shape : WireBlocks.Shape (geometry ht binary plan) B :=
  ConcreteSetup.shape ht binary plan.frontend (Equiv.refl _) privateFits degreeFits responseFits productFits

variable (setup : Current.TaggedFormat.Setup)

/-- The standalone transcript format: the one format of the endpoint. -/
abbrev format : Format (geometry ht binary plan) B binary.nPublic :=
  TaggedFormat.format (representations scalars)
    (shape ht binary plan privateFits degreeFits responseFits productFits) setup binary.nPublic

/-- The format absorbs no per-boundary metadata: node 0 binds every setup
constant once. -/
def metadata {C : Type} :
    (format ht binary plan scalars privateFits degreeFits responseFits productFits setup).RequestMetadata C :=
  fun _ _ _ _ => ()

omit [Fintype B] [DecidableEq B] in
theorem metadata_setupOnly {C : Type} :
    (format ht binary plan scalars privateFits degreeFits responseFits productFits setup).SetupOnly
      (metadata ht binary plan scalars privateFits degreeFits responseFits productFits setup (C := C)) :=
  fun _ _ _ _ _ _ _ => rfl

variable (card : Fintype.card B = Adapter.Mdoc.binaryOrder)

/-- All protocol callbacks are fixed here. Canonical wire construction
supplies the opening packet encoder. -/
def configuration : RuntimeVerifier.Public
    (g := geometry ht binary plan) binary (backend ht binary nodes) (F' := B)
    (Base := (format ht binary plan scalars privateFits degreeFits responseFits productFits setup).Base)
    (Key := (format ht binary plan scalars privateFits degreeFits responseFits productFits setup).Key)
    (C := Answer ht binary plan nodes) (Salt := Current.MerkleWireCodec.Salt c.n) where
  card := card
  packingDegree := rfl
  binaryField := Equiv.refl _
  binaryDecode := fun answer index =>
    if h : index < binaryCapacity binary plan then answer .binary ⟨index,h⟩ else 0
  binaryNonzero := fun answer => answer .binaryNonzero
  fingerprintBinary := fun answer => answer .fingerprints
  fallback := fallback ht binary plan nodes
  countBinary := (geometry ht binary plan).affineRows
  rowDimension := rfl
  maskingDegree := rfl
  binaryRows := rfl
  openings := rfl
  columns := rfl
  openingPositive := c.query_pos
  openingBase := fun _ => ⟨[],by simp⟩
  initialLink := fun _ => 0
  root := (format ht binary plan scalars privateFits degreeFits responseFits productFits setup).root
  bindSalt := fun _ column nonce => (column,nonce)
  sample := fun answer => answer .opening

end Runtime

/-- The concrete public data of one standalone proof system. -/
structure Runtime (c : Standalone.CertifiedProfile) (B : Type)
    [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B] where
  openings_lt : c.t < c.k
  binary : BinaryPublic B
  plan : FrontendSchedule.Plan B binary.circuit
  nodes : Fin (c.k+c.n) ↪ B
  scalars : Runtime.Scalars B
  privateFits : binary.nPrivate < 2^64
  degreeFits : binary.degree < 2^64
  responseFits : c.k+c.s < 2^64
  productFits : 2*c.k < 2^64
  columnsFit : c.n ≤ 2^64
  card : Fintype.card B = Adapter.Mdoc.binaryOrder
  setup : Current.TaggedFormat.Setup

namespace Runtime
variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B)

abbrev g := Runtime.geometry S.openings_lt S.binary S.plan

abbrev fmt := Runtime.format S.openings_lt S.binary S.plan S.scalars S.privateFits S.degreeFits
  S.responseFits S.productFits S.setup

abbrev protocol : Protocol.Setup c S.g B B where
  binary := S.binary
  P := Runtime.backend S.openings_lt S.binary S.nodes
  countBinary := S.g.affineRows
  binaryCapacity := Runtime.binaryCapacity S.binary S.plan
  fmt := S.fmt
  binaryPlan := S.plan
  binaryGeometry := rfl
  binaryFits := Nat.le_max_right _ _
  degreeFits := Nat.le_max_left _ _
  cfg := Runtime.configuration S.openings_lt S.binary S.plan S.nodes S.scalars S.privateFits
    S.degreeFits S.responseFits S.productFits S.setup S.card
  binaryCount := rfl
  metadata := Runtime.metadata S.openings_lt S.binary S.plan S.scalars S.privateFits S.degreeFits
    S.responseFits S.productFits S.setup
  columnsFit := S.columnsFit

end Runtime

namespace Defaults
variable {g : Standalone.Geometry}

def digest : Digest := fun _ => 0

def layer {F : Type} [Zero F] (rounds : ℕ) : LayerPayload F rounds := ⟨fun _ => (0,0),0,(0,0)⟩

def packing {F : Type} [Zero F] (degree : ℕ) : PackingPayload F degree := by
  by_cases h : degree = 1
  · exact (show PackingPayload F degree from h ▸ ())
  · exact (show PackingPayload F degree from by
      rw [PackingPayload,if_neg h]
      exact (fun _ => 0,0))

/-- The malformed-output normalizer has no caller-chosen default proof.
All scalar cells, authentication data and the final seal are fixed zero. -/
def proof (g : Standalone.Geometry) (B : Type) [Zero B] : Proof g B (OpeningBody.Authentication g) where
  body := {
    commitment := digest
    fingerprints := (0,0)
    binary := fun i => layer (g.binary.stages.get i).rounds
    packing := packing g.packingDegree
    binaryBackend := ⟨⟨fun _ => 0,fun _ => 0⟩,fun _ _ => 0⟩
    authentication := {
      nonce := fun _ _ => 0
      frontierLength := ⟨0,Nat.zero_lt_succ _⟩
      frontier := Fin.elim0 } }
  finalSeal := digest

end Defaults
end LfzkV2.Standalone

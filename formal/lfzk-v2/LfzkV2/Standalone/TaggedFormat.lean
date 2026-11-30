import LfzkV2.Current.TaggedFormat
import LfzkV2.Standalone.Format
import LfzkV2.Standalone.WireBlocks
import LfzkV2.Standalone.ProofBodyCodec
import LfzkV2.Standalone.MerkleWireCodec

/-! The standalone transcript format (`Current.TaggedFormat` for one field):
the tagged node grammar of `rust/src/runtime/v2/transcript/DESIGN.md` and
the `ZkProof` body of `rust/src/runtime/v2/proto/zk.rs`.

- Node 0 is the statement (`ZkProofStatement`): the `ZkStatement` message
  with the context, the setup's `Circuit`, `CommitmentLayout` and
  `JointGeometry` messages, the `PublicInputs` message and the `Commitment`.
  It is the key, so it binds the circuit's public bits before the first
  draw.
- Each later node is the prover messages written since the previous draw,
  every message a u64 tag and its typed values. The node grammar, tags,
  terminators and seal are those of `Current.TaggedFormat`.
- The body is `LFV9`, the root, both fingerprint responses, the sumcheck,
  the packing U and A, the Polygero response, the opened rows and the
  opening, its frontier last: a u64 count, then that many digests. The
  complete proof is the body and its 32-byte seal block (`complete`).

As in `Current.TaggedFormat`, the statement constants are bytes fixed by the
trusted circuit (`Setup`); the format reads none of them back. -/
noncomputable section
namespace LfzkV2.Standalone.TaggedFormat
open LfzkV2.Current
open CanonicalPrefix TaggedCodec QueryRuntime
open Current.TaggedFormat (Setup bit bit_length fieldId publicInputsTag commitmentTag fingerprintTag
  roundTag crossTag claimsTag packingUTag packingATag responseTag wire)
open TranscriptV2.Framing (FieldCodec)
open scoped Classical

/-! ## Node 0: the statement -/

/-- The first node's key: the request and the commitment root. -/
structure Key (publicCount : ℕ) where
  session : BoundedBytes maxLength
  publicBits : Fin publicCount → Bool
  root : Digest

instance (publicCount : ℕ) : Fintype (Key publicCount) := by
  apply Fintype.ofInjective (fun key : Key publicCount => (key.session,key.publicBits,key.root))
  intro a b h
  cases a
  cases b
  cases h
  rfl

private def keyData (publicCount : ℕ) :
    (BoundedBytes maxLength × ((Fin publicCount → Bool) × Digest)) ≃ Key publicCount where
  toFun value := ⟨value.1,value.2.1,value.2.2⟩
  invFun key := (key.session,key.publicBits,key.root)
  left_inv _ := rfl
  right_inv key := by cases key; rfl

/-- The context inside the `ZkStatement` message, the setup constants, the
circuit's public bits and the root. -/
def first (setup : Setup) (publicCount : ℕ) : PrefixCodec (Key publicCount) :=
  ((bytesValue.prefixed setup.head).pair
    (((tagged publicInputsTag (elementsOf (fieldId .binary) bit publicCount)).prefixed setup.constants).pair
      (tagged commitmentTag digestValue))).equiv (keyData publicCount)

theorem first_encode (setup : Setup) (publicCount : ℕ) (key : Key publicCount) :
    (first setup publicCount).encode key =
      setup.head ++ bytesValue.encode key.session ++ setup.constants ++
      word publicInputsTag ++ (elementsOf (fieldId .binary) bit publicCount).encode key.publicBits ++
      word commitmentTag ++ digestValue.encode key.root := by
  simp only [first,tagged,PrefixCodec.equiv,PrefixCodec.pair,PrefixCodec.prefixed,PrefixCodec.marker,
    keyData,Equiv.coe_fn_symm_mk,List.append_assoc]

def firstBound (setup : Setup) (publicCount : ℕ) : ℕ :=
  setup.head.length+(16+maxLength)+setup.constants.length+(32+publicCount*16)+56

theorem first_length_le (setup : Setup) (publicCount : ℕ) (key : Key publicCount) :
    ((first setup publicCount).encode key).length ≤ firstBound setup publicCount := by
  rw [first_encode,bytesValue_encode]
  simp only [List.length_append,word_length,elementsOf_length _ bit 16 bit_length,digestValue_length]
  have := key.session.bound
  unfold firstBound
  omega

/-! ## Later nodes: the prover messages of each boundary -/

section Packets
variable {g : Standalone.Geometry} {F' : Type}
variable (repr : ProofBodyCodec.Representations F')

/-- Messages written at the frontend's first boundary, before its first
draw: the fingerprint responses. -/
def StartData (F' : Type) : WireBlocks.Start → Type
  | .none => Unit
  | .binary => F' × F'

def startCodec : (start : WireBlocks.Start) → PrefixCodec (StartData F' start)
  | .none => PrefixCodec.unit
  | .binary => tagged fingerprintTag (elementPair (fieldId .binary) repr.binary)

def startCache : (start : WireBlocks.Start) → StartData F' start → ProtocolWrites.Fresh g F'
  | .none, _ => {}
  | .binary, value => { fingerprints := some value }

/-- The prover message of each role. Assertion and row-batching roles
write none; there is no conversion boundary. -/
def RoleData (g : Standalone.Geometry) (F' : Type) : Role → Type
  | .fingerprint => Unit
  | .inputAssertions .. | .assertions .. => Unit
  | .sumcheck .. => F' × F'
  | .terminal .. => F'
  | .combine .. => F' × F'
  | .rowBatching => Unit
  | .conversion => Unit
  | .packing => Fin g.packingDegree → F'
  | .batching => WireBlocks.PackingA g F'
  | .opening => Response g F'

private def responseData (g : Standalone.Geometry) (F : Type) :
    ((Fin (g.rowDimension+g.maskingDegree) → F) × (Fin (2*g.rowDimension) → F)) ≃ Response g F where
  toFun value := ⟨value.1,value.2⟩
  invFun value := (value.h,value.z)
  left_inv _ := rfl
  right_inv value := by cases value; rfl

/-- `PolygeroResponse`: H on the first k+s nodes, then Z on the first 2k. -/
def response : PrefixCodec (Response g F') :=
  tagged responseTag (((elements (fieldId .binary) repr.binary (g.rowDimension+g.maskingDegree)).pair
    (elements (fieldId .binary) repr.binary (2*g.rowDimension))).equiv (responseData g F'))

def packingA : PrefixCodec (WireBlocks.PackingA g F') :=
  if h : g.packingDegree = 1 then by simpa only [WireBlocks.PackingA,h,↓reduceIte] using PrefixCodec.unit
  else by
    simpa only [WireBlocks.PackingA,h,↓reduceIte] using
      tagged packingATag (element (fieldId .binary) repr.binary)

def roleCodec : (role : Role) → PrefixCodec (RoleData g F' role)
  | .fingerprint => PrefixCodec.unit
  | .inputAssertions .. => PrefixCodec.unit
  | .assertions .. => PrefixCodec.unit
  | .sumcheck .. => tagged roundTag (elementPair (fieldId .binary) repr.binary)
  | .terminal .. => tagged crossTag (element (fieldId .binary) repr.binary)
  | .combine .. => tagged claimsTag (elementPair (fieldId .binary) repr.binary)
  | .rowBatching => PrefixCodec.unit
  | .conversion => PrefixCodec.unit
  | .packing => tagged packingUTag (elements (fieldId .binary) repr.binary g.packingDegree)
  | .batching => packingA repr
  | .opening => response repr

private def packingACache (value : WireBlocks.PackingA g F') : Option F' :=
  if h : g.packingDegree = 1 then none else
    some (by simpa only [WireBlocks.PackingA,h,↓reduceIte] using value)

def roleCache : (role : Role) → RoleData g F' role → ProtocolWrites.Fresh g F'
  | .sumcheck .., value => { frontend := .round ⟨value.1,value.2⟩ }
  | .terminal .., value => { frontend := .cross value }
  | .combine .., value => { frontend := .claims value.1 value.2 }
  | .packing, value => { packingU := some value }
  | .batching, value => { packingA := packingACache value }
  | .opening, value => { responses := some value }
  | _, _ => {}

abbrev Data (i : Fin g.roles.length) :=
  StartData F' (WireBlocks.startAt g i) × RoleData g F' (g.roles.get i)

def codec (i : Fin g.roles.length) : PrefixCodec (Data (F' := F') i) :=
  (startCodec repr (WireBlocks.startAt g i)).pair (roleCodec repr (g.roles.get i))

def cache (i : Fin g.roles.length) (value : Data (F' := F') i) : ProtocolWrites.Fresh g F' :=
  let start : ProtocolWrites.Fresh g F' := startCache (WireBlocks.startAt g i) value.1
  let role : ProtocolWrites.Fresh g F' := roleCache (g.roles.get i) value.2
  { fingerprints := start.fingerprints, packingU := role.packingU, packingA := role.packingA,
    frontend := role.frontend, responses := role.responses }

/-! ### Sizes -/

def startLength : WireBlocks.Start → ℕ
  | .none => 0
  | .binary => 32+2*repr.binary.width

def responseLength (g : Standalone.Geometry) : ℕ :=
  8+((24+(g.rowDimension+g.maskingDegree)*repr.binary.width)+
    (24+(2*g.rowDimension)*repr.binary.width))

def roleLength (g : Standalone.Geometry) : Role → ℕ
  | .sumcheck .. => 32+2*repr.binary.width
  | .terminal .. => 32+repr.binary.width
  | .combine .. => 32+2*repr.binary.width
  | .packing => 32+g.packingDegree*repr.binary.width
  | .batching => if g.packingDegree = 1 then 0 else 32+repr.binary.width
  | .opening => responseLength repr g
  | _ => 0

theorem startCodec_length (start : WireBlocks.Start) (value : StartData F' start) :
    ((startCodec repr start).encode value).length = startLength repr start := by
  cases start with
  | none => rfl
  | binary =>
      change ((tagged fingerprintTag (elementPair (fieldId .binary) repr.binary)).encode value).length = _
      simp only [tagged_length,elementPair_length,startLength]
      omega

private theorem cast_length {A B : Type} (h : A = B) (codec : PrefixCodec A) (width : ℕ)
    (hlen : ∀ value, (codec.encode value).length = width) (value : B) :
    ((cast (congrArg PrefixCodec h) codec).encode value).length = width := by
  cases h
  exact hlen value

theorem packingA_length (value : WireBlocks.PackingA g F') :
    ((packingA repr).encode value).length = roleLength repr g .batching := by
  by_cases h : g.packingDegree = 1
  · simp only [packingA,h,↓reduceDIte,roleLength,↓reduceIte]
    exact cast_length (by simp only [WireBlocks.PackingA,h,↓reduceIte]) PrefixCodec.unit 0 (fun _ => rfl) value
  · simp only [packingA,h,↓reduceDIte,roleLength,↓reduceIte]
    exact cast_length (by simp only [WireBlocks.PackingA,h,↓reduceIte])
      (tagged packingATag (element (fieldId .binary) repr.binary)) (32+repr.binary.width) (by
        intro value
        rw [tagged_length,element_length]
        omega) value

theorem response_length (value : Response g F') :
    ((response repr).encode value).length = responseLength repr g := by
  change (word responseTag ++ ((elements (fieldId .binary) repr.binary _).encode value.h ++
    (elements (fieldId .binary) repr.binary _).encode value.z)).length = _
  simp only [List.length_append,word_length,elements_length,responseLength]

theorem roleCodec_length (role : Role) (value : RoleData g F' role) :
    ((roleCodec repr role).encode value).length = roleLength repr g role := by
  cases role with
  | sumcheck side stage round =>
      change ((tagged roundTag (elementPair (fieldId .binary) repr.binary)).encode value).length = _
      rw [tagged_length,elementPair_length]
      simp only [roleLength]
      omega
  | terminal side stage =>
      change ((tagged crossTag (element (fieldId .binary) repr.binary)).encode value).length = _
      rw [tagged_length,element_length]
      simp only [roleLength]
      omega
  | combine side stage entries fragments last =>
      change ((tagged claimsTag (elementPair (fieldId .binary) repr.binary)).encode value).length = _
      rw [tagged_length,elementPair_length]
      simp only [roleLength]
      omega
  | packing =>
      change ((tagged packingUTag (elements (fieldId .binary) repr.binary g.packingDegree)).encode value).length = _
      rw [tagged_length,elements_length]
      simp only [roleLength]
      omega
  | batching => exact packingA_length repr value
  | opening => exact response_length repr value
  | conversion => rfl
  | fingerprint => rfl
  | inputAssertions => rfl
  | assertions => rfl
  | rowBatching => rfl

def dataLength (i : Fin g.roles.length) : ℕ :=
  startLength repr (WireBlocks.startAt g i)+roleLength repr g (g.roles.get i)

theorem codec_length (i : Fin g.roles.length) (value : Data (F' := F') i) :
    ((codec repr i).encode value).length = dataLength repr i := by
  change ((startCodec repr _).encode value.1 ++ (roleCodec repr _).encode value.2).length = _
  rw [List.length_append,startCodec_length,roleCodec_length]
  rfl

/-- An ambient bound on every later node; it adds no bytes. -/
def laterBound (g : Standalone.Geometry) : ℕ :=
  Finset.univ.sup fun i : Fin g.roles.length => dataLength (g := g) repr i

theorem codec_length_le (i : Fin g.roles.length) (value : Data (F' := F') i) :
    ((codec repr i).encode value).length ≤ laterBound repr g := by
  rw [codec_length]
  exact Finset.le_sup (f := fun i : Fin g.roles.length => dataLength (g := g) repr i) (Finset.mem_univ i)

/-! ### Data from the body and from the fresh writes -/

def startFromBody {Auth : Type} (body : Body g F' Auth) :
    (start : WireBlocks.Start) → StartData F' start
  | .none => ()
  | .binary => body.fingerprints

private def packingValues {Auth : Type} (body : Body g F' Auth) (h : g.packingDegree ≠ 1) :
    (Fin g.packingDegree → F') × F' := by
  simpa only [PackingPayload,h,↓reduceIte] using body.packing

def roleFromBody {Auth : Type} (body : Body g F' Auth) :
    (role : Role) → WireBlocks.ValidRole g role → RoleData g F' role
  | .fingerprint, _ => ()
  | .inputAssertions .., _ => ()
  | .assertions .., _ => ()
  | .sumcheck _ stage round, valid =>
      let hs := valid.2.choose
      (body.binary ⟨stage,hs⟩).coefficients ⟨round,valid.2.choose_spec⟩
  | .terminal _ stage, valid => (body.binary ⟨stage,valid.2⟩).cross
  | .combine _ stage .., valid => (body.binary ⟨stage,valid.2⟩).claims
  | .rowBatching, _ => ()
  | .conversion, _ => ()
  | .packing, valid => (packingValues body valid).1
  | .batching, _ => if h : g.packingDegree = 1 then
      (by simpa only [RoleData,WireBlocks.PackingA,h,↓reduceIte] using ()) else
      (by simpa only [RoleData,WireBlocks.PackingA,h,↓reduceIte] using (packingValues body h).2)
  | .opening, _ => body.binaryBackend.response

def fromBody {Auth : Type} (i : Fin g.roles.length) (body : Body g F' Auth) : Data (F' := F') i :=
  (startFromBody body (WireBlocks.startAt g i), roleFromBody body (g.roles.get i) (WireBlocks.role_valid g i))

private def roleBodyCache {Auth : Type} (body : Body g F' Auth) (role : Role) : ProtocolWrites.Fresh g F' where
  packingU := if role = .packing then (ProtocolWrites.packingPair body).map Prod.fst else none
  packingA := if role = .batching then (ProtocolWrites.packingPair body).map Prod.snd else none
  frontend := ProtocolWrites.frontendMessages body role
  responses := if role = .opening then some body.binaryBackend.response else none

private theorem roleFromBody_cache {Auth : Type} (body : Body g F' Auth) (role : Role)
    (valid : WireBlocks.ValidRole g role) :
    roleCache role (roleFromBody body role valid) = roleBodyCache body role := by
  cases role with
  | sumcheck side stage round =>
      obtain ⟨rfl,hs,hn⟩ := valid
      simp only [roleFromBody,roleCache,roleBodyCache,ProtocolWrites.frontendMessages,
        Current.ProtocolWrites.stageMessage,dif_pos hs,Current.ProtocolWrites.layerMessage,dif_pos hn]
      rfl
  | terminal side stage =>
      obtain ⟨rfl,hs⟩ := valid
      simp [roleFromBody,roleCache,roleBodyCache,ProtocolWrites.frontendMessages,
        Current.ProtocolWrites.stageMessage,Current.ProtocolWrites.layerMessage,hs]
  | combine side stage entries fragments last =>
      obtain ⟨rfl,hs⟩ := valid
      simp [roleFromBody,roleCache,roleBodyCache,ProtocolWrites.frontendMessages,
        Current.ProtocolWrites.stageMessage,Current.ProtocolWrites.layerMessage,hs]
  | packing =>
      change g.packingDegree ≠ 1 at valid
      simp [roleFromBody,roleCache,roleBodyCache,ProtocolWrites.frontendMessages,
        ProtocolWrites.packingPair,packingValues,valid]
  | batching =>
      have ha : (roleCache .batching (roleFromBody body .batching valid)).packingA =
          (ProtocolWrites.packingPair body).map Prod.snd := by
        by_cases he : g.packingDegree = 1
        · simp [roleCache,packingACache,he,ProtocolWrites.packingPair]
        · simp [roleCache,packingACache,he,roleFromBody,ProtocolWrites.packingPair,packingValues]
          exact (cast_cast _ _ _).trans (cast_eq _ _)
      exact congrArg (fun value : Option F' => ({ packingA := value } : ProtocolWrites.Fresh g F')) ha
  | conversion => exact False.elim valid
  | _ => rfl

private def startBodyCache {Auth : Type} (body : Body g F' Auth) :
    WireBlocks.Start → ProtocolWrites.Fresh g F'
  | .none => {}
  | .binary => { fingerprints := some body.fingerprints }

private theorem startFromBody_cache {Auth : Type} (body : Body g F' Auth) (start : WireBlocks.Start) :
    startCache (g := g) start (startFromBody body start) = startBodyCache body start := by
  cases start <;> rfl

/-- Each node's cache is the body's fresh writes at its boundary. -/
theorem fromBody_cache {Auth : Type} (i : Fin g.roles.length) (body : Body g F' Auth) :
    cache i (fromBody i body) = ProtocolWrites.fresh body i := by
  unfold cache fromBody
  rw [roleFromBody_cache,startFromBody_cache]
  by_cases hb : i.val = g.binaryStart
  · simp [WireBlocks.startAt,hb,startBodyCache,ProtocolWrites.fresh,roleBodyCache]
  · simp [WireBlocks.startAt,hb,startBodyCache,ProtocolWrites.fresh,roleBodyCache]

section Fresh
variable (shape : WireBlocks.Shape g F')

/-- A node's messages from its fresh writes alone, with public defaults
only off the honest image. The simulator writes these. -/
def startFromFresh (fresh : ProtocolWrites.Fresh g F') :
    (start : WireBlocks.Start) → StartData F' start
  | .none => ()
  | .binary => fresh.fingerprints.getD (shape.zero,shape.zero)

def roleFromFresh (fresh : ProtocolWrites.Fresh g F') : (role : Role) → RoleData g F' role
  | .fingerprint => ()
  | .inputAssertions .. => ()
  | .assertions .. => ()
  | .sumcheck .. => Current.TaggedFormat.polynomial shape.zero fresh.frontend
  | .terminal .. => Current.TaggedFormat.cross shape.zero fresh.frontend
  | .combine .. => Current.TaggedFormat.claims shape.zero fresh.frontend
  | .rowBatching => ()
  | .conversion => ()
  | .packing => fresh.packingU.getD (fun _ => shape.zero)
  | .batching =>
      if h : g.packingDegree = 1 then (by simpa only [RoleData,WireBlocks.PackingA,h,↓reduceIte] using ())
      else (by simpa only [RoleData,WireBlocks.PackingA,h,↓reduceIte] using fresh.packingA.getD shape.zero)
  | .opening => fresh.responses.getD ⟨fun _ => shape.zero,fun _ => shape.zero⟩

def fromFresh (i : Fin g.roles.length) (fresh : ProtocolWrites.Fresh g F') : Data (F' := F') i :=
  (startFromFresh shape fresh (WireBlocks.startAt g i), roleFromFresh shape fresh (g.roles.get i))

private theorem startFromFresh_body_for {Auth : Type} (body : Body g F' Auth) (i : Fin g.roles.length)
    (start : WireBlocks.Start) (hs : WireBlocks.startAt g i = start) :
    startFromFresh shape (ProtocolWrites.fresh body i) start = startFromBody body start := by
  cases start with
  | none => rfl
  | binary =>
      have hb : i.val = g.binaryStart := by
        unfold WireBlocks.startAt at hs
        split_ifs at hs
        simp_all
      simp [startFromFresh,startFromBody,ProtocolWrites.fresh,hb]

private theorem roleFromFresh_body_for {Auth : Type} (body : Body g F' Auth) (i : Fin g.roles.length)
    (role : Role) (hr : g.roles.get i = role) (valid : WireBlocks.ValidRole g role) :
    roleFromFresh shape (ProtocolWrites.fresh body i) role = roleFromBody body role valid := by
  simp only [List.get_eq_getElem] at hr
  cases role with
  | sumcheck side stage round =>
      obtain ⟨rfl,hs,hn⟩ := valid
      simp only [List.get_eq_getElem] at hn
      simp [roleFromFresh,roleFromBody,ProtocolWrites.fresh,hr,
        ProtocolWrites.frontendMessages,Current.ProtocolWrites.stageMessage,
        Current.ProtocolWrites.layerMessage,hs,hn,Current.TaggedFormat.polynomial]
  | terminal side stage =>
      obtain ⟨rfl,hs⟩ := valid
      simp [roleFromFresh,roleFromBody,ProtocolWrites.fresh,hr,
        ProtocolWrites.frontendMessages,Current.ProtocolWrites.stageMessage,
        Current.ProtocolWrites.layerMessage,hs,Current.TaggedFormat.cross]
  | combine side stage entries fragments last =>
      obtain ⟨rfl,hs⟩ := valid
      simp [roleFromFresh,roleFromBody,ProtocolWrites.fresh,hr,
        ProtocolWrites.frontendMessages,Current.ProtocolWrites.stageMessage,
        Current.ProtocolWrites.layerMessage,hs,Current.TaggedFormat.claims]
  | packing =>
      change g.packingDegree ≠ 1 at valid
      simp [roleFromFresh,roleFromBody,ProtocolWrites.fresh,hr,ProtocolWrites.packingPair,valid]
      rfl
  | batching =>
      by_cases hd : g.packingDegree = 1 <;>
        simp [roleFromFresh,roleFromBody,ProtocolWrites.fresh,hr,ProtocolWrites.packingPair,hd]
      rfl
  | conversion => exact False.elim valid
  | _ => simp [roleFromFresh,roleFromBody,ProtocolWrites.fresh,hr]

/-- On the honest image the fresh writes determine the node's messages. -/
theorem fromFresh_body {Auth : Type} (body : Body g F' Auth) (i : Fin g.roles.length) :
    fromFresh shape i (ProtocolWrites.fresh body i) = fromBody i body :=
  Prod.ext (startFromFresh_body_for shape body i _ rfl)
    (roleFromFresh_body_for shape body i _ rfl (WireBlocks.role_valid g i))

end Fresh

/-! ### The opening node -/

theorem startAt_opening : WireBlocks.startAt g g.openingIndex = .none := by
  have hlength := g.roles_length
  have hlast := g.openingIndex_last
  have hb : g.openingIndex.val ≠ g.binaryStart := by
    dsimp only [Geometry.binaryStart]
    omega
  simp only [WireBlocks.startAt,if_neg hb]

private def noneValue (start : WireBlocks.Start) (h : start = .none) : StartData F' start := by
  cases h
  exact ()

private def responseValue (role : Role) (h : role = .opening) (responses : Response g F') :
    RoleData g F' role := by
  cases h
  exact responses

def openingData (responses : Response g F') : Data (F' := F') g.openingIndex :=
  (noneValue _ startAt_opening,responseValue _ g.get_openingIndex responses)

private theorem noneValue_cache (start : WireBlocks.Start) (h : start = .none) :
    startCache (g := g) start (noneValue (F' := F') start h) = {} := by
  cases h
  rfl

private theorem responseValue_cache (role : Role) (h : role = .opening) (responses : Response g F') :
    roleCache role (responseValue role h responses) = { responses := some responses } := by
  cases h
  rfl

theorem openingData_cache (responses : Response g F') :
    cache g.openingIndex (openingData responses) = { responses := some responses } := by
  unfold cache openingData
  rw [noneValue_cache,responseValue_cache]

private theorem startFromBody_none {Auth : Type} (body : Body g F' Auth)
    (start : WireBlocks.Start) (h : start = .none) : startFromBody body start = noneValue start h := by
  cases h
  rfl

private theorem roleFromBody_opening {Auth : Type} (body : Body g F' Auth)
    (role : Role) (h : role = .opening) (valid : WireBlocks.ValidRole g role) :
    roleFromBody body role valid = responseValue role h body.binaryBackend.response := by
  cases h
  rfl

theorem fromBody_opening {Auth : Type} (body : Body g F' Auth) :
    fromBody g.openingIndex body = openingData body.binaryBackend.response :=
  Prod.ext (startFromBody_none body _ startAt_opening) (roleFromBody_opening body _ g.get_openingIndex _)

end Packets

/-! ## The proof body -/

section Body
variable {g : Standalone.Geometry} {F' : Type}
variable (repr : ProofBodyCodec.Representations F')

private abbrev Front (g : Standalone.Geometry) (F' : Type) :=
  Digest × ((F' × F') × (FrontendPayload F' g.binary × PackingPayload F' g.packingDegree))

private abbrev Rows (g : Standalone.Geometry) (F' : Type) :=
  Fin (g.dataRows+3) → Fin g.openings → F'

private abbrev Back (g : Standalone.Geometry) (F' : Type) :=
  Response g F' × (Rows g F' × (Fin g.openings → MerkleNonce))

/-- The root, the fingerprint responses, the sumcheck and the packing. -/
def front (repr : ProofBodyCodec.Representations F') (g : Standalone.Geometry) :
    PrefixCodec (Front g F') :=
  let b := PrefixCodec.field repr.binary
  ProofBodyCodec.digest.pair ((b.pair b).pair
    ((Current.ProofBodyCodec.frontend b g.binary).pair (Current.ProofBodyCodec.packing b g.packingDegree)))

def rows {F : Type} (field : PrefixCodec F) (g : Standalone.Geometry) (count : ℕ) :
    PrefixCodec (Fin count → Fin g.openings → F) :=
  PrefixCodec.vector (PrefixCodec.vector field g.openings) count

/-- The response, the opened rows, then the nonces. -/
def back (repr : ProofBodyCodec.Representations F') (g : Standalone.Geometry) : PrefixCodec (Back g F') :=
  let b := PrefixCodec.field repr.binary
  (ProofBodyCodec.response b g).pair ((rows b g (g.dataRows+3)).pair
    (PrefixCodec.vector Current.ProofBodyCodec.nonce g.openings))

private def bodyData (g : Standalone.Geometry) (F' : Type) :
    ((Front g F' × Back g F') × Digests (OpeningBody.frontierCapacity g)) ≃ FormatBody g F' where
  toFun value :=
    let (commitment,fingerprints,binary,packing) := value.1.1
    let (response,rows,nonce) := value.1.2
    { commitment := commitment, fingerprints := fingerprints, binary := binary, packing := packing
      binaryBackend := ⟨response,rows⟩
      authentication := { nonce := nonce, frontierLength := value.2.1, frontier := value.2.2 } }
  invFun value :=
    (((value.commitment,value.fingerprints,value.binary,value.packing),
      value.binaryBackend.response,value.binaryBackend.rows,value.authentication.nonce),
      ⟨value.authentication.frontierLength,value.authentication.frontier⟩)
  left_inv value := by
    rcases value with ⟨⟨⟨root,fingerprints,binary,packing⟩,response,rows,nonce⟩,⟨length,path⟩⟩
    rfl
  right_inv value := by
    rcases value with ⟨commitment,fingerprints,binary,packing,⟨response,rows⟩,⟨nonce,length,path⟩⟩
    rfl

/-- The frontier field of the body: its u64 count, then its digests. -/
def frontier (g : Standalone.Geometry) : PrefixCodec (Digests (OpeningBody.frontierCapacity g)) :=
  digests (OpeningBody.frontierCapacity g) (OpeningBody.frontierCapacity_lt g)

/-- `LFV9` and the composed body; the frontier ends it, after its count. -/
def body (repr : ProofBodyCodec.Representations F') (g : Standalone.Geometry) :
    WholeCodec (FormatBody g F') :=
  Whole.prefixed (Whole.equiv (Whole.andThen ((front repr g).pair (back repr g))
    (frontier g).whole) (bodyData g F')) ProofBodyCodec.lfv9

theorem body_encode (value : FormatBody g F') :
    (body repr g).encode value =
      ProofBodyCodec.lfv9 ++ Current.ProofBodyCodec.digest.encode value.commitment ++
      repr.binary.encode value.fingerprints.1 ++ repr.binary.encode value.fingerprints.2 ++
      (Current.ProofBodyCodec.frontend (PrefixCodec.field repr.binary) g.binary).encode value.binary ++
      (Current.ProofBodyCodec.packing (PrefixCodec.field repr.binary) g.packingDegree).encode value.packing ++
      (ProofBodyCodec.response (PrefixCodec.field repr.binary) g).encode value.binaryBackend.response ++
      (rows (PrefixCodec.field repr.binary) g (g.dataRows+3)).encode value.binaryBackend.rows ++
      (PrefixCodec.vector Current.ProofBodyCodec.nonce g.openings).encode value.authentication.nonce ++
      (frontier g).encode ⟨value.authentication.frontierLength,value.authentication.frontier⟩ := by
  simp only [body,Whole.prefixed_encode,Whole.equiv_encode,Whole.andThen_encode,front,back,
    PrefixCodec.pair,PrefixCodec.field,bodyData,Equiv.coe_fn_symm_mk,List.append_assoc]
  rfl

private theorem rows_length {F : Type} (field : PrefixCodec F) (width : ℕ)
    (hlen : ∀ value, (field.encode value).length = width) (count : ℕ) (value : Fin count → Fin g.openings → F) :
    ((rows field g count).encode value).length = count*g.openings*width := by
  rw [rows,PrefixCodec.vector_length _ (g.openings*width) (PrefixCodec.vector_length field width hlen g.openings)]
  ring

private theorem response_body_length {F : Type} (field : PrefixCodec F) (width : ℕ)
    (hlen : ∀ value, (field.encode value).length = width) (value : Response g F) :
    ((ProofBodyCodec.response field g).encode value).length = (3*g.rowDimension+g.maskingDegree)*width := by
  change ((PrefixCodec.vector field (g.rowDimension+g.maskingDegree)).encode value.h ++
    (PrefixCodec.vector field (2*g.rowDimension)).encode value.z).length = _
  rw [List.length_append,PrefixCodec.vector_length field width hlen,PrefixCodec.vector_length field width hlen]
  ring

/-- Maximum over the public frontier capacity, with all fixed scalar sizes
included. No part of this bound is serialized. The constant 76 is the magic
(4), the root (32), both fingerprint responses (2*16) and the frontier's
u64 count (8). -/
def bodyBound (g : Standalone.Geometry) : ℕ :=
  76 + Current.ProofBodyBounds.frontendCells g.binary*16 +
    (if g.packingDegree = 1 then 0 else (g.packingDegree+1)*16) +
    (3*g.rowDimension+g.maskingDegree+(g.dataRows+3)*g.openings)*16 +
    merkleNonceBytes*g.openings+32*OpeningBody.frontierCapacity g

theorem body_length_le (value : FormatBody g F') :
    ((body repr g).encode value).length ≤ bodyBound g := by
  have hb : ∀ v, ((PrefixCodec.field repr.binary).encode v).length = 16 :=
    fun v => (repr.binary.length v).trans repr.binaryWidth
  rw [body_encode]
  simp only [List.length_append,Current.ProofBodyBounds.digest_length,repr.binary.length,
    repr.binaryWidth,Current.ProofBodyBounds.frontend_length _ 16 hb,
    Current.ProofBodyBounds.packing_length _ 16 hb,response_body_length _ 16 hb,rows_length _ 16 hb,
    PrefixCodec.vector_length _ merkleNonceBytes Current.ProofBodyBounds.nonce_length,frontier,
    digests_length,ProofBodyCodec.lfv9,List.length_cons,List.length_nil]
  have hfrontier := value.authentication.frontierLength.isLt
  unfold bodyBound merkleNonceBytes
  split_ifs <;> nlinarith

private def proofData (g : Standalone.Geometry) (F' : Type) :
    FormatBody g F' × Digest ≃ Proof g F' (OpeningBody.Authentication g) where
  toFun value := ⟨value.1,value.2⟩
  invFun proof := (proof.body,proof.finalSeal)
  left_inv _ := rfl
  right_inv proof := by cases proof; rfl

/-- The complete proof: the body, then its 32-byte seal block. It depends
on no setup value. -/
def complete (repr : ProofBodyCodec.Representations F') (g : Standalone.Geometry) :
    WholeCodec (Proof g F' (OpeningBody.Authentication g)) :=
  withSeal (body repr g) (proofData g F')

end Body

/-! ## The format -/

section Format
variable {g : Standalone.Geometry} {F' : Type}
variable (repr : ProofBodyCodec.Representations F') (shape : WireBlocks.Shape g F')
variable (setup : Setup) (publicCount : ℕ)

def capacity : ℕ := max (firstBound setup publicCount) (laterBound repr g)

def ordinary (i : Fin g.roles.length) :
    Packet (ProtocolWrites.Fresh g F') (capacity (g := g) repr setup publicCount) where
  Data := Data (F' := F') i
  codec := codec repr i
  role := g.roles.get i
  cache := cache i
  bounded value := (codec_length_le repr i value).trans (le_max_right _ _)

private theorem roles_eq : Role.fingerprint ::
    (List.ofFn (ordinary (g := g) repr setup publicCount)).tail.map Packet.role = g.roles := by
  have hordinary : (List.ofFn (ordinary (g := g) repr setup publicCount)).map Packet.role = g.roles := by
    rw [List.map_ofFn]
    exact List.ofFn_get g.roles
  rw [List.map_tail,hordinary]
  rw [g.roles_eq]
  simp only [List.cons_append,List.tail_cons]

private theorem later_get (i : Fin g.roles.length) (h : i.val-1 <
      (List.ofFn (ordinary (g := g) repr setup publicCount)).tail.length) (hi : i.val ≠ 0) :
    (List.ofFn (ordinary (g := g) repr setup publicCount)).tail.get ⟨i.val-1,h⟩ =
      ordinary repr setup publicCount i := by
  simp only [List.get_eq_getElem,List.getElem_tail,List.getElem_ofFn]
  congr 1
  ext
  simp only
  omega

private theorem packet_block_cast {Fresh : Type} {capacity : ℕ} {first second : Packet Fresh capacity}
    (h : first = second) (value : first.Data) : second.block (h ▸ value) = first.block value := by
  cases h
  rfl

abbrev Request := PublicRequest publicCount
abbrev Base := BoundedBytes (capacity (g := g) repr setup publicCount)

def context (request : Request publicCount) (root : Digest) : Key publicCount :=
  ⟨request.session,request.publicBits,root⟩

def firstBase (key : Key publicCount) : Base (g := g) repr setup publicCount :=
  ⟨(first setup publicCount).encode key,
    (first_length_le setup publicCount key).trans (le_max_left _ _)⟩

/-- The node at boundary `i`: the statement, or the prover messages of the
fresh writes there. -/
def node (request : Request publicCount) (root : Digest) (i : Fin g.roles.length)
    (fresh : ProtocolWrites.Fresh g F') : Base (g := g) repr setup publicCount :=
  if i.val = 0 then firstBase repr setup publicCount (context publicCount request root)
  else ((ordinary repr setup publicCount i).block (fromFresh shape i fresh)).1

def block (request : Request publicCount) (body : FormatBody g F') (i : Fin g.roles.length) :
    Block (capacity (g := g) repr setup publicCount) (ProtocolWrites.Fresh g F') :=
  (node repr shape setup publicCount request body.commitment i (ProtocolWrites.fresh body i),
    ProtocolWrites.fresh body i)

private theorem fresh_zero (body : FormatBody g F') (i : Fin g.roles.length) (hi : i.val = 0) :
    ProtocolWrites.fresh body i = {} := by
  have hb : i.val ≠ g.binaryStart := by simp only [hi,Geometry.binaryStart]; omega
  have hr : g.roles.get i = .fingerprint := by simp [List.get_eq_getElem,g.roles_eq,hi]
  simp only [ProtocolWrites.fresh,hb,if_false,hr,reduceCtorEq,ProtocolWrites.frontendMessages]

theorem block_pos (request : Request publicCount) (body : FormatBody g F')
    (i : Fin g.roles.length) (hi : i.val ≠ 0) :
    block repr shape setup publicCount request body i =
      (ordinary repr setup publicCount i).block (fromBody i body) := by
  apply Prod.ext
  · simp only [block,node,if_neg hi,fromFresh_body]
  · exact (fromBody_cache i body).symm

def openingBase (responses : Response g F') : Base (g := g) repr setup publicCount :=
  ((ordinary repr setup publicCount g.openingIndex).block (openingData responses)).1

/-- The standalone format. -/
@[reducible] def format : Format g F' publicCount where
  wire := wire
  Key := Key publicCount
  keyFintype := inferInstance
  capacity := capacity (g := g) repr setup publicCount
  first := first setup publicCount
  first_bounded key := (first_length_le setup publicCount key).trans (le_max_left _ _)
  later := (List.ofFn (ordinary (g := g) repr setup publicCount)).tail
  roles_eq := roles_eq repr setup publicCount
  body := body repr g
  scalars := repr
  binaryPublic := shape.binaryPublic
  context := context publicCount
  root := Key.root
  root_context _ _ := rfl
  hashPublic key := some key.publicBits
  hashPublic_context _ _ := rfl
  jointContext := Current.MerkleWireCodec.hashDomain
  openingBase := openingBase repr setup publicCount
  Metadata _ := Unit
  block _ _ request body i _ := block repr shape setup publicCount request body i
  block_zero _ _ request body i _ hi := by
    simp only [block,node,if_pos hi,fresh_zero body i hi]
    rfl
  block_fresh _ _ _ _ _ _ := rfl
  block_opening _ _ request body _ := by
    have hi : g.openingIndex.val ≠ 0 := by
      have h := g.openingIndex_last
      have hlength := g.roles_length
      omega
    rw [block_pos repr shape setup publicCount request body _ hi,fromBody_opening]
    exact Prod.ext rfl (openingData_cache _)
  block_independent _ _ _ _ _ _ _ _ := rfl
  block_later _ _ request body i _ hi :=
    ⟨(later_get repr setup publicCount i _ hi).symm ▸ fromBody i body,
      (block_pos repr shape setup publicCount request body i hi).trans (packet_block_cast _ _).symm⟩
  bodyBound := bodyBound g
  body_bound := body_length_le repr
  node _ _ request root i writes _ := node repr shape setup publicCount request root i (writes (Fin.last i.val))
  block_node _ _ _ _ _ _ := rfl

end Format
end LfzkV2.Standalone.TaggedFormat

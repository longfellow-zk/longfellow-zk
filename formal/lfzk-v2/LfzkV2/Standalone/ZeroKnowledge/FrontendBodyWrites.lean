import LfzkV2.Standalone.ZeroKnowledge.FrontendRoleWrites
import LfzkV2.Standalone.ZeroKnowledge.CompleteFrontendBody
import LfzkV2.Standalone.ZeroKnowledge.FrontendSimulationWrites

/-! The fresh-write sequence stored by the public frontend simulator is
the prefix of the actual complete-body encoder
(`Current.ZeroKnowledge.Frontend.BodyWrites` for one field). The
fingerprint responses occur once at the frontend's opening boundary; frontend
fragments introduce no extra message or boundary. This is a static
body/schedule identity. -/
noncomputable section
namespace LfzkV2.Standalone.ZeroKnowledge.Frontend.BodyWrites
open LfzkV2.Current hiding LayerPayload
open LfzkV2.Current.ZeroKnowledge LfzkV2.Current.ZeroKnowledge.Frontend
open SumcheckV2
open scoped Classical
variable {g : Standalone.Geometry} {F' Authentication : Type}

def pureFresh (body : Body g F' Authentication) (role : Role) : ProtocolWrites.Fresh g F' :=
  { frontend := ProtocolWrites.frontendMessages body role }

def atRole (body : Body g F' Authentication) (index : ℕ) (role : Role) : ProtocolWrites.Fresh g F' where
  fingerprints := if index = g.binaryStart then some body.fingerprints else none
  packingU := if role = .packing then (ProtocolWrites.packingPair body).map Prod.fst else none
  packingA := if role = .batching then (ProtocolWrites.packingPair body).map Prod.snd else none
  frontend := ProtocolWrites.frontendMessages body role
  responses := if role = .opening then some body.binaryBackend.response else none

theorem mapIdx_ofFn {A V : Type} (items : List A) (f : ℕ → A → V) :
    items.mapIdx f = List.ofFn (fun i : Fin items.length => f i.val (items.get i)) := by
  induction items generalizing f with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.mapIdx_cons,List.ofFn_succ,ih,List.get_cons_zero,Fin.val_zero,Fin.val_succ]
      rfl

theorem bodyPrefix (body : Body g F' Authentication) :
    List.ofFn (fun i : Fin g.batchingIndex.val => ProtocolWrites.fresh body
      ⟨i.val,by have := i.isLt; have := g.batchingIndex.isLt; omega⟩) =
      g.backendPrefix.mapIdx (atRole body) := by
  rw [mapIdx_ofFn]
  congr 1
  funext i
  have role : g.roles.get ⟨i.val,by have := i.isLt; have := g.batchingIndex.isLt; omega⟩ = g.backendPrefix.get i := by
    simp only [g.roles_eq_backend,List.get_eq_getElem,List.getElem_append_left i.isLt]
    rfl
  simp only [ProtocolWrites.fresh,atRole,role]

theorem at_frontend (body : Body g F' Authentication) (index : ℕ) (role : Role) (side : Side)
    (owned : frontendSide role = some side) :
    atRole body index role =
      { fingerprints := if index = g.binaryStart then some body.fingerprints else none
        frontend := ProtocolWrites.frontendMessages body role } := by
  cases role <;> simp only [frontendSide,Option.some.injEq,reduceCtorEq] at owned
  all_goals rfl

theorem first_pure (body : Body g F' Authentication) (frontend : Frontend) (side : Side) :
    (frontend.roles side).head?.map (pureFresh body) = some {} := by
  simp only [Frontend.roles,List.head?_cons,Option.map_some,Option.some.injEq]
  unfold Frontend.opening
  split <;> rfl

theorem mapIdx_ignore {A V : Type} (items : List A) (f : A → V) :
    items.mapIdx (fun _ item => f item) = items.map f := by
  induction items with
  | nil => rfl
  | cons head tail ih => simpa only [List.mapIdx_cons,List.map_cons] using congrArg (List.cons (f head)) ih

theorem carry_first {A V : Type} (items : List A) (ordinary : A → V) (pending : V)
    (nonempty : items ≠ []) :
    items.mapIdx (fun index item => if index = 0 then pending else ordinary item) =
      pending :: (items.map ordinary).tail := by
  cases items with
  | nil => contradiction
  | cons head tail =>
      simp only [List.mapIdx_cons,List.map_cons,List.tail_cons]
      simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,mapIdx_ignore]

theorem frontend_nonempty (body : Body g F' Authentication) (frontend : Frontend) (side : Side) :
    frontend.roles side ≠ [] := by
  intro empty
  have first := first_pure body frontend side
  rw [empty] at first
  cases first

theorem first_get (body : Body g F' Authentication) (frontend : Frontend) (side : Side)
    (positive : 0 < (frontend.roles side).length) :
    pureFresh body (frontend.roles side)[0] = {} := by
  have first := first_pure body frontend side
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive,Option.map_some] at first
  exact Option.some.inj first

theorem binary_map (body : Body g F' Authentication) :
    (g.binary.roles .binary).mapIdx (fun i role => atRole body (i+g.binaryStart) role) =
      ({ fingerprints := some body.fingerprints } : ProtocolWrites.Fresh g F') ::
        ((g.binary.roles .binary).map (pureFresh body)).tail := by
  rw [← carry_first _ (pureFresh body) _ (frontend_nonempty body g.binary .binary)]
  apply List.mapIdx_eq_mapIdx_iff.mpr
  intro i bound
  have owned := RuntimeShape.frontend_side .binary g.binary ((g.binary.roles .binary)[i]) (List.getElem_mem bound)
  rw [at_frontend body (i+g.binaryStart) _ .binary owned]
  by_cases zero : i = 0
  · subst i
    have empty := congrArg ProtocolWrites.Fresh.frontend (first_get body g.binary .binary bound)
    simp only [pureFresh] at empty
    simp only [Nat.zero_add,↓reduceIte,empty]
  · have fingerprints : i+g.binaryStart ≠ g.binaryStart := by omega
    simp only [if_neg zero,if_neg fingerprints,pureFresh]

theorem backend_map (body : Body g F' Authentication) (packing : g.packingDegree ≠ 1) :
    g.backendPrefix.mapIdx (atRole body) =
      [WriteLog.empty] ++
        ({ fingerprints := some body.fingerprints } :: ((g.binary.roles .binary).map (pureFresh body)).tail) ++
        [{ packingU := (ProtocolWrites.packingPair body).map Prod.fst }] := by
  have roles : g.backendPrefix = [.fingerprint] ++ g.binary.roles .binary ++ [.packing] := by
    simp only [Standalone.Geometry.backendPrefix,if_neg packing]
  rw [roles,List.mapIdx_append,List.mapIdx_append]
  have start : ([Role.fingerprint] : List Role).length = g.binaryStart := rfl
  rw [start,binary_map]
  simp only [List.length_append,start,List.mapIdx_cons,List.mapIdx_nil,Nat.zero_add]
  have notFirst : (0 : ℕ) ≠ g.binaryStart := by unfold Standalone.Geometry.binaryStart; omega
  have notBinary : g.binaryStart+(g.binary.roles .binary).length ≠ g.binaryStart := by
    have := List.length_pos_iff.mpr (frontend_nonempty body g.binary .binary)
    omega
  simp only [atRole,if_neg notFirst,if_neg notBinary,ProtocolWrites.frontendMessages,
    reduceCtorEq,↓reduceIte,List.append_assoc]
  rfl

section Runtime
variable {c : Standalone.CertifiedProfile} {B : Type} [Field B] [Fintype B] [DecidableEq B] [Algebra (ZMod 2) B]
variable (S : Runtime c B) {Key Base C : Type}

def rawWrites (result : CompleteSimulation.RawResult S Key Base C) : List (CompleteSimulation.Fresh S) :=
  [WriteLog.empty] ++
    WriteLog.snapshots (Equiv.refl B) { fingerprints := some result.fingerprints }
      (Prefix.circuit S.plan result.binaryPayload false) ++
    [{ packingU := some result.packing.1 }]

theorem raw_bodyPrefix (root : Digest) (result : CompleteSimulation.RawResult S Key Base C) :
    List.ofFn (fun i : Fin S.g.batchingIndex.val => ProtocolWrites.fresh
      (CompleteFrontendBody.rawBody S root result)
      ⟨i.val,by have := i.isLt; have := S.g.batchingIndex.isLt; omega⟩) =
        rawWrites S result := by
  let body := CompleteFrontendBody.rawBody S root result
  have binaryMap :
      (S.plan.frontend.roles .binary).map
          (fun role => WriteLog.withMessage (Equiv.refl B) {}
            (Prefix.roleWrite (CompleteShape.bodyEquiv S.plan result.binaryPayload) role)) =
        (S.plan.frontend.roles .binary).map (pureFresh body) := by
    apply List.map_congr_left
    intro role member
    exact Prefix.role_snapshot body role (RuntimeShape.frontend_side .binary S.plan.frontend role member)
  have binarySnap := Prefix.circuit_snapshots (Equiv.refl B) S.plan result.binaryPayload
    ({ fingerprints := some result.fingerprints } : CompleteSimulation.Fresh S)
  rw [binaryMap] at binarySnap
  rw [bodyPrefix,backend_map body S.g.packingNontrivial.ne',CompleteFrontendBody.packingPair_rawBody]
  change [WriteLog.empty] ++
      ({ fingerprints := some result.fingerprints } :: ((S.plan.frontend.roles .binary).map (pureFresh body)).tail) ++
      [{ packingU := some result.packing.1 }] = _
  rw [← binarySnap]
  rfl

theorem raw_pending (root : Digest) (result : CompleteSimulation.RawResult S Key Base C) :
    ProtocolWrites.fresh (CompleteFrontendBody.rawBody S root result) S.g.batchingIndex =
      { packingA := some result.packing.2 } := by
  have counter : S.g.batchingIndex.val = (S.plan.frontend.roles .binary).length+2 := by
    simp only [Standalone.Geometry.batchingIndex,Standalone.Geometry.backendPrefix,
      if_neg S.g.packingNontrivial.ne',List.length_append,List.length_cons,List.length_nil]
    change 0+1+(S.plan.frontend.roles .binary).length+1 = _
    omega
  have notBinary : S.g.batchingIndex.val ≠ S.g.binaryStart := by
    rw [counter]
    change _ ≠ 1
    omega
  simp only [ProtocolWrites.fresh,Standalone.Geometry.get_batchingIndex,if_neg notBinary,
    ProtocolWrites.frontendMessages,reduceCtorEq,↓reduceIte,CompleteFrontendBody.packingPair_rawBody]
  rfl

variable (samples : CompleteSimulation.Samples B C)
variable (base : CompleteSimulation.BaseWriter S (Base := Base) (C := C))
variable (H : CompleteSimulation.Point S (Key := Key) (Base := Base) → Digest × C)

theorem simulated_bodyPrefix (root : Digest) (context : Key) (coins : CompleteSimulation.Coins S) :
    SimulationWrites.writes S coins =
      List.ofFn (fun i : Fin S.g.batchingIndex.val => ProtocolWrites.fresh
        (CompleteFrontendBody.body S root (CompleteSimulation.simulate S samples base H context coins))
        ⟨i.val,by have := i.isLt; have := S.g.batchingIndex.isLt; omega⟩) := by
  rw [CompleteFrontendBody.body,raw_bodyPrefix]
  rfl

end Runtime

end LfzkV2.Standalone.ZeroKnowledge.Frontend.BodyWrites

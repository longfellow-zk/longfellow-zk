import LfzkV2.Current.QueryPacket
import LfzkV2.Current.PacketReplay
import LfzkV2.Standalone.ReplayBlocks

/-! The one-field part of `Current.PacketReplay`; the generic part is imported. -/
noncomputable section
namespace LfzkV2.Standalone.CanonicalReplay
open LfzkV2.Current
open CanonicalPrefix QueryRuntime
open scoped Classical
open LfzkV2.Current.CanonicalReplay
section Replay
variable {g : Standalone.Geometry} {F' : Type} {Auth Key Fresh C : Type} {capacity : ℕ}
variable (e : Replay.Encoding g F' Auth Key (Block capacity Fresh) C)
variable (bodyCodec : WholeCodec (Body g F' Auth))
variable (packets : List (Packet Fresh capacity)) (hroles : packets.map Packet.role = g.roles)
variable (producer : Replay.Output g F' Auth → (i : Fin packets.length) →
  (Fin i.val → C) → (packets.get i).Data)

/-- The representation identity is discharged by the packet-based encoding
constructor. It concerns actual physical writes and parsed caches together. -/
def index (i : Fin packets.length) : Fin g.roles.length :=
  Fin.cast (by simpa only [List.length_map] using congrArg List.length hroles) i

/-- Collect the actual packet data using the same strict-prefix challenge
tape as the runtime encoder. This is a witness for canonicality, not extra
serialized proof data. -/
def replayValues (initialLink : Digest) (proof : Replay.Output g F' Auth)
    (H : Replay.Point g F' Auth Key (Block capacity Fresh) → Digest × C) : Values packets :=
  Values.ofFn packets (fun i => producer proof i
    (fun j => (H ((e.chain initialLink).point proof H j.val)).2))

private theorem replay_terminalBody (initialLink : Digest) (proof : Replay.Output g F' Auth)
    (H : Replay.Point g F' Auth Key (Block capacity Fresh) → Digest × C)
    (n : ℕ) (hn : n ≤ g.roles.length) :
    terminalBody ((e.chain initialLink).point proof H n) =
      if n = g.roles.length then some proof.body else none := by
  have hr := (e.chain initialLink).point_rank proof H hn
  have hb := e.replay_body initialLink proof H n
  cases hp : (e.chain initialLink).point proof H n with
  | round i history block =>
      rw [hp] at hr
      change i.val = n at hr
      have hi := i.isLt
      simp only [terminalBody,if_neg (by omega : n ≠ g.roles.length)]
  | finalSeal history body =>
      rw [hp] at hr
      change g.roles.length = n at hr
      have hbody := hb history body hp
      simp only [terminalBody,if_pos hr.symm,hbody]

/-- Every real replay point is a canonical parsed-prefix image once each
round's block is constructed from its public packet producer. No assertion
that all queries are canonical is required. -/
theorem point_eq_replay
    (hblock : ∀ proof i past,
      e.block proof (index packets hroles i) past = (packets.get i).block (producer proof i past))
    (initialLink : Digest) (proof : Replay.Output g F' Auth)
    (hbody : (bodyCodec.encode proof.body).length ≤ maxLength)
    (H : Replay.Point g F' Auth Key (Block capacity Fresh) → Digest × C)
    (n : ℕ) (hn : n ≤ packets.length) :
    pointAt bodyCodec packets hroles (e.context proof)
      (replayValues e packets producer initialLink proof H)
      (fun i => (H ((e.chain initialLink).point proof H i.val)).1) ⟨proof.body,hbody⟩ n hn =
        (e.chain initialLink).point proof H n := by
  have hlen : packets.length = g.roles.length := by
    simpa only [List.length_map] using congrArg List.length hroles
  let values := replayValues e packets producer initialLink proof H
  let links : Fin packets.length → Digest := fun i => (H ((e.chain initialLink).point proof H i.val)).1
  let expected := fun n hn => pointAt bodyCodec packets hroles (e.context proof) values links ⟨proof.body,hbody⟩ n hn
  have hrank : ∀ n hn, (expected n hn).rank = n := by
    intro n hn
    exact (reindex_rank hroles _).trans (embed_valueAt_rank bodyCodec packets values links _ n hn _)
  have hrealrank : ∀ n (hn : n ≤ packets.length),
      Input.rank ((e.chain initialLink).point proof H n) = n := by
    intro n hn
    exact (e.chain initialLink).point_rank proof H (by omega)
  have hcontext : ∀ n hn, (expected n hn).context = ((e.chain initialLink).point proof H n).context := by
    intro n hn
    rw [e.point_context]
    exact (reindex_context hroles _).trans (embed_context bodyCodec _ _ _)
  have hblocks : ∀ n hn, (expected n hn).block = ((e.chain initialLink).point proof H n).block := by
    intro n hn
    by_cases hlt : n < packets.length
    · let i : Fin packets.length := ⟨n,hlt⟩
      change (reindex hroles _).block = _
      rw [reindex_block]
      have hb := embed_valueAt_block bodyCodec packets values links ⟨proof.body,hbody⟩ i (e.context proof)
      have hv : Values.get values i = producer proof i
          (fun j => (H ((e.chain initialLink).point proof H j.val)).2) := Values.get_ofFn _ _ _
      rw [hv] at hb
      have ha := e.point_block initialLink proof H (index packets hroles i)
      rw [hblock] at ha
      exact hb.trans ha.symm
    · have he : n = packets.length := by omega
      rw [block_none _ ((hrank n hn).trans (he.trans hlen)),
        block_none _ ((hrealrank n hn).trans (he.trans hlen))]
  have hbodies : ∀ n hn, terminalBody (expected n hn) = terminalBody ((e.chain initialLink).point proof H n) := by
    intro n hn
    change terminalBody (reindex hroles _) = _
    rw [reindex_terminalBody,embed_valueAt_terminalBody]
    rw [replay_terminalBody e initialLink proof H n (by omega),hlen]
  change expected n hn = _
  induction n with
  | zero =>
      refine point_ext initialLink (expected 0 hn) ((e.chain initialLink).point proof H 0)
        ((hrank 0 hn).trans (hrealrank 0 hn).symm) ?_ ?_
        (hcontext 0 hn) (hblocks 0 hn) (hbodies 0 hn)
      · exact (parent_zero _ (hrank 0 hn)).trans (parent_zero _ (hrealrank 0 hn)).symm
      · exact (claimed_zero initialLink _ (hrank 0 hn)).trans
          (claimed_zero initialLink _ (hrealrank 0 hn)).symm
  | succ n ih =>
      have hlt : n < packets.length := by omega
      have hprev := ih (by omega)
      let block := if hnext : n+1 < packets.length then
          (packets.get ⟨n+1,hnext⟩).block (Values.get values ⟨n+1,hnext⟩)
        else (packets.get ⟨n,hlt⟩).block (Values.get values ⟨n,hlt⟩)
      have hstep : expected (n+1) hn = next proof.body block (links ⟨n,hlt⟩) (expected n (by omega)) := by
        change reindex hroles _ = _
        erw [embed_valueAt_succ bodyCodec packets values links _ n hlt _ block
          (by intro h; simp only [block,dif_pos h]),reindex_next]
        rfl
      refine point_ext initialLink (expected (n+1) hn) ((e.chain initialLink).point proof H (n+1))
        ((hrank (n+1) hn).trans (hrealrank (n+1) hn).symm) ?_ ?_
        (hcontext (n+1) hn) (hblocks (n+1) hn) (hbodies (n+1) hn)
      · have hp := next_parent proof.body block (links ⟨n,hlt⟩) (expected n (by omega))
          (by rw [hrank]; omega)
        exact (congrArg Input.parent hstep).trans
          (hp.trans ((congrArg some hprev).trans ((e.chain initialLink).point_parent proof H (by omega)).symm))
      · have hp := next_claimed proof.body block (links ⟨n,hlt⟩) initialLink (expected n (by omega))
          (by rw [hrank]; omega)
        exact (congrArg (Input.claimed initialLink) hstep).trans
          (hp.trans ((e.chain initialLink).point_link proof H (by omega)).symm)

end Replay


end LfzkV2.Standalone.CanonicalReplay

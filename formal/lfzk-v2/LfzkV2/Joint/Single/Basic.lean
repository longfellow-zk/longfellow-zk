import LfzkV2.Joint.Backend

/-! The basic one-field family and its coordinate equivalences. The standalone
v2 proof (`ZkProver`, `ZkVerifier`) commits one field: the Rust joint wrapper
runs with a single participant. -/
namespace LfzkV2.Joint.Single
open RecursivePolygero LigeroFamily
variable {k s n t : ℕ} (P : Joint.Participant k s n t)

def family : Family k s n t where
  count := 1
  nonempty := Nat.one_pos
  participant := fun _ => P

/-- Unlike `Equiv.funUnique`, both directions reduce definitionally. -/
private def finOneEquiv (β : Type _) : (Fin 1 → β) ≃ β where
  toFun f := f 0
  invFun b _ := b
  left_inv f := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv _ := rfl

def statementEquiv : (family P).Statement ≃ P.Statement := finOneEquiv P.Statement
def oracleEquiv : (family P).Oracle ≃ P.Oracle := finOneEquiv P.Oracle
def coinEquiv : (family P).Coin ≃ P.Coin := finOneEquiv P.Coin
def responseEquiv : (family P).Response ≃ P.Response := finOneEquiv P.Response
def leafEquiv : (family P).Leaf ≃ P.Leaf := finOneEquiv P.Leaf

theorem verify_iff (σ : P.Statement) (W : (family P).Oracle)
    (coin : P.Coin) (response : P.Response) (Q : QuerySet n t) :
    (family P).Verify ((statementEquiv P).symm σ) W
      ((coinEquiv P).symm coin) ((responseEquiv P).symm response) Q ↔
    P.backend.layer.verify σ (oracleEquiv P W) coin response (P.localQuery Q) := by
  change (∀ i : Fin 1, _) ↔ _
  rw [Fin.forall_fin_one]
  rfl

end LfzkV2.Joint.Single

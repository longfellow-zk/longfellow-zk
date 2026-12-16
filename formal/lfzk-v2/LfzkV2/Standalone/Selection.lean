import WitnessSelection.Collision

/-! The early one-field extraction view (`Current.Selection` without the prime
side). Selection takes the committed list, fingerprint coefficients and
response. It neither runs sumcheck nor depends on the later Polygero
statement; backend recovery still has to supply a matching member. -/
namespace LfzkV2.Standalone.Selection
open Finset WitnessSelection
open scoped Classical

variable {B IB : Type}

structure Context (B IB : Type) where
  list : Finset (Candidate B IB)
  coins : Coins B IB
  response : B × B

section Fingerprints
variable [Field B] [Fintype B] [DecidableEq B] [Fintype IB] [DecidableEq IB]

def Context.Matches (c : Context B IB) (w : Candidate B IB) : Prop :=
  w ∈ c.list ∧ fingerprint c.coins w = c.response

def Context.Collision (c : Context B IB) : Prop := c.coins ∈ badCoins c.list

noncomputable def Context.extract (c : Context B IB) : Option (Candidate B IB) :=
  select c.list c.coins c.response

theorem Context.extract_of_match (c : Context B IB) (w : Candidate B IB)
    (hgood : ¬ c.Collision) (hmatch : c.Matches w) : c.extract = some w :=
  select_of_match c.list c.coins c.response hgood w hmatch.1 hmatch.2

end Fingerprints
end LfzkV2.Standalone.Selection

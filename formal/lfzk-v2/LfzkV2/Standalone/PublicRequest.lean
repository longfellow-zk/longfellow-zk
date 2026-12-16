import LfzkV2.Current.CanonicalPrefix

/-! The public request a standalone proof answers (`Current.PublicRequest`
for one field): the statement context and the circuit's public bits. -/
namespace LfzkV2.Standalone
open LfzkV2.Current

structure PublicRequest (publicCount : ℕ) where
  session : BoundedBytes CanonicalPrefix.maxLength
  publicBits : Fin publicCount → Bool

end LfzkV2.Standalone

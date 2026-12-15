import Mathlib

def wishpool_target_prop : Prop := (
({p : ℕ | p.Prime ∧ (8 * p ^ 2 + 1).Prime} : Set ℕ).Infinite
)

import Target

theorem prime_input_of_prime_value {p : ℕ} (hp : p.Prime)
    (hv : (8 * p ^ 2 + 1).Prime) : p = 3 := by
  by_contra hne
  have hndvd : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · exact hne h.symm
  have hmod0 : p % 3 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
  have hmodlt : p % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hmod : (8 * p ^ 2 + 1) % 3 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rcases hcases with h | h <;> rw [h]
  have hdiv : 3 ∣ 8 * p ^ 2 + 1 := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hv).mp hdiv with h | h
  · omega
  · have hp2 := hp.two_le
    nlinarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hsubset :
      {p : ℕ | p.Prime ∧ (8 * p ^ 2 + 1).Prime} ⊆ ({3} : Set ℕ) := by
    intro p hp
    exact Set.mem_singleton_iff.mpr (prime_input_of_prime_value hp.1 hp.2)
  exact ((Set.finite_singleton 3).subset hsubset).not_infinite h

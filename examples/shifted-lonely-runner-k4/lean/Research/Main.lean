import Research.Prime107Proof

namespace Research

theorem shifted_lonely_runner_four (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  obtain ⟨d, u, c, hd, hupos, huinj, hdu, hbez⟩ := normalize_four v hpos hinj
  obtain ⟨t, ht⟩ :=
    shifted_primitive_of_mod107 u hupos huinj (gcd_four_eq_one_of_sum u c hbez) s
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨t / (d : ℝ), fun i m => ?_⟩
  have heq : (d : ℝ) * (u i : ℝ) = (v i : ℝ) := by exact_mod_cast hdu i
  rw [← heq, ← mul_assoc, div_mul_cancel₀ _ hd']
  exact ht i m

end Research

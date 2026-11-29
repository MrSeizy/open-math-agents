import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2
-- Credit: @MrSeizy
-- H1 := ∀ (s : ℕ → ℕ) (n : ℕ), 0 < s 0 →     (∀ i < n, 3*s i ≤ s (i+1)) →     ∃ c : ℕ → Fin 2, ∀ x i : ℕ, i ≤ n →       c x = c (x+s i) → c (x+s i) ≠ c (x+2*s i)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro s n hs hg
  obtain ⟨l, _hn, hcond⟩ := LacunaryStep142.intervals s n hs hg
  obtain ⟨c, hc⟩ := LacunaryStep142.separating l
  refine ⟨c, ?_⟩
  intro x i hi hEq
  apply hc x (s i) _ hEq
  exact hcond l le_rfl (le_add_of_nonneg_right (by positivity)) i hi


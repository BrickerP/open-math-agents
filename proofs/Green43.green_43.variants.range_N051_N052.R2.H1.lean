import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R2

-- Step Green43.green_43.variants.range_N051_N052.R2.H1: hypothesis H1 of reduction Green43.green_43.variants.range_N051_N052.R2
-- Credit: @BrickerP
-- H1 := (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℕ → ℤ,       c * N ≤ Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))) →     Green43.SievedLowerBound (fun N => (N : ℝ) ^ (0.51 : ℝ)) (fun N => (N : ℝ) ^ (0.52 : ℝ))

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R2.H1 := by
  intro h
  obtain ⟨c, hc, hev⟩ := h
  intro ε hε
  have htend :
      Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hge : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) / c ≤ (N : ℝ) ^ ε :=
    htend.eventually_ge_atTop ((1 : ℝ) / c)
  have hpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < N := Filter.eventually_gt_atTop 0
  filter_upwards [hev, hge, hpos] with N hcard hpow hN a
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hεpos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN0 ε
  have hone : (1 : ℝ) ≤ c * (N : ℝ) ^ ε := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hpow
  have hle : (N : ℝ) ^ (1 - ε) ≤ c * N := by
    rw [Real.rpow_sub hN0, Real.rpow_one, div_le_iff₀ hεpos]
    calc
      (N : ℝ) = (N : ℝ) * 1 := by ring
      _ ≤ (N : ℝ) * (c * (N : ℝ) ^ ε) := by gcongr
      _ = c * N * (N : ℝ) ^ ε := by ring
  exact hle.trans (by exact_mod_cast hcard a)

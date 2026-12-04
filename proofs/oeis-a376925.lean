import OMAStatements.S_oeis_a376925

open OMA.S_oeis_a376925

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 :=
  Nat.nth_prime_one_eq_three

private lemma prime_eq_two_or_three {q : ℕ} (hq : q.Prime) (hle : q ≤ 3) : q = 2 ∨ q = 3 := by
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q <;> simp_all

private lemma smooth_form (a b : ℕ) : IsSmooth 3 (2 ^ a * 3 ^ b) := by
  refine ⟨Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _), ?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with hd2 | hd3
  · have : q = 2 :=
      (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (Nat.Prime.dvd_of_dvd_pow hq hd2)
    omega
  · have : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (Nat.Prime.dvd_of_dvd_pow hq hd3)
    omega

private lemma factors_of_smooth {m : ℕ} (hs : IsSmooth 3 m) : ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
  rcases hs with ⟨hm0, hprime⟩
  suffices ∀ n, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 3) → ∃ a b : ℕ, n = 2 ^ a * 3 ^ b by
    exact this m hm0 hprime
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn0 hprime
    by_cases h1 : n = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hp23 := prime_eq_two_or_three hp (hprime p hp hdvd)
      obtain ⟨n', hn'⟩ := hdvd
      have hn'pos : 0 < n' := by
        rcases Nat.eq_zero_or_pos n' with h0 | h0
        · rw [h0, Nat.mul_zero] at hn'
          omega
        · exact h0
      have hlt : n' < n := by
        rw [hn']
        calc
          n' = 1 * n' := by rw [one_mul]
          _ < 2 * n' := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) hn'pos
          _ ≤ p * n' := Nat.mul_le_mul_right _ hp.two_le
      have hprime' : ∀ q : ℕ, q.Prime → q ∣ n' → q ≤ 3 := by
        intro q hq hqd
        apply hprime q hq
        exact hqd.trans ⟨p, by rw [hn', Nat.mul_comm]⟩
      obtain ⟨a, b, hab⟩ := ih n' hlt hn'pos hprime'
      rcases hp23 with rfl | rfl
      · exact ⟨a + 1, b, by rw [hn', hab]; ring⟩
      · exact ⟨a, b + 1, by rw [hn', hab]; ring⟩

private lemma three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = if Even k then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hk' : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        simpa using hk
      simp [hk, hk']
    · have hk' : Even (k + 1) := by
        rw [Nat.even_add_one]
        simpa using hk
      simp [hk, hk']

private lemma pow_two_mod_eight_of_ge_three {a : ℕ} (ha : 3 ≤ a) : 2 ^ a % 8 = 0 := by
  have hdvd : 8 ∣ 2 ^ a := by
    have : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
    simpa using this
  exact Nat.mod_eq_zero_of_dvd hdvd

private lemma two_pow_add_one_le {a f : ℕ} (h : 2 ^ a + 1 = 3 ^ f) : 3 ^ f ≤ 9 := by
  by_cases ha : a ≤ 3
  · have h8 : 2 ^ a ≤ 8 := by
      calc
        2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) ha
        _ = 8 := by decide
    omega
  · exfalso
    have ha3 : 3 ≤ a := by omega
    have hone : 3 ^ f % 8 = 1 := by
      rw [← h, Nat.add_mod, pow_two_mod_eight_of_ge_three ha3]
    rw [three_pow_mod_eight] at hone
    have hf : Even f := by
      by_cases he : Even f
      · exact he
      · simp [he] at hone
    obtain ⟨e, rfl⟩ := hf
    have he : 1 ≤ e := by
      have h4 : 4 ≤ a := by omega
      have hpow : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) h4
      have h16 : 2 ^ 4 = 16 := by decide
      have : 17 ≤ 2 ^ a + 1 := by omega
      by_contra hz
      have hz0 : e = 0 := by omega
      simp [hz0] at h
    have hmul : (3 ^ e - 1) * (3 ^ e + 1) = 2 ^ a := by
      have hsq : 3 ^ (e + e) - 1 = 2 ^ a := by
        have hle : 1 ≤ 3 ^ (e + e) := Nat.one_le_pow _ _ (by decide)
        exact (Nat.sub_eq_iff_eq_add hle).2 h.symm
      have hid : (3 ^ e - 1) * (3 ^ e + 1) = 3 ^ (e + e) - 1 := by
        have hsq2 : (3 ^ e) ^ 2 - 1 ^ 2 = (3 ^ e + 1) * (3 ^ e - 1) :=
          Nat.pow_two_sub_pow_two (3 ^ e) 1
        calc
          (3 ^ e - 1) * (3 ^ e + 1) = (3 ^ e + 1) * (3 ^ e - 1) := mul_comm _ _
          _ = (3 ^ e) ^ 2 - 1 ^ 2 := hsq2.symm
          _ = 3 ^ (e + e) - 1 := by
            rw [pow_two, ← pow_add, show (1 : ℕ) ^ 2 = 1 by decide]
      rw [hid, hsq]
    rcases (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro (3 ^ e + 1) hmul) with ⟨r, hr, hrpow⟩
    have hdiv2 : 3 ^ e + 1 ∣ 2 ^ a := by
      rw [mul_comm] at hmul
      exact Dvd.intro (3 ^ e - 1) hmul
    rcases (Nat.dvd_prime_pow Nat.prime_two).1 hdiv2 with ⟨s, hs, hspow⟩
    have hgap : (3 ^ e + 1) - (3 ^ e - 1) = 2 := by
      have hle : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by decide)
      set n := 3 ^ e
      have hn : 1 ≤ n := hle
      omega
    have hr1 : 1 ≤ r := by
      have h3 : 3 ≤ 3 ^ e := by
        calc
          3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he
      have h2 : 2 ≤ 3 ^ e - 1 := by
        have : 3 - 1 ≤ 3 ^ e - 1 := Nat.sub_le_sub_right h3 1
        simpa using this
      rw [hrpow] at h2
      have : 2 ^ 1 ≤ 2 ^ r := by simpa using h2
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 this
    have hsr : r < s := by
      have hlt : 3 ^ e - 1 < 3 ^ e + 1 := by
        have hle : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by decide)
        omega
      rw [hrpow, hspow] at hlt
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlt
    have hsplit : 2 ^ r * (2 ^ (s - r) - 1) = 2 := by
      have hk : r ≤ s := hsr.le
      have hpow : 2 ^ s = 2 ^ r * 2 ^ (s - r) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      have hsub : 2 ^ s - 2 ^ r = 2 := by
        rw [← hspow, ← hrpow]
        exact hgap
      have hfactor : 2 ^ r * (2 ^ (s - r) - 1) = 2 ^ r * 2 ^ (s - r) - 2 ^ r * 1 :=
        Nat.mul_sub (2 ^ r) (2 ^ (s - r)) 1
      rw [mul_one] at hfactor
      have : 2 ^ r * 2 ^ (s - r) - 2 ^ r = 2 := by
        rw [← hpow, hsub]
      exact hfactor.trans this
    have hr_eq : r = 1 := by
      have hd : 2 ^ r ∣ 2 := Dvd.intro _ hsplit
      have hle : 2 ^ r ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hge : 2 ≤ 2 ^ r := by
        calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
      have : r ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ r := by omega
        have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h2
        have : 4 ≤ 2 ^ r := by
          have : 2 ^ 2 = 4 := by decide
          omega
        omega
      omega
    have he1 : e = 1 := by
      have hsub : 3 ^ e - 1 = 2 := by
        rw [hrpow, hr_eq]
        decide
      have hval : 3 ^ e = 3 := by
        have hle : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by decide)
        set n := 3 ^ e
        have hn : 1 ≤ n := hle
        have : n - 1 = 2 := by simpa using hsub
        omega
      have : 3 ^ e = 3 ^ 1 := by simpa using hval
      exact Nat.pow_right_injective (by decide : 2 ≤ 3) this
    have : a = 3 := by
      have : 2 ^ a = 8 := by
        rw [← hmul, he1]
        decide
      have h4 : 2 ^ 3 = 8 := by decide
      have : 2 ^ a = 2 ^ 3 := by omega
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2) this)
    omega

private lemma three_pow_add_one_le {b c : ℕ} (h : 3 ^ b + 1 = 2 ^ c) : 2 ^ c ≤ 4 := by
  cases b with
  | zero =>
    simp at h
    omega
  | succ b =>
    cases b with
    | zero =>
      simp at h
      omega
    | succ b =>
      exfalso
      have hc : 3 ≤ c := by
        have h10 : 10 ≤ 3 ^ (b + 2) + 1 := by
          have hpow : (9 : ℕ) ≤ 3 ^ (b + 2) := by
            calc
              (9 : ℕ) = 3 ^ 2 := by decide
              _ ≤ 3 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [h] at h10
        have hlt : 2 ^ 3 < 2 ^ c := by
          calc
            2 ^ 3 = 8 := by decide
            _ < 10 := by decide
            _ ≤ 2 ^ c := h10
        have : 3 < c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlt
        omega
      have hmod : (3 ^ (b + 2) + 1) % 8 = if Even (b + 2) then 2 else 4 := by
        rw [Nat.add_mod, three_pow_mod_eight]
        by_cases hk : Even (b + 2)
        · simp [hk]
        · simp [hk]
      rw [h, pow_two_mod_eight_of_ge_three hc] at hmod
      by_cases hk : Even (b + 2)
      · simp [hk] at hmod
      · simp [hk] at hmod

private lemma coprime_forbids_shared_two {a b c d : ℕ} (h : Nat.Coprime (2 ^ a * 3 ^ b) (2 ^ c * 3 ^ d))
    (ha : 1 ≤ a) (hc : 1 ≤ c) : False := by
  have h2 : 2 ∣ Nat.gcd (2 ^ a * 3 ^ b) (2 ^ c * 3 ^ d) := by
    refine Nat.dvd_gcd ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  rw [h.gcd_eq_one] at h2
  omega

private lemma coprime_forbids_shared_three {a b c d : ℕ}
    (h : Nat.Coprime (2 ^ a * 3 ^ b) (2 ^ c * 3 ^ d)) (hb : 1 ≤ b) (hd : 1 ≤ d) : False := by
  have h3 : 3 ∣ Nat.gcd (2 ^ a * 3 ^ b) (2 ^ c * 3 ^ d) := by
    refine Nat.dvd_gcd ?_ ?_
    · exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    · exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  rw [h.gcd_eq_one] at h3
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a376925.main := by
  unfold Sums
  rw [show (2 : ℕ) - 1 = 1 by decide, nth_prime_one]
  constructor
  · refine ⟨8, 1, Nat.coprime_one_right _, ?_, smooth_form 0 0, ?_, by decide⟩
    · simpa using smooth_form 3 0
    · simpa using smooth_form 0 2
  · intro s hs
    rcases hs with ⟨x, y, hcop, hx, hy, hxy, rfl⟩
    obtain ⟨a, b, hxa⟩ := factors_of_smooth hx
    obtain ⟨c, d, hya⟩ := factors_of_smooth hy
    obtain ⟨e, f, hsa⟩ := factors_of_smooth hxy
    rw [hxa] at hcop hsa hx
    rw [hya] at hcop hsa hy
    subst hxa
    subst hya
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        simp at hsa
        by_cases hc : c = 0
        · subst hc
          by_cases hd : d = 0
          · subst hd
            simp at hsa
            omega
          · have hd1 : 1 ≤ d := by omega
            have hf0 : f = 0 := by
              by_contra hf
              have hf1 : 1 ≤ f := by omega
              have : 3 ∣ 3 ^ d + 1 := by
                have hsa' : 1 + 3 ^ d = 2 ^ e * 3 ^ f := by
                  simpa [Nat.pow_zero, one_mul] using hsa
                rw [add_comm, hsa']
                exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : f ≠ 0)) _
              have : 3 ∣ 1 := by
                have h3 : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
                exact (Nat.dvd_add_iff_right (m := 3 ^ d) (n := 1) h3).mpr this
              omega
            subst hf0
            simp at hsa
            rw [add_comm] at hsa
            have := three_pow_add_one_le hsa
            omega
        · have hc1 : 1 ≤ c := by omega
          have he0 : e = 0 := by
            by_contra he
            have : 2 ∣ 1 + 2 ^ c * 3 ^ d := by
              rw [hsa]
              exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
            have : 2 ∣ 1 := by
              have h2 : 2 ∣ 2 ^ c * 3 ^ d := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
              exact (Nat.dvd_add_iff_left (m := 1) (n := 2 ^ c * 3 ^ d) h2).mpr this
            omega
          subst he0
          simp at hsa
          have hd0 : d = 0 := by
            by_contra hd
            have hd1 : 1 ≤ d := by omega
            have hf0 : f ≠ 0 := by
              intro hf0
              simp [hf0] at hsa
            have hsum : 3 ∣ 1 + 2 ^ c * 3 ^ d := by
              rw [hsa]
              exact dvd_pow_self 3 hf0
            have h3 : 3 ∣ 2 ^ c * 3 ^ d := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
            have : 3 ∣ 1 := (Nat.dvd_add_iff_left (m := 1) (n := 2 ^ c * 3 ^ d) h3).mpr hsum
            omega
          subst hd0
          simp at hsa
          rw [add_comm] at hsa
          have := two_pow_add_one_le hsa
          omega
      · have hb1 : 1 ≤ b := by omega
        have hd0 : d = 0 := by
          by_contra hd
          exact coprime_forbids_shared_three hcop hb1 (by omega)
        subst hd0
        simp at hcop hsa
        by_cases hc : c = 0
        · subst hc
          simp at hsa
          have hf0 : f = 0 := by
            by_contra hf
            have : 3 ∣ 3 ^ b + 1 := by
              rw [hsa]
              exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : f ≠ 0)) _
            have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
            have : 3 ∣ 1 := (Nat.dvd_add_iff_right (m := 3 ^ b) (n := 1) h3).mpr this
            omega
          subst hf0
          simp at hsa
          have := three_pow_add_one_le hsa
          omega
        · have hc1 : 1 ≤ c := by omega
          have he0 : e = 0 := by
            by_contra he
            have : 2 ∣ 3 ^ b + 2 ^ c := by
              rw [hsa]
              exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
            have hodd : ¬ 2 ∣ 3 ^ b := by
              intro h2
              have : 2 = 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).1
                (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
              omega
            have : 2 ∣ 3 ^ b :=
              (Nat.dvd_add_iff_left (m := 3 ^ b) (n := 2 ^ c) (dvd_pow_self 2 (by omega))).mpr this
            exact hodd this
          subst he0
          simp at hsa
          have hlt : b < f := by
            have hpos : 0 < 2 ^ c := pow_pos (by decide) _
            have : 3 ^ b < 3 ^ f := by
              rw [← hsa]
              exact Nat.lt_add_of_pos_right hpos
            exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).1 this
          have : 3 ^ b ∣ 2 ^ c := by
            have hdiff : 3 ^ f - 3 ^ b = 2 ^ c := by
              have hle : 3 ^ b ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) hlt.le
              exact (Nat.sub_eq_iff_eq_add hle).2 (by omega)
            have hfac : 3 ^ f - 3 ^ b = 3 ^ b * (3 ^ (f - b) - 1) := by
              have hle : 3 ^ b ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) hlt.le
              have h1 : 1 ≤ 3 ^ (f - b) := Nat.one_le_pow _ _ (by decide)
              have heq : 3 ^ b * (3 ^ (f - b) - 1) + 3 ^ b = 3 ^ f := by
                calc
                  3 ^ b * (3 ^ (f - b) - 1) + 3 ^ b
                      = 3 ^ b * (3 ^ (f - b) - 1) + 3 ^ b * 1 := by rw [mul_one]
                  _ = 3 ^ b * ((3 ^ (f - b) - 1) + 1) := (Nat.mul_add _ _ _).symm
                  _ = 3 ^ b * 3 ^ (f - b) := by rw [Nat.sub_add_cancel h1]
                  _ = 3 ^ (b + (f - b)) := by rw [← pow_add]
                  _ = 3 ^ f := by rw [Nat.add_sub_of_le hlt.le]
              exact (Nat.sub_eq_iff_eq_add hle).2 heq.symm
            exact Dvd.intro _ (hfac.symm.trans hdiff)
          have : 3 ∣ 2 ^ c := (dvd_pow_self 3 (by omega : b ≠ 0)).trans this
          have : 3 = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_three this)
          omega
    · have ha1 : 1 ≤ a := by omega
      have hc0 : c = 0 := by
        by_contra hc
        exact coprime_forbids_shared_two hcop ha1 (by omega)
      subst hc0
      simp at hsa hcop
      by_cases hd : d = 0
      · subst hd
        simp at hsa
        have he0 : e = 0 := by
          by_contra he
          have : 2 ∣ 2 ^ a * 3 ^ b + 1 := by
            rw [hsa]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          have h2 : 2 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          have : 2 ∣ 1 := (Nat.dvd_add_iff_right (m := 2 ^ a * 3 ^ b) (n := 1) h2).mpr this
          omega
        subst he0
        simp at hsa
        have hb0 : b = 0 := by
          by_contra hb
          have hf0 : f ≠ 0 := by
            intro hf0
            simp [hf0] at hsa
          have : 3 ∣ 2 ^ a * 3 ^ b + 1 := by
            rw [hsa]
            exact dvd_pow_self 3 hf0
          have h3 : 3 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
          have : 3 ∣ 1 := (Nat.dvd_add_iff_right (m := 2 ^ a * 3 ^ b) (n := 1) h3).mpr this
          omega
        subst hb0
        simp at hsa
        have := two_pow_add_one_le hsa
        omega
      · have hd1 : 1 ≤ d := by omega
        have hb0 : b = 0 := by
          by_contra hb
          have hcop' : Nat.Coprime (2 ^ a * 3 ^ b) (2 ^ 0 * 3 ^ d) := by simpa using hcop
          exact coprime_forbids_shared_three hcop' (by omega) hd1
        subst hb0
        simp at hsa
        have he0 : e = 0 := by
          by_contra he
          have : 2 ∣ 2 ^ a + 3 ^ d := by
            rw [hsa]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
          have : 2 ∣ 3 ^ d := (Nat.dvd_add_iff_right (m := 2 ^ a) (n := 3 ^ d) h2).mpr this
          have : 2 = 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).1
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this)
          omega
        subst he0
        simp at hsa
        have hlt : d < f := by
          have hpos : 0 < 2 ^ a := pow_pos (by decide) _
          have : 3 ^ d < 3 ^ f := by
            rw [← hsa]
            exact Nat.lt_add_of_pos_left hpos
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).1 this
        have : 3 ^ d ∣ 2 ^ a := by
          have hdiff : 3 ^ f - 3 ^ d = 2 ^ a := by
            have hle : 3 ^ d ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) hlt.le
            exact (Nat.sub_eq_iff_eq_add hle).2 (by omega)
          have hfac : 3 ^ f - 3 ^ d = 3 ^ d * (3 ^ (f - d) - 1) := by
            have hle : 3 ^ d ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) hlt.le
            have h1 : 1 ≤ 3 ^ (f - d) := Nat.one_le_pow _ _ (by decide)
            have heq : 3 ^ d * (3 ^ (f - d) - 1) + 3 ^ d = 3 ^ f := by
              calc
                3 ^ d * (3 ^ (f - d) - 1) + 3 ^ d
                    = 3 ^ d * (3 ^ (f - d) - 1) + 3 ^ d * 1 := by rw [mul_one]
                _ = 3 ^ d * ((3 ^ (f - d) - 1) + 1) := (Nat.mul_add _ _ _).symm
                _ = 3 ^ d * 3 ^ (f - d) := by rw [Nat.sub_add_cancel h1]
                _ = 3 ^ (d + (f - d)) := by rw [← pow_add]
                _ = 3 ^ f := by rw [Nat.add_sub_of_le hlt.le]
            exact (Nat.sub_eq_iff_eq_add hle).2 heq.symm
          exact Dvd.intro _ (hfac.symm.trans hdiff)
        have : 3 ∣ 2 ^ a := (dvd_pow_self 3 (by omega)).trans this
        have : 3 = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
          (Nat.Prime.dvd_of_dvd_pow Nat.prime_three this)
        omega

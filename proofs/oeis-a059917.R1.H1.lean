import OMAReductions.R_oeis_a059917_R1

open OMA.S_oeis_a059917

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n hlo hhi
  have composite (m q : ℕ) (hq : 2 ≤ q) (hlt : q < m) (hdvd : q ∣ m) : ¬ m.Prime := by
    intro hp
    exact hlt.ne ((Nat.dvd_prime_two_le hp hq).mp hdvd)
  interval_cases n
  · exact composite (a 7) 257 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite (a 8) 12289 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite (a 9) 134382593 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite (a 10) 59393 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite (a 11) 790529 (by decide) (by decide +kernel) (by decide +kernel)

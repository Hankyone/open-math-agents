import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63.H1 := by
  intro D u S spec bal p prime nd source
  have left : p ∣ u*(∏ s ∈ S, (1+s)) := by
    rcases source with d | ⟨s,hs,d⟩
    · exact dvd_mul_of_dvd_left d _
    · exact dvd_mul_of_dvd_right (d.trans (Finset.dvd_prod_of_mem (fun q => 1+q) hs)) _
  rw [bal] at left
  have dp := (prime.dvd_mul.mp left).resolve_left nd
  obtain ⟨s,hs,ds⟩ := (prime.prime.dvd_finsetProd_iff _).mp dp
  exact ((Nat.prime_dvd_prime_iff_eq prime (spec s hs)).mp ds) ▸ hs

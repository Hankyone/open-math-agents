import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47

open Finset

theorem dyadic_budget {D x : ℕ} {S : Finset ℕ} (hD : D ≠ 0) (hx : x ≠ 0)
    (spec : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (bal : x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p) :
    x.factorization 2 + S.card ≤ D.factorization 2 := by
  have val := congrArg (fun z : ℕ => z.factorization 2) bal
  have pprod : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (spec p h).1.ne_zero
  have xprod : (∏ p ∈ S, (p+1)) ≠ 0 := by positivity
  change (x * _).factorization 2 = (D * _).factorization 2 at val
  rw [Nat.factorization_mul hx xprod, Nat.factorization_mul hD pprod,
    Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p (_ : p ∈ S) => Nat.succ_ne_zero p),
    Nat.factorization_prod_apply (fun p (hp : p ∈ S) => (spec p hp).1.ne_zero)] at val
  have zero : (∑ p ∈ S, p.factorization 2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (spec p hp).1).mp dv
    have := (spec p hp).2
    omega
  have bound : S.card ≤ ∑ p ∈ S, (p+1).factorization 2 := by
    calc
      S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        have hh := (spec p hp).1.eq_two_or_odd.resolve_left (by have := (spec p hp).2; omega)
        exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
  change x.factorization 2 + (∑ p ∈ S, (p+1).factorization 2) =
    D.factorization 2 + (∑ p ∈ S, p.factorization 2) at val
  rw [zero, Nat.add_zero] at val
  exact val ▸ Nat.add_le_add_left bound _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H2 := by
  intro D x S hD hx spec balance
  exact dyadic_budget hD hx spec balance

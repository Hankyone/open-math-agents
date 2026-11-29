import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47

open Finset OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47

private def pivot (D x : ℕ) : ℕ := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id

private def advance (D : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let p := pivot D st.1
  if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st

private def MaxPivot : Prop :=
  ∀ (D x : ℕ) (S : Finset ℕ) (ne : S.Nonempty), 0 < x →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D) →
    x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p →
    pivot D x = S.max' ne

private theorem max_pivot : MaxPivot := by
  intro D x S ne xpos spec balance
  let m := S.max' ne
  have hm : m ∈ S := S.max'_mem ne
  obtain ⟨pm, gm, nd⟩ := spec m hm
  have md : m ∣ x := by
    have h : m ∣ x * (∏ p ∈ S, (p+1)) := balance ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hm) _
    rcases pm.dvd_mul.mp h with h | h
    · exact h
    obtain ⟨q,hq,dq⟩ := (pm.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨pq,gq,_⟩ := spec q hq
    have hle : q ≤ m := S.le_max' q hq
    have om := pm.eq_two_or_odd.resolve_left (by omega)
    have oq := pq.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := dq
    have : t ≤ 1 := by_contra fun hn => by
      have := Nat.mul_le_mul_left m (show 2 ≤ t by omega)
      omega
    interval_cases t <;> simp_all <;> omega
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨pq,qx,_⟩ := Nat.mem_primeFactors.mp hx
    have h : q ∣ D * ∏ p ∈ S, p := balance ▸ dvd_mul_of_dvd_left qx _
    have := (pq.dvd_mul.mp h).resolve_left hd
    obtain ⟨p,hp,qp⟩ := (pq.prime.dvd_finsetProd_iff _).mp this
    have eq := (Nat.prime_dvd_prime_iff_eq pq (spec p hp).1).mp qp
    exact eq ▸ S.le_max' p hp
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pm, md, xpos.ne'⟩, nd⟩)

private theorem replayCore :
  ∀ (D x L : ℕ) (S : Finset ℕ), 0 < x →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < L) →
    x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p →
    (((advance D)^[S.card] (x,L)).1 = D ∧
      ∀ j < S.card, ((advance D)^[j] (x,L)).1 < D) := by
  intro D x L S
  induction S using Finset.strongInductionOn generalizing x L with
  | _ S ih =>
    intro hx spec bal
    by_cases ne : S.Nonempty
    · let p := S.max' ne
      have hp : p ∈ S := S.max'_mem ne
      have sp := spec p hp
      have hpiv := max_pivot D x S ne hx (fun q h => ⟨(spec q h).1,(spec q h).2.1,(spec q h).2.2.1⟩) bal
      change pivot D x = p at hpiv
      have pd : p ∣ x := by
        have nz : (x.primeFactors.filter fun r => ¬ r ∣ D).Nonempty := by
          by_contra h
          simp [pivot,Finset.not_nonempty_iff_eq_empty.mp h] at hpiv
          omega
        have hin := Finset.max'_mem _ nz
        have heq : (x.primeFactors.filter fun r => ¬ r ∣ D).max' nz = p := by
          rw [Finset.max'_eq_sup', Finset.sup'_eq_sup]; exact hpiv
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (heq ▸ hin)).1
      have step : advance D (x,L) = (x+x/p,p) := by
        simp [advance,hpiv,sp.2.1,sp.2.2.2]
      have nextBal : (x+x/p) * (∏ q ∈ S.erase p, (q+1)) = D * ∏ q ∈ S.erase p,q := by
        rw [← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase S (fun q : ℕ => q) hp] at bal
        obtain ⟨t,ht⟩ := pd
        have pp := sp.1.pos
        rw [ht] at bal ⊢
        rw [Nat.mul_div_cancel_left _ pp]
        apply Nat.eq_of_mul_eq_mul_left pp
        simpa only [id_eq] using (by linear_combination (norm := ring_nf) bal :
          p * ((p*t+t)*(∏ q ∈ S.erase p, (q+1))) = p * (D*∏ q ∈ S.erase p,q))
      have replayed := ih (S.erase p) (Finset.erase_ssubset hp) (x:=x+x/p) (L:=p)
        (Nat.add_pos_left hx _) (fun q h => by
          obtain ⟨hne,mem⟩ := Finset.mem_erase.mp h
          exact ⟨(spec q mem).1,(spec q mem).2.1,(spec q mem).2.2.1,
            lt_of_le_of_ne (S.le_max' q mem) hne⟩) nextBal
      have card : S.card = (S.erase p).card+1 := (Finset.card_erase_add_one hp).symm
      rw [card,Function.iterate_succ_apply,step]
      refine ⟨replayed.1, ?_⟩
      intro j hj
      cases j with
      | zero =>
        simp
        have inc : x < x+x/p := by
          have pos := Nat.div_pos (Nat.le_of_dvd hx pd) sp.1.pos
          omega
        by_cases h : (S.erase p).card = 0
        · have eq : x+x/p = D := by simpa [h] using replayed.1
          exact eq ▸ inc
        · have hh : x+x/p < D := by simpa using replayed.2 0 (Nat.pos_of_ne_zero h)
          exact inc.trans hh
      | succ j =>
        rw [Function.iterate_succ_apply,step]
        exact replayed.2 j (by omega)
    · have hs := Finset.not_nonempty_iff_eq_empty.mp ne
      subst S
      simpa using bal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1 := by
  intro D x L S hx spec bal
  have h := replayCore D x L S hx spec bal
  refine ⟨?_, h.2⟩
  intro k hk
  let last := ((advance D)^[S.card] (x,L))
  have hlast : last.1 = D := h.1
  have empty : (D.primeFactors.filter fun p => ¬ p ∣ D) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hnd
    exact hnd (Nat.dvd_of_mem_primeFactors hp)
  have fix : Function.IsFixedPt (advance D) last := by
    change (if 2 < pivot D last.1 ∧ pivot D last.1 < last.2 then _ else last) = last
    simp [hlast, pivot, empty]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  change ((advance D)^[S.card+t] (x,L)).1 = D
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact (congrArg Prod.fst (fix.iterate t)).trans hlast

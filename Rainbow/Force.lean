import Rainbow.ReserveGroups
import Rainbow.HierarchyAll

open Finset
namespace Rainbow.Long
open ChainRate
variable {k n r R L : ℕ}

noncomputable def factor (r : ℕ) := 2*((r+1)*(coefficient r+1))

lemma factorMin (r : ℕ) : 2 ≤ factor r := by
  have : 0 < (r+1)*(coefficient r+1) := by positivity
  unfold factor
  omega

/-- One vector simultaneously enforces both lengths, with different deletion tolerances. -/
theorem force (hr : 2 ≤ r) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (kr : factor r*scale L R (4*r+2) ≤ k)
    (nk : 2*k ≤ n) (sn : n ≤ scale L R (4*r+4)) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches e c →
        ∀ j ≤ 1, ∀ S : Finset (Fin n), n-S.card ≤ scale L R (2*r+2*j) →
          ∀ m ≤ 2*r+1-j, Inside c S m := by
  let D := scale L R (4*r+2)
  let A := scale L R (4*r+6)
  let M := (coefficient r+1)*D
  have r2 := (Nat.mul_le_mul_right _ (factorMin r)).trans kr
  have rp : 0 < scale L R (4*r+2) := by unfold scale;positivity
  have hk : 1 ≤ k := by omega
  have enough : 2*((r+1)*M) ≤ k := by
    unfold M D
    unfold factor at kr
    simpa only [mul_assoc] using kr
  have fits (j : ℕ) (h : j < r+1) : amount L R r j ≤ k :=
    ((amountLe pr r (show j ≤ r by omega)).trans_eq (amountLast L R r)).trans (by omega)
  obtain ⟨e,B,sum,cap,_,g⟩ := fundAll (amount L R r) hk nk enough fits
  refine ⟨e,sum,any_budget hk e sum,?_⟩
  rintro c ⟨sc,massEq⟩ j hj S rem
  have ceiling : n^2/k+1 ≤ A := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    apply lt_of_le_of_lt (Nat.pow_le_pow_left sn 2)
    have eq : scale L R (4*r+4)^2 = A * D := by
      rw [pow_two];apply pairEqual;omega
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_left (by unfold D;omega) (by unfold A scale;positivity)
  have all (i) : mass c S {i} ≤ 2*A :=
    (mass_mono (subset_univ S) Subset.rfl).trans
      ((massEq i).le.trans (Nat.mul_le_mul_left _ ((cap i).trans ceiling)))
  have tot (i) (hi : i ≤ r) : mass c univ (B i) = 2*(M*amount L R r i) := by
    obtain ⟨len,fix⟩ := g i (by omega)
    rw [mass_sum,← len,← sum_const_nat fix,mul_sum]
    exact sum_congr rfl fun i _ => massEq i
  have size : S.card ≤ n := by simpa using card_le_univ S
  refine hierarchy hr pl pr (size.trans sn) sc all B ?_ ?_ hj ?_
  · intro i hi l hl
    apply (mass_mono (subset_univ S) Subset.rfl).trans
    rw [massEq,(g i (by omega)).2 _ hl]
  · exact fun i hi => (mass_mono (subset_univ S) Subset.rfl).trans_eq (tot _ hi)
  intro i hi ji
  have loss := mass_drop sc (B i) (subset_univ S)
  rw [tot i hi] at loss
  have cost : (∑ v ∈ univ \ S, (nbr c univ (B i) v).card) ≤ D*amount L R r i := by
    have bound (v) (_ : v ∈ univ \ S) : (nbr c univ (B i) v).card ≤ n := by
      simpa using card_le_univ (nbr c univ (B i) v)
    apply (sum_le_sum bound).trans
    rw [sum_const,smul_eq_mul,card_sdiff (subset_univ S),card_univ,Fintype.card_fin]
    apply (Nat.mul_le_mul rem sn).trans
    apply pairMono pr;omega
  change 2*(coefficient r*D*amount L R r i) ≤ _
  unfold M at loss
  linarith only [loss,cost]

end Rainbow.Long

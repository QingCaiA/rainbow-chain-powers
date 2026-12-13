import Rainbow.Problem

open Finset
namespace Rainbow.Long
variable {k n m s : ℕ}

def Separated {C : Type*} (s : ℕ) (B : ℕ → Finset C) :=
  ∀ i j, i < j → j < s → Disjoint (B i) (B j)

lemma places (a : ℕ → ℕ) (h : s*m ≤ k) (cap : ∀ j < s, a j ≤ k) :
    ∃ (I : Finset (Fin k)) (w : Fin k → ℕ) (B : ℕ → Finset (Fin k)),
      I.card = s*m ∧ (∀ l ∈ I, w l ≤ k) ∧ Separated s B ∧
      ∀ j < s, B j ⊆ I ∧ (B j).card = m ∧ ∀ l ∈ B j, w l = a j := by
  induction s with
  | zero => exact ⟨∅,fun _ => 0,fun _ => ∅,by simp [Separated]⟩
  | succ s ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨I,w,B,size,small,apart,groups⟩ :=
      ih (by omega) (fun j hj => cap j (by omega))
    obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (s:=Iᶜ) (n:=m)
      (by rw [card_compl,Fintype.card_fin,size];omega)
    have d : Disjoint I D := disjoint_left.mpr fun _ hi hd => mem_compl.mp (ds hd) hi
    let G := fun j => if j=s then D else B j
    refine ⟨I ∪ D,fun l => if l ∈ D then a s else w l,G,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint d,size,dc,Nat.succ_mul]
    · intro l hl
      dsimp only
      split
      · exact cap s (by omega)
      rename_i ld
      exact small l ((mem_union.mp hl).resolve_right ld)
    · intro i j lt le
      have si : i < s := by omega
      simp only [G,if_neg si.ne]
      split
      · exact Disjoint.mono_left (groups i si).1 d
      exact apart i j lt (by omega)
    intro j hj
    by_cases e : j=s
    · subst j
      simp only [G,if_true]
      exact ⟨subset_union_right,dc,fun l hl => if_pos hl⟩
    obtain ⟨bi,bc,bw⟩ := groups j (by omega)
    simp only [G,if_neg e]
    exact ⟨bi.trans subset_union_left,bc,fun l hl =>
      (if_neg (disjoint_left.mp d (bi hl))).trans (bw l hl)⟩

theorem fundAll (a : ℕ → ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (h : 2*(s*m) ≤ k) (cap : ∀ j < s, a j ≤ k) :
    ∃ (e : Fin k → ℕ) (B : ℕ → Finset (Fin k)),
      (∑ i, e i) = n.choose 2 ∧ (∀ i, e i ≤ n^2/k+1) ∧ Separated s B ∧
      ∀ j < s, (B j).card = m ∧ ∀ l ∈ B j, e l = a j := by
  obtain ⟨I,w,B,len,small,sep,g⟩ := places (m:=m) a (by omega) cap
  let E := n.choose 2 - ∑ i ∈ I, w i
  let q := k-s*m
  have hq : 0 < q := by unfold q;omega
  have hqk : k ≤ 2*q := by unfold q;omega
  have hC : Iᶜ.card = q := by rw [card_compl,Fintype.card_fin,len]
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (s:=Iᶜ) (n:=E%q)
    (by rw [hC];exact (Nat.mod_lt _ hq).le)
  have affordable : (∑ i ∈ I, w i) ≤ n.choose 2 := by
    apply (sum_le_sum small).trans
    rw [sum_const,smul_eq_mul,len,Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),
      mul_right_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsmall : k ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let e := fun i => if i ∈ I then w i else E/q + if i ∈ S then 1 else 0
  have old (i) (hi : i ∈ I) : e i = w i := if_pos hi
  have hrest : (∑ i ∈ Iᶜ, e i) = E := by
    calc
      _ = ∑ i ∈ Iᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun _ hi => if_neg (mem_compl.mp hi)
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨e,B,?_,?_,sep,?_⟩
  · rw [← sum_add_sum_compl I,sum_congr rfl old,hrest]
    exact Nat.add_sub_of_le affordable
  · intro i
    dsimp [e]
    split
    · rename_i hi
      exact (small _ hi).trans (hsmall.trans (Nat.le_succ _))
    split <;> omega
  intro j hj
  obtain ⟨sub,l,t⟩ := g j hj
  exact ⟨l,fun i hi => (old i (sub hi)).trans (t _ hi)⟩

end Rainbow.Long

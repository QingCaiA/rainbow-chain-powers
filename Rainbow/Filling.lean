import Rainbow.Problem
open Finset
namespace Rainbow

variable {k n : ℕ}

noncomputable def ascending (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  S.offDiag.filter fun p => p.1 < p.2

lemma ascending_size (S : Finset (Fin n)) :
    (ascending S).card = S.card.choose 2 := by
  have h : S.offDiag.card = 2*(ascending S).card := upper_half _ (by
    intro x y he
    obtain ⟨a,b,c⟩ := mem_offDiag.mp he
    exact ⟨mem_offDiag.mpr ⟨b,a,c.symm⟩,c⟩)
  rw [offDiag_card] at h
  rw [Nat.choose_two_right,Nat.mul_sub,mul_one,h,Nat.mul_div_cancel_left _ (by decide)]

/-- Fill the unspecified edges on and across the deleted set, with the given
remaining balances. No assumption on the colours already assigned inside S. -/
theorem fillOutside (hk : 1 ≤ k) (S : Finset (Fin n)) (c : Fin n → Fin n → Fin k)
    (sc : ∀ x y, c x y = c y x) (f g e : Fin k → ℕ)
    (paid : ∀ i, mass c S {i} = 2*f i)
    (rest : S.card.choose 2 + (∑ i, g i) = n.choose 2)
    (total : ∀ i, e i = f i + g i) :
    ∃ d, Matches e d ∧ ∀ x ∈ S, ∀ y ∈ S, d x y = c x y := by
  let U := ascending (univ : Finset (Fin n)) \ ascending S
  have us : ascending S ⊆ ascending univ := by
    intro p hp
    obtain ⟨h,l⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp h).2.2⟩,l⟩
  have count : (∑ i ∈ univ, g i) = U.card := by
    unfold U
    rw [card_sdiff us,ascending_size,ascending_size,card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,hu⟩ := assignEdges ⟨0,hk⟩ g univ U count
  let d := fun x y => if x ∈ S ∧ y ∈ S then c x y else u (min x y,max x y)
  have sym (x y) : d x y = d y x := by simp only [d,and_comm,sc,min_comm,max_comm]
  refine ⟨d,⟨sym,fun i => ?_⟩,fun x hx y hy => if_pos ⟨hx,hy⟩⟩
  have half {a : Fin n → Fin n → Fin k} (s : ∀ x y, a x y = a y x) (T) :
      mass a T {i} = 2*((pairs a T {i}).filter (fun p => p.1 < p.2)).card :=
    upper_half _ (by
      intro x y he
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
      exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [s]⟩,hn⟩)
  let X := (pairs c S {i}).filter (fun p => p.1 < p.2)
  let Y := U.filter (fun p => u p = i)
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro p hp hy
    obtain ⟨e,l⟩ := mem_filter.mp hp
    obtain ⟨a,b,ne,_⟩ := mem_pairs.mp e
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,ne⟩,l⟩)
  have split : ((pairs d univ {i}).filter fun p => p.1 < p.2) = X ∪ Y := by
    ext ⟨x,y⟩
    by_cases h : x < y
    · by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
        simp [X,Y,U,ascending,d,h,h.ne,a,b,mem_offDiag,min_eq_left h.le,max_eq_right h.le]
    simp [X,Y,U,ascending,h]
  have a : 2*X.card = 2*f i := (half sc S).symm.trans (paid i)
  have b : Y.card = g i := by simpa using hu i
  rw [half sym,split,card_union_of_disjoint dis,mul_add,a,b,total,mul_add]

end Rainbow

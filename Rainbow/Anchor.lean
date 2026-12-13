import Rainbow.Relay
import Rainbow.RowBound

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {f : V → Finset C} {ρ : V → ℕ}

lemma listed (K : Caps c S D d A) (h : Gate c S (ρ) f) (size : ∀ v, (f v).card ≤ q)
    (v0 : v ∈ S) (hy : y ∈ nbr c S D v)
    (good : FinishAt c (nbr c S D v) v (q+1) y) :
    c v y ∈ f v ∨ c v y ∈ f y := by
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
  have one (F : Finset C) (sz : F.card ≤ q) (out : c v y ∉ F) :
      ∃ x, Blade c S v (y,x) ∧ Avoid c v y x F := by
    obtain ⟨x,hx,ne,l,r,p⟩ := good {y} (insert (c v y) F)
      (by simp) ((card_insert_le ..).trans (by omega))
    obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
    simp only [mem_insert,mem_singleton,not_or] at ne l r
    exact ⟨x,⟨ys,xs,vy,vx,Ne.symm ne,Ne.symm r.1,Ne.symm l.1,p.symm⟩,out,r.2,l.2⟩
  by_contra! both
  rcases le_total (ρ v) (ρ y) with l|l
  · obtain ⟨x,b,k⟩ := one _ (size v) both.1
    exact k.2.2 (((h _ v0 _ ys _ b.right l b).resolve_left k.1).resolve_left k.2.1)
  obtain ⟨x,b,k⟩ := one _ (size y) both.2
  have e : Blade c S y (v,x) := ⟨v0,b.right,vy.symm,b.lr,b.vr,
    by change c y v ≠ c y x;rw [K.sym];exact b.first,
    by change c y v ≠ c v x;rw [K.sym];exact b.spokes,b.second.symm⟩
  have m := h _ ys _ v0 _ b.right l e
  rw [K.sym y v] at m
  exact k.2.1 ((m.resolve_left k.1).resolve_left k.2.2)

lemma overflow (K : Caps c S D d A) (h : Gate c S (ρ) f) (size : ∀ v, (f v).card ≤ q)
    (v0 : v ∈ S) (cut : 100*block q ≤ L) (high : L*d < (nbr c S D v).card)
    (few : (nbr c S D v \ T).card ≤ 4*block q*d) :
    (nbr c S D v).card ≤ 2*(T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
  classical
  let N := nbr c S D v
  let P := N.filter fun y => ¬ FinishAt c N v (q+1) y
  let Q := T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y
  have price : P.card ≤ 1+2*((q+1)+(q+1)*d+d)+2*(q+1)*d :=
    bridge_bad K v0 (filter_subset _ _) (fun _ p => (mem_filter.mp p).2)
  obtain ⟨R,cost,hit⟩ := shade K v0 (Subset.refl N) (f v)
  have sub : N ⊆ (N \ T) ∪ P ∪ R ∪ Q := by
    intro y hy
    by_cases t : y ∈ T
    · by_cases r : FinishAt c N v (q+1) y
      · rcases listed K h size v0 hy r with e|e
        · exact mem_union_left _ (mem_union_right _ (hit _ hy e))
        exact mem_union_right _ (mem_filter.mpr ⟨t,(mem_nbr.mp hy).2.1,mem_inter.mpr
          ⟨(mem_nbr.mp hy).2.2,e⟩⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,r⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,t⟩)))
  have m := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le ((N \ T) ∪ P) R
  have := card_union_le (N \ T) P
  have := K.pos
  have := Nat.mul_le_mul_right d (size v)
  change N.card ≤ 2*Q.card
  change L*d < N.card at high
  change (N \ T).card ≤ _ at few
  have bp := Nat.mul_le_mul_right d cut
  unfold block at bp few
  linarith only [bp,high,m,few,price,cost,card_union_le ((N \ T) ∪ P) R,
    card_union_le (N \ T) P,K.pos,Nat.mul_le_mul_left q K.pos,Nat.mul_le_mul_right d (size v),
    Nat.zero_le (q*d),Nat.zero_le (q^2*d)]

lemma paid (K : Caps c S D d A) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (xs : X ⊆ S) (ts : T ⊆ S) (size : ∀ y, (f y).card ≤ q) :
    (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) ≤ T.card*(q*a) := by
  have e : (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) =
      ∑ y ∈ T, (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
    simp only [card_filter];rw [sum_comm]
  rw [e,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have sub : (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y) ⊆
      (D ∩ f y).biUnion fun i => nbr c S {i} y := by
    intro v hv
    obtain ⟨vx,ne,k⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨_,k,mem_nbr.mpr ⟨xs vx,ne.symm,mem_singleton.mpr (K.sym ..)⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ a fun _ hi =>
    degree_bound K.sym (ts hy) (tiny _ (mem_inter.mp hi).1)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (size _))))

theorem anchor (K : Caps c S D d A) (h : Gate c S ρ f)
    (rk : ∀ v ∈ S, ρ v < q) (size : ∀ v, (f v).card ≤ q)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (bd : d ≤ b) (tp : 0 < t)
    (lim : S.card*A*t ≤ (b*d)^2) (bal : A*b ≤ t*(b*d))
    (sq : ∃ p : ℕ, d ≤ p ∧ p^2 ≤ b*d ∧ S.card^2*d ≤ p^4)
    (cut : 100*block q ≤ L) (cp : 1 ≤ L) (ts : T ⊆ S)
    (big : cost q L*(b*d) + 4*(T.card*(q*a)) < mass c S D) :
    ∃ z Y, Fans q c S D z Y d ∧ ∀ y ∈ Y, y ∉ T := by
  have z := rowBound K h rk size bd tp lim bal sq cp
  let X := high c S D (L*b)
  have xs : X ⊆ S := filter_subset _ _
  by_contra! no
  have few (v) (hv : v ∈ X) : (nbr c S D v \ T).card ≤ 4*block q*d := by
    by_contra! large
    obtain ⟨Y,ys,g⟩ := fan (q:=q) K (xs hv) sdiff_subset large
    obtain ⟨y,hy,e⟩ := no v Y g
    exact (mem_sdiff.mp (ys hy)).2 e
  have both := sum_le_sum (s:=X) fun v hv =>
    overflow K h size (xs hv) cut ((Nat.mul_le_mul_left L bd).trans_lt (mem_filter.mp hv).2) (few v hv)
  rw [← mul_sum] at both
  have p := both.trans (Nat.mul_le_mul_left 2 (paid K tiny xs ts size))
  change _ ≤ _ + 2*∑ v ∈ X, (nbr c S D v).card at z
  linarith only [big,z,p]

end Rainbow.Long

import Rainbow.Window

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}


def Fans (q : ℕ) (c : V → V → C) (S : Finset V) (D : Finset C) (v : V) (Y : Finset V) (d : ℕ) :=
  v ∈ S ∧ Y ⊆ nbr c S D v ∧ (∀ y ∈ Y, FinishAt c (nbr c S D v) v (q+10) y) ∧
    3*block q*d < Y.card

lemma fan (K : Caps c S D d A) (hv : v ∈ S) (sub : X ⊆ nbr c S D v)
    (many : 4*block q*d < X.card) : ∃ Y ⊆ X, Fans q c S D v Y d := by
  classical
  let T := X.filter fun y => ¬ FinishAt c (nbr c S D v) v (q+10) y
  have price : T.card ≤ 1+2*((q+10)+(q+10)*d+d)+2*(q+10)*d :=
    bridge_bad K hv ((filter_subset _ _).trans sub) (fun _ p => (mem_filter.mp p).2)
  refine ⟨X \ T,sdiff_subset,hv,sdiff_subset.trans sub,
    fun y hy => of_not_not fun n => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,n⟩),?_⟩
  rw [card_sdiff (show T ⊆ X from filter_subset _ _)]
  have := K.pos
  apply Nat.le_sub_of_add_le
  unfold block at many ⊢
  linarith only [many,price,K.pos,Nat.mul_le_mul_left q K.pos,Nat.zero_le (q*d),Nat.zero_le (q^2*d)]

lemma bottleneck (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans q c S D v Y d)
    (hw : w ∈ S) (vw : v ≠ w) (wide : width q*b < (nbr c S B w).card)
    (side : SparseSide c S Y B w b d) (db : d ≤ b)
    (miss : c v w ∉ F) (lock : ∀ i, Port q c S v w i → i ∈ F) :
    Few Y (fun y => ¬(w ≠ y ∧ (c w y = c v y ∨ c w y ∈ F))) (block q*d) := by
  classical
  obtain ⟨hv,sub,fin,_⟩ := g
  have no : ¬ Port q c S v w (c v w) := fun p => miss (lock _ p)
  unfold Port at no
  have fail := (not_and.mp no) vw
  push_neg at fail
  obtain ⟨U,G,u,f,v0,w0,h,stop⟩ := fail
  let P := insert (c v w) G
  let L := fun i => Y.filter fun y => w ≠ y ∧ c w y = i ∧ c v y ≠ i
  have ps : P.card ≤ (q+1) := (card_insert_le ..).trans (by omega)
  have price : ((P \ F).biUnion L).card ≤ (q+1)*(width q*d) := by
    refine (card_biUnion_le_card_mul _ _ (width q*d) ?_).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans ps))
    intro i hi
    by_contra! big
    exact (mem_sdiff.mp hi).2 (lock i (window (q:=q) H K hv hw vw wide
      ((filter_subset _ _).trans sub) (fun _ p => fin _ (mem_filter.mp p).1)
      (fun _ p => (mem_filter.mp p).2) (side.cut (filter_subset _ _)) db big))
  have a : Few Y (fun y => y ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
  have l : Few Y (fun y => y ∈ (P \ F).biUnion L) ((q+1)*(width q*d)) :=
    ⟨_,price,fun _ _ e => e⟩
  apply ((a.add (shade K hv sub P)).add l).weaken
    (show U.card+P.card*d+(q+1)*(width q*d) ≤ block q*d by
      unfold block width
      linarith only [u,Nat.mul_le_mul_right d ps,Nat.mul_le_mul_left q K.pos,K.pos,
        Nat.zero_le (q*d),Nat.zero_le (q^2*d)]) |>.imp
  intro y hy bad
  by_cases z : y ∈ U
  · exact .inl (.inl z)
  by_cases r : c v y ∈ P
  · exact .inl (.inr r)
  have ne : c v w ≠ c v y := fun e => r (mem_insert.mpr (.inl e.symm))
  have wy : w ≠ y := fun e => ne (congrArg (c v) e)
  have same : c v y ≠ c w y := fun e => bad ⟨wy,.inl e.symm⟩
  have m : c w y ∈ P := by
    by_contra out
    obtain ⟨ys,vy,_⟩ := mem_nbr.mp (sub hy)
    exact stop 1 (.inl rfl) (clearOne hv
      ⟨hw,ys,vw,vy,wy,ne,fun e => out (mem_insert.mpr (.inl e.symm)),same⟩ v0 w0 z
      ⟨h,fun e => r (mem_insert_of_mem e),fun e => out (mem_insert_of_mem e)⟩)
  exact .inr (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨m,fun e => bad ⟨wy,.inr e⟩⟩,
    mem_filter.mpr ⟨hy,wy,rfl,same⟩⟩)

lemma limited (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans q c S D v Y d)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, width q*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    (size : F.card ≤ q)
    (miss : ∀ w ∈ T, v ≠ w ∧ ∃ P ⊆ F, c v w ∉ P ∧ ∀ i, Port q c S v w i → i ∈ P) :
    T.card ≤ 3*a := by
  classical
  have cost : Few (T ×ˢ Y) (fun z => ¬(z.1 ≠ z.2 ∧
      (c z.1 z.2 = c v z.2 ∨ c z.1 z.2 ∈ F))) (T.card*(block q*d)) :=
    rows fun w hw => by
      obtain ⟨ne,P,p,l,k⟩ := miss w hw
      apply (bottleneck H K g (sub hw) ne (wide _ hw) (side _ hw) db l k).imp
      exact fun _ _ n e => n ⟨e.1,e.2.imp_right (fun u => p u)⟩
  have cp : Few (Y ×ˢ T) (fun z => z.2 ≠ z.1 ∧ c z.2 z.1 = c v z.1) (Y.card*a) := by
    apply rows
    intro y hy
    obtain ⟨ys,_,e⟩ := mem_nbr.mp (g.2.1 hy)
    exact ⟨_,degree_bound H.sym ys (tiny _ e),fun w hw h =>
      mem_nbr.mpr ⟨sub hw,h.1.symm,mem_singleton.mpr ((H.sym ..).trans h.2)⟩⟩
  have fav : Few (T ×ˢ Y) (fun z => z.1 ≠ z.2 ∧ c z.1 z.2 ∈ F) (q*(2*A)) :=
    ⟨_,(mass_bound c S F A (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ size),
      fun z m e => mem_pairs.mpr ⟨sub (mem_product.mp m).1,
        (mem_nbr.mp (g.2.1 (mem_product.mp m).2)).1,e⟩⟩
  have z := (cost.add (cp.swap.add fav)).bound (by
    rintro ⟨w,y⟩ _
    by_cases k : w ≠ y ∧ (c w y = c v y ∨ c w y ∈ F)
    · exact .inr (k.2.imp (fun e => ⟨k.1,e⟩) (fun e => ⟨k.1,e⟩))
    exact .inl k)
  rw [card_product] at z
  have len := g.2.2.2
  by_contra! big
  have h : q*d ≤ block q*d := by
    unfold block
    linarith only [Nat.zero_le d,Nat.zero_le (q*d),Nat.zero_le (q^2*d)]
  have ht := Nat.mul_le_mul_left a h
  have pos := Nat.zero_le (a*(block q*d))
  linarith only [z,Nat.mul_le_mul_left q budget,ht,pos,Nat.mul_le_mul_left T.card len.le,
    Nat.mul_lt_mul_of_pos_right big (show 0 < Y.card by omega),Nat.mul_le_mul_left a len.le,
    Nat.zero_le (a*d)]

end Rainbow.Long

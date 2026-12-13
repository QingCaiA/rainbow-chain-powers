import Rainbow.Cost
import Mathlib.Data.Fintype.Card

/- From Rainbow/ObserverPair.lean -/
section
open Finset
namespace Rainbow.Nested
variable {I J V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {G : Finset J} {x y : I → V} {w : J → V}
  {S R : Finset V} {B : Finset C} {c : V → V → C} {b A d q L : ℕ}

lemma byRow {P : I × I → Prop} (cost : Few (E ×ˢ E) P (L*L)) (large : L < E.card) :
    ∃ i ∈ E, Few E (fun j => P (i,j)) L := by
  classical
  obtain ⟨T,ht,cov⟩ := cost
  by_contra! bad
  have h (i) (hi : i ∈ E) : L < (E.filter fun j => (i,j) ∈ T).card := by
    by_contra! no
    exact bad i hi ⟨_,no,fun j hj p => mem_filter.mpr ⟨hj,cov _ (mem_product.mpr ⟨hi,hj⟩) p⟩⟩
  have s := sum_le_sum (s:=E) fun i hi => (h i hi).le
  rw [sum_const,smul_eq_mul] at s
  have le : (∑ i ∈ E, (E.filter fun j => (i,j) ∈ T).card) ≤ T.card := by
    have a : ((E ×ˢ E).filter fun p => p ∈ T) ⊆ T := fun _ e => (mem_filter.mp e).2
    simpa only [card_filter,sum_product] using card_le_card a
  by_cases pos : L=0
  · subst L
    obtain ⟨i,hi⟩ := card_pos.mp large
    linarith [h i hi,single_le_sum (f:=fun i => (E.filter fun j => (i,j) ∈ T).card)
      (fun _ _ => Nat.zero_le _) hi]
  exact (not_lt_of_ge (s.trans (le.trans ht))) (Nat.mul_lt_mul_of_pos_right large (by omega))

lemma Few.weaken {P : I → Prop} {m n : ℕ} (f : Few E P m) (l : m ≤ n) : Few E P n := by
  obtain ⟨T,t,h⟩ := f
  exact ⟨T,t.trans l,h⟩
end Rainbow.Nested

end

/- From Rainbow/Align.lean -/
section
open Finset
namespace Rainbow.Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S R : Finset V} {B : Finset C}
  {c : V → V → C} {F : V → Finset C} {b A d q L : ℕ}

def Hit (c : V → V → C) (F : V → Finset C) (w x : V) :=
  w = x ∨ c w x ∈ F w

lemma repeatCost (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E) (u : V) (_hu : u ∈ S)
    (row : (nbr c S B u).card ≤ d) :
    Few E (fun i => u ≠ x i ∧ x i ≠ y i ∧ c u (x i) ∈ B ∧ c (x i) (y i) = c u (x i)) (d*b) := by
  classical
  let N := nbr c S B u
  let P := N.biUnion fun v => (nbr c S {c u v} v).image (Prod.mk v)
  have cost : P.card ≤ d*b := (card_biUnion_le_card_mul _ _ b fun v hv =>
    card_image_le.trans (degree_bound H.sym (mem_nbr.mp hv).1 (H.small _ (mem_nbr.mp hv).2.2))).trans
      (Nat.mul_le_mul_right _ row)
  let G := E.filter fun i => (x i,y i) ∈ P
  refine ⟨G,?_,fun i e z => mem_filter.mpr ⟨e,mem_biUnion.mpr
    ⟨x i,mem_nbr.mpr ⟨a.sub _ e,z.1,z.2.2.1⟩,mem_image_of_mem _
      (mem_nbr.mpr ⟨g.sub _ e,z.2.1,mem_singleton.mpr z.2.2.2⟩)⟩⟩⟩
  exact (card_le_card_of_injOn (fun i => (x i,y i)) (fun _ e => (mem_filter.mp e).2)
    (inj.mono (filter_subset _ _))).trans cost

end Rainbow.Nested

end

/- From Rainbow/Windmill.lean -/
section
open Finset
namespace Rainbow
variable {V C : Type*}
structure Blade (c : V → V → C) (S : Finset V) (v : V) (p : V × V) : Prop where
  left : p.1 ∈ S
  right : p.2 ∈ S
  vl : v ≠ p.1
  vr : v ≠ p.2
  lr : p.1 ≠ p.2
  spokes : c v p.1 ≠ c v p.2
  first : c v p.1 ≠ c p.1 p.2
  second : c v p.2 ≠ c p.1 p.2
end Rainbow

end

/- From Rainbow/ListBound.lean -/
section
/-!
# Short colour lists with exceptional pairs

An ordinary pair has its colour on both endpoint lists. For a colour
listed at m vertices we count at most 2bm ordered pairs, using both the
global cap and the number of available endpoints. Each exceptional pair
is charged to a vertex which lists the other endpoint as exceptional.
-/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {c : V → V → C} {B : Finset C} {b A q d : ℕ}

theorem sparse_lists (H : Caps c S B b A) (sub : T ⊆ S)
    (L : V → Finset C) (E : V → Finset V)
    (size : ∀ y ∈ T, (L y).card ≤ q) (few : ∀ y ∈ T, (E y).card ≤ d)
    (hit : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → z ∉ E y → y ∉ E z → c y z ∈ L y) :
    T.card ≤ 1 + 2*d + 2*q*b := by
  by_cases hz : T.card = 0
  · omega
  let I := T.biUnion L
  let U := fun i : C => T.filter fun y => i ∈ L y
  let P := I.biUnion fun i => pairs c (U i) {i}
  let X := T.biUnion fun y => (E y).image (Prod.mk y)
  let D := T.image fun y => (y,y)
  have listed : (∑ i ∈ I, (U i).card) ≤ T.card*q := by
    calc
      _ = ∑ y ∈ T, (I.filter fun i => i ∈ L y).card := by
        simp only [U,card_eq_sum_ones,sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _y ∈ T, q := by
        apply sum_le_sum
        intro y hy
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size y hy)
      _ = _ := by simp
  have ordinary : P.card ≤ 2*b*(T.card*q) := by
    calc
      _ ≤ ∑ i ∈ I, mass c (U i) {i} := card_biUnion_le
      _ ≤ ∑ i ∈ I, 2*b*(U i).card := by
        apply sum_le_sum
        intro i _
        rcases le_total (U i).card b with h|h
        · nlinarith only [mass_le c (U i) {i}, Nat.mul_le_mul_right (U i).card h,
            Nat.zero_le (b*(U i).card)]
        · have cap := (H.sub ((filter_subset _ T).trans sub : U i ⊆ S) Subset.rfl).all i
          nlinarith only [cap,H.sq,Nat.mul_le_mul_left b h]
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ listed
  have exceptional : X.card ≤ T.card*d :=
    card_biUnion_le_card_mul T _ d fun y hy => card_image_le.trans (few y hy)
  have cover : T ×ˢ T ⊆ D ∪ (X ∪ X.image Prod.swap) ∪ P := by
    rintro ⟨y,z⟩ hyz
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    by_cases eq : y = z
    · subst z
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hy))
    by_cases yz : z ∈ E y
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ yz⟩)))
    by_cases zy : y ∈ E z
    · have h : (z,y) ∈ X := mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ zy⟩
      exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨(z,y),h,rfl⟩)))
    have a := hit y hy z hz eq yz zy
    have e : c y z ∈ L z := by rw [H.sym y z]; exact hit z hz y hy (Ne.symm eq) zy yz
    exact mem_union_right _ (mem_biUnion.mpr ⟨c y z,mem_biUnion.mpr ⟨y,hy,a⟩,
      mem_pairs.mpr ⟨mem_filter.mpr ⟨hy,a⟩,mem_filter.mpr ⟨hz,e⟩,eq,mem_singleton_self _⟩⟩)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    T.card*T.card = (T ×ˢ T).card := (card_product _ _).symm
    _ ≤ _ := card_le_card cover
    _ ≤ T.card + (T.card*d + T.card*d) + 2*b*(T.card*q) := by
      apply (card_union_le _ _).trans
      refine Nat.add_le_add ?_ ordinary
      apply (card_union_le _ _).trans
      refine Nat.add_le_add card_image_le ?_
      exact (card_union_le _ _).trans
        (Nat.add_le_add exceptional (card_image_le.trans exceptional))
    _ = T.card * (1 + 2*d + 2*q*b) := by ring

end Rainbow

end

/- From Rainbow/Connect.lean -/
section
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y U : Finset V} {c : V → V → C} {B : Finset C} {b A h : ℕ} {v w : V}

noncomputable def bridgeRate (h : ℕ) : ℕ := 5*h*h + 6*h + 12

/-- Robust two-step completion through a specified set of intermediate vertices. -/
def FinishAt (c : V → V → C) (T : Finset V) (w : V) (h : ℕ) (y : V) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∃ x ∈ T, x ∉ U ∧ c y x ∉ F ∧ c w x ∉ F ∧ c y x ≠ c w x

private lemma bridge_list (H : Caps c S B b A) (hw : w ∈ S) (F : Finset C)
    (few : F.card ≤ h) : (nbr c S (B ∩ F) w).card ≤ h*b := by
  let g := fun i => nbr c S {i} w
  have sub : nbr c S (B ∩ F) w ⊆ (B ∩ F).biUnion g := by
    intro x hx
    obtain ⟨hs,ne,hi⟩ := mem_nbr.mp hx
    exact mem_biUnion.mpr ⟨_,hi,mem_nbr.mpr ⟨hs,ne,mem_singleton_self _⟩⟩
  apply (card_le_card sub).trans
  exact (card_biUnion_le_card_mul _ g _ (fun i hi =>
    degree_bound H.sym hw (H.small i (mem_inter.mp hi).1))).trans
    (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans few))

lemma bridge_bad (H : Caps c S B b A) (hw : w ∈ S)
    (sub : Y ⊆ nbr c S B w)
    (bad : ∀ y ∈ Y, ¬ FinishAt c (nbr c S B w) w h y) :
    Y.card ≤ 1 + 2*(h + h*b + b) + 2*h*b := by
  have block (y : V) : ∃ (U : Finset V) (F : Finset C),
      U.card ≤ h ∧ F.card ≤ h ∧ (y ∈ Y → ∀ x ∈ nbr c S B w, x ∉ U →
        c w x ∉ F → c y x ≠ c w x → c y x ∈ F) := by
    by_cases hy : y ∈ Y
    · have nope := bad y hy
      unfold FinishAt at nope
      push_neg at nope
      obtain ⟨U,F,hu,hf,fail⟩ := nope
      refine ⟨U,F,hu,hf,fun _ x hx out free ne => ?_⟩
      by_contra unused
      exact ne (fail x hx out unused free)
    · exact ⟨∅,∅,by simp,by simp,fun e => (hy e).elim⟩
  choose U F hit using block
  let E := fun y => U y ∪ nbr c S (B ∩ F y) w ∪ nbr c S {c w y} y
  have incl : Y ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  refine sparse_lists H incl F E (fun y _ => (hit y).2.1) ?_ ?_
  · intro y hy
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (hit y).1 (bridge_list H hw _ (hit y).2.1)))
      (degree_bound H.sym (incl hy) (H.small _ (mem_nbr.mp (sub hy)).2.2)))
  · intro y hy z hz ne yz zy
    obtain ⟨zs,wz,col⟩ := mem_nbr.mp (sub hz)
    apply (hit y).2.2 hy z (sub hz)
    · exact fun e => yz (mem_union_left _ (mem_union_left _ e))
    · exact fun e => yz (mem_union_left _ (mem_union_right _
        (mem_nbr.mpr ⟨zs,wz,mem_inter.mpr ⟨col,e⟩⟩)))
    · exact fun e => zy (mem_union_right _ (mem_nbr.mpr
        ⟨incl hy,ne.symm,mem_singleton.mpr ((H.sym z y).trans e)⟩))

end Rainbow

end

/- From Rainbow/Joints.lean -/
section
open Finset
namespace Rainbow.Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S R : Finset V} {v w y z : V} {D : Finset C}

def Avoid (c : V → V → C) (y v z : V) (F : Finset C) :=
  c y v ∉ F ∧ c y z ∉ F ∧ c v z ∉ F

end Rainbow.Nested

end

/- From Rainbow/Fork.lean -/
section
open Finset
namespace Rainbow.ChainRate
variable {C : Type*} [DecidableEq C]
lemma three_colours (a b d : C) : ({a,b,d} : Finset C).card ≤ 3 :=
  (card_insert_le _ _).trans (by have := card_insert_le b ({d} : Finset C); rw [card_singleton] at this; omega)
end Rainbow.ChainRate

end

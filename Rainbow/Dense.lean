import Rainbow.Direct

open Finset
namespace Rainbow.Long
open Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t h₀ : ℕ}

omit [DecidableEq V] [DecidableEq C] in
lemma Gate.cut (h : Gate c S r F) (s : T ⊆ S) : Gate c T r F := by
  intro u hu v hv z hz le b
  exact h u (s hu) v (s hv) z (s hz) le
    ⟨s b.left,s b.right,b.vl,b.vr,b.lr,b.spokes,b.first,b.second⟩

lemma blockCost {E : Finset (V × V)} (H : Caps c S B b A)
    (sub : E ⊆ pairs c S B) (h : Gate c S r F) (size : ∀ v, (F v).card ≤ h₀)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (top : ∀ u ∈ S, ∀ i ∈ E, r u ≤ r i.1)
    (same : ∀ i ∈ E, ∀ j ∈ E, r i.2 ≤ r j.2) :
    E.card ≤ 10000000000*((h₀+1)*(d*b)) := by
  have p (i) (hi : i ∈ E) := mem_pairs.mp (sub hi)
  have ax : MapCap E Prod.fst S d := by
    refine ⟨fun i hi => (p i hi).1,fun v => ?_⟩
    by_cases hv : v ∈ S
    · apply le_trans _ (row v hv)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨l,m⟩ e
        obtain ⟨ee,g⟩ := mem_filter.mp e
        change l=v at g
        subst l
        exact mem_nbr.mpr (p _ ee).2
      exact fun _ h1 _ h2 e => Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) e
    apply le_trans _ (Nat.zero_le d)
    apply (card_eq_zero.mpr _).le
    apply subset_empty.mp
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    exact (hv (f ▸ (p i e).1)).elim
  have ay : MapCap E Prod.snd S d := by
    refine ⟨fun i hi => (p i hi).2.1,fun v => ?_⟩
    by_cases hv : v ∈ S
    · apply le_trans _ (row v hv)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨l,m⟩ e
        obtain ⟨ee,g⟩ := mem_filter.mp e
        change m=v at g
        subst m
        obtain ⟨l',_,n,b'⟩ := p _ ee
        exact mem_nbr.mpr ⟨l',n.symm,by rw [H.sym];exact b'⟩
      exact fun _ h1 _ h2 e => Prod.ext e ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    apply le_trans _ (Nat.zero_le d)
    apply (card_eq_zero.mpr _).le
    apply subset_empty.mp
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    exact (hv (f ▸ (p i e).2.1)).elim
  exact fixedRanks H ax ay (fun _ _ _ _ e => e) (fun _ m => (p _ m).2.2)
    h size row bd tp lim bal sq top same

theorem bounded (H : Caps c S B b A) (h : Gate c S r F)
    (rk : ∀ v ∈ S, r v < h₀) (size : ∀ v, (F v).card ≤ h₀)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4) :
    mass c S B ≤ 2*(h₀*h₀)*(10000000000*((h₀+1)*(d*b))) := by
  let U := fun i => S.filter fun v => r v ≤ i
  let E := fun p : ℕ × ℕ => (pairs c (U p.1) B).filter fun e => r e.1 = p.1 ∧ r e.2 = p.2
  let G := (range h₀ ×ˢ range h₀).biUnion E
  have price : G.card ≤ (h₀*h₀)*(10000000000*((h₀+1)*(d*b))) := by
    have len : (range h₀ ×ˢ range h₀).card = h₀*h₀ := by simp
    rw [← len]
    apply card_biUnion_le_card_mul
    intro p _
    have sub : U p.1 ⊆ S := filter_subset _ _
    have m := card_le_card sub
    obtain ⟨e,be,ec,l⟩ := sq
    apply blockCost (H.sub sub Subset.rfl) (filter_subset _ _) (h.cut sub) size
      (fun v hv => (card_le_card (filter_subset_filter _ sub)).trans (row v (sub hv)))
      bd tp (le_trans (by gcongr) lim) bal ⟨e,be,ec,le_trans (by gcongr) l⟩
    · intro u hu i hi
      exact (mem_filter.mp hu).2.trans_eq (mem_filter.mp hi).2.1.symm
    intro i hi j hj
    exact ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm).le
  have good (u v) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
      (col : c u v ∈ B) (le : r v ≤ r u) : (u,v) ∈ G :=
    mem_biUnion.mpr ⟨(r u,r v),mem_product.mpr ⟨mem_range.mpr (rk _ hu),mem_range.mpr (rk _ hv)⟩,
      mem_filter.mpr ⟨mem_pairs.mpr ⟨mem_filter.mpr ⟨hu,le_rfl⟩,mem_filter.mpr ⟨hv,le⟩,ne,col⟩,rfl,rfl⟩⟩
  have sub : pairs c S B ⊆ G ∪ G.image Prod.swap := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,ne,col⟩ := mem_pairs.mp hp
    rcases le_total (r u) (r v) with l|l
    · exact mem_union_right _ (mem_image.mpr ⟨_,good v u hv hu ne.symm (by rwa [H.sym]) l,rfl⟩)
    exact mem_union_left _ (good u v hu hv ne col l)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add price (card_image_le.trans price)).trans (by ring_nf;exact le_rfl)))

end Rainbow.Long

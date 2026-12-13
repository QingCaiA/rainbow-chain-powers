import Rainbow.Reserves

/- From Rainbow/Mark.lean -/
section
open Finset
namespace Rainbow.Nested
open Cuts
variable {V C : Type*} [DecidableEq V] {c : V → V → C}
  {S Y D : Finset V} {x y z : V} {j : C} {p : V → C}

/-- Every rainbow triangle consumes the mark of each non-hub vertex.
Each pair of hub vertices in it consumes the same global colour. -/
structure Mark (c : V → V → C) (S Y : Finset V) (j : C) (p : V → C) : Prop where
  out : ∀ x ∈ S, x ∉ Y → ∀ y z, Blade c S x (y,z) → c x y = p x ∨ c x z = p x
  hub : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z, Blade c S x (y,z) → c x y = j
  sub : Y ⊆ S

omit [DecidableEq V] in
lemma flip (sym : ∀ x y, c x y = c y x) (b : Blade c S x (y,z)) :
    Blade c S x (z,y) :=
  ⟨b.right,b.left,b.vr,b.vl,b.lr.symm,b.spokes.symm,
    by change c x z ≠ c z y; rw [sym z y];exact b.second,
    by change c x y ≠ c z y; rw [sym z y];exact b.first⟩

noncomputable def extend (c : V → V → C) (x : V) (l : V → C) (y z : V) :=
  if y = x then l z else if z = x then l y else c y z

lemma esym (sym : ∀ x y, c x y = c y x) (x : V) (l : V → C) :
    ∀ y z, extend c x l y z = extend c x l z y := by
  intro y z
  by_cases a : y=x <;> by_cases b : z=x <;> simp [extend,a,b,sym y z]

lemma keep {l : V → C} {a : V} (fresh : x ∉ S)
    (u : a ∈ S) (v : y ∈ S) (w : z ∈ S) (b : Blade (extend c x l) (insert x S) a (y,z)) :
    Blade c S a (y,z) := by
  have ax : a ≠ x := fun e => fresh (e ▸ u)
  have yx : y ≠ x := fun e => fresh (e ▸ v)
  have zx : z ≠ x := fun e => fresh (e ▸ w)
  exact ⟨v,w,b.vl,b.vr,b.lr,by simpa [extend,ax,yx,zx] using b.spokes,
    by simpa [extend,ax,yx,zx] using b.first,by simpa [extend,ax,yx,zx] using b.second⟩

variable [DecidableEq C]

lemma mass_step (c : V → V → C) (fresh : x ∉ S) (ds : D ⊆ S) (i a k : C) :
    mass (extend c x (fun y => if y ∈ D then i else a)) (insert x S) {k} =
    mass c S {k} + 2*((if k=i then D.card else 0)+(if k=a then S.card-D.card else 0)) := by
  let l := fun y => if y ∈ D then i else a
  let f := extend c x l
  let q := fun u v => if u ≠ v ∧ f u v = k then 1 else (0:ℕ)
  have row : (∑ y ∈ S, q x y) =
      (if k=i then D.card else 0)+(if k=a then S.card-D.card else 0) := by
    have tot : (∑ y ∈ S, q x y) = (∑ y ∈ D, q x y) + ∑ y ∈ S \ D, q x y := by
      rw [add_comm,sum_sdiff ds]
    have l1 : (∑ y ∈ D, q x y) = if k=i then D.card else 0 := by
      have e (y) (hy : y ∈ D) : q x y = if k=i then 1 else 0 := by
        have n : x ≠ y := fun e => fresh (e.symm ▸ ds hy)
        simp [q,f,l,extend,hy,n,eq_comm]
      rw [sum_congr rfl e,sum_const,smul_eq_mul]
      split <;> simp
    have l2 : (∑ y ∈ S \ D, q x y) = if k=a then S.card-D.card else 0 := by
      have e (y) (hy : y ∈ S \ D) : q x y = if k=a then 1 else 0 := by
        have n : x ≠ y := fun e => fresh (e.symm ▸ (mem_sdiff.mp hy).1)
        simp [q,f,l,extend,(mem_sdiff.mp hy).2,n,eq_comm]
      rw [sum_congr rfl e,sum_const,smul_eq_mul,card_sdiff ds]
      split <;> simp
    rw [tot,l1,l2]
  have col : (∑ y ∈ S, q y x) = ∑ y ∈ S, q x y := by
    apply sum_congr rfl
    intro y hy
    have n : y ≠ x := fun e => fresh (e ▸ hy)
    simp [q,f,extend,n,n.symm]
  have inner : (∑ y ∈ S, ∑ z ∈ S, q y z) = mass c S {k} := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton]
    refine sum_congr rfl (fun y hy => sum_congr rfl (fun z hz => ?_))
    simp [q,f,extend,show y ≠ x from fun e => fresh (e ▸ hy),show z ≠ x from fun e => fresh (e ▸ hz)]
  change mass f (insert x S) {k} = _
  have all : mass f (insert x S) {k} = ∑ y ∈ insert x S, ∑ z ∈ insert x S, q y z := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton,q]
  rw [all,sum_insert fresh]
  simp_rw [sum_insert fresh]
  rw [sum_add_distrib,col,inner,row,show q x x = 0 by simp [q]]
  omega
end Rainbow.Nested

end

/- From Rainbow/Paint.lean -/
section
open Finset
namespace Rainbow.Nested
open Cuts
variable {V : Type*} [DecidableEq V] {k u v x t : ℕ}

noncomputable def toll (u v : ℕ) := edges v + v*(u-v)
def State (S : Finset V) (u v t : ℕ) (j : Fin k) (f : Money k) : Prop :=
  ∃ (c : V → V → Fin k) (Y : Finset V) (p : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ i, mass c S {i} = 2*(f i + if i=j then toll u v else 0)) ∧
    Mark c S Y j p ∧ Y.card = u ∧
    ∀ d ≤ t, d ≤ v ∨ d=u → ∃ D ⊆ Y, D.card = d ∧
      (d ≤ v → ∀ y ∈ D, ∀ z ∈ Y, c y z = j) ∧
      ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y

lemma initial (j : Fin k) (vu : v ≤ u) {f : Money k} (pl : Plan (u-v) f)
    (S : Finset V) (hu : S.card = u) : State S u v u j f := by
  obtain ⟨D,ds,dv⟩ := exists_subset_card_eq (show v ≤ S.card by omega)
  let Z := S \ D
  have cz : Z.card = u-v := by rw [show Z = _ from rfl,card_sdiff ds,hu,dv]
  obtain ⟨g,sym,m,free⟩ := Realization.on_set (show 1 ≤ k from by have := j.isLt;omega) pl Z cz
  let c := Realization.glue D (fun _ _ => j) g j
  have sc : ∀ a b, c a b = c b a := Realization.glue_sym (fun _ _ => rfl : ∀ x y : V, j=j) sym D j
  have fixed (a) (ha : a ∈ D) (b) : c a b = j := by simp [c,Realization.glue,ha]
  have rest (a) (ha : a ∉ D) (b) (hb : b ∉ D) : c a b = g a b := by
    simp [c,Realization.glue,ha,hb]
  refine ⟨c,S,fun _ => j,sc,?_,⟨fun _ h n => (n h).elim,?_,Subset.rfl⟩,hu,?_⟩
  · intro i
    have h := Realization.glue_mass (show Disjoint D Z from disjoint_sdiff)
      (fun _ _ => j) g j i
    rw [show D ∪ Z = S from union_sdiff_of_subset ds,m,dv,cz] at h
    have mono : mass (fun _ _ : V => j) D {i} = 2*(if i=j then edges v else 0) := by
      by_cases e : i=j
      · subst i
        have e : pairs (fun _ _ => j) D {j} = D.offDiag := by ext ⟨a,b⟩; simp [mem_offDiag]
        rw [mass,e,offDiag_card,dv,if_pos rfl]
        have := twice v
        omega
      have e' : pairs (fun _ _ => j) D {i} = ∅ := by ext ⟨a,b⟩; simp [Ne.symm e]
      rw [mass,e',card_empty,if_neg e]
    change mass c S {i} = _ at h
    rw [mono] at h
    rw [h,toll]
    split <;> omega
  · intro a ha b hb z blade
    by_cases ad : a ∈ D
    · exact fixed a ad b
    by_cases bd : b ∈ D
    · rw [sc]; exact fixed b bd a
    by_cases zd : z ∈ D
    · exact (blade.second (show c a z = c b z by rw [sc a z,sc b z,fixed z zd,fixed z zd])).elim
    apply False.elim
    apply free 3 le_rfl
    have ab := rest a ad b bd
    have az := rest a ad z zd
    have bz := rest b bd z zd
    let f := fun i : ℕ => if i = 1 then b else if i = 2 then z else a
    have ab' : a ≠ b := blade.vl
    have az' : a ≠ z := blade.vr
    have bz' : b ≠ z := blade.lr
    have eq₁ : g a b ≠ g a z := by rw [← ab,← az];exact blade.spokes
    have eq₂ : g a b ≠ g b z := by rw [← ab,← bz];exact blade.first
    have eq₃ : g a z ≠ g b z := by rw [← az,← bz];exact blade.second
    refine ⟨f,rfl,?_,?_,?_⟩
    · intro i hi j hj
      have := mem_range.mp hi
      have := mem_range.mp hj
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      have h' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl <;>
        simp [f,ab',az',bz',ab'.symm,az'.symm,bz'.symm]
    · intro i hi j hj
      have := mem_range.mp hi
      have := mem_range.mp hj
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      have h' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl <;>
        simp [f,sym z a,eq₁,eq₂,eq₃,eq₁.symm,eq₂.symm,eq₃.symm]
    intro i hi
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    have h : z ∈ S := blade.right
    rcases this with rfl|rfl|rfl <;> simp [f,Z,ha,hb,h,ad,bd,zd]
  intro d _ ok
  by_cases h : d ≤ v
  · obtain ⟨T,td,ct⟩ := exists_subset_card_eq (show d ≤ D.card by omega)
    exact ⟨T,td.trans ds,ct,fun _ y hy z _ => fixed y (td hy) z,fun _ hy n => (n hy).elim⟩
  exact ⟨S,Subset.rfl,hu.trans (ok.resolve_left h).symm,fun a => (h a).elim,fun _ hy n => (n hy).elim⟩

end Rainbow.Nested

end

import Rainbow.Run
import Rainbow.Register

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {E : Finset V} {G P : Finset C} {l : C}

noncomputable def budget (r i : ℕ) := 10*(2*r+2-i)
noncomputable def allowance (r : ℕ) := 100*(r+1)

def Short (r : ℕ) (c : V → V → C) (S : Finset V) :=
  ∀ n v w T P, Run c S n v w T P → n ≤ 2*r

/-- A request leaves every element of E and G available. -/
def ReadyAt (r : ℕ) (c : V → V → C) (S : Finset V) (v : V)
    (E : Finset V) (G : Finset C) (i : ℕ) :=
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ budget r i → F.card ≤ budget r i →
    v ∉ U → Disjoint U E → Disjoint F G → ∃ n w, i ≤ n ∧ Clear c S n v w U F

abbrev FreeAt (r : ℕ) (c : V → V → C) (S : Finset V) (v : V) (i : ℕ) :=
  ReadyAt r c S v ∅ ∅ i

lemma extendTo {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2)
    (bound : i ≤ r) (g : ReadyAt r c S w E G i)
    (x : X.card ≤ budget r (i+1)) (f : F.card ≤ budget r (i+1))
    (xs : Disjoint X E) (fs : Disjoint F G)
    (away : Clear c S n v w (X ∪ E) (F ∪ G)) :
    ∃ m z, i+1 ≤ m ∧ Clear c S m v z X F := by
  obtain ⟨T,P,h,a,b⟩ := away
  obtain ⟨tx,te⟩ := disjoint_union_right.mp a
  obtain ⟨pf,pg⟩ := disjoint_union_right.mp b
  have ct := h.count
  have u : (T.erase w ∪ X).card ≤ budget r i := by
    apply (card_union_le ..).trans
    have : (T.erase w).card ≤ T.card := card_erase_le
    unfold budget at x ⊢
    omega
  have u' : (P ∪ F).card ≤ budget r i := by
    apply (card_union_le ..).trans
    unfold budget at f ⊢
    omega
  obtain ⟨m,z,le,t⟩ := g _ _ u u' (by simp [disjoint_left.mp tx h.ends.2])
    (disjoint_union_left.mpr ⟨Disjoint.mono_left (erase_subset ..) te,xs⟩)
    (disjoint_union_left.mpr ⟨pg,fs⟩)
  exact ⟨_,z,by show i+1 ≤ n+m;omega,Clear.join h t tx pf⟩

lemma plainExtend (p : Clear c S n v w X F) (lo : 1 ≤ n) (hi : n ≤ 2)
    (bound : i ≤ r) (g : FreeAt r c S w i)
    (x : X.card ≤ budget r (i+1)) (f : F.card ≤ budget r (i+1)) :
    ∃ m z, i+1 ≤ m ∧ Clear c S m v z X F :=
  extendTo lo hi bound g x f (disjoint_empty_right _) (disjoint_empty_right _) (by simpa using p)

lemma terminal (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (g : FreeAt r c S v r) (extra : ReadyAt r c S v E G (r+1)) : False := by
  obtain ⟨n,w,a,T,P,t,_,_⟩ := extra ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
  have := bad _ _ _ _ _ t
  have := t.count
  obtain ⟨m,z,b,Y,Q,u,dy,dq⟩ := g (T.erase v) P
    ((card_erase_le ..).trans (by unfold budget;omega)) (by unfold budget;omega)
    (by simp) (by simp) (by simp)
  have h := (t.reverse sc).join u (fun x hx hy => by
    by_contra ne
    exact disjoint_left.mp dy hy (mem_erase.mpr ⟨ne,hx⟩)) dq.symm
  have := bad _ _ _ _ _ h
  omega

lemma firstFailure (P : ℕ → Prop) (r : ℕ) :
    (∀ i ≤ r, 0 < i → P i) ∨
    ∃ h < r, (∀ i ≤ h, 0 < i → P i) ∧ ¬ P (h+1) := by
  induction r with
  | zero => exact Or.inl (fun _ _ _ => by omega)
  | succ r ih =>
    rcases ih with a|⟨h,l,w,p⟩
    · by_cases s : P (r+1)
      · left
        intro i hi pi
        rcases hi.eq_or_lt with e|e
        · rwa [e]
        exact a i (by omega) pi
      exact Or.inr ⟨r,by omega,a,s⟩
    exact Or.inr ⟨h,by omega,w,p⟩

structure Profile (r : ℕ) (c : V → V → C) (S : Finset V) where
  ht : V → ℕ
  U : V → Finset V
  F : V → Finset C
  bound : ∀ v, ht v ≤ r
  offer : ∀ v ∈ S, ∀ i ≤ ht v, FreeAt r c S v i
  price : ∀ v, (U v).card ≤ budget r (ht v+1) ∧ (F v).card ≤ budget r (ht v+1) ∧ v ∉ U v
  stop : ∀ v n w, ht v+1 ≤ n → ¬ Clear c S n v w (U v) (F v)

theorem profile (hr : 2 ≤ r) (sc : ∀ u v, c u v = c v u) (bad : Short r c S) :
    Nonempty (Profile r c S) := by
  have each (v : V) : ∃ i U F, i ≤ r ∧ (v ∈ S → ∀ j ≤ i, FreeAt r c S v j) ∧
      ((U : Finset V).card ≤ budget r (i+1) ∧ (F : Finset C).card ≤ budget r (i+1) ∧ v ∉ U) ∧
      ∀ n w, i+1 ≤ n → ¬ Clear c S n v w U F := by
    rcases firstFailure (FreeAt r c S v) (r+1) with all|⟨i,le,haveAll,no⟩
    · exact (terminal sc bad (all r (by omega) (by omega)) (all (r+1) le_rfl (by omega))).elim
    unfold FreeAt ReadyAt at no
    push_neg at no
    obtain ⟨U,F,u,f,v0,_,_,h⟩ := no
    refine ⟨i,U,F,by omega,?_,⟨u,f,v0⟩,h⟩
    intro vs j hj
    by_cases e : j=0
    · subst j
      intro X G _ _ v0 _ _
      exact ⟨0,v,le_rfl,_,_,.nil vs,by simp [v0],by simp⟩
    exact haveAll j hj (by omega)
  choose h U F good using each
  exact ⟨⟨h,U,F,fun v => (good v).1,fun v => (good v).2.1,
    fun v => (good v).2.2.1,fun v => (good v).2.2.2⟩⟩

variable (p : Profile r c S)
lemma Profile.gate :
    ∃ f, (∀ v, (f v : Finset C).card ≤ allowance r) ∧ Gate c S p.ht f := by
  refine ⟨fun v => p.F v ∪ (p.U v).image (c v),fun v => ?_,?_⟩
  · obtain ⟨u,f,_⟩ := p.price v
    apply (card_union_le ..).trans
    apply (Nat.add_le_add f (card_image_le.trans u)).trans
    unfold budget allowance
    omega
  intro u hu v hv x _ l g
  by_contra! k
  obtain ⟨a,b,e⟩ := p.price u
  have one := clearOne hu g e
    (fun m => k.1 (mem_union_right _ (mem_image_of_mem _ m)))
    (fun m => k.2.1 (mem_union_right _ (mem_image_of_mem _ m)))
    (F:=p.F u) ⟨fun m => k.1 (mem_union_left _ m),fun m => k.2.1 (mem_union_left _ m),
      fun m => k.2.2 (mem_union_left _ m)⟩
  obtain ⟨n,w,h,t⟩ := plainExtend one le_rfl (by decide) (p.bound u) (p.offer _ hv _ l) a b
  exact p.stop _ _ _ h t

lemma Profile.hit (hw : w ∈ S) (le : p.ht v ≤ p.ht w) (out : w ∉ p.U v)
    (k : Port (allowance r) c S v w l) : l ∈ p.F v := by
  by_contra miss
  obtain ⟨a,b,e⟩ := p.price v
  obtain ⟨n,u,g⟩ := k.2 (p.U v) (p.F v) (a.trans (by unfold budget allowance;omega))
    (b.trans (by unfold budget allowance;omega)) e out miss
  obtain ⟨_,_,h,t⟩ := plainExtend g (by omega) (by omega) (p.bound v) (p.offer _ hw _ le) a b
  exact p.stop _ _ _ h t

lemma Profile.positive (p : Profile r c S) (h : Supply c S v 1 (allowance r)) : 0 < p.ht v := by
  by_contra! small
  obtain ⟨a,b,e⟩ := p.price v
  obtain ⟨_,g⟩ := h _ _ (a.trans (by unfold budget allowance;omega))
    (b.trans (by unfold budget allowance;omega)) e
  exact p.stop _ _ _ (by omega) g

end Rainbow.Long

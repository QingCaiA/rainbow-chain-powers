import Rainbow.Height

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {p : Profile r c S} {l : C}

def Near (p : Profile r c S) (z v : V) :=
  v ∈ S ∧ 0 < p.ht v ∧ v ∉ p.U z ∧ ∃ l, Port (allowance r) c S z v l

def Raised (p : Profile r c S) (z v : V) :=
  ReadyAt r c S v {z} (p.F z) (p.ht v+1)

noncomputable def index (p : Profile r c S) (z v : V) : ℕ := by
  classical
  exact if p.ht v < p.ht z ∨ Raised p z v then p.ht v else p.ht v - 1

lemma nearRaise (sc : ∀ u v, c u v = c v u) (zs : z ∈ S)
    (a : Near p z v) (eq : p.ht z = p.ht v) : Raised p z v := by
  obtain ⟨vs,_,out,l,k⟩ := a
  have kz := p.hit vs eq.le out k
  intro U F u f v0 ze fg
  have z0 : z ∉ U := by simpa using ze
  obtain ⟨n,t,g⟩ := (k.reverse sc).2 U F
    (u.trans (by unfold budget allowance;omega)) (f.trans (by unfold budget allowance;omega))
    v0 z0 (disjoint_right.mp fg kz)
  exact plainExtend g (by omega) (by omega) (p.bound v) (p.offer z zs _ eq.ge) u f

lemma top (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (a : Near p z v) (b : Raised p z v) : p.ht v < r := by
  by_contra! h
  have eq := le_antisymm (p.bound v) h
  unfold Raised at b
  rw [eq] at b
  exact terminal sc bad (p.offer v a.1 _ h) b

lemma rangeIndex (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (zs : z ∈ S) (pos : 0 < p.ht z) (a : Near p z v) :
    0 < index p z v ∧ index p z v < r := by
  have := a.2.1
  have := p.bound z
  have := p.bound v
  have := nearRaise sc zs a
  have := top sc bad a
  unfold index
  split
  · rename_i h
    rcases h with l|l
    · omega
    exact ⟨a.2.1,top sc bad a l⟩
  rename_i h
  obtain ⟨h1,h2⟩ := not_or.mp h
  have ne : p.ht z ≠ p.ht v := fun e => h2 (nearRaise sc zs a e)
  omega

def Barrier (p : Profile r c S) (z v : V) (U : Finset V) (F : Finset C) :=
  U.card ≤ budget r (p.ht v+1) ∧ F.card ≤ budget r (p.ht v+1) ∧ v ∉ U ∧
    Disjoint U {z} ∧ Disjoint F (p.F z) ∧
    (¬ Raised p z v → ∀ n w, p.ht v+1 ≤ n → ¬ Clear c S n v w U F)

lemma barrier (p : Profile r c S) (z v : V) : ∃ U F, Barrier p z v U F := by
  by_cases a : Raised p z v
  · exact ⟨∅,∅,by simp [Barrier,a]⟩
  unfold Raised ReadyAt at a
  push_neg at a
  obtain ⟨U,F,g,h,b,u,f,l⟩ := a
  exact ⟨U,F,g,h,b,u,f,fun _ => l⟩

/-- To transfer one extra step, the connecting route must leave the anchor
and all of its reserved colours untouched. -/
lemma blockRaise (a : Near p z v) (b : Near p z w)
    (step : p.ht v+1 = p.ht w) (s : Raised p z v) (t : ¬ Raised p z w)
    (h : Barrier p z w X F) (v0 : v ∉ X)
    (k : Port (allowance r) c S w v l) (out : l ∉ p.F z) : l ∈ F := by
  by_contra miss
  obtain ⟨u,f,w0,d,e,no⟩ := h
  obtain ⟨_,kv⟩ := a.2.2.2
  obtain ⟨_,kw⟩ := b.2.2.2
  have hf := (p.price z).2.1
  obtain ⟨n,le,g⟩ := k.2 (X ∪ {z}) (F ∪ p.F z)
    ((card_union_le ..).trans (by rw [card_singleton];unfold budget at u f hf;unfold allowance;omega))
    ((card_union_le ..).trans (by unfold budget at u f hf;unfold allowance;omega))
    (by simp [w0,kw.1.symm]) (by simp [v0,kv.1.symm]) (by simp [miss,out])
  unfold Raised at s
  rw [step] at s
  obtain ⟨m,y,lo,rte⟩ := extendTo (by omega : 1 ≤ n) (by omega) (p.bound w) s u f d e g
  exact no t _ _ lo rte

lemma tie (sc : ∀ u v, c u v = c v u) (zs : z ∈ S)
    (a : Near p z v) (b : Near p z w) (le : p.ht v < p.ht w)
    (eq : index p z v = index p z w) :
    p.ht v+1 = p.ht w ∧ Raised p z v ∧ ¬Raised p z w := by
  have := nearRaise sc zs b
  unfold index at eq
  have av := a.2.1
  split_ifs at eq with u d d
  · omega
  · obtain ⟨x,y⟩ := not_or.mp d
    have ne : p.ht z ≠ p.ht w := fun e => y (nearRaise sc zs b e)
    exact ⟨by omega,u.resolve_left (by omega),y⟩
  · omega
  · omega

/-- All near vertices can be assigned one of r-1 indices. Outside small
endpoint exceptions, a connection within one index is listed at both ends. -/
theorem protectedIndices (p : Profile r c S)
    (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (zs : z ∈ S) (pos : 0 < p.ht z) :
    (∀ v, Near p z v → 0 < index p z v ∧ index p z v < r) ∧
    ∃ (U : V → Finset V) (F : V → Finset C),
      (∀ v, (U v).card ≤ allowance r) ∧ (∀ v, (F v).card ≤ allowance r) ∧
      ∀ v w, Near p z v → Near p z w → index p z v = index p z w →
        v ∉ U w → w ∉ U v → ∀ l, Port (allowance r) c S v w l → l ∈ F v ∩ F w := by
  choose X G h using barrier p z
  let U := fun v => p.U v ∪ X v
  let F := fun v => p.F v ∪ G v ∪ p.F z
  have each {v w : V} (a : Near p z v) (b : Near p z w)
      (eq : index p z v = index p z w) (wv : w ∉ U v)
      {l} (k : Port (allowance r) c S v w l) : l ∈ F v := by
    simp only [U,mem_union,not_or] at wv
    by_cases out : l ∈ p.F z
    · exact mem_union_right _ out
    apply mem_union_left
    rcases le_or_gt (p.ht v) (p.ht w) with le|le
    · exact mem_union_left _ (p.hit b.1 le wv.1 k)
    obtain ⟨step,s,t⟩ := tie sc zs b a le eq.symm
    exact mem_union_right _ (blockRaise b a step s t (h v) wv.2 k out)
  refine ⟨fun _ => rangeIndex sc bad zs pos,U,F,?_,?_,?_⟩
  · intro v
    have a := (p.price v).1
    have b := (h v).1
    apply (card_union_le ..).trans
    unfold budget at a b
    unfold allowance
    omega
  · intro v
    have a := (p.price v).2.1
    have b := (h v).2.1
    have t := (p.price z).2.1
    apply (card_union_le ..).trans
    have := card_union_le (p.F v) (G v)
    unfold budget at a b t
    unfold allowance
    omega
  intro v w a b e t u l k
  exact mem_inter.mpr ⟨each a b e u k,each b a e.symm t (k.reverse sc)⟩

end Rainbow.Long

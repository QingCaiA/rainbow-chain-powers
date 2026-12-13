import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Rainbow.Problem

/- From Rainbow/UpperPlan.lean -/
section
namespace Rainbow

/-- The counts of a colouring built entirely by monochromatic binary cuts. -/
inductive Plan {k : ℕ} : ℕ → (Fin k → ℕ) → Prop
  | single {n : ℕ} (h : n ≤ 1) : Plan n 0
  | join {a b : ℕ} {f g : Fin k → ℕ} (i : Fin k) :
      Plan a f → Plan b g → Plan (a+b) (fun j => f j + g j + if j=i then a*b else 0)

end Rainbow

end

/- From Rainbow/UpperCuts.lean -/
section
/-! Arithmetic of monochromatic cuts. A pool only records a predicate on its
budget, so the order in which its constituent cliques will be filled is free. -/

namespace Rainbow.Cuts
open Finset
variable {k : ℕ}
abbrev Money (k : ℕ) := Fin k → ℕ
abbrev Pool (k : ℕ) := Money k → Prop
noncomputable abbrev edges (n : ℕ) := n.choose 2

def add (n : ℕ) (P : Pool k) (e : Money k) : Prop :=
  ∃ f g, Plan n f ∧ P g ∧ ∀ i, e i = f i + g i

noncomputable def many (m n : ℕ) (P : Pool k) : Pool k :=
  Nat.rec (motive := fun _ => Pool k) P (fun _ Q => add n Q) m

def emptyPool : Pool k := fun e => e = 0
def ready (P : Pool k) (C : ℕ) : Prop := ∀ e, (∑ i, e i) = C → P e

noncomputable def spend (e : Money k) (i : Fin k) (d : ℕ) : Money k :=
  fun j => e j - if j = i then d else 0

theorem refund {e : Money k} {i d} (h : d ≤ e i) (j : Fin k) :
    spend e i d j + (if j = i then d else 0) = e j := by
  unfold spend
  split
  · subst j
    exact Nat.sub_add_cancel h
  · simp

theorem spent {e : Money k} {i d} (h : d ≤ e i) :
    (∑ j, spend e i d j) + d = ∑ j, e j := by
  conv_rhs => arg 2; ext j; rw [← refund h j]
  simp [sum_add_distrib,Finset.sum_ite_eq']

theorem afford {e : Money k} {d : ℕ} (h : k*d < ∑ i, e i) :
    ∃ i, d+1 ≤ e i := by
  by_contra! hh
  have hle : (∑ i, e i) ≤ ∑ _i : Fin k, d := sum_le_sum fun i _ => by have := hh i; omega
  simp at hle
  omega

theorem splitCut {e : Money k} {P : Pool k} {i a b} (h : a*b ≤ e i)
    (p : add a (add b P) (spend e i (a*b))) : add (a+b) P e := by
  obtain ⟨f,g,hf,⟨u,v,hu,hv,hh⟩,he⟩ := p
  refine ⟨_,v,Plan.join i hf hu,hv,fun j => ?_⟩
  have := refund h j
  rw [he,hh] at this
  omega

theorem star {e : Money k} {P : Pool k} {i a} (h : a ≤ e i)
    (p : add a P (spend e i a)) : add (a+1) P e := by
  obtain ⟨f,g,hf,hg,he⟩ := p
  refine ⟨_,g,Plan.join i hf (.single (show 1 ≤ 1 by decide)),hg,fun j => ?_⟩
  have := refund h j
  rw [he] at this
  simp only [Pi.zero_apply,add_zero,mul_one]
  omega

theorem pull {a b : ℕ} {P : Pool k} {e : Money k}
    (p : add a (add b P) e) : add b (add a P) e := by
  obtain ⟨f,g,hf,⟨u,v,hu,hv,hh⟩,he⟩ := p
  exact ⟨u,fun j => f j + v j,hu,⟨f,v,hf,hv,fun _ => rfl⟩,
    fun j => by rw [he,hh]; dsimp; omega⟩

theorem pullMany {m a b : ℕ} {P : Pool k} {e : Money k}
    (p : many m a (add b P) e) : add b (many m a P) e := by
  induction m generalizing e with
  | zero => exact p
  | succ m ih =>
    obtain ⟨f,g,hf,hg,he⟩ := p
    exact pull ⟨f,g,hf,ih hg,he⟩

theorem base {P : Pool k} {e : Money k} {a} (ha : a ≤ 1) (p : P e) : add a P e :=
  ⟨0,e,.single ha,p,fun _ => (zero_add _).symm⟩

theorem emptyReady : ready (emptyPool (k := k)) 0 := by
  intro e he
  exact funext fun i => Nat.eq_zero_of_le_zero (he ▸ single_le_sum (f := e) (fun i _ => Nat.zero_le _) (mem_univ i))

theorem manyZero (m : ℕ) : ready (many m 0 (emptyPool (k := k))) 0 := by
  induction m with
  | zero => exact emptyReady
  | succ m ih => exact fun e he => base (by decide) (ih e he)

theorem manyOne (m : ℕ) : ready (many m 1 (emptyPool (k := k))) 0 := by
  induction m with
  | zero => exact emptyReady
  | succ m ih => exact fun e he => base (by decide) (ih e he)

theorem stepEdges (n : ℕ) : edges (n+1) = edges n + n := by
  simp [edges,Nat.choose_succ_succ,add_comm]

theorem twice (n : ℕ) : 2*edges n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stepEdges]; nlinarith

theorem cross (a b : ℕ) : edges (a+b) = edges a + edges b + a*b := by
  nlinarith [twice (a+b),twice a,twice b]

theorem least (n : ℕ) : n ≤ edges n + 1 := by
  cases n with
  | zero => omega
  | succ n => rw [stepEdges]; omega

theorem clusters (k n : ℕ) : ready (many k n (emptyPool (k := k))) (k * edges n) := by
  induction n with
  | zero =>
    have h : edges 0 = 0 := rfl
    rw [h,mul_zero]
    exact manyZero k
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      have h : edges 1 = 0 := rfl
      rw [h,mul_zero]
      exact manyOne k
    suffices ∀ m s : ℕ, m+s=k →
        ready (many m (n+1) (many s n (emptyPool (k := k)))) (k*edges n + m*n) from by
      rw [stepEdges,mul_add]
      exact this k 0 (by omega)
    intro m
    induction m with
    | zero =>
      intro s hs
      have : s = k := by omega
      subst s
      simpa [many] using ih
    | succ m hm =>
      intro s hs e he
      · have hk := Nat.mul_le_mul_left k (least n)
        have hmn : 0 < (m+1)*n := Nat.mul_pos (by omega) (by omega)
        obtain ⟨i,hi⟩ := afford (e := e) (d := n-1) (by
          have := Nat.mul_sub_left_distrib k n 1
          rw [mul_add,mul_one] at hk
          rw [mul_one] at this
          omega)
        have hp := hm s.succ (by omega) (spend e i n) (by
          have := spent (e := e) (i := i) (d := n) (by omega)
          rw [Nat.succ_mul] at he
          omega)
        exact star (by omega) (pullMany (b := n) hp)

/-- A reserve of k², or k times the order of the clique being processed,
suffices for successive single-vertex cuts. -/
theorem stars {P : Pool k} {C n : ℕ} (hp : ready P C) (hc : k*k ≤ C ∨ k*n ≤ C) :
    ready (add n P) (edges n + C) := by
  induction n with
  | zero =>
    intro e he
    exact base (by decide) (hp e (by simpa [edges] using he))
  | succ n ih =>
    have hc' : k*k ≤ C ∨ k*n ≤ C := by
      rw [Nat.mul_succ] at hc
      omega
    intro e he
    rw [stepEdges] at he
    by_cases hz : n = 0
    · subst n
      exact base (by decide) (hp e (by simpa [edges] using he))
    have hn : k*n < ∑ i, e i := by
      rcases hc with h|h
      · have hsq : 2*k*n ≤ k*k + n*n := by
          have h : (2:ℤ)*k*n ≤ (k:ℤ)*k + (n:ℤ)*n := by
            nlinarith [sq_nonneg ((k:ℤ)-n)]
          exact_mod_cast h
        nlinarith [twice n, show 0<n by omega]
      · rw [Nat.mul_succ] at h
        omega
    obtain ⟨i,hi⟩ := afford hn
    apply star (i := i) (by omega)
    apply ih hc'
    have := spent (e := e) (i := i) (d := n) (by omega)
    omega

end Rainbow.Cuts

end

/- From Rainbow/Bundle.lean -/
section
/-! Equal packets covering all cross edges in one row. -/
open Finset
namespace Rainbow
open Cuts
variable {k : ℕ}

def packets (x t : ℕ) : Pool k :=
  fun e => ∃ g : Money k, (∑ i, g i) = x ∧ ∀ i, e i = g i*t

end Rainbow

end

/- From Rainbow/Realize.lean -/
section
/-!
Realise every binary monochromatic cut plan as an edge colouring. A closed
walk which crosses a cut must cross it at least twice. Thus a rainbow
simple cycle could only lie wholly in one of the two recursively coloured
parts. Exact budgets are counted in both orientations.
-/

namespace Rainbow
open Finset

namespace Realization

variable {V : Type*} [DecidableEq V] {k n : ℕ}
    {A B S : Finset V} {c d : V → V → Fin k} {i : Fin k}

noncomputable def glue (A : Finset V) (c d : V → V → Fin k) (i : Fin k) (x y : V) : Fin k :=
  if x ∈ A then (if y ∈ A then c x y else i)
  else (if y ∈ A then i else d x y)

theorem glue_sym (sc : ∀ x y, c x y = c y x) (sd : ∀ x y, d x y = d y x)
    (A : Finset V) (i : Fin k) (x y : V) : glue A c d i x y = glue A c d i y x := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [glue, hx, hy, sc x y, sd x y]

private noncomputable def weight (c : V → V → Fin k) (A B : Finset V) (j : Fin k) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ c x y = j then 1 else 0

private theorem weight_mass (c : V → V → Fin k) (A : Finset V) (j : Fin k) :
    mass c A {j} = weight c A A j := by
  simp only [mass, pairs, card_filter, sum_product, mem_singleton, weight]

private theorem weight_eq (eq : ∀ x ∈ A, ∀ y ∈ B, c x y = d x y) (j : Fin k) :
    weight c A B j = weight d A B j := by
  unfold weight
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [eq x hx y hy]

private theorem weight_const (dis : Disjoint A B)
    (eq : ∀ x ∈ A, ∀ y ∈ B, c x y = i) (j : Fin k) :
    weight c A B j = if j = i then A.card * B.card else 0 := by
  have h : weight c A B j = ∑ _ ∈ A, ∑ _ ∈ B, if j = i then 1 else 0 := by
    unfold weight
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
    simp only [eq x hx y hy, ne, ne_eq, not_false_eq_true, true_and, eq_comm (a := i)]
  rw [h]
  by_cases ji : j = i <;> simp [ji]

theorem glue_mass (dis : Disjoint A B) (c d : V → V → Fin k) (i j : Fin k) :
    mass (glue A c d i) (A ∪ B) {j} =
      mass c A {j} + mass d B {j} + 2 * (if j = i then A.card * B.card else 0) := by
  let f := glue A c d i
  have apart (y : V) (hy : y ∈ B) : y ∉ A := disjoint_left.mp dis.symm hy
  have split : mass f (A ∪ B) {j} =
      weight f A A j + weight f A B j + (weight f B A j + weight f B B j) := by
    simp only [weight_mass, weight, sum_union dis, sum_add_distrib]
  have aa : weight f A A j = weight c A A j :=
    weight_eq (fun x hx y hy => by simp [f, glue, hx, hy]) j
  have bb : weight f B B j = weight d B B j :=
    weight_eq (fun x hx y hy => by simp [f, glue, apart x hx, apart y hy]) j
  have ab := weight_const (c := f) (i := i) dis
    (fun x hx y hy => by simp [f, glue, hx, apart y hy]) j
  have ba := weight_const (c := f) (i := i) dis.symm
    (fun x hx y hy => by simp [f, glue, apart x hx, hy]) j
  rw [split, aa, bb, ab, ba, mul_comm B.card A.card, weight_mass, weight_mass]
  omega

/-- A closed binary sequence cannot change value at exactly one step. -/
private theorem same_side {l : ℕ} (P : ℕ → Prop) (cl : P l ↔ P 0)
    (once : ∀ a < l, ∀ b < l, ¬(P a ↔ P (a+1)) → ¬(P b ↔ P (b+1)) → a = b) :
    ∀ n ≤ l, P n ↔ P 0 := by
  have stable (a : ℕ) (ha : a < l) : P a ↔ P (a+1) := by
    by_contra change
    have before (m : ℕ) (hm : m ≤ a) : P m ↔ P 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have step : P m ↔ P (m+1) := by
          by_contra bad
          have := once a ha m (by omega) change bad
          omega
        exact step.symm.trans (ih (by omega))
    have after (m : ℕ) (lo : a+1 ≤ m) (hi : m ≤ l) : P (a+1) ↔ P m := by
      induction m, lo using Nat.le_induction with
      | base => rfl
      | succ m lo ih =>
        apply (ih (by omega)).trans
        by_contra bad
        have := once a ha m (by omega) change bad
        omega
    exact change ((before a le_rfl).trans (cl.symm.trans (after l ha le_rfl).symm))
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => exact (stable n hn).symm.trans (ih (by omega))

theorem glue_cycle (c d : V → V → Fin k) (i : Fin k) {l : ℕ}
    (cycle : RingIn (glue A c d i) (A ∪ B) ∅ l) :
    RingIn c A ∅ l ∨ RingIn d B ∅ l := by
  obtain ⟨a, cl, vi, ei, mem⟩ := cycle
  have cross (n : ℕ) (chg : ¬(a n ∈ A ↔ a (n+1) ∈ A)) :
      glue A c d i (a n) (a (n+1)) = i := by
    by_cases h : a n ∈ A <;> by_cases g : a (n+1) ∈ A <;> simp_all only
      [glue, h, g, if_true, if_false, iff_self, not_true_eq_false]
  have side : ∀ n ≤ l, a n ∈ A ↔ a 0 ∈ A := by
    refine same_side (fun t => a t ∈ A) (by simp only [cl]) ?_
    intro m hm n hn cm cn
    exact ei (mem_range.mpr hm) (mem_range.mpr hn) ((cross m cm).trans (cross n cn).symm)
  by_cases loc : a 0 ∈ A
  · left
    have inside (j : ℕ) (hj : j ≤ l) := (side j hj).mpr loc
    refine ⟨a, cl, vi, ei.congr ?_, fun j hj => ⟨inside j hj.le, by simp⟩⟩
    intro j hj
    have lt := mem_range.mp hj
    simp only [glue, inside j lt.le, inside (j+1) lt, if_true]
  · right
    have outside (j : ℕ) (hj : j ≤ l) : a j ∉ A := mt (side j hj).mp loc
    refine ⟨a, cl, vi, ei.congr ?_, fun j hj => ⟨?_, by simp⟩⟩
    · intro j hj
      have lt := mem_range.mp hj
      simp only [glue, outside j lt.le, outside (j+1) lt, if_false]
    · exact (mem_union.mp (mem j hj).1).resolve_left (outside j hj.le)

theorem on_set (hk : 1 ≤ k) {w : Fin k → ℕ} (p : Plan n w) (S : Finset V)
    (hs : S.card = n) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c S {i} = 2*w i) ∧ ∀ l, 3 ≤ l → ¬ RingIn c S ∅ l := by
  induction p generalizing S with
  | @single n small =>
    have eq := card_le_one.mp (hs.le.trans small)
    let c : V → V → Fin k := fun _ _ => ⟨0, hk⟩
    refine ⟨c, fun _ _ => rfl, fun i => ?_, ?_⟩
    · have emp : pairs c S {i} = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        rintro ⟨x,y⟩ h
        obtain ⟨hx,hy,ne,_⟩ := mem_pairs.mp h
        exact ne (eq x hx y hy)
      simp [mass, emp]
    · rintro l hl ⟨a, _, vi, _, mem⟩
      have bad : 0 = (1:ℕ) := vi (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (eq _ (mem 0 (by omega)).1 _ (mem 1 (by omega)).1)
      omega
  | @join a b f g i _ _ left right =>
    obtain ⟨A, sub, ha⟩ := le_card_iff_exists_subset_card.mp (show a ≤ S.card by omega)
    let B := S \ A
    have hU : A ∪ B = S := union_sdiff_of_subset sub
    have hd : Disjoint A B := disjoint_sdiff
    have hb : B.card = b := by
      have := card_union_of_disjoint hd
      rw [hU] at this
      omega
    obtain ⟨c, sc, wc, nc⟩ := left A ha
    obtain ⟨d, sd, wd, nd⟩ := right B hb
    refine ⟨glue A c d i, glue_sym sc sd A i, ?_, ?_⟩
    · intro j
      have m := glue_mass hd c d i j
      rw [hU, wc, wd, ha, hb] at m
      dsimp only
      omega
    · intro l hl cyc
      rw [← hU] at cyc
      exact (glue_cycle c d i cyc).elim (nc l hl) (nd l hl)

end Realization

/-- Exact prescribed edge counts on the complete graph. The same colouring
avoids all rainbow cycles, of every length at least three. -/
theorem realize {k n : ℕ} (hk : 1 ≤ k) {w : Fin k → ℕ} (p : Plan n w) :
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ ∀ l, 3 ≤ l → ¬ RingIn c univ ∅ l :=
  Realization.on_set hk p univ (by simp)

end Rainbow

end

/- From Rainbow/Reserve.lean -/
section
/-! Keep the entire packet account separate from the reserve of cut cliques.
Only k times the width (not k squared) is needed in the latter account.
Adapted from the cut-plan lemmas in UpperGrowth and UpperPotential. -/
open Real Finset
namespace Rainbow.Cuts

def withPackets {k : ℕ} (P : Pool k) (N u : ℕ) : Pool k :=
  fun e => ∃ f g, P f ∧ packets N u g ∧ ∀ i, e i = f i + g i

theorem packets_commute {k : ℕ} {P : Pool k} {N u t : ℕ} :
    withPackets (add t P) N u = add t (withPackets P N u) := by
  funext e
  apply propext
  constructor
  · rintro ⟨f,g,⟨a,b,x,y,h⟩,z,j⟩
    exact ⟨a,_,x,⟨b,g,y,z,fun _ => rfl⟩,fun i => by rw [j,h,add_assoc]⟩
  · rintro ⟨a,b,x,⟨f,g,y,z,h⟩,j⟩
    exact ⟨_,g,⟨a,f,x,y,fun _ => rfl⟩,z,fun i => by rw [j,h,add_assoc]⟩

theorem with_ready {k C u N : ℕ} {P : Pool k} (hp : ready P C) (hu : 0 < u)
    (large : k*u ≤ C) : ready (withPackets P N u) (C+N*u) := by
  intro e he
  have take (m : ℕ) (e : Money k) (he : (∑ i, e i) = C+m*u) :
      withPackets P m u e := by
    induction m generalizing e with
    | zero =>
      refine ⟨e,0,hp _ (by simpa using he),⟨0,by simp,by simp⟩,by simp⟩
    | succ m ih =>
      rw [Nat.succ_mul] at he
      obtain ⟨i,hi⟩ := afford (e := e) (d := u) (by omega)
      have fit : u ≤ e i := by omega
      obtain ⟨f,g,p,⟨w,ws,hg⟩,eq⟩ := ih (spend e i u) (by have := spent fit; omega)
      refine ⟨f,_,p,⟨fun j => w j + if j = i then 1 else 0,?_,fun _ => rfl⟩,?_⟩
      · simp [sum_add_distrib,Finset.sum_ite_eq',ws]
      intro j
      have re := refund fit j
      rw [eq,hg] at re
      change e j = f j + (w j + (if j = i then 1 else 0))*u
      rw [add_mul,← add_assoc]
      by_cases hji : j = i <;> simpa [hji] using re.symm
  exact take N e he

end Rainbow.Cuts

end

/- From Rainbow/Payments.lean -/
section
open Finset
namespace Rainbow.Nested
open Cuts
variable {k x u v t m N C r : ℕ}

noncomputable def bill (u x : ℕ) := edges x + x*u
lemma bill_next (u x : ℕ) : bill u (x+1) = bill u x + (u+x) := by
  unfold bill
  rw [stepEdges,Nat.succ_mul]
  omega
end Rainbow.Nested

end

/- From Rainbow/Sums.lean -/
section
open Finset
namespace Rainbow.Long
open Cuts Nested
variable {k x u v s t m N C r : ℕ}

inductive Base {k : ℕ} (v s : ℕ) : ℕ → Money k → Prop
  | ground {f} (p : Plan (v-s) f) : Base v s v f
  | grow {u f} (p : Base v s u f) (i : Fin k) :
    Base v s (u+1) (fun l => f l + if l=i then u else 0)

noncomputable def seed (u v s : ℕ) := edges (v-s) + bill v (u-v)

lemma units (N : ℕ) : ready (packets (k:=k) N 1) (N*1) := by
  intro e he
  exact ⟨e,by simpa using he,by simp⟩
end Rainbow.Long

end

/- From Rainbow/Seven.lean -/
section
open Finset
namespace Rainbow.Long
open Cuts Nested
variable {k x u v s t m N C r : ℕ}
lemma safe6 {y : ℕ} (hk : 1 ≤ k) (h : k*k ≤ x*u) :
    k*(u+y-u)+(y+1)*u < seed u v s + bill u (y+1) + C + (0+x)*u := by
  rw [Nat.add_sub_cancel_left,zero_add]
  unfold bill
  have aux : 2*k*y ≤ k*k + y*y := by
    have s : 2*(k:ℤ)*y ≤ (k:ℤ)*k + (y:ℤ)*y := by nlinarith [sq_nonneg ((k:ℤ)-y)]
    exact_mod_cast s
  linarith only [aux,twice (y+1),h,Nat.zero_le (seed u v s),Nat.zero_le C,
    Nat.mul_pos hk hk,Nat.zero_le y]
lemma outside6 {y z : ℕ} (lt : t ≤ u) (big : 4*k ≤ y) (py : 0 < y) :
    k*(u+y-t)+(y+1)*t < seed u v s + bill u (y+1) + C + z*t := by
  rw [bill_next]
  unfold bill
  linarith only [Nat.mul_le_mul_left k (Nat.sub_le (u+y) t),twice y,
    Nat.zero_le C,Nat.zero_le (seed u v s),Nat.zero_le u,
    Nat.mul_le_mul_right (u-t) (show k ≤ y by omega),Nat.mul_le_mul_right y big,py, Nat.zero_le (z*t), Nat.mul_le_mul_left y lt, Nat.zero_le (k*t),Nat.zero_le (y*t),Nat.zero_le t,lt, congrArg (k*·) (show u+y-t = u-t+y by omega),congrArg (y*·) (Nat.sub_add_cancel lt),congrArg (k*·) (Nat.sub_add_cancel lt)]

end Rainbow.Long

end

import Rainbow.Layers
import Rainbow.Labels

open Finset
namespace Rainbow.Cascade
open Nested Long ChainRate
variable {V C : Type*} {Y : Finset V} {c : V → V → C}
  {j i : C} {p q : V → C} {m k n r d : ℕ} {a : V → ℕ} {w : ℕ → ℕ} {x y : V}

lemma zeroCharge (h : Live w 0 a j q x y i) (mono : Monotone w)
    (hx : w d ≤ a x) (hy : a y < w (d+1)) : i = q x := by
  rcases h with ⟨l,_,_⟩|⟨u,l,g,_⟩|⟨_,_,_,e⟩
  · omega
  · have : d < u := lt_of_not_ge (fun ud => (not_lt_of_ge (mono ud)) (hx.trans_lt l))
    have := mono (show d+1 ≤ u by omega)
    omega
  simpa using e

set_option maxHeartbeats 1100000 in
theorem avoid {S : Finset V} (h : Bands c S Y w 0 a j q p)
    (mono : Monotone w) (all : ∀ y ∈ Y, a y < w r) (hm : 2*r+3 ≤ m) :
    ¬ Inside c S m := by
  rintro ⟨f,sub,hf,rain⟩
  have mem (a : ℕ) (u : a ≤ 2*m) : a ∈ range (2*m+1) := mem_range.mpr (by omega)
  have diff {a b d e : ℕ} (aa : a ≤ 2*m) (bb : b ≤ 2*m) (dd : d ≤ 2*m) (ee : e ≤ 2*m)
      (ab : loose m a b) (de : loose m d e) (ne : (a≠d ∨ b≠e) ∧ (a≠e ∨ b≠d)) :
      c (f a) (f b) ≠ c (f d) (f e) := by
    intro eq
    rcases rain _ (mem _ aa) _ (mem _ bb) ab _ (mem _ dd) _ (mem _ ee) de eq with r|r <;> omega
  have tri (i a b d : ℕ) (hi : i < m) (ha : 2*i ≤ a ∧ a ≤ 2*i+2)
      (hb : 2*i ≤ b ∧ b ≤ 2*i+2) (hd : 2*i ≤ d ∧ d ≤ 2*i+2)
      (ne : a≠b ∧ a≠d ∧ b≠d) : Blade c S (f a) (f b,f d) := by
    have ab : loose m a b := ⟨ne.1,i,by omega,ha.1,ha.2,hb⟩
    have ad : loose m a d := ⟨ne.2.1,i,by omega,ha.1,ha.2,hd⟩
    have bd : loose m b d := ⟨ne.2.2,i,by omega,hb.1,hb.2,hd⟩
    refine ⟨sub _ (mem b (by omega)),sub _ (mem d (by omega)),fun e => ne.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.2 (hf (mem _ (by omega)) (mem _ (by omega)) e),?_,?_,?_⟩
    · exact diff (by omega) (by omega) (by omega) (by omega) ab ad (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ab bd (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ad bd (by omega)
  have joint (i : ℕ) (lo : 1 ≤ i) (hi : i < m) : f (2*i) ∈ Y := by
    by_contra out
    have left := h.out _ (sub _ (mem (2*i) (by omega))) out _ _
      (tri (i-1) (2*i) (2*i-2) (2*i-1) (by omega) (by omega) (by omega) (by omega) (by omega))
    have right := h.out _ (sub _ (mem (2*i) (by omega))) out _ _
      (tri i (2*i) (2*i+1) (2*i+2) (by omega) (by omega) (by omega) (by omega) (by omega))
    have dis (b d : ℕ) (hb : 2*i-2 ≤ b ∧ b < 2*i) (hd : 2*i < d ∧ d ≤ 2*i+2) :
        c (f (2*i)) (f b) ≠ c (f (2*i)) (f d) :=
      diff (by omega) (by omega) (by omega) (by omega)
        ⟨by omega,i-1,by omega,by omega,by omega,by omega,by omega⟩
        ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
    rcases left with l|l <;> rcases right with r|r <;>
      exact dis _ _ (by omega) (by omega) (l.trans r.symm)

  have edge (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < m) :
      Live w 0 a j q (f (2*i)) (f (2*(i+1))) (c (f (2*i)) (f (2*(i+1)))) :=
    h.hub _ (joint i lo (by omega)) _ (joint (i+1) (by omega) (by omega)) _
      (tri i (2*i) (2*(i+1)) (2*i+1) (by omega) (by omega) (by omega) (by omega) (by omega))
  have neq (i : ℕ) (lo : 1 ≤ i) (hi : i+2 < m) :
      c (f (2*i)) (f (2*(i+1))) ≠ c (f (2*(i+1))) (f (2*(i+1+1))) :=
    diff (by omega) (by omega) (by omega) (by omega)
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩
      ⟨by omega,i+1,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
  have trim (b : ℕ) (hb : b ≤ r) (i : ℕ) (lo : b+1 ≤ i) (hi : i+b < m) :
      a (f (2*i)) < w (r-b) := by
    induction b generalizing i with
    | zero => exact all _ (joint i lo (by omega))
    | succ b ih =>
      let d := r-(b+1)
      have l := ih (by omega) (i-1) (by omega) (by omega)
      have t := ih (by omega) (i+1) (by omega) (by omega)
      rw [show r-b=d+1 by unfold d;omega] at l t
      have e := edge (i-1) (by omega) (by omega)
      have ne := neq (i-1) (by omega) (by omega)
      rw [show i-1+1=i by omega] at e ne
      by_contra! high
      exact ne ((zeroCharge e.flip mono high l).trans
        (zeroCharge (edge i (by omega) (by omega)) mono high t).symm)
  have low (i) (hi : r+1 ≤ i) (l : i+r < m) : a (f (2*i)) < w 0 := by
    simpa using trim r le_rfl i hi l
  have x := low (r+1) le_rfl (by omega)
  have y := low (r+1+1) (by omega) (by omega)
  rcases edge (r+1) (by omega) (by omega) with ⟨h,_,_⟩|⟨u,_,p,_⟩|⟨u,_,p,_⟩
  · omega
  · exact not_le_of_gt y ((mono (Nat.zero_le u)).trans p)
  · exact not_le_of_gt x ((mono (Nat.zero_le u)).trans p)

end Rainbow.Cascade

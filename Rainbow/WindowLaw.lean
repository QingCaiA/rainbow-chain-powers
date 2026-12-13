import Rainbow.Force
import Rainbow.Deletion
import Mathlib.Data.Nat.Sqrt

open Finset
namespace Rainbow
open Long
variable {r k n x L R j : ℕ}

noncomputable def stretch (r : ℕ) := 4*span r*factor r
noncomputable def inflation (r : ℕ) := 4*stretch r
noncomputable def entry (r : ℕ) := factor r * inflation r ^ (2*r+1)
noncomputable def loss (r : ℕ) := 2*factor r * inflation r ^ (r+1)

lemma stretchPos (r : ℕ) : 1 ≤ stretch r := by
  have h := factorMin r
  unfold stretch span
  exact show 0 < _ from by positivity

lemma inflationPos (r : ℕ) : 1 ≤ inflation r := by
  unfold inflation
  have := stretchPos r;omega

lemma entryPos (r : ℕ) : 1 ≤ entry r := by
  unfold entry
  have := factorMin r
  have := inflationPos r
  exact show 0 < _ from by positivity

lemma lossPos (r : ℕ) : 1 ≤ loss r := by
  unfold loss
  have := factorMin r
  have := inflationPos r
  exact show 0 < _ from by positivity

lemma squareAbove (y : ℕ) (p : 0 < y) :
    ∃ R : ℕ, 1 ≤ R ∧ y ≤ R^2 ∧ R^2 ≤ 4*y := by
  refine ⟨Nat.sqrt y+1,by omega,(Nat.lt_succ_sqrt' y).le,?_⟩
  linarith only [Nat.sqrt_le' y,Nat.sqrt_le_self y,p]

lemma selectScale (xp : 1 ≤ x) (large : entry r*x^(2*r+1) ≤ k)
    (fit : n ≤ 2*span r*k*x) :
    ∃ L R, 1 ≤ L ∧ 1 ≤ R ∧ factor r*scale L R (4*r+2) ≤ k ∧
      n ≤ scale L R (4*r+4) ∧
      ∀ j ≤ 1, k ≤ loss r * (scale L R (2*r+2*j) * x^(r+1-j)) := by
  obtain ⟨R,pr,lo,hi⟩ := squareAbove _ (Nat.mul_pos (stretchPos r) xp)
  rw [← mul_assoc] at hi
  change R^2 ≤ inflation r*x at hi
  have pp := factorMin r
  let W := factor r * R^(4*r+2)
  have wp : 0 < W := by unfold W;positivity
  have wk : W ≤ k := by
    apply le_trans _ large
    unfold entry W
    rw [mul_assoc,← mul_pow,show 4*r+2=2*(2*r+1) by omega,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
  let L := k / W
  have pl : 1 ≤ L := (Nat.le_div_iff_mul_le wp).mpr (by simpa)
  have eq : L*W = factor r*scale L R (4*r+2) := by unfold W scale;ring
  have pay : factor r*scale L R (4*r+2) ≤ k := eq ▸ Nat.div_mul_le_self k W
  have bound : k ≤ 2*factor r*scale L R (4*r+2) := by
    have m := Nat.mod_add_div k W
    have b := Nat.mod_lt k wp
    have u := Nat.le_mul_of_pos_left W pl
    change k%W+W*L=k at m
    linarith only [m,b,u,eq]
  refine ⟨L,R,pl,pr,pay,?_,?_⟩
  · have e : scale L R (4*r+4) = scale L R (4*r+2)*R^2 := by
      unfold scale
      rw [mul_assoc,← pow_add]
    rw [e]
    apply le_trans fit
    have b := Nat.mul_le_mul_right (span r*x) bound
    have d := Nat.mul_le_mul_left (scale L R (4*r+2)) lo
    unfold stretch at d
    linarith only [b,d]
  intro j hj
  have e : scale L R (4*r+2) = scale L R (2*r+2*j)*(R^2)^(r+1-j) := by
    unfold scale
    rw [mul_assoc,← pow_mul,← pow_add,show 2*r+2*j+2*(r+1-j) = 4*r+2 by omega]
  have t := Nat.pow_le_pow_left hi (r+1-j)
  rw [mul_pow] at t
  have u := t.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (inflationPos r)
    (Nat.sub_le (r+1) j)))
  apply bound.trans
  rw [e]
  unfold loss
  linarith only [Nat.mul_le_mul_left (2*factor r*scale L R (2*r+2*j)) u]

theorem simultaneous (hr : 2 ≤ r) (xp : 1 ≤ x) (large : entry r*x^(2*r+1) ≤ k)
    (lo : span r*k*x ≤ n) (hi : n ≤ 2*span r*k*x) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches e c →
        ∀ j ≤ 1, ∀ S : Finset (Fin n), loss r*((n-S.card)*x^(r+1-j)) ≤ k →
          ∀ m ≤ 2*r+1-j, Inside c S m := by
  obtain ⟨L,R,pl,pr,pay,fit,bound⟩ := selectScale xp large hi
  have nk : 2*k ≤ n := by
    apply le_trans _ lo
    exact (Nat.mul_le_mul_right k (by unfold span;omega : 2 ≤ span r)).trans
      (Nat.le_mul_of_pos_right _ xp)
  obtain ⟨e,a,h,u⟩ := force hr pl pr pay nk fit
  refine ⟨e,a,h,fun c g j hj S b => u c g j hj S ?_⟩
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_left (b.trans (bound j hj)) (lossPos r))
    (by positivity)

theorem windowLaw (hr : 2 ≤ r) (xp : 1 ≤ x) (large : entry r*x^(2*r+1) ≤ k)
    (lo : span r*k*x ≤ n) (hi : n ≤ 2*span r*k*x) (hj : j ≤ 1) :
    k < loss r*(deletion (2*r+1-j) k n*x^(r+1-j)) ∧
    deletion (2*r+1-j) k n*x^(r+1-j) ≤ 2*k := by
  have cap := (Nat.le_mul_of_pos_left _ (entryPos r)).trans large
  have hk : 1 ≤ k := le_trans (by exact show 0 < x^(2*r+1) from by positivity) cap
  constructor
  · obtain ⟨e,s,_,all⟩ := simultaneous hr xp large lo hi
    obtain ⟨c,p,S,b,no⟩ := (deletionLeast (2*r+1-j) n hk).1 e s
    by_contra! le
    exact no (all c p j hj S ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b)).trans le) _ le_rfl)
  let h := r-1-j
  have l : h+2 = r+1-j := by unfold h;omega
  rw [← l]
  exact clearUpper (h:=h) hk xp (by omega) ((Nat.pow_le_pow_right xp (by omega)).trans cap)
    lo (by unfold h;omega)

theorem splitPair (hr : 2 ≤ r) (xp : 1 ≤ x) (large : entry r*x^(2*r+1) ≤ k)
    (lo : span r*k*x ≤ n) (hi : n ≤ 2*span r*k*x) :
    x*deletion (2*r+1) k n < 2*loss r*deletion (2*r) k n ∧
    deletion (2*r) k n < 2*loss r*x*deletion (2*r+1) k n := by
  have o := windowLaw hr xp large lo hi (by decide : 0 ≤ 1)
  have e := windowLaw hr xp large lo hi (by decide : 1 ≤ 1)
  simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_succ] at e o
  constructor <;> apply lt_of_mul_lt_mul_right _ (Nat.zero_le (x^r))
  · linarith only [o.2,e.1]
  · linarith only [e.2,o.1]

end Rainbow

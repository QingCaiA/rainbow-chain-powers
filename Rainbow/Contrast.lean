import Rainbow.Spectrum

open Filter
namespace Rainbow
open Cascade
variable {r k : ℕ}

/-- In the same band of host sizes as the ordinary thresholds, the two costs
are separated by any prescribed constant, for every sufficiently large k. -/
theorem criticalSplit (hr : 2 ≤ r) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      (k:ℝ)^power r ≤ (2*(entry r:ℝ))*n ∧ (n:ℝ) ≤ span r*(k:ℝ)^power r ∧
      0 < deletion (2*r+1) k n ∧ M*deletion (2*r+1) k n < deletion (2*r) k n := by
  let p := entry r
  have pp : 1 ≤ p := entryPos _
  have sp := spanPos r
  let H := 2*loss r*M
  let a : ℝ := 1/(2*(r:ℝ)+1)
  have t : Tendsto (fun k : ℕ => (k:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop (by unfold a;positivity : (0:ℝ)<a)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (p^(2*r+1)),eventually_ge_atTop 1,
    t.eventually (eventually_ge_atTop ((2:ℝ)*p*H))] with k big hk above
  obtain ⟨x,xp,large,bound⟩ := chooseRatio r k p pp big
  let n := span r*k*x
  have hi : n ≤ 2*span r*k*x := by unfold n;linarith only [Nat.zero_le (span r*k*x)]
  have o := windowLaw hr xp large le_rfl hi (by decide : 0 ≤ 1)
  have split := (splitPair hr xp large le_rfl hi).1
  have eq : (k:ℝ)^power r = (k:ℝ)*(k:ℝ)^a := by
    rw [power,Real.rpow_add (by positivity : 0 < (k:ℝ)),Real.rpow_one]
  have lx : (x:ℝ) ≤ (k:ℝ)^a := by
    apply le_of_pow_le_pow_left₀ (by omega : 2*r+1 ≠ 0) (by positivity)
    have u : x^(2*r+1) ≤ k := (Nat.le_mul_of_pos_left _ pp).trans large
    unfold a
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
    exact_mod_cast u
  have hx : H ≤ x := by
    rw [eq,Nat.cast_mul] at bound
    have q := mul_le_mul_of_nonneg_left above (Nat.cast_nonneg (α:=ℝ) k)
    have u : (H:ℝ) ≤ x := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)*(2*p))
      linarith only [bound,q]
    exact_mod_cast u
  refine ⟨n,bound.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right x (Nat.le_mul_of_pos_left k sp))) (by positivity)),?_,?_,?_⟩
  · unfold n
    rw [eq,Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lx (by positivity)) (by positivity)
  · have h := o.1
    rw [Nat.sub_zero] at h
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,zero_mul,mul_zero] at h
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*loss r))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hx).trans_lt split

end Rainbow

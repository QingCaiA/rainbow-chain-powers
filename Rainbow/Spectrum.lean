import Rainbow.Interval
import Rainbow.Recursive
import Rainbow.Start
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter
namespace Rainbow
open Cascade ChainRate Long
variable {k m n r s l : ℕ}

lemma upperThreshold (hr : 2 ≤ r) (len : 2*r ≤ m) (hk : 1 ≤ k) :
    (threshold m k:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^power r := by
  obtain ⟨N,a,b⟩ := Cascade.upper hr len hk
  rw [(leastThreshold (by omega : 1 ≤ m) hk).unique a]
  exact b

lemma chooseRatio (r k P : ℕ) (hp : 1 ≤ P) (big : P^(2*r+1) ≤ k) :
    ∃ x : ℕ, 1 ≤ x ∧ P*x^(2*r+1) ≤ k ∧
      (k:ℝ)^power r ≤ (2*(P:ℝ))*↑(k*x:ℕ) := by
  let y := (k:ℝ)^(1/(2*(r:ℝ)+1))
  have hk : 0 < k := lt_of_lt_of_le (by positivity) big
  have pp : 0 < (P:ℝ) := by positivity
  have yp : 0 < y := by unfold y;positivity
  have eq : y^(2*r+1) = k := by
    unfold y
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have small : (P:ℝ) ≤ y := by
    apply le_of_pow_le_pow_left₀ (by omega : 2*r+1 ≠ 0) yp.le
    rw [eq]
    exact_mod_cast big
  let x := ⌊y/P⌋₊
  have xl : 1 ≤ x := Nat.le_floor (by rw [Nat.cast_one];exact (one_le_div pp).mpr small)
  have up := (le_div_iff₀ pp).mp (Nat.floor_le (by positivity : 0 ≤ y/P))
  change (x:ℝ)*P ≤ y at up
  have a := pow_le_pow_left₀ (by positivity) up (2*r+1)
  rw [eq,mul_pow] at a
  have b : x^(2*r+1) * P^(2*r+1) ≤ k := by exact_mod_cast a
  have low : P ≤ P^(2*r+1) := by simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ 2*r+1)
  refine ⟨x,xl,by rw [mul_comm];exact (Nat.mul_le_mul_left _ low).trans b,?_⟩
  have low' := (div_lt_iff₀ pp).mp (Nat.lt_floor_add_one (y/P))
  change y < ((x:ℝ)+1)*P at low'
  have c : y ≤ 2*(P:ℝ)*x := by
    linarith only [low',mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ x by exact_mod_cast xl) pp.le]
  rw [power,Real.rpow_add (by positivity : 0 < (k:ℝ)),Real.rpow_one,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg k)]

/-- Includes every shorter prefix, without assuming a matching upper bound there. -/
theorem lowerThreshold (hr : 2 ≤ r) (hm : 1 ≤ m) (len : m ≤ 2*r+1)
    (big : entry r^(2*r+1) ≤ k) :
    (k:ℝ)^power r / (2*(entry r:ℝ)) < threshold m k := by
  have ep := entryPos r
  have hk : 1 ≤ k := lt_of_lt_of_le (by positivity : 0 < entry r^(2*r+1)) big
  obtain ⟨x,p,large,h⟩ := chooseRatio r k (entry r) ep big
  let n := span r*k*x
  have u : n ≤ 2*span r*k*x := by unfold n;linarith only [Nat.zero_le (span r*k*x)]
  obtain ⟨e,sum,_,all⟩ := simultaneous hr p large le_rfl u
  have lt : n < threshold m k := by
    by_contra! b
    obtain ⟨c,a,l,no⟩ := (leastThreshold hm hk).1 n b e sum
    exact no (all c ⟨a,l⟩ 0 (by decide) univ (by simp) m (by omega)).copy
  have nn : k*x ≤ n := Nat.mul_le_mul_right x (Nat.le_mul_of_pos_left k (spanPos r))
  apply lt_of_le_of_lt _ (Nat.cast_lt.mpr (nn.trans_lt lt))
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact h

theorem paired (hr : 2 ≤ r) (lo : 2*r ≤ m) (hi : m ≤ 2*r+1)
    (big : entry r^(2*r+1) ≤ k) :
    IsLeast {a | Graph.Universal (range (2*m+1)) (loose m) k a} (threshold m k) ∧
    (k:ℝ)^(1+1/(2*(r:ℝ)+1)) / (2*(entry r:ℝ)) < threshold m k ∧
    (threshold m k:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1+1/(2*(r:ℝ)+1)) := by
  have ep := entryPos r
  have hk : 1 ≤ k := lt_of_lt_of_le (by positivity : 0 < entry r^(2*r+1)) big
  exact ⟨leastThreshold (by omega) hk,lowerThreshold hr (by omega) hi big,upperThreshold hr lo hk⟩

theorem everyDepth (hm : 1 ≤ m) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      IsLeast {a | Graph.Universal (range (2*m+1)) (loose m) k a} (threshold m k) ∧
      c*(k:ℝ)^(1+ε) < threshold m k := by
  let r := m+2
  have := entryPos r
  refine ⟨1/(2*(r:ℝ)+1),1/(2*(entry r:ℝ)),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (entry r^(2*r+1)),eventually_ge_atTop 1] with k h hk
  refine ⟨leastThreshold hm hk,?_⟩
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact lowerThreshold (by unfold r;omega) hm (by unfold r;omega) h

theorem strictSeparation (hr : 2 ≤ r) (rs : r < s) (hm : 1 ≤ m)
    (hi : m ≤ 2*r+1) (ll : 2*s ≤ l) :
    Tendsto (fun k : ℕ => (threshold l k:ℝ) / threshold m k) atTop (nhds 0) := by
  have less : power s < power r := by
    unfold power
    exact add_lt_add_left (one_div_lt_one_div_of_lt (by positivity)
      (by linarith only [show (r:ℝ) < s by exact_mod_cast rs])) _
  let C := (16*(s:ℝ)+11)*(2*(entry r:ℝ))
  have g : Tendsto (fun k : ℕ => (k:ℝ)^(power r-power s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr less)).comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun k : ℕ => C/(k:ℝ)^(power r-power s)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop g
  apply squeeze_zero' _ _ t
  · exact Eventually.of_forall fun k => by positivity
  filter_upwards [eventually_ge_atTop (entry r^(2*r+1)),eventually_ge_atTop 1] with k big hk
  have a := lowerThreshold hr hm hi big
  have b := upperThreshold (show 2 ≤ s by omega) ll hk
  have := entryPos r
  have pos : 0 < (threshold m k:ℝ) := lt_trans (by positivity) a
  rw [div_le_div_iff₀ pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [mul_assoc,← Real.rpow_add (by positivity : 0 < (k:ℝ)),add_sub_cancel]
  have lo := (div_lt_iff₀ (by positivity : (0:ℝ)<2*entry r)).mp a
  unfold C
  rw [mul_assoc,mul_comm (2*(entry r:ℝ))]
  exact mul_le_mul_of_nonneg_left lo.le (by positivity)

end Rainbow

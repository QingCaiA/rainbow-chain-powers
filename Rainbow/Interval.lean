import Rainbow.WindowLaw

namespace Rainbow
variable {r k n x j : ℕ}

lemma spanPos (r : ℕ) : 1 ≤ span r := by unfold span;omega

/-- Integer comparison without divisions or rounding in the statement. -/
theorem intervalLaw (hr : 2 ≤ r) (hk : 1 ≤ k)
    (lo : span r*k ≤ n) (hi : entry r*n^(2*r+1) ≤ k*(span r*k)^(2*r+1))
    (hj : j ≤ 1) :
    k^(r+1-j+1) < loss r * (deletion (2*r+1-j) k n * n^(r+1-j)) ∧
    deletion (2*r+1-j) k n * n^(r+1-j) ≤ 2*(2*span r)^(r+1-j)*k^(r+1-j+1) := by
  let x := n/(span r*k)
  have sp := spanPos r
  have p := Nat.mul_pos sp hk
  have xp : 1 ≤ x := (Nat.le_div_iff_mul_le p).mpr (by simpa)
  have l : span r*k*x ≤ n := Nat.mul_div_le _ _
  have u : n ≤ 2*span r*k*x := by
    have a := Nat.mod_add_div n (span r*k)
    have b := Nat.mod_lt n p
    change n%(span r*k)+span r*k*x=n at a
    linarith only [a,b,Nat.le_mul_of_pos_right (span r*k) xp]
  have large : entry r*x^(2*r+1) ≤ k := by
    apply le_of_mul_le_mul_right _ (pow_pos p (2*r+1))
    rw [mul_assoc,← mul_pow,mul_comm x]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)).trans hi
  obtain ⟨a,b⟩ := windowLaw hr xp large l u hj
  let t := r+1-j
  let d := deletion (2*r+1-j) k n
  change k^(t+1) < loss r * (d*n^t) ∧ d*n^t ≤ 2*(2*span r)^t*k^(t+1)
  change k < loss r*(d*x^t) at a
  change d*x^t ≤ 2*k at b
  constructor
  · have w : x*k ≤ n := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right x (Nat.le_mul_of_pos_left k sp)).trans l
    have z := Nat.mul_le_mul_left (loss r*d) (Nat.pow_le_pow_left w t)
    rw [mul_pow] at z
    rw [pow_succ]
    linarith only [z,Nat.mul_lt_mul_of_pos_right a (pow_pos hk t)]
  have z := Nat.mul_le_mul_left d (Nat.pow_le_pow_left u t)
  rw [mul_pow,mul_pow (2*span r)] at z
  rw [pow_succ k]
  linarith only [z,Nat.mul_le_mul_right ((2*span r)^t*k^t) b]

end Rainbow

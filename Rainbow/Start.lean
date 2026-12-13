import Rainbow.Reserves
import Rainbow.Targets

open Finset
namespace Rainbow.Cuts
lemma auxiliary {k r : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hl : k ≤ edges r)
    (m p : ℕ) (hmp : m+p=k) :
    ready (add ((7*k+m)*r) (many p r (emptyPool (k := k))))
      (edges ((7*k+m)*r) + p*edges r) := by
  have hkr : 1 ≤ k*r := Nat.mul_pos hk hr
  induction m generalizing p with
  | zero =>
    have : p=k := by omega
    subst p
    exact stars (clusters k r) (.inl (Nat.mul_le_mul_left k hl))
  | succ m ih =>
    intro e he
    rw [← add_assoc,Nat.succ_mul] at he ⊢
    let y := (7*k+m)*r
    have hy : 7*(k*r) ≤ y := by unfold y; nlinarith
    have hy' : 0 < y := by omega
    have hpay : k*(y*r) < ∑ i, e i := by
      change (∑ i, e i) = edges (y+r) + p*edges r at he
      nlinarith only [twice (y+r),he,Nat.zero_le (p*edges r),
        Nat.mul_le_mul_left y hy, Nat.mul_le_mul_left y (show 1 ≤ r by omega),
        Nat.mul_le_mul_left r (show 1 ≤ r by omega),hy',Nat.zero_le (k*r*y)]
    obtain ⟨i, hi⟩ := afford hpay
    apply splitCut (Nat.le_of_succ_le hi)
    apply ih (p+1) (by omega)
    have := spent (Nat.le_of_succ_le hi)
    rw [cross] at he
    rw [Nat.succ_mul p (edges r)]
    unfold y at this ⊢
    omega

lemma fullPlan {k : ℕ} (hk : 1 ≤ k) :
    ready (Plan (k:=k) (8*k*(2*k))) (edges (8*k*(2*k))) := by
  intro e he
  have cap : k ≤ edges (2*k) := by nlinarith [twice (2*k)]
  have h := auxiliary (by omega : 1 ≤ 2*k) hk cap k 0 (by omega)
  rw [show 7*k+k = 8*k by omega,zero_mul,add_zero] at h
  obtain ⟨f,g,hf,hg,hh⟩ := h e he
  change g = 0 at hg
  have : e = f := by funext j; simpa [hg] using hh j
  rwa [this]

lemma extendPlan {k m n : ℕ} (hm : 2*k < m) (hn : m ≤ n)
    (hp : ready (Plan (k := k) m) (edges m)) :
    ready (Plan (k := k) n) (edges n) := by
  induction n, hn using Nat.le_induction with
  | base => exact hp
  | succ x hmx ih =>
    intro e he
    rw [stepEdges] at he
    have hpay : k*x < ∑ i, e i := by
      nlinarith [twice x]
    obtain ⟨i,hi⟩ := afford hpay
    have h : x ≤ e i := by omega
    have p := ih (spend e i x) (by have := spent h; omega)
    have h' := Plan.join i p (Plan.single (k := k) (show 1 ≤ 1 by decide))
    simpa only [Pi.zero_apply,add_zero,mul_one,refund h] using h'

end Rainbow.Cuts

namespace Rainbow
open ChainRate
variable {m k n : ℕ}

noncomputable def threshold (m k : ℕ) : ℕ :=
  sInf {a | Graph.Universal (range (2*m+1)) (loose m) k a}

lemma triangleOfCopy {c : Fin n → Fin n → Fin k}
    (hm : 1 ≤ m) (p : Graph.Copy c (range (2*m+1)) (loose m)) :
    RingIn c univ ∅ 3 := by
  obtain ⟨f,sub,rain⟩ := p
  let g := fun i : ℕ => if i < 3 then i else 0
  have idg (i) (hi : i < 3) : g i = i := if_pos hi
  have step (i) : g (i+1) < 3 := by unfold g;split <;> omega
  have edge (i) (hi : i < 3) : loose m i (g (i+1)) := by
    have := step i
    exact ⟨by unfold g;split <;> omega,0,hm,by omega,by omega,by omega,by omega⟩
  refine ⟨fun i => f (g i),rfl,?_,?_,fun i _ => by simp⟩
  · intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    simp only [idg _ a,idg _ b] at eq
    exact sub (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
  intro i hi j hj eq
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  simp only [idg _ a,idg _ b] at eq
  have := step i
  have := step j
  rcases rain _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) (edge i a)
    _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) (edge j b) eq with h|h
  · exact h.1
  unfold g at h;split_ifs at h <;> omega

theorem leastThreshold (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLeast {a | Graph.Universal (range (2*m+1)) (loose m) k a} (threshold m k) := by
  refine ⟨Nat.sInf_mem ?_,fun _ a => Nat.sInf_le a⟩
  refine ⟨8*k*(2*k),?_⟩
  intro n hn e he
  have h := Cuts.extendPlan (by nlinarith : 2*k < 8*k*(2*k)) hn (Cuts.fullPlan hk)
  obtain ⟨c,s,mass,free⟩ := realize hk (h e he)
  exact ⟨c,s,mass,fun p => free 3 le_rfl (triangleOfCopy hm p)⟩

end Rainbow

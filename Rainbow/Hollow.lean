import Rainbow.Ledger
import Rainbow.Avoid

open Finset
namespace Rainbow.Cascade
open Cuts Nested Long
variable {k x u v s N r h : ℕ} {w : ℕ → ℕ}

/-- The same induction builds the account from the narrow end and consumes it
    from the wide end. No recursion is needed on the colour distribution. -/
lemma stock {D : ℕ} (hk : 1 ≤ k) (bn : 4*k ≤ N) (start : k*w 0 ≤ D) (pos : ∀ i, 0 < w i) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (h : ℕ) :
    ∃ (P : Pool k) (C : ℕ), ready P C ∧ k*w h ≤ C ∧
      ∀ x ≥ N, w h ≤ u → Serve w u v s (w h) x P C →
        Serve (k:=k) w u v s (w 0) (x+h*N) (fun e => (∑ i, e i) = D) D := by
  have pn : 0 < N := by omega
  induction h with
  | zero =>
    exact ⟨_,D,fun _ he => he,start,fun x _ _ p => by simpa using p⟩
  | succ h ih =>
    obtain ⟨P,C,ok,big,consume⟩ := ih
    have good : ready (withPackets P N (w h)) (C+N*w h) := with_ready ok (pos _) big
    refine ⟨_,_,good,(ratio h).trans (Nat.le_add_left ..),?_⟩
    intro x nx le p
    have l := mono (Nat.le_succ h)
    have sm := l.trans le
    have a := batch pn p l ⟨h,rfl⟩ sm (fun y hy => outside6 sm (by omega) (by omega))
    rw [Nat.succ_mul,add_comm (h*N),← add_assoc]
    exact consume _ (by omega) sm a

theorem payCore {D : ℕ} (hk : 1 ≤ k) (bn : 4*k ≤ N) (nx : N ≤ x)
    (start : k*w 0 ≤ D) (pos : ∀ i, 0 < w i) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (big : k*k ≤ x*w h)
    (e : Money k) (sum : (∑ i, e i) = edges (w h+(x+h*N)) + D) :
    ∃ (f g : Money k), Ledger w (w h) 0 0 (w 0) (x+h*N) f ∧ (∑ i, g i) = D ∧ ∀ i, e i = f i + g i := by
  obtain ⟨P,C,ok,pay,consume⟩ := stock (u:=w h) (v:=0) (s:=0) hk bn start pos mono ratio h
  have readyAll := with_ready (N:=x) ok (pos h) pay
  have p := openBank (w:=w) (s:=0) hk (Nat.zero_le _) (big.trans (Nat.le_add_left ..))
    (pay.trans (Nat.le_add_right ..)) readyAll
  have q := batch (show 0 < x by omega) p le_rfl ⟨h,rfl⟩ le_rfl (fun _ _ => safe6 hk big)
  rw [zero_add] at q
  apply consume x nx le_rfl q e
  rw [sum,cross]
  simp [seed,bill,show edges 0 = 0 by rfl,mul_comm,add_assoc]

end Rainbow.Cascade

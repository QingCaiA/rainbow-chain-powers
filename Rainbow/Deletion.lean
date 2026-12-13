import Rainbow.Filling
import Rainbow.Hollow

open Finset
namespace Rainbow
open Long Cascade Nested Cuts
variable {m n k r h t x : ℕ}

/-- Every ordered quota has a realization admitting deletion of at most t vertices. -/
def Possible (m k n t : ℕ) :=
  ∀ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ S : Finset (Fin n), n-S.card ≤ t ∧ ¬ Inside c S m

noncomputable def deletion (m k n : ℕ) : ℕ := sInf {t | Possible m k n t}

theorem deletionLeast (m n : ℕ) (hk : 1 ≤ k) :
    IsLeast {t | Possible m k n t} (deletion m k n) := by
  refine ⟨Nat.sInf_mem ?_,fun _ a => Nat.sInf_le a⟩
  refine ⟨n,?_⟩
  intro e he
  obtain ⟨c,h⟩ := any_budget hk e he
  refine ⟨c,h,∅,by simp,?_⟩
  rintro ⟨f,u,_⟩
  have := u 0 (mem_range.mpr (by omega))
  simp at this

lemma clearing {e : Fin k → ℕ} (hk : 1 ≤ k) (he : (∑ i, e i) = n.choose 2)
    {w : ℕ → ℕ} {X N D : ℕ}
    (bn : 4*k ≤ N) (nx : N ≤ X) (start : k*w 0 ≤ D) (pos : ∀ i, 0 < w i)
    (mono : Monotone w) (ratio : ∀ i, k*w (i+1) ≤ N*w i) (big : k*k ≤ X*w h)
    (len : w h + (X+h*N) + t = n) (area : edges (w h + (X+h*N)) + D = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ∃ S : Finset (Fin n),
      n-S.card = t ∧ ∀ m ≥ 2*h+3, ¬ Inside c S m := by
  obtain ⟨f,g,l,sum,paid⟩ := payCore hk bn nx start pos mono ratio big e (he.trans area.symm)
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=w h+(X+h*N))
    (by simp;omega)
  obtain ⟨_,c,Y,a,p,q,sc,cnt,b,all,_⟩ := build (⟨0,hk⟩ : Fin k) le_rfl
    (fun _ => .inr (Nat.zero_le _)) l S sz
  have cm (i) : mass c S {i} = 2*f i := by
    simpa [toll,show edges 0 = 0 by rfl] using cnt i
  obtain ⟨d,mt,fix⟩ := fillOutside hk S c sc f g e cm (by rw [sz,sum];exact area) paid
  refine ⟨d,mt,S,by omega,?_⟩
  rintro m hm ⟨u,su,inj,rain⟩
  apply avoid b mono all hm
  refine ⟨u,su,inj,?_⟩
  intro a ha b hb l v hv z hz t eq
  apply rain _ ha _ hb l _ hv _ hz t
  rwa [fix _ (su a ha) _ (su b hb),fix _ (su v hv) _ (su z hz)]

noncomputable def span (r : ℕ) := 4*r+10

set_option maxHeartbeats 1000000 in
theorem clearUpper (hk : 1 ≤ k) (xp : 1 ≤ x) (hr : h ≤ r)
    (small : x^(h+2) ≤ k) (fit : span r*k*x ≤ n) (hm : 2*h+3 ≤ m) :
    deletion m k n * x^(h+2) ≤ 2*k := by
  let t := k / x^(h+2) + 1
  have tx : k ≤ t*x^(h+2) := by
    unfold t
    rw [Nat.succ_mul]
    have := Nat.mod_add_div k (x^(h+2))
    have := Nat.mod_lt k (by positivity : 0 < x^(h+2))
    rw [mul_comm (k / _)]
    omega
  have tx' : t*x^(h+2) ≤ 2*k := by
    unfold t
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self k (x^(h+2))
    omega
  apply le_trans _ tx'
  apply Nat.mul_le_mul_right
  apply (deletionLeast m n hk).2
  let w := fun i => t*x^(i+1)
  let N := 4*k*x
  have bn : 4*k ≤ N := Nat.le_mul_of_pos_right _ xp
  have wt : w h ≤ 2*k :=
    (Nat.mul_le_mul_left t (Nat.pow_le_pow_right xp (by omega))).trans tx'
  have tp : t ≤ 2*k := (Nat.le_mul_of_pos_right t (by positivity : 0 < x^(h+2))).trans tx'
  have np : w h + h*N + N + t ≤ n := by
    unfold span at fit
    have := Nat.le_mul_of_pos_right k xp
    unfold N
    linarith only [fit,wt,tp,this,hk,Nat.mul_le_mul_right (k*x) hr]
  let X := n-(w h+h*N+t)
  have nx : N ≤ X := by unfold X;omega
  have len : w h+(X+h*N)+t=n := by unfold X;omega
  have ratio (i) : k*w (i+1) ≤ N*w i := by
    have e : w (i+1) = x*w i := by unfold w;rw [pow_succ];ring
    rw [e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right x (by omega))
  have big : k*k ≤ X*w h := by
    have e : t*x^(h+2) = x*w h := by unfold w;rw [pow_succ];ring
    rw [e] at tx
    apply (Nat.mul_le_mul_left k tx).trans
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right x (by omega : k ≤ 4*k)).trans nx
  let u := w h+(X+h*N)
  have start : k*w 0 ≤ edges t + u*t := by
    have a : k*x ≤ N := Nat.mul_le_mul_right x (by omega)
    have b : k*x ≤ u := by unfold u;omega
    have e : k*w 0 = k*x*t := by simp [w];ring
    rw [e]
    exact (Nat.mul_le_mul_right t b).trans (Nat.le_add_left ..)
  have area : edges u + (edges t + u*t) = n.choose 2 := by
    rw [← add_assoc,← cross,show u+t=n from len]
  intro e he
  obtain ⟨c,mt,S,del,free⟩ := clearing hk he bn nx start (fun i => by unfold w t;positivity)
    (fun i j ij => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega))) ratio big len area
  exact ⟨c,mt,S,del.le,free _ hm⟩

end Rainbow

import Rainbow.Dense

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {f : V → Finset C} {ρ : V → ℕ}

noncomputable def cost (q L : ℕ) := 2*(q*q)*(10000000000*((q+1)*L))

noncomputable def high (c : V → V → C) (S : Finset V) (B : Finset C) (l : ℕ) :=
  S.filter fun u => l < (nbr c S B u).card

theorem rowBound (H : Caps c S B b A) (h : Gate c S ρ f)
    (rk : ∀ v ∈ S, ρ v < q) (size : ∀ v, (f v).card ≤ q)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (cp : 1 ≤ L) :
    mass c S B ≤ cost q L*(d*b) +
      2 * ∑ x ∈ high c S B (L*d), (nbr c S B x).card := by
  let U := high c S B (L*d)
  let Z := S \ U
  have sub : Z ⊆ S := sdiff_subset
  have rest (v) (hv : v ∈ Z) : (nbr c Z B v).card ≤ L*d := by
    have a := mem_sdiff.mp hv
    apply (card_le_card (filter_subset_filter _ sub)).trans
    exact le_of_not_gt (fun t => a.2 (mem_filter.mpr ⟨a.1,t⟩))
  obtain ⟨e,be,ec,l⟩ := sq
  have dd := Nat.le_mul_of_pos_left d cp
  have zz := card_le_card sub
  have sm := bounded (H.sub sub Subset.rfl) (h.cut sub) (fun v hv => rk v (sub hv)) size rest
    (bd.trans dd) tp (le_trans (by gcongr) (lim.trans (by gcongr)))
    (by linarith only [Nat.mul_le_mul_left L bal])
    ⟨e,be,ec.trans (by gcongr),le_trans (by gcongr) l⟩
  have e' : S \ Z = U := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have z := mass_drop H.sym B sub
  rw [e'] at z
  change _ ≤ _ + 2 * ∑ x ∈ U, _
  unfold cost
  linarith only [z,sm]

lemma crowd (H : Caps c S B b A) (h : Gate c S ρ f)
    (rk : ∀ v ∈ S, ρ v < q) (size : ∀ v, (f v).card ≤ q)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (cp : 1 ≤ L) (big : cost q L*(d*b)+2*(m*S.card) < mass c S B) :
    m ≤ (high c S B (L*d)).card := by
  have z := rowBound H h rk size bd tp lim bal sq cp
  by_contra! small
  have l := sum_le_sum (s:=high c S B (L*d)) (fun x _ =>
    show (nbr c S B x).card ≤ S.card from card_filter_le ..)
  rw [sum_const,smul_eq_mul] at l
  have := l.trans (Nat.mul_le_mul_right _ small.le)
  omega

lemma tallCost (c : V → V → C) (S : Finset V) (B : Finset C) (l : ℕ) :
    (high c S B l).card*l ≤ mass c S B := by
  let T := high c S B l
  rw [mass_rows,← smul_eq_mul,← sum_const]
  exact (sum_le_sum (s:=T) (fun _ e => (mem_filter.mp e).2.le)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

end Rainbow.Long

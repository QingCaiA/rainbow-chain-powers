import Rainbow.Run
import Rainbow.Dense

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {n m h : ℕ} {P Q : Finset C} {i j : C}
lemma push (p : Run c S n v w T P) (g : Supply c S w m h)
    (tn : T.card + X.card ≤ h) (pn : P.card + F.card ≤ h)
    (tx : Disjoint T X) (pf : Disjoint P F) :
    ∃ z, Clear c S (n+m) v z X F := by
  obtain ⟨z,q⟩ := g (T.erase w ∪ X) (P ∪ F)
    ((card_union_le ..).trans ((Nat.add_le_add_right (card_erase_le ..) _).trans tn))
    ((card_union_le ..).trans pn) (by simp [disjoint_left.mp tx p.ends.2])
  exact ⟨z,Clear.join p q tx pf⟩

end Rainbow.Long

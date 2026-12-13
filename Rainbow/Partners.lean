import Rainbow.Relay
import Rainbow.Protection

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {U : V → Finset V} {f : V → Finset C} {i : C}

noncomputable def demand (q : ℕ) := 1000*(q+1)

omit [DecidableEq C] in
lemma singletonMap (s : X ⊆ S) : MapCap X id S 1 :=
  ⟨fun _ e => s e,fun _ => card_le_one.mpr fun _ m _ n =>
    (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm⟩

set_option maxHeartbeats 900000 in
theorem matched (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 0 < a) (tp : 0 < t)
    (ar : A ≤ t*a) (budget : A ≤ a*b)
    (xs : X ⊆ S) (ys : Y ⊆ S)
    (us : ∀ v, (U v).card ≤ q) (size : ∀ v, (f v).card ≤ q)
    (hold : ∀ v ∈ X, ∀ w ∈ Y, v ∉ U w → w ∉ U v →
      ∀ i, Port q c S v w i → i ∈ f v ∩ f w)
    (wide : ∀ w ∈ Y, width q*b < (nbr c S B w).card)
    (large : ∀ v ∈ X, 4*block q*b < (nbr c S D v).card)
    (nx : demand q*t ≤ X.card) (ny : demand q*a ≤ Y.card) : False := by
  classical
  have ex {L R : Finset V} : Few (L ×ˢ R) (fun e => e.2 ∈ U e.1) (L.card*q) :=
    rows fun i _ => ⟨_,us i,fun _ _ e => e⟩
  have cost := mutualCost H (singletonMap xs) (singletonMap ys) f size tp (r:=2*a) (by linarith)
  obtain ⟨P,p,hit⟩ := (cost.add (ex (L:=X) (R:=Y))).add (ex (L:=Y) (R:=X)).swap
  have l (v) (hv : v ∈ X) : (Y.filter fun w => (v,w) ∉ P).card ≤ 3*a := by
    obtain ⟨T,_,g⟩ := fan (q:=q) K (xs hv) Subset.rfl (large _ hv)
    apply limited H K g tiny budget ((filter_subset _ _).trans ys)
      (fun w hw => wide _ (mem_filter.mp hw).1) (fun _ _ => .inl le_rfl) le_rfl (size v)
    intro w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    have out := fun q => e (hit (v,w) (mem_product.mpr ⟨hv,m⟩) q)
    refine ⟨fun eq => out (.inl (.inl (.inl eq))),f v ∩ f w,inter_subset_left,
      fun q => out (.inl (.inl (.inr (mem_inter.mp q)))),?_⟩
    exact hold v hv w m (fun a => out (.inr a)) (fun a => out (.inl (.inr a)))
  have e : ((X ×ˢ Y).filter fun e => e ∉ P).card ≤ X.card*(3*a) := by
    simpa only [card_filter,sum_product,sum_const,smul_eq_mul] using sum_le_sum l
  have s : X ×ˢ Y ⊆ P ∪ ((X ×ˢ Y).filter fun e => e ∉ P) := by
    intro i hi
    by_cases a : i ∈ P
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  have bnd := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add p e))
  rw [card_product] at bnd
  unfold demand at nx ny
  have xp : 0 < X.card := lt_of_lt_of_le (by positivity) nx
  have yp : 0 < Y.card := lt_of_lt_of_le (by positivity) ny
  linarith only [bnd,Nat.mul_le_mul_left X.card ny,Nat.mul_le_mul_right Y.card nx,
    Nat.le_mul_of_pos_right X.card ap,Nat.le_mul_of_pos_right Y.card tp,
    Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right X.card ap),
    Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right Y.card tp),
    Nat.zero_le (q*X.card),Nat.zero_le (q*Y.card),Nat.mul_pos xp yp]

lemma surround {r : ℕ} (p : Profile r c S) (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans (allowance r) c S D z Y d)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, width (allowance r)*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    :
    ∃ X ⊆ T, T.card ≤ X.card + (3*a+allowance r+1) ∧ ∀ w ∈ X, Near p z w := by
  classical
  let X := T.filter (Near p z)
  let E := insert z (p.U z)
  let L := (T \ X) \ E
  have ls : L ⊆ T := sdiff_subset.trans sdiff_subset
  have bound : L.card ≤ 3*a := by
    apply limited H K g tiny budget (ls.trans sub) (fun w hw => wide w (ls hw))
      (fun w hw => side w (ls hw)) db (F:=∅) (by simp)
    intro w hw
    obtain ⟨a,e⟩ := mem_sdiff.mp hw
    simp only [E,mem_insert,not_or] at e
    refine ⟨Ne.symm e.1,∅,Subset.rfl,by simp,fun i pnew => ?_⟩
    have l := wide w (ls hw)
    have pos := p.positive (firm (q:=allowance r) H (sub (ls hw)) (by
      unfold width at l
      linarith only [l,Nat.zero_le ((allowance r+1)*b)]))
    exact ((mem_sdiff.mp a).2 (mem_filter.mpr ⟨ls hw,sub (ls hw),pos,e.2,i,pnew⟩)).elim
  have s : T ⊆ X ∪ E ∪ L := by
    intro v h
    simp only [L,mem_union,mem_sdiff,h]
    tauto
  have ep : E.card ≤ allowance r+1 := (card_insert_le ..).trans (by have := (p.price z).1;unfold Rainbow.Long.budget at this;unfold allowance;omega)
  refine ⟨X,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have := card_le_card s
  have := card_union_le (X ∪ E) L
  have := card_union_le X E
  omega

end Rainbow.Long

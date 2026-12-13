import Rainbow.Partners
import Rainbow.Anchor

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

noncomputable def cutoff (q : ℕ) := 100*block q
noncomputable def need (r : ℕ) := r*demand (allowance r) + allowance r + 5

lemma strongWidth (q : ℕ) : width q ≤ 4*block q := by
  unfold width block
  linarith only [Nat.zero_le q,Nat.zero_le (q^2)]

lemma margin (q : ℕ) : 4*block q ≤ 4*cutoff q := by
  unfold cutoff
  omega

lemma selectIndex (ι : V → ℕ) (good : ∀ v ∈ X, 0 < ι v ∧ ι v < r)
    (lt : r*m < X.card) :
    ∃ j, 0 < j ∧ j < r ∧ ∃ Y ⊆ X, m < Y.card ∧ ∀ v ∈ Y, ι v = j := by
  let L := fun j => X.filter fun v => ι v = j
  have sub : X ⊆ (range r).biUnion L := fun v hv =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (good v hv).2,mem_filter.mpr ⟨hv,rfl⟩⟩
  by_contra no
  apply not_le_of_gt lt
  apply (card_le_card sub).trans
  apply le_trans _ (by rw [card_range] : (range r).card*m ≤ r*m)
  apply card_biUnion_le_card_mul
  intro j hj
  by_contra! big
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨vx,e⟩ := mem_filter.mp hv
  have j0 := (good v vx).1
  rw [e] at j0
  exact no ⟨j,j0,mem_range.mp hj,L j,filter_subset _ _,big,fun _ h => (mem_filter.mp h).2⟩

noncomputable def teams (c : V → V → C) (S : Finset V) (r b : ℕ)
    (B : ℕ → Finset C) (j : ℕ) := high c S (B j) (4*cutoff (allowance r)*b)

set_option maxHeartbeats 1100000 in
theorem conflict (hr : 2 ≤ r) (ap : 0 < a) (ad : A ≤ a*d) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (P : V → Prop) (ι : V → ℕ) (U : V → Finset V) (F : V → Finset C)
    (us : ∀ v, (U v).card ≤ allowance r) (fs : ∀ v, (F v).card ≤ allowance r)
    (hold : ∀ v w, P v → P w → ι v = ι w →
        v ∉ U w → w ∉ U v → ∀ l, Port (allowance r) c S v w l → l ∈ F v ∩ F w)
    (each : ∀ j < r, ∃ h, 0 < h ∧ h < r ∧ ∃ X ⊆ teams c S r b B j,
      demand (allowance r)*t j ≤ X.card ∧ ∀ v ∈ X, P v ∧ ι v = h) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance r)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance r)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  choose h Xprop using each
  have diff (i j) (ij : i < j) (hj : j < r) :
      h i (ij.trans hj) ≠ h j hj := by
    intro eq
    have hi := ij.trans hj
    obtain ⟨_,_,X,sx,cx,ix⟩ := Xprop i hi
    obtain ⟨_,_,Z,sz,cz,iz⟩ := Xprop j hj
    exact matched (cap j hj) (cap i hi) (small i hi) (ap.trans_le (up i hi)) (ap.trans_le (at' i hi))
      (product i hi) (ad.trans (Nat.mul_le_mul (up i hi) db)) (sx.trans (sub i)) (sz.trans (sub j))
      us fs (fun v hv w hw => hold v w (ix _ hv).1 (iz _ hw).1
        ((ix _ hv).2.trans (eq.trans (iz _ hw).2.symm))) (fun w hw => wide j w (sz hw))
      (fun v hv => (Nat.mul_le_mul_right b (margin _)).trans_lt (mem_filter.mp (sx hv)).2)
      cx ((Nat.mul_le_mul_left _ (spacing _ _ ij hj)).trans cz)
  let H := fun j => if hj : j < r then h j hj else 0
  have inj : Set.InjOn H ↑(range r) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    simp only [H,dif_pos a,dif_pos b] at e
    exact le_antisymm (le_of_not_gt (fun l => diff j i l a e.symm))
      (le_of_not_gt (fun l => diff i j l b e))
  have subH (j) (hj : j ∈ range r) : H j ∈ (range r).erase 0 := by
    have l := mem_range.mp hj
    simp only [H,dif_pos l]
    exact mem_erase.mpr ⟨(Xprop j l).1.ne',mem_range.mpr (Xprop j l).2.1⟩
  have sz := card_le_card_of_injOn H subH inj
  rw [card_erase_of_mem (mem_range.mpr (by omega : 0 < r)),card_range] at sz
  omega

/- A single fan reaches r populations across separated scales. -/
set_option maxHeartbeats 1100000 in
theorem populations (hr : 2 ≤ r) (p : Profile r c S) (bad : Short r c S)
    (K : Caps c S D d A) (g : Fans (allowance r) c S D z Y d)
    (tiny : ∀ l ∈ D, mass c S {l} ≤ 2*a) (ad : A ≤ a*d) (ap : 0 < a) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (outside : ∀ y ∈ Y, ∀ j < r, (nbr c S (B j) y).card ≤ cutoff (allowance r)*b)
    (many : ∀ j < r, need r*t j ≤ (high c S (B j) (4*cutoff (allowance r)*b)).card) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance r)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance r)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  have zh : 0 < p.ht z := by
    have l := g.2.2.2.trans_le (card_le_card g.2.1)
    apply p.positive
    apply firm K g.1
    apply lt_of_le_of_lt _ l
    apply Nat.mul_le_mul_right
    unfold block
    linarith only [Nat.zero_le (allowance r),Nat.zero_le ((allowance r)^2)]
  obtain ⟨_,U,F,us,fs,hold⟩ := protectedIndices p K.sym bad g.1 zh
  have each (j) (hj : j < r) : ∃ h, 0 < h ∧ h < r ∧ ∃ X ⊆ W j,
      demand (allowance r)*t j ≤ X.card ∧ ∀ v ∈ X, Near p z v ∧ index p z v = h := by
    have side (w) (hw : w ∈ W j) : SparseSide c S Y (B j) w b d := by
      right
      intro y hy
      have h := (mem_filter.mp hw).2
      rw [mul_assoc] at h
      exact (Nat.mul_le_mul_left 4 (outside y hy j hj)).trans h.le
    obtain ⟨X,sx,loss,near⟩ := surround p (cap j hj) K g tiny ad (sub j) (wide j) side db
    have big := many j hj
    change need r*t j ≤ (W j).card at big
    have e := at' j hj
    have tp := ap.trans_le e
    have lt : r*(demand (allowance r)*t j) < X.card := by
      unfold need at big
      linarith only [big,loss,e,tp,Nat.le_mul_of_pos_right (allowance r) tp]
    obtain ⟨i,h,l,Z,tz,card,s⟩ := selectIndex (index p z) (fun _ h => rangeIndex K.sym bad g.1 zh (near _ h)) lt
    exact ⟨i,h,l,Z,tz.trans sx,card.le,fun v hv => ⟨near _ (tz hv),s v hv⟩⟩
  exact conflict hr ap ad db B u t cap small at' up product spacing (Near p z) (index p z) U F us fs hold each

lemma twoArms (sc : ∀ u v, c u v = c v u)
    (bad : ∀ n v w T P, Run c S n v w T P → n < 2*r)
    (g : FreeAt r c S v r) : False := by
  obtain ⟨n,w,a,T,P,t,_,_⟩ := g ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
  have := bad _ _ _ _ _ t
  have := t.count
  obtain ⟨m,z,b,Y,Q,u,dy,dq⟩ := g (T.erase v) P
    ((card_erase_le ..).trans (by unfold budget;omega)) (by unfold budget;omega)
    (by simp) (by simp) (by simp)
  have h := (t.reverse sc).join u (fun x hx hy => by
    by_contra ne
    exact disjoint_left.mp dy hy (mem_erase.mpr ⟨ne,hx⟩)) dq.symm
  have := bad _ _ _ _ _ h
  omega

set_option maxHeartbeats 1000000 in
theorem evenPop (hr : 2 ≤ r) (p : Profile r c S)
    (sc : ∀ u v, c u v = c v u) (bad : ∀ n v w T P, Run c S n v w T P → n < 2*r)
    (ad : A ≤ a*d) (ap : 0 < a) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (many : ∀ j < r, need r*t j ≤ (high c S (B j) (4*cutoff (allowance r)*b)).card) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance r)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance r)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  have us (v) : (p.U v).card ≤ allowance r :=
    (p.price v).1.trans (by unfold budget allowance;omega)
  have fs (v) : (p.F v).card ≤ allowance r :=
    (p.price v).2.1.trans (by unfold budget allowance;omega)
  refine conflict hr ap ad db B u t cap small at' up product spacing (· ∈ S) p.ht p.U p.F us fs ?_ ?_
  · intro v w a b eq vw wv l k
    exact mem_inter.mpr ⟨p.hit b eq.le wv k,p.hit a eq.ge vw (k.reverse sc)⟩
  intro j hj
  have good (v) (hv : v ∈ W j) : 0 < p.ht v ∧ p.ht v < r := by
    refine ⟨p.positive (firm (cap j hj) (sub _ hv) ?_),?_⟩
    · have h := wide j v hv
      unfold width at h
      linarith only [h,Nat.zero_le ((allowance r+1)*b)]
    by_contra! l
    exact twoArms sc bad (p.offer _ (sub j hv) _ l)
  have tp := ap.trans_le (at' j hj)
  have big : r*(demand (allowance r)*t j) < (W j).card := by
    apply lt_of_lt_of_le _ (many j hj)
    unfold need
    linarith only [tp,Nat.zero_le (allowance r*t j)]
  obtain ⟨i,h,l,Z,tz,card,s⟩ := selectIndex p.ht good big
  exact ⟨i,h,l,Z,tz,card.le,fun v hv => ⟨sub j (tz hv),s v hv⟩⟩

end Rainbow.Long

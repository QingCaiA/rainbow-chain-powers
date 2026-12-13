import Rainbow.Depth

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {i : C}

lemma shade (H : Caps c S B b A) (hv : v ∈ S) (sub : Y ⊆ nbr c S B v)
    (F : Finset C) : Few Y (fun y => c v y ∈ F) (F.card*b) := by
  refine ⟨(F ∩ B).biUnion fun i => nbr c S {i} v,
    (card_biUnion_le_card_mul _ _ b fun j hj =>
      degree_bound H.sym hv (H.small _ (mem_inter.mp hj).2)).trans
       (Nat.mul_le_mul_right _ (card_le_card inter_subset_left)),?_⟩
  intro y hy p
  obtain ⟨ys,ne,e⟩ := mem_nbr.mp (sub hy)
  exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨p,e⟩,mem_nbr.mpr ⟨ys,ne,mem_singleton_self _⟩⟩

lemma leaf (hv : v ∈ S) (sub : y ∈ nbr c S D v)
    (fin : FinishAt c (nbr c S D v) v (q+10) y)
    (u : X.card ≤ q+9) (f : F.card ≤ q+9)
    (v0 : v ∉ X) (y0 : y ∉ X) (out : c v y ∉ F) : Clear c S 1 v y X F := by
  obtain ⟨z,hz,ne,l,r,p⟩ := fin (insert y X) (insert (c v y) F)
    ((card_insert_le ..).trans (by omega)) ((card_insert_le ..).trans (by omega))
  obtain ⟨zs,vz,_⟩ := mem_nbr.mp hz
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp sub
  simp only [mem_insert,not_or] at ne l r
  exact clearOne hv ⟨ys,zs,vy,vz,Ne.symm ne.1,Ne.symm r.1,Ne.symm l.1,p.symm⟩ v0 y0 ne.2 ⟨out,r.2,l.2⟩

lemma firm (H : Caps c S B b A) (hv : v ∈ S) (wide : 1000*(q+1)*b < (nbr c S B v).card) :
    Supply c S v 1 q := by
  classical
  intro U F u f v0
  let N := nbr c S B v
  let P := N.filter fun y => ¬ FinishAt c N v (q+10) y
  have price : P.card ≤ 1+2*((q+10)+(q+10)*b+b)+2*(q+10)*b :=
    bridge_bad H hv (filter_subset _ _) (fun _ p => (mem_filter.mp p).2)
  obtain ⟨Q,cost,e⟩ := shade H hv (Subset.refl N) F
  obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ N ⊆ P ∪ Q ∪ U from by
    intro l
    have := card_le_card l
    have := card_union_le (P ∪ Q) U
    have := card_union_le P Q
    have := Nat.mul_le_mul_right b f
    have := H.pos
    change 1000*(q+1)*b < N.card at wide
    linarith only [wide,this,card_le_card l,card_union_le (P ∪ Q) U,card_union_le P Q,price,cost,Nat.mul_le_mul_right b f,u,Nat.mul_le_mul_left q H.pos,Nat.zero_le (q*b)])
  simp only [mem_union,not_or] at out
  exact ⟨y,leaf (q:=q) hv hy (of_not_not (fun j => out.1.1 (mem_filter.mpr ⟨hy,j⟩)))
    (by omega) (by omega) v0 out.2 (fun j => out.1.2 (e y hy j))⟩

lemma twoSteps (sc : ∀ u v, c u v = c v u)
    (hv : v ∈ S) (hw : w ∈ S) (sub : y ∈ nbr c S D v)
    (fin : FinishAt c (nbr c S D v) v (q+10) y) (vw : v ≠ w)
    (u : X.card ≤ q) (f : F.card ≤ q)
    (v0 : v ∉ X) (w0 : w ∉ X) (y0 : y ∉ X) (z0 : z ∉ X)
    (b : Blade c S w (y,z)) (clean : Avoid c w y z F) (vz : v ≠ z)
    (out : c v y ∉ F) (l : c v y ≠ c w y) (g : c v y ≠ c w z) (t : c v y ≠ c y z) :
    Clear c S 2 v w X F := by
  have p := single hw b
  let T : Finset V := insert w (insert z {y})
  let P := ink c w y z
  have tc : T.card ≤ 3 := ChainRate.three_colours ..
  have pc : P.card ≤ 3 := ChainRate.three_colours ..
  have a : Disjoint T X := by simp [T,w0,z0,y0]
  have k : Disjoint P F := by simpa [P,ink,Avoid] using clean
  have s := leaf (q:=q) hv sub fin (X:=T.erase y ∪ X) (F:=P ∪ F)
    ((card_union_le ..).trans ((Nat.add_le_add_right (card_erase_le ..) _).trans (by omega)))
    ((card_union_le ..).trans (by omega)) (by simp [T,vw,vz,(mem_nbr.mp sub).2.1,v0])
    (by simp [y0]) (by simp [P,ink,out,l,g,t])
  exact (Clear.join p (s.reverse sc) a k).reverse sc

end Rainbow.Long

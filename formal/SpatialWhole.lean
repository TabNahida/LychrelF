import SpatialGap
import DecimalEcho

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

open Guard.Budget (ten)
open DecimalRead (W O T)
open DecimalEcho (Double Tracks)

theorem enough (pos : 0<x) (d : Double y x k) (t : Nat)
    (size : W (O x t) ≤ W x+k) : ∃ j, Double (O y t) (O x t) j := by
  have f (i : Nat) (room : W (O x i) ≤ W x+k) :
      ∃ j, Double (O y i) (O x i) j ∧ W (O x i)+j=W x+k := by
    induction i with
    | zero => exact ⟨k,d,rfl⟩
    | succ i ih =>
      have g := DecimalRead.gain (DecimalRead.at_pos pos i)
      change W (T (O x i)) ≤ _ at room
      obtain ⟨j,r,s⟩ := ih (by omega)
      have fit := r.parts
      have cap : Guard.Budget.cost (O y i) (O x i) j = DecimalRead.G (O x i) := by
        have wid := r.size
        have h : upper ten (O y i) (width ten (O x i)+j)=DecimalRead.G (O x i) := by
          rw [upper,show width ten (O y i)-(width ten (O x i)+j)=width ten (O x i) by
            unfold W at wid;omega]
          exact Guard.Budget.atStart fit
        rw [Guard.Budget.cost,h]; exact Nat.max_self _
      have le : Guard.Budget.cost (O y i) (O x i) j≤j := by omega
      have eq : DecimalRead.G (O y i)=DecimalRead.G (O x i) := by
        apply Guard.Budget.equalRise fit
        unfold Guard.Budget.cost at le
        omega
      have wy := r.size
      have py := Middle.positive ten (n:=O y i) (show 0<W (O y i) by
        have : 0<W (O x i) := Middle.width_pos ten (DecimalRead.at_pos pos _);omega)
      have h := DecimalRead.gain py
      let delta := Guard.Budget.cost (O y i) (O x i) j
      refine ⟨j-delta,⟨Guard.Budget.preserved fit le,?_⟩,?_⟩
      · change W (T (O y i))=2*W (T (O x i))+(j-delta)
        unfold delta; omega
      change W (T (O x i))+(j-delta)=_
      unfold delta; omega
  obtain ⟨j,e,_⟩ := f t size
  exact ⟨_,e⟩

theorem through (i t : Nat) (le : i≤t) : W (O x i)≤W (O x t) := by
  have h := up ten (O x i) (t-i)
  unfold W O
  rw [←Nat.add_sub_of_le le,Middle.shift]
  exact h

/-- For initially disjoint ends the final reference width gives the
least possible offset, even if the necessary condition asks only for sums. -/
theorem exact_offset (p : 0<x) (room : W x≤d) :
    (∃ y, 0<y ∧ W y=W x+d ∧ Follows ten x y t) ↔ W (O x t)≤d := by
  constructor
  · rintro ⟨y,py,eq,h⟩
    have lx : 0<W x := Middle.width_pos ten p
    exact Follows.wall ten (by decide) p py eq (by omega) h (Nat.dvd_refl d) room
  intro le
  obtain ⟨y,py,c⟩ := DecimalEcho.zero_middle p (d-W x)
  have u := c.size
  refine ⟨y,py,by omega,?_⟩
  intro i hi
  have r := through (x:=x) i t hi
  obtain ⟨j,f⟩ := enough p c i (by omega)
  exact fun _ hj => Guard.Same.pairs ten f.parts.same hj

end Spatial

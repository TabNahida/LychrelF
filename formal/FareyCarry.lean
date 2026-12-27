import FareyFloor

/-! The difference of the two staircases is a bit for uv+u+v-1
successive samples. Its first value and the next one are both zero. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 6000000

variable {b u v r s i j m : Nat}

def endAt (u v : Nat) := u*v+u+v
def carry (u v r s i : Nat) := decide (stair u r r i < stair v s (s-1) i)

theorem Pair.window (h : Pair u v r s) (hi : i+1<endAt u v) :
    stair u r r i + (carry u v r s i).toNat = stair v s (s-1) i := by
  let x := stair u r r i
  let y := stair v s (s-1) i
  have hu := h.left
  have hv := h.right
  have a : x*u≤(i+1)*r := by
    rw [Nat.succ_mul];exact Nat.div_mul_le_self _ _
  have d : (i+1)*s≤(y+1)*v := by
    have hy : i*s+(s-1) < v*(y+1) := Nat.lt_mul_div_succ _ (by omega)
    have := h.spos
    rw [Nat.succ_mul,Nat.mul_comm (y+1) v];omega
  have e : ((i+1)*s)*u=((i+1)*r)*v+(i+1) := by
    rw [Nat.mul_assoc,Nat.mul_comm s u,h.det];grind
  have xy : x≤y := by
    by_cases l : y+1≤x
    · have l1 := Nat.mul_le_mul_right v a
      have l2 := Nat.mul_le_mul_right u d
      have l3 : ((y+1)*v)*u ≤ (x*u)*v := by
        rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)
      omega
    omega
  have a' : (i+1)*r+1 ≤ (x+1)*u := by
    rw [Nat.succ_mul,Nat.mul_comm (x+1) u]
    exact Nat.lt_mul_div_succ _ (by omega)
  have d' : y*v+1≤(i+1)*s := by
    have := h.spos
    have w : y*v≤i*s+(s-1) := Nat.div_mul_le_self _ _
    rw [Nat.succ_mul];omega
  have yx : y≤x+1 := by
    by_cases l : x+2≤y
    · have l1 := Nat.mul_le_mul_right v a'
      have l2 := Nat.mul_le_mul_right u d'
      have l3 : ((x+1)*u)*v+u*v ≤ (y*v)*u := by
        rw [←Nat.add_mul,←Nat.succ_mul,Nat.mul_right_comm]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)
      rw [Nat.succ_mul] at l1 l2
      unfold endAt at hi
      omega
    omega
  change x+(decide (x<y)).toNat=y
  by_cases t : x<y
  · rw [decide_eq_true t];simp;omega
  rw [decide_eq_false t];simp;omega

theorem changeStep (h : Pair u v r s) (hi : i+j+1<endAt u v) :
    jump u r r j i+(carry u v r s (i+j)).toNat =
      jump v s (s-1) j i+(carry u v r s i).toNat := by
  have := h.window hi
  have := h.window (show i+1<endAt u v by omega)
  have := up u r r i j
  have := up v s (s-1) i j
  unfold jump;omega

theorem small (h : Pair u v r s) (i : Nat) :
    jump u r r 1 i≤1 ∧ jump v s (s-1) 1 i≤1 :=
  ⟨first (by have := h.left;omega) h.rlt _ _,first (by have := h.right;omega) h.slt _ _⟩

theorem checkColumn {x y : Nat} {c d f : Bool} (hb : 3≤b)
    (eq : x+f.toNat=y+c.toNat) (hi : x≤2)
    (lo : x=0 → c=true → d=true) (z : x=2 → c=false → d=false) :
    Column b x y c d d f ∧ c.toNat ≤ x+b*d.toNat ∧
      x+b*d.toNat ≤ 2*(b-1)+c.toNat := by
  cases c <;> cases d <;> simp [Column] at * <;> omega

theorem basic (hb : 3≤b) (h : Pair u v r s) (hm : m+3≤endAt u v) :
    Segment b (jump u r r 2) (jump v s (s-1) 2)
      (carry u v r s) (fun i => carry u v r s (i+1)) m := by
  intro i hi
  have one := changeStep h (i:=i) (j:=1) (by omega)
  have two := changeStep h (i:=i) (j:=2) (by omega)
  have a := small h i
  have t := small h (i+1)
  have e := split u r r i
  refine checkColumn hb two (by omega) ?_ ?_
  · intro x y
    rw [y] at one
    cases c : carry u v r s (i+1) <;> rw [c] at one <;> simp at one ⊢ <;> omega
  intro x y
  rw [y] at one
  cases c : carry u v r s (i+1) <;> rw [c] at one <;> simp at one ⊢ <;> omega

def Can (b u v m : Nat) :=
  ∃ L H c d, Digits b L ∧ Digits b H ∧ Primitive L u ∧ Primitive H v ∧ Segment b L H c d m

theorem baseline (hb : 3≤b) (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (hm : m+3≤endAt u v) : Can b u v m := by
  obtain ⟨r,s,h⟩ := pair hu hv cop
  refine ⟨_,_,_,_,?_,?_,least (by omega) h.cops.1 (by decide : 0<2) (by omega) r,
    least (by omega) h.cops.2 (by decide : 0<2) (by omega) (s-1),basic hb h hm⟩
  · intro i;rw [split];have := small h i;have := small h (i+1);omega
  intro i;rw [split];have := small h i;have := small h (i+1);omega

#print axioms baseline
end Ribbon.Farey

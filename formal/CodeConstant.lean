import CodePack

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

variable {qv cv : Nat → Nat} {g : Nat → Gate} {v : Modes}

/-- If every flat-step bit is the same, the first sum has no choices. -/
def constant (a q : Nat) : Modes → Nat
  | [] => q
  | d::w => constant a (move d q (if d=1 then a else 0)) w

def alive (a q : Nat) : Modes → Bool
  | [] => true
  | d::w => q != 9 && alive a (move d q (if d=1 then a else 0)) w

def edge (a : Nat) (z : Int) := if a=0 then 0 else z-1

theorem flat_tail (p : Rows qv cv g v i) (z : a≤1)
    (e : pack (carries g) v i=edge a (scale v)) :
    alive a (qv i) v=true ∧ qv (i+v.length)=constant a (qv i) v := by
  induction v generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons d w ih =>
    rw [Rows] at p
    rw [pack,scale] at e
    have H := binary_range g w (i+1)
    have P := rad w
    have o : delta d (g i)=(if d=1 then a else 0) ∧
        pack (carries g) w (i+1)=edge a (scale w) := by
      by_cases b : d=1
      · rw [weight,ite_eq_left b] at e
        rw [ite_eq_left b]
        rcases bit_values g i d with h|h <;> rw [h] at e <;>
          simp only [Int.mul_one,Int.mul_zero] at e <;> unfold carries at h <;>
          unfold edge at * <;> split at * <;> omega
      have M : carries g i d=0 := by simp [carries,delta,b]
      simp only [weight,b,ite_false,M,Int.mul_one,Int.mul_zero,Int.zero_add] at e
      exact ⟨by simp [delta,b],e⟩
    rw [constant,alive,Bool.and_eq_true,bne_iff_ne]
    have t := ih p.2 o.2
    rw [p.1.nextQ,o.1] at t
    rw [List.length_cons,show i+(w.length+1)=i+1+w.length by omega]
    exact ⟨⟨p.1.avoid,t.1⟩,t.2⟩

def rejects (a q : Nat) :=
  !(alive a q cycle && alive a (constant a q cycle) cycle)

theorem rejected (z : a≤1) (e : q≤18) : rejects a q=true := by
  have h : (List.range 2).all (fun u => (List.range 19).all (rejects u)) = true := by
    decide +kernel
  exact List.all_eq_true.mp
    (List.all_eq_true.mp h a (List.mem_range.mpr (by omega))) q (List.mem_range.mpr (by omega))

theorem first_bound (p : Trail qv cv g) (r : Nat) : qv (53*r)≤18 := (p r).1.small

theorem two_blocks (p : Trail qv cv g) (a : Nat) (z : a≤1) (r : Nat)
    (e : Bits g r=edge a D) : Bits g (r+1)≠edge a D := by
  intro f
  unfold Bits at e f
  rw [←base] at e f
  have u := flat_tail (p r) z e
  have v := flat_tail (p (r+1)) z f
  rw [size,show 53*r+53=53*(r+1) by omega] at u
  have w := rejected z (first_bound p r)
  simp only [rejects,u.1,←u.2,v.1,Bool.true_and,Bool.not_true,Bool.false_eq_true] at w

end DecimalCoding

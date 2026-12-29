import CodeCell

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

abbrev Modes := List Nat

def cycle := DecimalSignal.block.map Int.toNat
def D : Int := 4294967296

def scale : Modes → Int
  | [] => 1
  | d::w => scale w * weight d

/-- Most significant bit first. The input function supplies an integer
    at every step, including zeros at gains in a binary expansion. -/
def pack (f : Nat → Nat → Int) : Modes → Nat → Int
  | [],_ => 0
  | d::w,i => scale w * f i d + pack f w (i+1)

def charges (c : Nat → Nat) (i d : Nat) := cost d (c i)
def carries (s : Nat → Gate) (i d : Nat) : Int := delta d (s i)

theorem size : cycle.length=53 := by decide +kernel
theorem base : scale cycle=D := by decide +kernel

variable {qv cv : Nat → Nat} {g : Nat → Gate} {v : Modes}

def Rows (qv cv : Nat → Nat) (g : Nat → Gate) : Modes → Nat → Prop
  | [],_ => True
  | d::w,i => Follows d (cv i) (qv i) (qv (i+1)) (g i) ∧ Rows qv cv g w (i+1)

theorem assemble (p : Rows qv cv g v i) :
    (qv (i+v.length):Int) = scale v*(qv i:Int)-pack (charges cv) v i+
      pack (carries g) v i := by
  induction v generalizing i with
  | nil => simp [scale,pack]
  | cons d w ih =>
    rw [Rows] at p
    rw [List.length_cons,show i+(w.length+1)=i+1+w.length by omega,ih p.2,
      p.1.equation,scale,pack,pack]
    unfold charges carries
    rw [Int.mul_add,Int.mul_sub,Int.mul_assoc]
    omega

def Trail (qv cv : Nat → Nat) (g : Nat → Gate) :=
  ∀ r, Rows qv cv g cycle (53*r)

def Beta (cv : Nat → Nat) (r : Nat) := pack (charges cv) cycle (53*r)
def Bits (g : Nat → Gate) (r : Nat) := pack (carries g) cycle (53*r)

theorem block_step (p : Trail qv cv g) (r : Nat) :
    (qv (53*(r+1)):Int)=D*(qv (53*r):Int)-Beta cv r+Bits g r := by
  have a := assemble (p r)
  rw [size,base] at a
  rw [show 53*(r+1)=53*r+53 by omega]
  exact a

theorem rad (v : Modes) : 0<scale v := by
  induction v with
  | nil => decide
  | cons d w ih => rw [scale];unfold weight;split <;> omega

theorem binary_range (g : Nat → Gate) (v : Modes) (i : Nat) :
    0≤pack (carries g) v i ∧ pack (carries g) v i<scale v := by
  induction v generalizing i with
  | nil => simp [pack,scale]
  | cons d w ih =>
    have b := ih (i+1)
    have c := rad w
    have r : carries g i d=0 ∨ (d=1 ∧ carries g i d=1) := by
      unfold carries delta
      split <;> omega
    rw [pack,scale]
    rcases r with a|⟨a,k⟩
    · rw [a,Int.mul_zero]
      unfold weight
      split <;> omega
    rw [k,Int.mul_one]
    simp only [weight,a,ite_true]
    omega

theorem bit_bound (g : Nat → Gate) (r : Nat) : 0≤Bits g r ∧ Bits g r<D := by
  have a := binary_range g cycle (53*r)
  rw [base] at a
  exact a

theorem bit_values (g : Nat → Gate) (i d : Nat) :
    carries g i d=0 ∨ carries g i d=1 := by
  unfold carries delta
  split <;> omega

def EqualBits (g h : Nat → Gate) : Modes → Nat → Prop
  | [],_ => True
  | d::w,i => delta d (g i)=delta d (h i) ∧ EqualBits g h w (i+1)

theorem bit_split (g h : Nat → Gate)
    (e : pack (carries g) v i=pack (carries h) v i) : EqualBits g h v i := by
  induction v generalizing i with
  | nil => trivial
  | cons d w ih =>
    rw [pack,pack] at e
    have u := binary_range g w (i+1)
    have a := binary_range h w (i+1)
    have s : carries g i d=carries h i d := by
      rcases bit_values g i d with z|z <;> rcases bit_values h i d with b|b <;>
        rw [z,b] at e ⊢ <;> simp only [Int.mul_zero,Int.mul_one] at e <;> omega
    rw [s] at e
    rw [EqualBits]
    refine ⟨?_,ih (by omega)⟩
    unfold carries at s
    omega

theorem bit_pack {h : Nat → Gate} (e : EqualBits g h v i) :
    pack (carries g) v i=pack (carries h) v i := by
  induction v generalizing i with
  | nil => rfl
  | cons d w ih =>
    rw [EqualBits] at e
    rw [pack,pack,ih e.2]
    simp only [carries,e.1]

end DecimalCoding

import VisitLimit

/-! Two identical copies separated by any number of zeroes preserve
the delay and the exact intermediate palindrome times. -/
namespace Visit
open Shift Coded Middle
set_option maxHeartbeats 1800000
variable {b x t j r k : Nat}

def factor (b d k : Nat) := b^(k+d)+1

def blank (_hb : 1<b) (k : Nat) : Word b := List.replicate k ⟨0,by omega⟩

theorem zeroBlock (hb : 1<b) (k : Nat) : value (blank hb k)=0 := by
  simp only [value,blank,List.reverse_replicate]
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,fromLow,ih]

theorem block (hb : 1<b) (k : Nat) (w : Word b) :
    value (w ++ (blank hb k ++ w))=value w * factor b w.length k := by
  rw [value_append,value_append,zeroBlock, List.length_append, factor]
  simp [blank,Nat.mul_add]

theorem mirror (hb : 1<b) (k : Nat) (pos : 0<x) :
    let c := factor b (width hb x) k
    width hb (x*c)=2*width hb x+k ∧
      Ordinary.rev b (x*c)=Ordinary.rev b x*c := by
  let w := (digits hb x).reverse
  have a : value w=x := by
    unfold w value
    rw [List.reverse_reverse]
    exact (EndpointGrowth.standard_form hb x).1
  have h : 0<lead w := by
    have g : 0<atPos w 0 := leading hb pos
    revert g
    cases w with
    | nil => simp [atPos]
    | cons => exact fun g => g
  have d := (correct hb _ (lead_append w (blank hb k ++ w) h)).2
  rw [block,a,show w.length=width hb x by simp [w,width],List.reverse_append,
    List.reverse_append,show (blank hb k).reverse=blank hb k by simp [blank],
    show w.reverse=digits hb x by simp [w],List.append_assoc] at d
  dsimp only
  constructor
  · unfold width at *
    rw [d]
    simp only [List.length_append,blank,List.length_replicate]
    omega
  · rw [Ordinary.reversal hb,Ordinary.reversal hb,d,block]
    rfl

variable {hb : 1<b}

theorem copies (s : Schedule hb x r) (k : Nat) (lim : t≤r+1) :
    let c := factor b (width hb x) k
    atTime b (x*c) t=atTime b x t*c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have p : 0<atTime b x t :=
      Nat.lt_of_lt_of_le s.pos (monotone x 0 (Nat.zero_le t))
    have g := (mirror hb k p).2
    rw [s.widths t (by omega)] at g
    dsimp only at *
    change atTime b (x*_) t+Ordinary.rev b (atTime b (x*_) t)=
      (atTime b x t+Ordinary.rev b (atTime b x t))*_
    rw [ih (by omega),g,Nat.add_mul]

theorem duplicate (hb : 1<b) (pos : 0<x) (hit : atTime b x (r+1)=b*x) (k : Nat) :
    let y := x*factor b (width hb x) k
    0<y ∧ width hb y=2*width hb x+k ∧ atTime b y (r+1)=b*y ∧
      ∀ i, i<r+1 → (Ordinary.rev b (atTime b y i)=atTime b y i ↔
        Ordinary.rev b (atTime b x i)=atTime b x i) := by
  dsimp only
  have s := schedule hb pos hit
  have p : 0<factor b (width hb x) k := Nat.succ_pos _
  refine ⟨Nat.mul_pos pos p,(mirror hb k pos).1,?_,?_⟩
  · rw [copies s k (Nat.le_refl _),hit,Nat.mul_assoc]
  intro i lt
  have h : 0<atTime b x i :=
    Nat.lt_of_lt_of_le pos (monotone x 0 (Nat.zero_le i))
  have g := (mirror hb k h).2
  rw [s.widths i (by omega)] at g
  rw [copies s k (by omega : i≤r+1),g]
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_right p e,fun e => by rw [e]⟩

#print axioms duplicate
end Visit

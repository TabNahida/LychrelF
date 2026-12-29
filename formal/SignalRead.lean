import DecimalHidden
import StripRead

namespace DecimalSignal
open DecimalStrip (O W ten cut)
set_option maxHeartbeats 1400000
set_option maxRecDepth 131072
variable {i j x y n r b : Nat} {u v : Nat → Nat} {m : Int}

def bitAt (b i : Nat) := b/2^i%2

theorem bytes (n b : Nat) : Tape n (bitAt b) := by
  intro i _
  unfold bitAt;omega

def sample (x j i : Nat) (u : Nat → Nat) :=
  let d := mode 2 i
  let g := neutral d (u i)
  decide ((if DecimalStrip.Fast.bit x (DecimalStrip.Fast.size x)=1
              then 10 else 1)=d ∧
          DecimalStrip.Fast.gate x j=g ∧ DecimalStrip.Fast.gate x (j+1)=g)

theorem sample_ok (e : sample x j i u=true) :
    DecimalStrip.factor x=mode 2 i ∧
    cut x j=neutral (mode 2 i) (u i) ∧ cut x (j+1)=neutral (mode 2 i) (u i) := by
  simpa only [DecimalStrip.factor,Middle.upper,Nat.sub_zero,DecimalStrip.Fast.bit_eq,
    DecimalStrip.Fast.size_eq,DecimalStrip.Fast.gate_eq,sample,decide_eq_true_eq] using e

def track (j : Nat) (u : Nat → Nat) : Nat → Nat → Nat → Bool
  | _,_,0 => true
  | x,i,n+1 => sample x j i u && track j u (DecimalStrip.Fast.advance x) (i+1) n

theorem later (x r : Nat) : O (DecimalStrip.Fast.advance x) r=O x (r+1) := by
  rw [←DecimalStrip.Fast.advance_eq]
  induction r with
  | zero => rfl
  | succ r ih =>
    change Middle.next 10 (O (Middle.next 10 x) r)=Middle.next 10 (O x (r+1))
    rw [ih]

theorem extract (e : track j u x i n=true) (s : r<n) :
    sample (O x r) j (i+r) u=true := by
  induction n generalizing x i r with
  | zero => omega
  | succ n ih =>
    rw [track,Bool.and_eq_true] at e
    cases r with
    | zero => exact e.1
    | succ r =>
      have a := ih e.2 (r:=r) (by omega)
      rwa [later,show i+1+r=i+(r+1) by omega] at a

theorem details (e : track j u x 0 106=true) : Observes 2 x j u u := by
  intro i h
  have a := extract e (r:=i) h
  rw [Nat.zero_add] at a
  exact sample_ok a

def audit : List Int → (Nat → Int) → Int → Int → Bool
  | [],_,a,b => decide (a=b)
  | d::w,x,a,b =>
    let p := (d+1)*a+d*x 0
    decide (d∣p) && audit w (rest x) (p/d) b

theorem audit_ok {w : List Int} {z : Nat → Int} {a b : Int} (e : audit w z a b=true) :
    Flow 0 w z a b := by
  induction w generalizing a z with
  | nil => exact of_decide_eq_true (p:=a=b) e
  | cons d w ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at e
    refine ⟨_,?_,ih e.2⟩
    rw [Int.mul_comm,Int.ediv_mul_cancel e.1]
    exact ⟨0,by grind⟩

end DecimalSignal

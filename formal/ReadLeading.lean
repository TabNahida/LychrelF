import ReadMasks
import StripPadded

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

abbrev Q (x j : Nat) := pair ten x j
abbrev T (x : Nat) := next 10 x

theorem step_pos (p : 0<x) : 0<T x := DecimalStrip.pos p 1
theorem room (p : 0<x) : W x≤W (T x) := DecimalStrip.room p 1

theorem pair_bound (x j : Nat) : Q x j≤18 := by
  have h : Middle.high ten x j<10 := Middle.small ten _ _
  have l : Middle.low ten x j<10 := Middle.small ten _ _
  unfold Q pair
  omega

def initial := 524286

theorem root_start (p : 0<x) : Has initial (Q x 0) := by
  have h := Middle.leading ten p
  have l := pair_bound x 0
  have a : 1≤Q x 0 := by unfold Q pair;omega
  have w : (List.range 18).all (fun t => initial.testBit (t+1)) = true := by decide +kernel
  rw [show Q x 0=Q x 0-1+1 by omega]
  exact List.all_eq_true.mp w _ (List.mem_range.mpr (by omega))

def rootGain (m : Nat) :=
  ((m >>> 10) <<< 1) ||| (if m.testBit 9 then 2^10 else 0)

theorem root_flat (p : 0<x) (f : factor x=1) (a : Has m (Q x 0)) :
    Has (flat 0 0 m) (Q (T x) 0) := by
  have v := DecimalStrip.valid x 1
  have c := DecimalStrip.at_cell (j:=0) (Middle.width_pos ten p)
  rw [DecimalReset.root p,f] at c
  rw [f] at v
  rw [Q,pair,Nat.add_comm]
  exact blockGood v (by decide) (by decide) a c

theorem root_gain (p : 0<x) (f : factor x=10) (a : Has m (Q x 0)) :
    Has (rootGain m) (Q (T x) 0) := by
  have v := DecimalStrip.valid x 1
  have c := DecimalStrip.at_cell (j:=0) (Middle.width_pos ten p)
  rw [DecimalReset.root p,f] at c
  rw [f] at v
  obtain ⟨_,_,_,u,w⟩ := c
  obtain ⟨_,_⟩ := v
  dsimp only at u w
  have h := Middle.leading ten (step_pos p)
  unfold T at h
  unfold Q at a
  unfold rootGain Q T
  rw [pair]
  by_cases e : pair ten x 0=9
  · have b : m.testBit 9=true := e ▸ a
    simp only [b,ite_true]
    exact (singleton (by omega)).right _
  exact ((a.drop (n:=10) (j:=pair ten x 0-10) (by omega)).raiseBy (by omega)).left _

/-- Only the incoming high carry of the second column is left free. -/
def fits (d x y b : Nat) : Bool :=
  if d=10 then decide (10≤x+(y+b)/10) else decide (x+(y+b)/10<10)

def leadX (d x y b : Nat) : Nat :=
  (if d=10 then 1 else x+(y+b)/10)+x%10

def leadY (d x y b : Nat) : Nat :=
  (if d=10 then x+(y+b)/10-10 else (y+b)%10)+(y+x/10)%10

def near (d x y b u v : Nat) : Bool :=
  fits d x y b && u==leadX d x y b && v==leadY d x y b

theorem two_high_all (p : 0<x) :
    ∃ b≤1, near (factor x) (Q x 0) (Q x 1) b (Q (T x) 0) (Q (T x) 1)=true := by
  have v₁ := DecimalStrip.valid x 1
  have v₂ := DecimalStrip.valid x 2
  have c := DecimalStrip.full_cell p 0
  have e := DecimalStrip.full_cell p 1
  have h := Middle.leading ten (step_pos p)
  rw [DecimalReset.root p] at c
  obtain ⟨_,_⟩ := v₁
  obtain ⟨_,_⟩ := v₂
  obtain ⟨_,_,_,u,w⟩ := c
  obtain ⟨_,_,_,i,k⟩ := e
  simp only [show 0+1=1 by rfl,show 1+1=2 by rfl] at u w i k
  unfold Q T
  have p' (j : Nat) : pair ten (next 10 x) j=
      Middle.low ten (next 10 x) j + Middle.high ten (next 10 x) j := rfl
  rw [p',p']
  unfold T at h
  rcases DecimalStrip.factor_cases x with f|f
  · refine ⟨1-(cut x 2).a,by omega,?_⟩
    simp only [near,leadX,leadY,fits,f,show ¬ (1:Nat)=10 by decide,ite_false,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq]
    rw [f] at u i
    omega
  rw [f] at u i
  have hi : Middle.high ten (next 10 x) 0=1 := by omega
  have hl : (cut x 1).a=pair ten x 0-9 := by omega
  have lo : (cut x 1).c=pair ten x 0/10 := by omega
  by_cases t : pair ten x 1=9 ∧ (cut x 2).a=0
  · refine ⟨1,by decide,?_⟩
    simp only [near,leadX,leadY,fits,f,ite_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  refine ⟨0,by decide,?_⟩
  simp only [near,leadX,leadY,fits,f,ite_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  by_cases z : (cut x 1).a≤Middle.high ten (next 10 x) 1 <;> omega

def leadOK : List Nat → Nat → Nat → Bool
  | [],_,_ => true
  | d::ds,x,y => [0,1].any fun b =>
    fits d x y b && leadOK ds (leadX d x y b) (leadY d x y b)

def trace (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => factor x :: trace (T x) n

theorem lead_real_all (p : 0<x) (n : Nat) :
    leadOK (trace x n) (Q x 0) (Q x 1)=true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,t,v⟩ := two_high_all p
    simp only [near,Bool.and_eq_true,beq_iff_eq] at v
    rw [trace,leadOK]
    refine List.any_eq_true.mpr ⟨b,by simp;omega,?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨v.1.1,?_⟩
    rw [←v.1.2,←v.2]
    exact ih (step_pos p)

def precheck (ds : List Nat) : Bool :=
  (List.range 19).any fun q => (List.range 19).any fun r => leadOK ds q r

theorem real_path_all (p : 0<x) (n : Nat) : precheck (trace x n)=true :=
  List.any_eq_true.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (pair_bound x 0)),
    List.any_eq_true.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (pair_bound x 1)),lead_real_all p n⟩⟩

theorem two_high (p : 0<x) (_w : 2≤W x) :
    ∃ b≤1, near (factor x) (Q x 0) (Q x 1) b (Q (T x) 0) (Q (T x) 1)=true :=
  two_high_all p

theorem lead_real (p : 0<x) (_w : 2≤W x) (n : Nat) :
    leadOK (trace x n) (Q x 0) (Q x 1)=true :=
  lead_real_all p n

theorem real_path (p : 0<x) (_w : 2≤W x) (n : Nat) : precheck (trace x n)=true :=
  real_path_all p n

end DecimalSeventeen

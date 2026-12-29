import CodeLine

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

def radix : Modes → Nat
  | [] => 1
  | d::w => if d=1 then 2*radix w else radix w

theorem radix_eq (v : Modes) : (radix v:Int)=scale v := by
  induction v with
  | nil => rfl
  | cons d w ih =>
    rw [radix,scale]
    unfold weight
    split <;> omega

/-- One low bit per step, and one high bit at each flat step.
    Both are read from the most significant end. -/
def Span : Modes → List Nat → List Nat → Nat → Nat → Prop
  | [],x,y,l,h => x=y ∧ l=0 ∧ h=0
  | d::w,x,y,l,h => ∃ z,
    Edge d (l/2^w.length) (h/radix w) x z ∧
    Span w z y (l%2^w.length) (h%radix w)

def inspect : Modes → List Nat → List Nat → Nat → Nat → Nat → Bool
  | [],x,y,l,h,_ => decide (x=y ∧ l=0 ∧ h=0)
  | _::_,[],_,_,_,_ => false
  | d::w,q::qs,y,l,h,m =>
    let b := m/2^w.length
    let c := l/2^w.length
    let g := neutral d c
    let a := gateAfter d b g q qs
    decide (c=side q ∧ q≠9 ∧ h/radix w=delta d a) &&
    match make d b g (q::qs) with
    | none => false
    | some z => decide (z.headD 9≠9) &&
        inspect w z y (l%2^w.length) (h%radix w) (m%2^w.length)

theorem inspect_ok {v : Modes} {x y : List Nat}
    (e : inspect v x y l h m=true) : Span v x y l h := by
  induction v generalizing x l h m with
  | nil => simpa only [Span,inspect,decide_eq_true_eq] using e
  | cons d w ih =>
    cases x with
    | nil => contradiction
    | cons q qs =>
      rw [inspect] at e
      simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      obtain ⟨⟨c,u,k⟩,e⟩ := e
      cases r : make d (m/2^w.length) (neutral d (l/2^w.length)) (q::qs) with
      | none => rw [r] at e; contradiction
      | some z =>
        simp only [r,Bool.and_eq_true,decide_eq_true_eq] at e
        rw [Span]
        exact ⟨z,one r c u e.1 k,ih e.2⟩

def Forever (x : List Nat) (u v : Nat → Nat) : Prop :=
  ∃ X : Nat → List Nat, X 0=x ∧ ∀ i, Span cycle (X i) (X (i+1)) (u i) (v i)

def firstThen (a b : Nat) (n : Nat) := if n=0 then a else b

theorem transient {x y : List Nat}
    (a : Span cycle x y i j) (b : Span cycle y y l h) :
    Forever x (firstThen i l) (firstThen j h) := by
  refine ⟨fun n => if n=0 then x else y,rfl,?_⟩
  intro n
  cases n with
  | zero => exact a
  | succ n => simpa only [firstThen,Nat.succ_ne_zero,ite_false] using b

theorem periodic {x : List Nat} (b : Span cycle x x l h) :
    Forever x (fun _ => l) (fun _ => h) := ⟨fun _ => x,rfl,fun _ => b⟩

end DecimalCoding

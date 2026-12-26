import RunShell

/-!
An arbitrary binary code inside a cycle of complementary runs.
The short letter adds one neutral pair. The other changes the orientation
of the entire remaining word. Its width on either side is the longer of
the two center widths.
-/
namespace SwitchLayer
open Coded
set_option maxHeartbeats 4000000
variable {b : Nat}

def inv (x : Fin b) : Fin b := ⟨b-1-x.val,by omega⟩

def bar (x : Word b) := x.map inv

theorem bar_len (x : Word b) : (bar x).length = x.length := List.length_map _

theorem bar_low (x : Word b) :
    fromLow x + fromLow (bar x) + 1 = b^x.length := by
  induction x with
  | nil => simp [bar,fromLow]
  | cons d w ih =>
    have h : d.val+(inv d).val+1=b := by simp only [inv]; omega
    change fromLow (d::w)+fromLow (inv d :: bar w)+1 = _
    simp only [fromLow,List.length_cons,Nat.pow_succ]
    grind

theorem bar_val (x : Word b) : value x + value (bar x) + 1 = b^x.length := by
  simpa [value,bar] using bar_low x.reverse

theorem bar_mirror (x : Word b) :
    mirrorSum x + mirrorSum (bar x) + 2 = 2*b^x.length := by
  have a := bar_val x
  have v := bar_val x.reverse
  rw [List.length_reverse] at v
  have rev : (bar x).reverse = bar x.reverse := List.map_reverse.symm
  rw [mirrorSum,mirrorSum,rev]
  omega

def bit (c : Bool) := if c then 1 else 0

theorem bits (c : Bool) : bit c + bit (!c) = 1 := by cases c <;> decide

def digit (hb : 1 < b) (a : Bool) : Fin b := ⟨(b-1)*bit a,by
  cases a <;> simp [bit] <;> omega⟩

theorem digit_val (hb : 1 < b) (a : Bool) :
    (digit hb a).val+bit a = b*bit a := by
  cases a <;> simp [digit,bit] <;> omega

structure Center (b : Nat) where
  word : Word b
  high : Bool
  long : Bool

def Center.pad (r : Center b) (hb : 1 < b) : Pair b :=
  ⟨[digit hb r.high],[digit hb (!r.high)]⟩

def Center.sides (r : Center b) (hb : 1 < b) : Pair b :=
  if r.long then ⟨r.word,r.word⟩
  else ⟨r.word ++ [digit hb (!r.high)], digit hb r.high :: r.word⟩

def Center.factor (r : Center b) := if r.long then 1 else b
def Center.width (r : Center b) := r.word.length + if r.long then 0 else 1

def Center.body (r : Center b) (hb : 1 < b) : List Bool → Word b
  | [] => r.word
  | false :: w => (r.pad hb).wrap (r.body hb w)
  | true :: w => (r.sides hb).wrap (bar (r.body hb w))

variable {r s : Center b}

theorem side_width (hb : 1 < b) (r : Center b) :
    (r.sides hb).l.length = r.width ∧ (r.sides hb).r.length = r.width ∧
    b^r.width = r.factor*b^r.word.length := by
  cases h : r.long <;> simp [Center.width,Center.sides,Center.factor,h,Nat.pow_succ,Nat.mul_comm]

theorem empty_val : value ([] : Word b) = 0 := rfl

theorem single (d : Fin b) : value [d] = d.val := by simp [value,fromLow]

theorem prepend (d : Fin b) (x : Word b) :
    value (d::x) = d.val*b^x.length+value x := by
  simpa only [List.singleton_append,single] using value_append [d] x

theorem side_values (hb : 1 < b) (r : Center b) :
    let t := b^r.word.length
    let k := r.factor
    let p := r.sides hb
    value p.l + bit (!r.high) = k*(value r.word + bit (!r.high)) ∧
    value p.r + t*bit r.high = value r.word + k*t*bit r.high ∧
    value p.l + value p.r.reverse + 1 = k*(mirrorSum r.word+1) ∧
    value p.r + value p.l.reverse + t = mirrorSum r.word+k*t := by
  have a := digit_val hb r.high
  have z := digit_val hb (!r.high)
  have h := bits r.high
  cases e : r.long <;>
    simp only [Center.sides,e,Bool.false_eq_true,ite_false,ite_true,Center.factor,
      List.reverse_cons,List.reverse_append,
      value_append,prepend,List.length_reverse,List.length_singleton,Nat.pow_one,
      List.reverse_nil,List.length_nil,Nat.pow_zero,empty_val,mirrorSum]
    <;> refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- The two length factors are the multipliers in the center equation. -/
def Fits (a d : Nat) (c : Bool) (x y : Word b) : Prop :=
  a*b^x.length = d*b^y.length ∧
    mirrorSum x + a*bit c*b^x.length + 1 = d*value y + b^x.length + d*bit (!c)

instance (a d : Nat) (c : Bool) (x y : Word b) : Decidable (Fits a d c x y) := by
  unfold Fits
  infer_instance

variable {x y : Word b} {a d : Nat} {c e : Bool}

theorem invert (h : Fits a d c x y) : Fits a d (!c) (bar x) (bar y) := by
  obtain ⟨size,val⟩ := h
  have u := bar_mirror x
  have v := bar_val y
  have w := bits c
  simp only [Fits,bar_len,Bool.not_not]
  exact ⟨size,by grind⟩

def Link (a d : Nat) (c e : Bool) (p q : Pair b) : Prop :=
  p.l.length = p.r.length ∧ q.l.length = q.r.length ∧ p.l.length = q.l.length ∧
  value p.l + value p.r.reverse + a*bit c*b^p.l.length + 1 =
    b^p.l.length + a*(value q.l + bit e) ∧
  value p.r + value p.l.reverse + 1 + b^p.l.length*d*bit (!e) =
    d*value q.r + b^p.l.length + d*bit (!c)

theorem layer {p q : Pair b} (link : Link a d c e p q) (fit : Fits a d e x y) :
    Fits a d c (p.wrap x) (q.wrap y) := by
  obtain ⟨h1,h2,h3,upper,lower⟩ := link
  obtain ⟨l,f⟩ := fit
  unfold Fits
  rw [sum_wrap _ _ h1,val_wrap _ _ h2]
  have len (p : Pair b) (x : Word b) (h : p.l.length = p.r.length) :
      b^(p.wrap x).length = b^p.l.length * (b^x.length * b^p.l.length) := by
    simp only [Pair.wrap,List.length_append,Nat.pow_add,h]
  rw [len _ _ h1,len _ _ h2,← h3]
  have len' := congrArg (fun n => n*(b^p.l.length*b^p.l.length)) l
  have scale := congrArg (fun n => n*(b^p.l.length*value q.l)) l
  have major := congrArg (fun n => n*(b^p.l.length*b^x.length)) upper
  have mid := congrArg (fun n => n*b^p.l.length) f
  constructor <;> grind

theorem change (hb : 1 < b) (same : r.width = s.width)
    (mode : a*s.factor = d*r.factor) (fit : Fits a d s.high r.word s.word) :
    Link a d s.high (!s.high) (r.sides hb) (s.sides hb) := by
  obtain ⟨l,f⟩ := fit
  obtain ⟨p1,p2,p3⟩ := side_width hb r
  obtain ⟨q1,q2,q3⟩ := side_width hb s
  obtain ⟨_,_,upper,lower⟩ := side_values hb r
  obtain ⟨out1,out2,_,_⟩ := side_values hb s
  simp only [Link,p1,p2,q1,q2,p3,Bool.not_not]
  have scales := p3.symm.trans ((congrArg (b^·) same).trans q3)
  have h1 := congrArg (fun n => n*r.factor) f
  have h2 := congrArg (fun n => n*a) out1
  have h3 := congrArg (fun n => n*(value s.word + bit (!s.high))) mode
  have h4 := congrArg (fun n => n*d) out2
  have h5 := congrArg (fun n => n*bit s.high) l
  have h6 := congrArg (fun n => n*(d*bit s.high)) scales
  exact ⟨trivial,trivial,same,by grind,by grind⟩

theorem stay (hb : 1 < b) (r s : Center b) (a d : Nat) :
    Link a d s.high s.high (r.pad hb) (s.pad hb) := by
  have h := bits r.high
  have x := digit_val hb r.high
  have y := digit_val hb (!r.high)
  have t := digit_val hb s.high
  have u := digit_val hb (!s.high)
  simp only [Link,Center.pad,List.reverse_singleton,List.length_singleton,Nat.pow_one,single]
  exact ⟨trivial,trivial,trivial,by grind,by grind⟩

theorem induction_code (hb : 1 < b) (same : r.width = s.width)
    (mode : a*s.factor = d*r.factor) (fit : Fits a d s.high r.word s.word)
    (w : List Bool) : Fits a d s.high (r.body hb w) (s.body hb w) := by
  induction w with
  | nil => exact fit
  | cons bit w ih =>
    cases bit with
    | false => exact layer (stay hb _ _ _ _) ih
    | true => exact layer (change hb same mode fit) (invert ih)

end SwitchLayer

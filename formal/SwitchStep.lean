import SwitchLayer

/-!
From the local identities at a moving center to ordinary reverse-and-add.
At a low shift the next body acquires an extra neutral pair.
-/
namespace SwitchStep
open Coded SwitchLayer
open RunShell (PairBlock Slice)
set_option maxHeartbeats 3000000
variable {b : Nat}

def toSlice (x : Word b) : Slice := ⟨x.length,value x,value x.reverse⟩

def push (low : Bool) (w : List Bool) := if low then false::w else w

def down (b : Nat) (low : Bool) := if low then b else 1

theorem extra (hb : 1 < b) (r : Center b) (low : Bool) (w : List Bool) :
    let x := r.body hb w
    let y := r.body hb (push low w)
    let d := down b low
    b^y.length = d*d*b^x.length ∧
    value y + bit (!r.high) + d*b^x.length*bit r.high =
      d*value x+d*bit (!r.high)+d*d*b^x.length*bit r.high := by
  have h := digit_val hb r.high
  have t := digit_val hb (!r.high)
  cases low with
  | false => simp [push,down]
  | true =>
    simp only [push,ite_true,Center.body,down,Center.pad,Pair.wrap,
      List.length_append,List.singleton_append,List.length_cons,
      prepend,value_append,empty_val,List.length_nil,Nat.pow_zero,Nat.pow_succ,Nat.zero_add]
    constructor <;> grind

variable {x y z : Word b} {a d : Nat} {c : Bool}

theorem shift (fit : SwitchLayer.Fits a d c x y)
    (len : b^z.length = d*d*b^y.length)
    (total : value z + bit (!c) + d*b^y.length*bit c =
      d*value y+d*bit (!c)+d*d*b^y.length*bit c) :
    b^z.length = a*d*b^x.length ∧
    mirrorSum x + a*d*bit c*b^x.length + bit c = value z + b^x.length := by
  obtain ⟨l,f⟩ := fit
  have t := bits c
  have m := congrArg (fun n => n*d) l
  have u := congrArg (fun n => n*bit c) l
  have v := congrArg (fun n => n*(d*bit c)) l
  constructor <;> grind

theorem outside {p q : PairBlock} {growth : Nat}
    (w : p.w = q.w)
    (high : p.x + p.ry b + 1 = growth*(q.x+bit c))
    (low : p.y + p.rx b = q.y + b^p.w*bit c)
    (len : b^z.length = growth*b^x.length)
    (f : mirrorSum x + growth*bit c*b^x.length + bit c = value z + b^x.length) :
    (p.wrap b (toSlice x)).val + (p.wrap b (toSlice x)).back =
    (q.wrap b (toSlice z)).val := by
  have scaled := congrArg (fun n => n*b^x.length*b^p.w) high
  unfold mirrorSum at f
  have center := congrArg (fun n => n*b^p.w) f
  simp only [PairBlock.wrap,toSlice,← w,len]
  grind

structure Row (b : Nat) where
  edge : PairBlock
  mid : Center b

def Row.ok (r : Row b) := r.edge.ok b ∧ r.edge.outer b
instance (r : Row b) : Decidable r.ok := by unfold Row.ok; infer_instance

def Row.low (r s : Row b) := r.mid.long && !s.mid.long
def Row.up (r s : Row b) := if s.low r then b else 1
def Row.gain (r s : Row b) := r.up s * down b (r.low s)

def Row.next (r s : Row b) : Prop :=
  r.edge.w = s.edge.w ∧ r.mid.width = s.mid.width ∧
  r.up s * s.mid.factor = down b (r.low s) * r.mid.factor ∧
  SwitchLayer.Fits (r.up s) (down b (r.low s)) s.mid.high r.mid.word s.mid.word ∧
  r.edge.x+r.edge.ry b+1 = r.gain s*(s.edge.x+bit s.mid.high) ∧
  r.edge.y+r.edge.rx b = s.edge.y+b^r.edge.w*bit s.mid.high

instance (r s : Row b) : Decidable (r.next s) := by
  unfold Row.next
  infer_instance

def Row.encode (r : Row b) (hb : 1 < b) (w : List Bool) :=
  r.edge.wrap b (toSlice (r.mid.body hb w))

def Row.num (r : Row b) (hb : 1 < b) (w : List Bool) := (r.encode hb w).val

variable {r s : Row b}

theorem numeral (hb : 1 < b) (ok : r.ok) (w : List Bool) :
    let z := r.num hb w
    0 < z ∧ (digits hb z).length = (r.encode hb w).len ∧
      digits hb z ≠ (digits hb z).reverse ∧ value (digits hb z) = (r.encode hb w).back :=
  RunShell.outside hb ok.1 ok.2 (x:=toSlice (r.mid.body hb w)) ⟨_,rfl,rfl,rfl⟩

theorem step (hb : 1 < b) (ok : r.ok) (go : r.next s) (w : List Bool) :
    add hb (r.num hb w) = s.num hb (push (r.low s) w) := by
  obtain ⟨h,same,mode,fit,high,low⟩ := go
  have mid := induction_code hb same mode fit w
  have t := extra hb s.mid (r.low s) w
  have e := shift mid t.1 t.2
  rw [add,(numeral hb ok w).2.2.2]
  exact outside h high low e.1 e.2

variable {ι : Type}
theorem every_code (hb : 1 < b) (phase : ι → Row b) (next : ι → ι)
    (good : ∀ i, (phase i).ok ∧ (phase i).next (phase (next i))) (i : ι) (w : List Bool) :
    Lychrel hb ((phase i).num hb w) := by
  refine ⟨(numeral hb (good i).1 w).1,?_⟩
  intro t
  induction t generalizing i w with
  | zero => exact (numeral hb (good i).1 w).2.2.1
  | succ t ih =>
    rw [iterate,step hb (good i).1 (good i).2]
    exact ih _ _

end SwitchStep

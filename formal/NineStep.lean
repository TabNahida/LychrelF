import PellLengths

/-! A finite state reads a pair from each end of a fixed-width decimal
word. Store six bits per addition. Bit 0 gives the carry from the low
end, bit 1 the carry required at the high end. The other four bits hold
zero, or one plus a pending digit when the addition increases the width.
Only the sufficient direction of the transition is needed for counting. -/
namespace Nine
open PellMiddle
open Coded (value mirrorSum)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {x y q t : Nat} {w : W}

def a (x : Nat) := x%2
def b (x : Nat) := x/2%2
def delay (x : Nat) := x/4%16
def digit (d : Nat) : D := ⟨d%10,by omega⟩
def saved (x : Nat) : W := if delay x=0 then [] else [digit (delay x-1)]

def frame (x : Nat) (w r : W) := ∃ v : W, v.length = w.length ∧
    mirrorSum w+a x = b x*scale w+value v ∧ r = saved x ++ v

def route : Nat → Nat → W → Prop
  | 0, _, w => value w = 0
  | t+1, x, w => ∃ r, frame x w r ∧ route t (x/64) r

def high (x y q : Nat) : D :=
  if delay x=0 then digit (q+b y) else digit (delay x-1)
def low (x q : Nat) : D := digit (q+a x)

def allowed (x y q : Nat) : Bool :=
  (a y == (q+a x)/10) && (b x == (q+b y)/10) &&
  (delay y == if delay x=0 then 0 else (q+b y)%10+1)

def link : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, q => q == 0
  | t+1, x, y, q => allowed x y q &&
      link t (x/64) (y/64) ((high x y q).val+(low x q).val)

private theorem delay_eq (e : allowed x y q = true) (v : W) :
    saved x ++ pad (digit (q+b y)) (low x q) v =
      pad (high x y q) (low x q) (saved y ++ v) := by
  simp only [allowed,Bool.and_eq_true,beq_iff_eq] at e
  have h := e.2
  by_cases z : delay x=0
  · simp [saved,high,h,z]
  · have r : delay y=(q+b y)%10+1 := by simpa [z] using h
    simp [saved,high,r,z,pad,digit]

theorem extend {r : W} (i j : D) (qij : q=i.val+j.val)
    (e : allowed x y q = true) (h : frame y w r) :
    frame x (pad i j w) (pad (high x y q) (low x q) r) := by
  obtain ⟨v,l,z,rfl⟩ := h
  refine ⟨pad (digit (q+b y)) (low x q) v, by simp [l], ?_, (delay_eq e _).symm⟩
  obtain ⟨u,vv⟩ := (show a y=(q+a x)/10 ∧ b x=(q+b y)/10 by
    simp only [allowed,Bool.and_eq_true,beq_iff_eq] at e; exact e.1)
  rw [both,← qij,val,show scale v = scale w by simp [scale,l],
      show scale (pad i j w) = scale w*100 by simp [scale,Nat.pow_add]]
  have c : b x*10*scale w+(q+b y)%10*scale w = (q+b y)*scale w := by
    rw [vv,← Nat.add_mul,Nat.div_add_mod']
  have d : a y*10+(q+a x)%10=q+a x := by rw [u,Nat.div_add_mod']
  rw [Nat.add_mul q (b y)] at c
  change (q*scale w+mirrorSum w)*10+q+a x =
    b x*(scale w*100)+(((q+b y)%10*scale w+value v)*10+(q+a x)%10)
  grind

theorem lift (i j : D) (qij : q=i.val+j.val) (e : link t x y q = true)
    (u : route t y w) : route t x (pad i j w) := by
  induction t generalizing x y q i j w with
  | zero =>
    simp only [link,beq_iff_eq] at e
    have l : i.val=0 := by omega
    have r : j.val=0 := by omega
    simp only [route] at u ⊢
    rw [val,l,r,u]; simp
  | succ t ih =>
    simp only [link,Bool.and_eq_true] at e
    obtain ⟨f,g⟩ := e
    obtain ⟨r,h,p⟩ := u
    exact ⟨_,extend i j qij f h,ih _ _ rfl g p⟩

end Nine

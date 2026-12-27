import PacketLift

/-! Twelve-digit shifts for arbitrary delays p>=3. Only the six
digits of the upper block are needed to follow the whole orbit. -/
namespace Packets.Cubic
open PowerCuts PowerCuts.Strip PowerBases Ordinary
set_option maxHeartbeats 5400000
set_option maxRecDepth 3800
variable {b s t z v w : Nat} {u f : List Nat}

def start (b s t : Nat) := [1,1,s,b-t-2,t,b-s-1]
def next (b s t : Nat) := [s+1,b-t,s+t+2,b-(s+t+2),t-1,b-s-2]
def body (b z v w : Nat) := [z,b-v,w-1,b-w,v-1,b-z]

def Ready (b : Nat) (u : List Nat) :=
  Head b u ∧ rev b (root b u) ≠ root b u

theorem ready (hb : 1<b) (v : allowed b u) (lead : 0<u.head?.getD 0)
    (diff : turn b u≠u) : Ready b u := by
  have p : Head b u := ⟨v,lead⟩
  refine ⟨p,?_⟩
  intro e
  have h := (same hb p (s:=tip 0) rfl).mp e
  have ht := validBar hb u.reverse
  have va : allowed b (turn b u) := ht
  have a (l : List Nat) : (asWord hb l).length=l.length := by simp [asWord]
  have eq : asWord hb (turn b u) = asWord hb u := by
    apply List.reverse_inj.mp
    apply same_digits hb
    · simp [a,turn]
    · change Coded.value _=Coded.value _
      rw [read_word hb va,read_word hb v]
      exact Int.ofNat_inj.mp h
  apply diff
  rw [← decode_word hb va,eq,decode_word hb v]

theorem link (hb : 1<b) (p : Head b u) (ok : allowed b f)
    (len : u.length=f.length) (k : Nat)
    (h : num b u+1+((b:Int)^u.length-num b u.reverse)=k*(num b f+1)) :
    orbit b (root b u) 1=k*root b f := by
  have q : allowed b u.reverse := by simpa [allowed] using p.valid
  have z := step hb p (s:=tip 0) rfl
  have c : (advance b u:Int)+1=k*(num b f+1) := by
    unfold advance turn
    rw [Int.natCast_add,Int.natCast_add]
    change num b u+num b (bar b u.reverse)+1+1=_
    rw [complement q,List.length_reverse]
    omega
  apply Int.ofNat_inj.mp
  rw [root,root,z,c,len,Int.mul_assoc]
  rw [Int.natCast_mul,factor hb ok]

local macro "digits6" : tactic =>
  `(tactic| (simp [start,next,body,num,PowerBases.read]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             grind -verbose))

theorem initial (hb : 1<b) (lo : 2≤t) (lt : t<s) (hi : 2*(s+t+2)+1<b) :
    Ready b (start b s t) := by
  apply ready hb
  · simp [start,allowed];omega
  · exact Nat.zero_lt_one
  · simp [start,turn,bar];omega

theorem second (hb : 1<b) (lo : 2≤t) (lt : t<s) (hi : 2*(s+t+2)+1<b) :
    Ready b (next b s t) := by
  apply ready hb
  · simp [next,allowed];omega
  · simp [next]
  · simp [next,turn,bar];omega

theorem middle (hb : 1<b) (lo : 0<v) (lt : v<z) (le : z<w) (hi : w<b) :
    Ready b (body b z v w) := by
  apply ready hb
  · simp [body,allowed];omega
  · simp [body];omega
  · simp [body,turn,bar];omega

theorem openStep (hb : 1<b) (lo : 2≤t) (lt : t<s) (hi : 2*(s+t+2)+1<b) :
    orbit b (root b (start b s t)) 1=root b (next b s t) := by
  rw [← Nat.one_mul (root b (next b s t))]
  apply link hb (initial hb lo lt hi).1 (second hb lo lt hi).1.valid rfl
  digits6

theorem enter (hb : 1<b) (lo : 2≤t) (lt : t<s) (hi : 2*(s+t+2)+1<b) :
    orbit b (root b (next b s t)) 1=root b (body b (2*s+3) (2*t) (2*(s+t+2)+1)) := by
  rw [← Nat.one_mul (root b (body b _ _ _))]
  apply link hb (second hb lo lt hi).1
    (middle hb (by omega : 0<2*t) (by omega : 2*t<2*s+3) (by omega) hi).1.valid rfl
  digits6

theorem double (hb : 1<b) (lo : 0<v) (lt : v<z) (le : z<w) (hi : 2*w<b) :
    orbit b (root b (body b z v w)) 1=root b (body b (2*z) (2*v) (2*w)) := by
  rw [← Nat.one_mul (root b (body b (2*z) (2*v) (2*w)))]
  apply link hb (middle hb lo lt le (by omega)).1
    (middle hb (by omega : 0<2*v) (by omega : 2*v<2*z) (by omega) hi).1.valid rfl
  digits6

theorem close (hb : 1<b) (lo : 2≤t) (lt : t<s) (hi : 2*(s+t+2)+1<b)
    (x : 2*z=b+1) (y : 2*v+s=b+1) (a : 2*w+t=2*b) :
    orbit b (root b (body b z v w)) 1=b*root b (start b s t) := by
  apply link hb (middle hb (by omega : 0<v) (by omega : v<z)
    (by omega : z<w) (by omega)).1 (initial hb lo lt hi).1.valid rfl
  simp [start,body,num,PowerBases.read]
  try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  repeat rw [Int.ofNat_sub (by omega)]
  try simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  rw [show (s:Int)=b+1-2*v by omega,show (t:Int)=2*b-2*w by omega,
    show (b:Int)=2*z-1 by omega]
  grind -verbose

#print axioms close
end Packets.Cubic

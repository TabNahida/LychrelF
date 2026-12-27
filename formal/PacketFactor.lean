import ShiftClock

/-! A complementary pair of blocks can be separated by any run of
maximal digits. Symmetric concatenations have the same scalar
factor before and after reversal, whether the unit digit vanishes or not. -/
namespace Packets
open PowerCuts PowerCuts.Strip PowerBases Ordinary
set_option maxHeartbeats 2000000
variable {b a x r : Nat} {u : List Nat} {s : Strip}

def part (b : Nat) (u : List Nat) (k : Nat) :=
  u ++ RadixShift.run b k ++ bar b u

def word (b : Nat) (u : List Nat) : Strip → List Nat
  | tip g => part b u g
  | add g h s => part b u g ++ blank h ++ word b u s

def span (a : Nat) : Strip → Nat
  | tip g => a+g+a
  | add g h s => a+g+a+h+span a s

def scale (b a : Nat) : Strip → Int
  | tip g => (b:Int)^g*b^a-1
  | add g h s => ((b:Int)^g*b^a-1)*b^h*b^(span a s)+scale b a s

def seed (b : Nat) (u : List Nat) (s : Strip) := PowerBases.read b (word b u s)
def root (b : Nat) (u : List Nat) := seed b u (tip 0)

structure Head (b : Nat) (u : List Nat) : Prop where
  valid : allowed b u
  lead : 0 < u.head?.getD 0

theorem Head.nonempty (p : Head b u) : 0 < u.length := by
  have := p.lead
  cases u <;> simp_all

theorem Head.range (hb : 1<b) (p : Head b u) :
    0 < PowerBases.read b u ∧ PowerBases.read b u < b^u.length := by
  obtain ⟨pos,w,_⟩ := canonical hb p.valid p.lead
  rw [width_eq hb] at w
  have t := Middle.within hb (PowerBases.read b u)
  unfold Middle.width at t
  rw [w] at t
  exact ⟨pos,t⟩

theorem Head.word (hb : 1<b) (p : Head b u) (s : Strip) : Head b (Packets.word b u s) := by
  constructor
  · induction s <;> simp_all [Packets.word,part,joint,p.valid,validRun hb,validBar hb,validBlank hb]
  · have h := p.lead
    cases s <;> cases u <;> simp_all [Packets.word,part]

theorem length (b : Nat) (u : List Nat) (s : Strip) :
    (word b u s).length = span u.length s := by
  induction s <;> simp_all [word,part,span,RadixShift.size,Nat.add_assoc]

theorem joined (b : Nat) (u : List Nat) (g h : Nat) (s : Strip) :
    word b u (s.put h g) = word b u s ++ blank h ++ part b u g := by
  induction s <;> simp_all [put,word,List.append_assoc]

def turn (b : Nat) (u : List Nat) := bar b u.reverse

theorem backwards (v : allowed b u) (s : Strip) :
    (word b u s).reverse = word b (turn b u) s.flip := by
  have h (k : Nat) : (part b u k).reverse = part b (turn b u) k := by
    simp [part,turn,turnBar,twiceTurn v,RadixShift.symmRun]
  induction s with
  | tip g => exact h _
  | add g k s ih =>
    rw [word,Strip.flip,joined,List.reverse_append,List.reverse_append,h,ih]
    simp [blank]

theorem single (hb : 1<b) (v : allowed b u) (k : Nat) :
    num b (part b u k)=(num b u+1)*((b:Int)^k*b^u.length-1) := by
  simp only [part,cat,lenBar,RadixShift.size,maxValue hb,complement v]
  grind -verbose

theorem factor (hb : 1<b) (v : allowed b u) (s : Strip) :
    (seed b u s:Int)=(num b u+1)*scale b u.length s := by
  change num b (word b u s)=_
  induction s with
  | tip g => exact single hb v g
  | add g k s ih =>
    simp only [word,cat,lenBlank,length,zeroValue,single hb v,scale,ih]
    grind -verbose

theorem mirror (hb : 1<b) (p : Head b u) (sym : s.flip=s) :
    (rev b (seed b u s):Int)=(num b (turn b u)+1)*scale b u.length s := by
  have q := p.word hb s
  have z := (canonical hb q.valid q.lead).2.2.2
  rw [seed,z,backwards p.valid,sym]
  simpa only [seed,turn,lenBar,List.length_reverse] using
    factor hb (validBar hb u.reverse) s

theorem positive (hb : 1<b) (p : Head b u) (s : Strip) :
    0 < scale b u.length s := by
  have h : 0 < (seed b u s:Int) := by
    have := ((p.word hb s).range hb).1
    unfold seed
    omega
  rw [factor hb p.valid] at h
  have g : 0 < num b u+1 := by unfold num;omega
  by_cases d : 0 < scale b u.length s
  · exact d
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt g) (show scale b u.length s ≤ 0 by omega)
  omega

theorem basic (hb : 1<b) (p : Head b u) :
    (root b u:Int)=(num b u+1)*((b:Int)^u.length-1) := by
  simpa only [root,scale,Int.pow_zero,Int.one_mul] using factor hb p.valid (tip 0)

theorem extent (hb : 1<b) (p : Head b u) (s : Strip) :
    0 < seed b u s ∧ width b (seed b u s)=span u.length s := by
  have h := p.word hb s
  obtain ⟨pos,w,_⟩ := canonical hb h.valid h.lead
  exact ⟨pos,w.trans (length b u s)⟩

#print axioms factor
#print axioms mirror
end Packets

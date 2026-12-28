import DecimalFibonacci
import ImagePairs

/-!
Split off a pair of decimal columns in a fixed-width predecessor.
The outside state records the high carry sent towards the left and
the low carry arriving from the right.
-/
namespace DecimalAncestor
open Coded ImagePairs
set_option maxHeartbeats 1500000
abbrev W := Word 10
abbrev D := Fin 10

inductive Cut where
  | a | b | c | d
  deriving DecidableEq, Repr

def Cut.hi : Cut → Nat
  | .a | .d => 0
  | .b | .c => 1

def Cut.lo : Cut → Nat
  | .a | .c => 0
  | .b | .d => 1

theorem Cut.bits (s : Cut) : s.hi ≤ 1 ∧ s.lo ≤ 1 := by cases s <;> decide

theorem make {a b : Nat} (h : a ≤ 1) (l : b ≤ 1) :
    ∃ s : Cut, s.hi = a ∧ s.lo = b := by
  rcases Nat.eq_zero_or_pos a with h|h
  · rcases Nat.eq_zero_or_pos b with l|l
    · exact ⟨.a,h.symm,l.symm⟩
    · exact ⟨.d,h.symm,show 1=b by omega⟩
  · rcases Nat.eq_zero_or_pos b with l|l
    · exact ⟨.c,show 1=a by omega,l.symm⟩
    · exact ⟨.b,show 1=a by omega,show 1=b by omega⟩

def Arrives (s : Cut) (w : W) :=
  ∃ z : W, z.length = w.length ∧ mirrorSum z + s.lo = s.hi*10^w.length + value w

def Column (s t : Cut) (r x y : Nat) :=
  r ≤ 18 ∧ r + t.hi = 10*s.hi + x ∧ r + s.lo = 10*t.lo + y

theorem wrapped (x y : D) (w : W) :
    value (wrap x w y) = 10*(x.val*10^w.length + value w) + y.val := by
  have one (a : D) : value [a] = a.val := by simp [value,fromLow]
  change value (([x] ++ w) ++ [y]) = _
  rw [value_append,value_append,one,one]
  simp only [List.length_singleton,Nat.pow_one]
  omega

theorem stepEquation (x y a b : D) (w z : W) (s : Cut) (len : z.length=w.length) :
    mirrorSum (wrap a z b) + s.lo = s.hi*10^(wrap x w y).length + value (wrap x w y) ↔
    let r := a.val+b.val
    let m := 10^w.length
    r+s.lo+10*(r*m+mirrorSum z) = y.val+10*((10*s.hi+x.val)*m+value w) := by
  have width : (wrap x w y).length = w.length+2 := by simp [wrap]
  rw [sum,wrapped,len,width,Nat.pow_add]
  dsimp [layer]
  rw [Nat.add_mul (10*s.hi), Nat.mul_assoc 10, ← Nat.mul_assoc s.hi]
  omega

theorem peelStep {s : Cut} {x y : D} {w : W} (u : Arrives s (wrap x w y)) :
    ∃ t r, Column s t r x.val y.val ∧ Arrives t w := by
  obtain ⟨z,len,eq⟩ := u
  obtain ⟨a,b,v,wz,vlen⟩ := peel (n:=w.length) (w:=z) (by rw [len];simp [wrap])
  subst z
  rw [stepEquation x y a b w v s vlen] at eq
  let r := a.val+b.val
  let M := 10^w.length
  change r+s.lo+10*(r*M+mirrorSum v) = y.val+10*((10*s.hi+x.val)*M+value w) at eq
  have h := s.bits
  have size : r ≤ 18 := by unfold r;omega
  obtain ⟨c,cl,low⟩ : ∃ c : Nat, c ≤ 1 ∧ r+s.lo = 10*c+y.val := by
    by_cases a : r+s.lo < 10
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
  have rule : r*M+mirrorSum v+c = (10*s.hi+x.val)*M+value w := by omega
  have top : value w < M := EndpointGrowth.word_bound (by decide) w
  have rest : mirrorSum v+c < 2*M := by
    have l := EndpointGrowth.word_bound (by decide : 1 < 10) v
    have r' := EndpointGrowth.word_bound (by decide : 1 < 10) v.reverse
    rw [List.length_reverse,vlen] at r'
    rw [vlen] at l
    unfold M mirrorSum
    omega
  have above : r ≤ 10*s.hi+x.val := by
    apply Classical.byContradiction
    intro h
    have z := Nat.mul_le_mul_right M (show 10*s.hi+x.val+1 ≤ r by omega)
    rw [Nat.add_mul,Nat.one_mul] at z
    omega
  have below : 10*s.hi+x.val ≤ r+1 := by
    apply Classical.byContradiction
    intro h
    have z := Nat.mul_le_mul_right M (show r+2 ≤ 10*s.hi+x.val by omega)
    rw [Nat.add_mul] at z
    omega
  obtain ⟨t,th,tl⟩ := make (a:=10*s.hi+x.val-r) (by omega) cl
  have step : r+t.hi = 10*s.hi+x.val := by omega
  rw [← step, Nat.add_mul r t.hi] at rule
  unfold M at rule
  exact ⟨t,r,⟨size,step,by omega⟩,v,vlen,by rw [tl];omega⟩

theorem buildStep {s t : Cut} {x y : D} {r : Nat} {w : W}
    (edge : Column s t r x.val y.val) (rest : Arrives t w) :
    ∃ z : W, z.length = (wrap x w y).length ∧
      mirrorSum z + s.lo = s.hi*10^(wrap x w y).length + value (wrap x w y) ∧
      (0 < r → 0 < lead z) := by
  obtain ⟨v,len,eq⟩ := rest
  obtain ⟨bound,high,low⟩ := edge
  let a : D := ⟨min 9 r,by omega⟩
  let b : D := ⟨r-9,by omega⟩
  have s' : a.val+b.val=r := by dsimp [a,b];omega
  refine ⟨wrap a v b,by simp [wrap,len],?_,?_⟩
  · rw [stepEquation x y a b w v s len]
    dsimp only
    rw [s',← high,Nat.add_mul]
    omega
  · intro p
    change 0 < min 9 r
    omega

#print axioms peelStep
#print axioms buildStep
end DecimalAncestor

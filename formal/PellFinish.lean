import PellCut

/-! Arithmetic inside the possible outer blocks, with no limit on the
width of the words between them. -/
namespace PellFinish
open Coded (Word digits value fromLow lead mirrorSum)
open PellFront (T)
open PellMiddle (W D scale)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {a b e : Nat}

theorem boxed (p q v : W) (h : 0 < lead p) :
    T ((value p*scale v+value v)*10^q.length+value q) =
      (value p*scale v+value v)*10^q.length+value q+
      ((value q.reverse*scale v+value v.reverse)*10^p.length+value p.reverse) := by
  let w := (p ++ v) ++ q
  have z : value w = (value p*scale v+value v)*10^q.length+value q := by
    unfold w
    rw [Coded.value_append,Coded.value_append]
    rfl
  have l : 0 < lead w := Coded.lead_append _ _ (Coded.lead_append _ _ h)
  have r : Ordinary.rev 10 (value w) = value w.reverse := by
    rw [Ordinary.reversal PellMiddle.ten,(Coded.correct PellMiddle.ten _ l).2]
  have k : value w.reverse =
      (value q.reverse*scale v+value v.reverse)*10^p.length+value p.reverse := by
    unfold w
    rw [List.reverse_append,List.reverse_append,← List.append_assoc,Coded.value_append,
        Coded.value_append,List.length_reverse,List.length_reverse]
    rfl
  rw [z,k] at r
  exact congrArg (fun y => (value p*scale v+value v)*10^q.length+value q+y) r

private theorem one (v : W) (pos : 0 < v.length) :
    value v+10*value v.reverse = scale v+1 ↔ value v=1 := by
  have r : 0 < v.reverse.length := by simpa
  have h : v = v.reverse.reverse := by simp
  generalize v.reverse = u at h r ⊢
  rw [h]
  cases u with
  | nil => simp at r
  | cons i w =>
    have c : value (i::w) = i.val*10^w.length+value w := by
      rw [show i::w = [i]++w by rfl,Coded.value_append]
      rfl
    rw [show value (i::w).reverse = i.val+10*fromLow w by simp [value,fromLow],
        c,scale,List.length_reverse,List.length_cons,Nat.pow_succ]
    constructor
    · intro e
      have f : i.val=1 := by omega
      simp only [f,Nat.one_mul] at e ⊢
      omega
    · intro e
      have f : i.val=1 := by omega
      have g : fromLow w = 0 := by omega
      have z := EndpointGrowth.zero_digits PellMiddle.ten w.reverse (by simpa [value] using g)
      rw [f,Nat.one_mul,show value w = 0 from z]
      omega

private theorem parts (u : W) (ok : e ≤ 1) :
    ∃ d : Nat, d ≤ 1 ∧ ∃ v : W, v.length = u.length ∧
      mirrorSum u + e = d*scale u+value v := by
  let z := mirrorSum u+e
  have lim : z < 2*scale u := by have := PellMiddle.small u; unfold z; omega
  have nz := PellMiddle.size u
  obtain ⟨w,l,s⟩ := EndpointGrowth.fixed_width PellMiddle.ten u.length (z%scale u)
    (Nat.mod_lt _ nz)
  refine ⟨z/scale u,Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul nz).mpr lim),w,l,?_⟩
  rw [s]
  exact (Nat.div_add_mod' z (scale u)).symm

def Equation (a b e d : Nat) := ∀ v : W,
    T (((a+d)*scale v+value v)*1000+b) + e*1000*(scale v+1) =
      7436*(1000*scale v+1)+1000*(value v+10*value v.reverse+d*(scale v+1))

theorem finish (u : W) (pos : 0 < u.length) (bit : e ≤ 1)
    (left : Equation a b e 0) (right : Equation a b e 1) :
    T ((a*scale u+(mirrorSum u+e))*1000+b) = 7436*(1000*scale u+1) ↔
    mirrorSum u = 0 ∨ (e=1 ∧ mirrorSum u+1=scale u) := by
  obtain ⟨d,hd,v,len,z⟩ := parts u bit
  have eq := one v (by omega)
  have nz := PellMiddle.size u
  have sc : scale v = scale u := by simp [scale,len]
  have sv : value v < scale u := by rw [← sc]; exact EndpointGrowth.word_bound PellMiddle.ten v
  have a0 : value v=0 → value v.reverse=0 := by
    intro h
    rw [value,List.reverse_reverse]
    exact EndpointGrowth.zero_digits PellMiddle.ten v h
  rw [z,← Nat.add_assoc,← Nat.add_mul,← sc]
  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl <;>
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · have t := left v
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at *
    omega
  · have t := left v
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.one_mul] at *
    omega
  · have t := right v
    simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at *
    omega
  · have t := right v
    simp only [Nat.one_mul] at *
    constructor
    · intro ok
      right
      exact ⟨trivial,by omega⟩
    · intro ok
      have f : value v = 0 := by omega
      have g := a0 f
      omega

def NarrowEquation (d : Nat) := ∀ v : W,
    T (((3772+d)*scale v+value v)*10000+3663) + (10000*scale v+1000) =
      7436*(10000*scale v+1)+10000*mirrorSum v+d*(10000*scale v+1000)

theorem narrow (u : W) (left : NarrowEquation 0) (right : NarrowEquation 1) :
    T ((3772*scale u+(mirrorSum u+1))*10000+3663) = 7436*(10000*scale u+1) ↔
    mirrorSum u+1=scale u := by
  obtain ⟨d,hd,v,len,z⟩ := parts u (Nat.le_refl 1)
  have sc : scale v = scale u := by simp [scale,len]
  rw [z,← Nat.add_assoc,← Nat.add_mul,← sc]
  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
  · have t := left v
    have sv : value v < scale u := by rw [← sc]; exact EndpointGrowth.word_bound PellMiddle.ten v
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at *
    omega
  · have t := right v
    simp only [Nat.one_mul] at *
    unfold mirrorSum at t
    constructor
    · intro e; omega
    · intro e
      have f : value v=0 := by omega
      have g : value v.reverse=0 := by rw [value,List.reverse_reverse]; exact EndpointGrowth.zero_digits PellMiddle.ten v f
      omega

end PellFinish

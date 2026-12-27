import SlowRegime

/-! Bounded excess over the minimum growth rate is an eventual exact
    schedule. Otherwise the excess tends to infinity in all residues. -/
namespace Slow
open Shift Middle
set_option maxHeartbeats 2800000
variable {b r x t : Nat} {hb : 1<b}

def BoundedRate (hb : 1<b) (r x : Nat) :=
  ∃ C, ∀ t, width hb (atTime b x t)*(r+1)≤t+C

def Excess (hb : 1<b) (r x : Nat) :=
  ∀ C, ∃ t, ∀ s, t≤s → s+C<width hb (atTime b x s)*(r+1)

theorem maximum (f : Nat → Nat) (c : Nat) (u : ∀ t, f t≤c) : ∃ i, ∀ t, f t≤f i := by
  induction c with
  | zero => exact ⟨0,fun t => Nat.le_trans (u t) (Nat.zero_le _)⟩
  | succ c ih =>
    by_cases a : ∃ i, f i=c+1
    · obtain ⟨i,g⟩ := a
      exact ⟨i,fun t => by rw [g];exact u t⟩
    apply ih;intro t
    have h : f t≠c+1 := fun e => a ⟨t,e⟩
    have := u t
    omega

theorem cost (hb : 1<b) (pow : 2^r=b) (p : 0<x) (s : Nat) :
    width hb x*(r+1)+s ≤ width hb (atTime b x s)*(r+1)+r := by
  have u := Nat.div_add_mod s (r+1)
  rw [Nat.mul_comm] at u
  have f : s%(r+1)<r+1 := Nat.mod_lt s (by omega)
  have h := Nat.le_trans (growth hb (Nat.le_of_eq pow.symm) p (s/(r+1)))
    (mono hb x (show s/(r+1)*(r+1)≤s by omega))
  have d := Nat.mul_le_mul_right (r+1) h
  rw [Nat.add_mul] at d
  omega

theorem dichotomy (hb : 1<b) (pow : 2^r=b) (p : 0<x) :
    BoundedRate hb r x ∨ Excess hb r x := by
  by_cases h : BoundedRate hb r x
  · exact Or.inl h
  right;intro C
  have a : ∃ t, t+(C+r)<width hb (atTime b x t)*(r+1) := by
    apply Classical.byContradiction;intro bad
    exact h ⟨C+r,fun t => Nat.le_of_not_lt (fun u => bad ⟨t,u⟩)⟩
  obtain ⟨t,e⟩ := a
  refine ⟨t,fun s d => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le d
  have g := cost hb pow (pos (b:=b) p t) i
  rw [←sum] at g
  omega

theorem BoundedRate.tail (a : BoundedRate hb r x) (pow : 2^r=b) (p : 0<x) :
    ∃ t, Regime hb r (atTime b x t) := by
  obtain ⟨C,e⟩ := a
  let T := 4*(r+1)
  let f s := width hb (atTime b x (T+s))*(r+1)-(T+s)
  obtain ⟨i,q⟩ := maximum f C (fun s => by have := e (T+s);unfold f;omega)
  let y := atTime b x (T+i)
  have d : T+i≤width hb y*(r+1) := by
    have g := cost hb pow p (T+i)
    have m := Nat.mul_le_mul_right (r+1) (show 1≤width hb x from nonempty hb p)
    rw [Nat.one_mul] at m
    unfold y;omega
  have wide : 4≤width hb y := by
    have l := growth hb (Nat.le_of_eq pow.symm) p 4
    exact Nat.le_trans (by omega : 4≤width hb x+4)
      (Nat.le_trans l (mono hb x (Nat.le_add_right T i)))
  refine ⟨T+i,wide,fun j => ?_⟩
  let z := sample b r y j
  have lo : width hb y+j≤width hb z :=
    growth hb (Nat.le_of_eq pow.symm) (pos p _) j
  have high : width hb (atTime b z r)≤width hb y+j := by
    have m := q (i+j*(r+1)+r)
    unfold f at m
    rw [← Nat.add_assoc,←Nat.add_assoc T i,sum,sum b x (T+i)] at m
    apply Nat.le_of_not_lt
    intro bad
    have n := Nat.mul_le_mul_right (r+1) (show width hb y+j+1≤width hb (atTime b z r) from bad)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at n
    unfold z sample y at n
    unfold y at d
    omega
  exact Nat.le_antisymm (Nat.le_trans high lo) (mono hb z (Nat.zero_le r))

theorem rate (hb : 1<b) (pow : 2^r=b) (p : 0<x) :
    BoundedRate hb r x ↔ ∃ t, Regime hb r (atTime b x t) := by
  refine ⟨fun a => a.tail pow p,?_⟩
  rintro ⟨t,h⟩
  let y := atTime b x t
  refine ⟨(width hb y+1)*(r+1),fun s => ?_⟩
  let j := s/(r+1)+1
  have q := Nat.div_add_mod s (r+1)
  rw [Nat.mul_comm] at q
  have d : s%(r+1)<r+1 := Nat.mod_lt s (by omega)
  have z : j*(r+1)=s/(r+1)*(r+1)+(r+1) := Nat.succ_mul _ _
  have m := mono hb x (show s≤t+j*(r+1) by omega)
  rw [sum] at m
  have l := Nat.le_trans m (Nat.le_of_eq (h.size pow j))
  have n := Nat.mul_le_mul_right (r+1) l
  rw [Nat.add_mul] at n
  rw [Nat.add_mul,Nat.one_mul]
  unfold y
  omega

#print axioms rate
#print axioms dichotomy
end Slow

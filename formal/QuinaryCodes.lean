import QuinaryLetters

/-! Exact coincidences of switched words in base five. -/
namespace QuinaryCodes
open Coded SwitchLayer SwitchStep SwitchRead SwitchOrbits SwitchCount SwitchRange QuinaryLetters
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

theorem hb : 1 < 5 := by decide
def slot (t : Nat) : Fin 22 := ⟨t%22, Nat.mod_lt _ (by decide)⟩
def rowsAt (t : Nat) := phase (slot t)
def seed (x : List Bool) := (rowsAt 0).num hb x

theorem next (t : Nat) : slot (t+1) = slot t+1 := by
  apply Fin.ext
  change (t+1)%22 = (t%22+1)%22
  omega

theorem good : Good rowsAt := by
  intro t
  rw [rowsAt,rowsAt,next]
  exact ⟨(valid _).1,(valid _).2.1⟩

theorem widths : depth (rowsAt 0) = 1773 ∧ (rowsAt 0).mid.width = 57 :=
  ⟨first.1,first.2.1⟩

theorem every (x : List Bool) : Lychrel hb (seed x) := avoid hb good x

theorem marker (x : List Bool) (t : Nat) : iterate hb (seed x) t % 25 = 15 ↔ t%22 = 0 := by
  rw [seed,trace hb good,Row.num,Row.encode]
  obtain ⟨le,eq,_⟩ := (valid (slot t)).2.2
  exact (congrArg (· = 15) (RunShell.last_digits le 5 _)).to_iff.trans eq

theorem growth (t : Nat) : pads rowsAt t = 5*(t/22)+extras (slot t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pads,ih,rowsAt,rowsAt,next,Nat.add_assoc,(valid _).2.2.2.2]
    change _ + (_ + if t%22 = 21 then 5 else 0) = _
    split <;> omega

theorem rounds (x : List Bool) (t : Nat) :
    iterate hb (seed x) (22*t) = seed (expand (5*t) x) := by
  rw [seed,trace hb good,growth,rowsAt,
      show slot (22*t) = 0 from Fin.ext (by change 22*t%22=0; omega),
      show 22*t/22=t by omega]
  rfl

theorem pad_add (n m : Nat) (x : List Bool) :
    expand (n+m) x = expand n (expand m x) := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [expand,List.replicate_succ,List.cons_append] at ih ⊢
    exact congrArg (false::·) ih

theorem collision (x y : List Bool) (t s : Nat) :
    iterate hb (seed x) t = iterate hb (seed y) s ↔
    t%22 = s%22 ∧ expand (5*(t/22)) x = expand (5*(s/22)) y := by
  constructor
  · intro eq
    have again : iterate hb (seed x) (t+21*t) = iterate hb (seed y) (s+21*t) := by
      rw [iterate_sum,iterate_sum hb (seed y),eq]
    have v := (marker y (s+21*t)).mp (by rw [← again,marker];omega)
    have rem : t%22 = s%22 := by omega
    let a := t-t/22
    rw [show t+21*t = 22*(a+t/22) by unfold a; omega,
        show s+21*t = 22*(a+s/22) by unfold a; omega,rounds,rounds,
        Nat.mul_add,Nat.mul_add 5 a,pad_add,pad_add (5*a) (5*(s/22))] at again
    have l : (rowsAt 0).mid.long = true := first.2.2.1
    have pos : 0 < (rowsAt 0).mid.word.length := by
      have h : (rowsAt 0).mid.word.length = 57 := first.2.2.2
      omega
    have same := read hb (good 0).1 l pos again
    exact ⟨rem,List.append_cancel_left same⟩
  · rintro ⟨rem,h⟩
    have tt := iterate_sum hb (seed x) (22*(t/22)) (t%22)
    have ss := iterate_sum hb (seed y) (22*(s/22)) (s%22)
    rw [show 22*(t/22)+t%22=t by omega,rounds,rem,h] at tt
    rw [show 22*(s/22)+s%22=s by omega,rounds] at ss
    exact tt.trans ss.symm

theorem rigid : Rigid hb rowsAt 5 := by
  rintro x y ⟨t,s,eq⟩
  have e := congrArg (weight (rowsAt 0).mid.width) ((collision x y t s).mp eq).2
  simp only [expand,weight_add,weight_zeros] at e
  omega

-- Phase 21 is one digit shorter. Its last step is H, so there is
-- no additional zero to undo, even at the beginning of a switch.
def prior (t : Nat) := rowsAt (21+t)

theorem prior_good : Good prior := fun t => good (21+t)

theorem earlier (x : List Bool) : add hb ((prior 0).num hb x) = seed x := by
  rw [SwitchStep.step hb (prior_good 0).1 (prior_good 0).2]
  rfl

theorem prior_rigid : Rigid hb prior 5 := by
  rintro x y ⟨t,s,eq⟩
  have h := congrArg (fun n => iterate hb n 1) eq
  simp only [← iterate_sum] at h
  simp only [iterate,earlier] at h
  exact rigid x y ⟨t,s,h⟩

theorem many (D : Nat) (h : 1772 ≤ D) : Many hb D (total 57 ((D-1772)/2) 5) := by
  have wd : depth (prior 0) = 1772 ∧ (prior 0).mid.width = 57 := by decide +kernel
  rw [← wd.2]
  exact many_residues hb prior_good (by rw [wd.2];decide) (by rw [wd.1];omega) prior_rigid

theorem digits3000 : Many hb 3000 100017707001094 := by
  have e : total 57 614 5 = 100017707001094 := by decide +kernel
  rw [← e]
  exact many 3000 (by decide)

theorem digits10000 :
    Many hb 10000
    2578216836760187516292277665838083980576999834372932801866365689691131600142388886101203234217 := by
  have e : total 57 4114 5 =
      2578216836760187516292277665838083980576999834372932801866365689691131600142388886101203234217 :=
    by decide +kernel
  rw [← e]
  exact many 10000 (by decide)

#print axioms collision
#print axioms many
#print axioms digits10000

end QuinaryCodes

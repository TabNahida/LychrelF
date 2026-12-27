import SevenShift

/-! For each delay one and the same base realizes every width at
least seven with nonzero units and no palindrome before the shift. -/
namespace SmallShift
open Ordinary PowerBases PowerCuts
set_option maxHeartbeats 3500000
variable {b m q p d : Nat}

def familyBase (m : Nat) := m*(3*m)+3*m/2-1
def familyWord (b q d : Nat) :=
  if d=7 then Seven.start b q else Long.start b q (d-8)

theorem shape (hb : 1<b) (lo : 6≤q) (big : 2*q≤b) (size : 7≤d) :
    let w := familyWord b q d
    allowed b w ∧ 0<w.head?.getD 0 ∧ w.length=d ∧ value b w % b=q := by
  have last (xs : List Nat) : value b (xs++[q]) % b=q := by
    rw [value,RadixShift.readAppend]
    simp only [List.length_cons,List.length_nil,PowerBases.read,
      Nat.pow_zero,Nat.mul_one,Nat.add_zero]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (show q<b by omega)]
  dsimp only [familyWord]
  split
  · refine ⟨by simp [Seven.start,allowed];omega,by simp [Seven.start],?_,?_⟩
    · simp [Seven.start];omega
    · exact last [1,0,q-1,b-2*q,2*q-2,b-2*q]
  · refine ⟨by rw [Long.start,Long.good hb];omega,by rw [Long.start,Long.head];omega,?_,?_⟩
    · simp [Long.start,Long.both,RadixShift.run];omega
    · have h := last ([1,1,q-1,b-q-1]++RadixShift.run b (d-8)++[b-2,b-2,b-q])
      simpa only [Long.start,Long.both,List.append_assoc,List.cons_append,List.nil_append] using h

theorem scale (j : Nat) :
    let m := 2^(j+2)
    let q := 3*m
    12*2^j=q ∧ 12≤q ∧ 2*q≤familyBase m ∧
    2*((2*q+3)*2^j)=familyBase m+1 := by
  let m := 2^(j+2)
  have eq : m=4*2^j := by unfold m;rw [Nat.pow_add];grind -verbose
  have ge : 4≤m := by have := Nat.two_pow_pos j;omega
  have hi := Nat.mul_le_mul_right (3*m) ge
  have q : 2*((2*(3*m)+3)*2^j)=m*(3*m)+6*2^j := by rw [eq];grind -verbose
  change 12*2^j=3*m ∧ 12≤3*m ∧ 2*(3*m)≤familyBase m ∧ 2*((2*(3*m)+3)*2^j)=familyBase m+1
  unfold familyBase
  omega

theorem wide (r : Nat) (size : 7≤d) :
    let m := 2^(r+1)
    let b := familyBase m
    let x := value b (familyWord b (3*m) d)
    1<b ∧ avoids b x (r+2) ∧ width b x=d ∧ x%b=3*m := by
  let m := 2^(r+1)
  let b := familyBase m
  let w := familyWord b (3*m) d
  have bounds : 6≤3*m ∧ 2*(3*m)≤b := by
    unfold b m
    cases r with
    | zero => decide
    | succ j =>
      have t := scale j
      exact ⟨Nat.le_trans (by decide : 6≤12) t.2.1,t.2.2.1⟩
  have hb : 1<b := by omega
  obtain ⟨ok,h,len,unit⟩ := shape hb bounds.1 bounds.2 size
  obtain ⟨pos,sz,_⟩ := canonical hb ok h
  have build (i : Nat) (hb : 1<familyBase (2^(i+1))) :
      segment hb (value (familyBase (2^(i+1))) (familyWord (familyBase (2^(i+1))) (3*2^(i+1)) d))
        (i+2) (familyBase (2^(i+1))*value (familyBase (2^(i+1)))
        (familyWord (familyBase (2^(i+1))) (3*2^(i+1)) d)) := by
    unfold familyWord
    split
    · cases i with
      | zero => exact Seven.two (by decide)
      | succ j =>
        have t := scale j
        exact Seven.result hb t.2.1 t.2.2.2 t.1
    · cases i with
      | zero => exact Long.tiny _ (by decide)
      | succ j =>
        have t := scale j
        exact Long.result hb (Nat.le_trans (by decide : 6≤12) t.2.1) t.2.2.2 t.1 _
  have path := build r hb
  refine ⟨hb,⟨pos,?_,?_⟩,sz.trans len,unit⟩
  · rw [orbit_eq hb];exact path.1
  · intro i l
    rw [orbit_eq hb]
    exact Ne.symm (path.2 i l)

theorem minimumNonzero (r d : Nat) :
    (∃ b x, 1<b ∧ avoids b x (r+2) ∧ width b x=d ∧ x%b≠0) ↔ 7≤d := by
  constructor
  · rintro ⟨b,x,hb,h,wd,nz⟩
    have lo := atLeastSix hb (by omega : 0<r+1) h
    by_cases eq : width b x=6
    · have f := (extremal hb (by omega : 0<r+1)).mp ⟨h,eq⟩
      rw [f.2,Nat.mul_mod_right] at nz
      contradiction
    omega
  · intro size
    have f := wide r size
    have pos := Nat.two_pow_pos (r+1)
    exact ⟨_,_,f.1,f.2.1,f.2.2.1,by rw [f.2.2.2];omega⟩

#print axioms wide
#print axioms minimumNonzero
end SmallShift

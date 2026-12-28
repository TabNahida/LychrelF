import DecimalLengths

/-!
The 51-step return with a palindrome at time 12 (time 34 for width 68).
Widths up to 151 are checked in DecimalReturn51Table. A two-copy orbit
then supplies every width from 152 on.
-/
namespace DecimalReturn51
open EndAgreement
open DecimalLengths (twin duplicate commute pad orbit_add)
set_option maxHeartbeats 0
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024

def mark (n : Nat) : Nat := if n = 68 then 34 else 12

def Example (n x : Nat) : Prop :=
  (10^(n-1) ≤ x ∧ x < 10^n) ∧
  Ordinary.orbit 10 x (mark n) = Ordinary.rev 10 (Ordinary.orbit 10 x (mark n)) ∧
  Agree (by decide : 1 < 10) 28 x (Ordinary.orbit 10 x 51)

abbrev Row := Nat × Nat × Nat

def high (n : Nat) := if n = 68 then 1052645943210936033946910329 else 2957837048499831278065366383
def low (n : Nat) := if n = 68 then 32910738341629112348457150 else 4926625609712479048506387582
def numeral (n m u : Nat) := (high n*10^m+u)*10^28 + low n
def widths : List Nat := [67, 67, 68, 69, 69, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 72, 73, 74, 74, 74, 74, 75, 75, 75, 75, 75, 76, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 80, 81, 82, 82, 82, 82, 83, 83, 83, 83, 84, 85, 85]
def offsets (n : Nat) : List Nat :=
  if n = 68 then [68, 68, 68, 68, 69, 69, 69, 69, 69, 70, 71, 72, 72, 72, 72, 73, 73, 73, 73, 74, 75, 75, 75, 75, 76, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 80, 81, 82, 82, 82, 82, 83, 83, 83, 83, 83, 84, 85]
  else widths.map (fun w => w + (n-67))
def before (n : Nat) := (offsets n).take (mark n)
def after (n : Nat) := (offsets n).drop (mark n+1)

def valid (n : Nat) (r : Row) : Bool :=
  let x := numeral n (n-56) r.1
  let y := r.2.1
  decide (10^(n-1) ≤ x ∧ x < 10^n ∧ r.1 < 10^(n-56) ∧ r.2.2 < 10^(n-38) ∧
    march 10 8 x (before n) = some y ∧
    march 10 8 y [if n = 68 then 79 else n+4] = some (y+y) ∧
    march 10 8 (y+y) (after n) = some (numeral n (n-38) r.2.2))

theorem sound_row {n : Nat} {r : Row} (hv : valid n r = true) :
    Example n (numeral n (n-56) r.1) := by
  simp only [valid, decide_eq_true_eq] at hv
  obtain ⟨b,c,d,e,p,q,h⟩ := hv
  let x := numeral n (n-56) r.1
  let y := r.2.1
  have len : (offsets n).length = 51 := by
    by_cases hn : n = 68 <;> simp [offsets,hn,widths]
  have a : (before n).length = mark n := by
    rw [before, List.length_take,len]
    unfold mark
    split <;> decide
  have z : mark n + (1 + (after n).length) = 51 := by
    rw [after,List.length_drop,len]
    unfold mark
    split <;> decide
  have p' : Ordinary.orbit 10 x (mark n) = y := by
    have h := sound (by decide : 1 < 10) p
    rw [a] at h
    exact h
  have q' : Ordinary.orbit 10 y 1 = y + y := sound (by decide) q
  have h' : Ordinary.orbit 10 (y+y) (after n).length = numeral n (n-38) r.2.2 :=
    sound (by decide) h
  change Example n x
  refine ⟨⟨b,c⟩, ?_, ?_⟩
  · rw [p']
    change y + Ordinary.rev 10 y = y + y at q'
    exact (Nat.add_left_cancel q').symm
  · have out : Ordinary.orbit 10 x 51 = numeral n (n-38) r.2.2 := by
      rw [← z, orbit_add, p', orbit_add, q', h']
    rw [out]
    exact common (by decide : 1 < 10) (w:=28)
      (a:=high n) (c:=low n) (u:=r.1) (m:=n-56) (v:=r.2.2) (n:=n-38)
      (by by_cases hn : n = 68 <;> simp only [high,low,hn,ite_true,ite_false] <;> decide)
      ⟨d,e⟩ rfl rfl

def consecutive (n : Nat) : List Row → Bool
  | [] => true
  | r::rs => valid n r && consecutive (n+1) rs

theorem interval {n : Nat} {rs : List Row} (h : consecutive n rs = true)
    (w : Nat) (lo : n ≤ w) (hi : w < n + rs.length) : ∃ x, Example w x := by
  induction rs generalizing n with
  | nil => simp at hi; omega
  | cons r rs ih =>
    rw [consecutive, Bool.and_eq_true] at h
    by_cases eq : n = w
    · subst w
      exact ⟨_, sound_row h.1⟩
    · rw [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

def seed : Nat := 2957837048499831278065366383035000229914926625609712479048506387582
def via : Nat := 13774798576444669506867777403432553635523430477776860596644467589747731
def last : Nat := 2957837048499831278065366383813876752540231321353477773174926625609712479048506387582
def initial : Row := (3500022991, via, 81387675254023132135347777317)
theorem reaches : Ordinary.orbit 10 seed 12 = via :=
  sound (by decide : 1 < 10) (d:=7) (ns:=widths.take 12) (by decide +kernel)
theorem returns : Ordinary.orbit 10 seed 51 = last :=
  sound (by decide : 1 < 10) (d:=7) (ns:=widths) (by decide +kernel)

theorem large (k : Nat) (hk : 85 ≤ k) : Example (67+k) (twin k seed) := by
  have eq : Ordinary.orbit 10 (twin k seed) 12 = twin k via :=
    commute (ns:=widths.take 12) (by simp [widths]; omega) (by decide +kernel)
  have fin : Ordinary.orbit 10 (twin k seed) 51 = twin k last :=
    commute (ns:=widths) (by simp [widths]; omega) (by decide +kernel)
  have p : Ordinary.orbit 10 seed 12 = Ordinary.rev 10 (Ordinary.orbit 10 seed 12) ∧
      Agree (by decide : 1 < 10) 28 seed (Ordinary.orbit 10 seed 51) := (sound_row (n:=67) (r:=initial) (by decide +kernel)).2
  rw [reaches, returns] at p
  have sm : mark (67+k) = 12 := by unfold mark; split <;> omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h : 10^66 ≤ seed := by decide
    rw [show 67+k-1 = 66+k by omega, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  · have h : seed < 10^67 := by decide
    have h' : seed < 10^k := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add]
    calc
      twin k seed < seed*10^k+10^k := Nat.add_lt_add_left h' _
      _ = (seed+1)*10^k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 10^67*10^k := Nat.mul_le_mul_right _ h
  · rw [sm, eq, (duplicate 71 k via (by decide) (by omega) (by decide) (by decide)).2, ← p.1]
  · rw [fin]
    obtain ⟨a,c,m,n,d,l,u,v⟩ := p.2
    refine ⟨a,c,m ++ c ++ pad (k-67) ++ a ++ m, n ++ c ++ pad (k-85) ++ a ++ n, d,l,?_,?_⟩
    · have e := (duplicate 67 k seed (by decide) (by omega) (by decide) (by decide)).1
      dsimp at e
      rw [e,u]
      simp [List.append_assoc]
    · have e := (duplicate 85 k last (by decide) hk (by decide) (by decide)).1
      dsimp at e
      rw [e,v]
      simp [List.append_assoc]

#print axioms large
#print axioms interval
end DecimalReturn51

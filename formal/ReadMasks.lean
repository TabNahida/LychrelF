import ResetStop

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

/-- Bits 0 to 18 represent sets of possible sums in a second column. -/
def Has (m i : Nat) := m.testBit i = true

theorem Has.nz (h : Has m i) : m≠0 := by
  intro e
  simp [Has,e,Nat.testBit_eq_decide_div_mod_eq] at h

theorem Has.left (h : Has m i) (n : Nat) : Has (m ||| n) i := by
  simp [Has,Nat.testBit_or,show m.testBit i=true from h]

theorem Has.right (h : Has m i) (n : Nat) : Has (n ||| m) i := by
  simp [Has,Nat.testBit_or,show m.testBit i=true from h]

theorem Has.raiseBy (h : Has m i) (e : j=n+i) : Has (m <<< n) j := by
  subst j
  simp [Has,Nat.testBit_shiftLeft,show m.testBit i=true from h]

theorem Has.drop (h : Has m i) (e : i=n+j) : Has (m >>> n) j := by
  rwa [Has,Nat.testBit_shiftRight,←e]

theorem Has.take (h : Has m i) (e : i<n) : Has (m%2^n) i := by
  simp [Has,Nat.testBit_mod_two_pow,e,show m.testBit i=true from h]

def full := 524287

theorem start (h : i≤18) : Has full i := by
  have w : (List.range 19).all (fun t => full.testBit t) = true := by decide +kernel
  exact List.all_eq_true.mp w i (List.mem_range.mpr (by omega))

theorem lowbit (e : i≤1) : Has 3 i := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> unfold Has <;> decide

theorem singleton (e : i=j) : Has (2^j) i := by
  simp [Has,e]

/-- Duplicate each of the low n bits into two consecutive positions. -/
def spread : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => (spread n (m >>> 1) <<< 2) ||| (3*(m%2))

theorem spread_ok (a : Has m i) (h : i<n)
    (b : 2*i≤j) (c : j≤2*i+1) : Has (spread n m) j := by
  induction n generalizing m i j with
  | zero => omega
  | succ n ih =>
    rw [spread]
    cases i with
    | zero =>
      have e : m%2=1 := by simpa [Has,Nat.testBit_zero] using a
      rw [e,Nat.mul_one]
      exact (lowbit (by omega)).right _
    | succ i =>
      have d := ih (m:=m>>>1) (i:=i) (j:=j-2) (a.drop (n:=1) (j:=i) (by omega))
        (by omega) (by omega) (by omega)
      exact (d.raiseBy (n:=2) (j:=j) (by omega)).left _

def flat (a b m : Nat) : Nat :=
  let v := if a=0 then m else m >>> 10
  let k := if a=0 then 18-9*b else 9-9*b
  (spread 9 v <<< b) ||| (if m.testBit 9 then 2^k else 0)

theorem blockGood {g : Gate} (hw : g.good 1) (a₀ : a≤1) (b₀ : b≤1) (r : Has m q)
    (c : Cell 1 ⟨1-a,b⟩ g q h l) : Has (flat a b m) (h+l) := by
  obtain ⟨p,t⟩ := hw
  obtain ⟨i,j,k,f,u⟩ := c
  dsimp only at f u
  by_cases nine : q=9
  · subst q
    have bit : m.testBit 9=true := r
    unfold flat
    simp only [bit,ite_true]
    apply Has.right
    apply singleton
    split <;> omega
  apply Has.left
  by_cases e : a=0
  · simp only [e,ite_true]
    apply Has.raiseBy (i:=h+l-b) _ (by omega)
    exact spread_ok r (by omega) (by omega) (by omega)
  simp only [e,ite_false]
  apply Has.raiseBy (i:=h+l-b) _ (by omega)
  exact spread_ok (r.drop (n:=10) (j:=q-10) (by omega)) (by omega) (by omega) (by omega)

def gain (a b m : Nat) : Nat :=
  (((m%512) ||| ((m >>> 10) <<< 1)) <<< (a+b)) |||
    (if m.testBit 9 then 3 <<< (a+9*(1-b)) else 0)

theorem gainGood {g : Gate} (hw : g.good 10) (b₀ : b≤1) (r : Has m q)
    (c : Cell 10 ⟨a+1,b⟩ g q h l) : Has (gain a b m) (h+l) := by
  obtain ⟨p,t⟩ := hw
  obtain ⟨i,j,k,f,u⟩ := c
  dsimp only at f u
  unfold gain
  by_cases nine : q=9
  · subst q
    have bit : m.testBit 9=true := r
    simp only [bit,ite_true]
    apply Has.right
    exact (lowbit (i:=h+l-(a+9*(1-b))) (by omega)).raiseBy (by omega)
  apply Has.left
  by_cases small : q<9
  · exact ((r.take (n:=9) small).left _).raiseBy (by omega)
  exact (((r.drop (n:=10) (j:=q-10) (by omega)).raiseBy (n:=1) (j:=q-9) (by omega)).right _).raiseBy (by omega)

end DecimalSeventeen

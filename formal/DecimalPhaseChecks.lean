import DecimalPhaseData

/-!
Index 0..1 runs through 01, 2..5 through 0001, and 6..16 through
00001110001. A step with the indicated growth either strictly raises
the current rank or certifies both vertices for the next test.
-/
namespace DecimalPhase
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def turn (i : Nat) : Nat :=
  if i = 1 then 0 else if i = 5 then 2 else if i = 16 then 6 else i+1

def rise (i : Nat) : Nat :=
  if i = 1 ∨ i = 5 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 16 then 1 else 0

def leading (i : Nat) : Nat :=
  [8,17, 1,2,5,10, 1,2,4,9,18,9,10,1,2,5,10][i]?.getD 0

def alt (r : Nat) : Nat × Nat × Nat :=
  [(8,12,9), (17,5,0), (8,13,5), (17,6,11),
   (8,14,8), (17,8,17), (8,16,16), (17,13,14)][r]?.getD (0,0,0)

def dial (a b : Nat) : Nat :=
  if a = 8 then
    if b = 12 then 0 else if b = 13 then 2 else if b = 14 then 4 else 6
  else
    if b = 5 then 1 else if b = 6 then 3 else if b = 8 then 5 else 7

def gain (a h : Nat) := (a+h)/10
def first (a h : Nat) := a%10 + if gain a h = 1 then 1 else (a+h)%10
def second (a b h : Nat) :=
  (b+a/10)%10 + if gain a (gain b h) = 1 then (a+gain b h)%10 else (b+h)%10
def third (a b c h : Nat) :=
  (c+(b+a/10)/10)%10 +
    if gain a (gain b (gain c h)) = 1 then (b+gain c h)%10 else (c+h)%10

def tagged (i a b c : Nat) := identify a b c = i ∧ a = leading i

def aligned (i a b c x y z : Nat) :=
  tagged i a b c ∧ tagged (turn i) x y z ∧
  (i < 2 → (a,b,c) = alt (dial a b) ∧
    (x,y,z) = alt (dial x y) ∧ dial x y = (dial a b+1)%8)

instance (i a b c : Nat) : Decidable (tagged i a b c) := by unfold tagged; infer_instance
instance (i a b c x y z : Nat) : Decidable (aligned i a b c x y z) := by
  unfold aligned; infer_instance

def law (k p q : Nat) (P : Prop) :=
  15 ≤ p+k ∧ q ≤ 15+k ∧ (p < q ∨ p = 15 ∧ q = 15 ∧ P)

def test (k p q : Nat) (P : Prop) [Decidable P] : Bool :=
  decide (15 ≤ p+k ∧ q ≤ 15+k ∧ (p < q ∨ p = 15 ∧ q = 15 ∧ P))

theorem tested {k p q : Nat} {P : Prop} [Decidable P] (h : test k p q P = true) :
    law k p q P := by
  unfold law
  unfold test at h
  exact of_decide_eq_true h

def each : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && each n f

theorem atLt {n i : Nat} {f : Nat → Bool} (h : each n f = true) (lt : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

def trial1 (i a h : Nat) : Bool :=
  let x := first a h
  if gain a h = rise i then
    test 8 (one i a) (one (turn i) x)
      ((i,a) ∈ oneLive ∧ (turn i,x) ∈ oneLive)
  else true

def trial2 (i a b h : Nat) : Bool :=
  let x := first a (gain b h)
  let y := second a b h
  if gain a (gain b h) = rise i ∧ (turn i,x) ∈ oneLive then
    test 12 (two i a b) (two (turn i) x y)
      ((i,a,b) ∈ twoLive ∧ (turn i,x,y) ∈ twoLive)
  else true

def trial3 (i a b c h : Nat) : Bool :=
  let x := first a (gain b (gain c h))
  let y := second a b (gain c h)
  let z := third a b c h
  if gain a (gain b (gain c h)) = rise i ∧ (turn i,x,y) ∈ twoLive then
    test 12 (three i a b c) (three (turn i) x y z)
      (aligned i a b c x y z)
  else true

theorem ok1 : (each 17 fun i => each 18 fun j => each 2 (trial1 i (j+1))) = true := by
  decide +kernel

theorem ok2 : (oneLive.all fun u => each 19 fun b => each 2 (trial2 u.1 u.2 b)) = true := by
  decide +kernel

theorem ok3 : (twoLive.all fun u => each 19 fun c =>
    each 2 (trial3 u.1 u.2.1 u.2.2 c)) = true := by
  decide +kernel

theorem rank1 {i a h : Nat} (phase : i < 17) (pos : 0 < a) (lo : a < 19)
    (bit : h < 2) (ok : gain a h = rise i) :
    law 8 (one i a) (one (turn i) (first a h)) ((i,a) ∈ oneLive ∧ (turn i,first a h) ∈ oneLive) := by
  have t := atLt (atLt (atLt ok1 phase) (i:=a-1) (by omega)) bit
  rw [show a-1+1 = a by omega] at t
  simp only [trial1,ite_eq_left ok] at t
  exact tested t

theorem rank2 {i a b h : Nat} (src : (i,a) ∈ oneLive) (lo : b < 19)
    (bit : h < 2) (ok : gain a (gain b h) = rise i)
    (dst : (turn i, first a (gain b h)) ∈ oneLive) :
    law 12 (two i a b) (two (turn i) (first a (gain b h)) (second a b h))
      ((i,a,b) ∈ twoLive ∧ (turn i, first a (gain b h), second a b h) ∈ twoLive) := by
  have t := atLt (atLt (List.all_eq_true.mp ok2 _ src) lo) bit
  simp only [trial2,ite_eq_left (And.intro ok dst)] at t
  exact tested t

theorem rank3 {i a b c h : Nat} (src : (i,a,b) ∈ twoLive) (lo : c < 19)
    (bit : h < 2) (ok : gain a (gain b (gain c h)) = rise i)
    (dst : (turn i, first a (gain b (gain c h)), second a b (gain c h)) ∈ twoLive) :
    law 12 (three i a b c)
      (three (turn i) (first a (gain b (gain c h))) (second a b (gain c h)) (third a b c h))
      (aligned i a b c (first a (gain b (gain c h))) (second a b (gain c h)) (third a b c h)) := by
  have t := atLt (atLt (List.all_eq_true.mp ok3 _ src) lo) bit
  simp only [trial3,ite_eq_left (And.intro ok dst)] at t
  exact tested t

end DecimalPhase

import QuarterLimit

namespace DecimalRead.Quarter.Band
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 18500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- The i-th nibble records the maximum past length (clipped at six)
with cost at most i, and the (i+3)-rd records the future, clipped
at twelve. The proof only uses the local inequalities below. -/
def heights : Nat → Nat
  | 1 => 0x330000430000c30000c30000630000630000630000630000630666772666cb2666cc6666ccc666ccc666a74666644666644666644666644666
  | 2 => 0x661666ca1666961666661666cc5666ccc666aa7666ccc666ca7666963666222666433666533666533666533666533666533666533666533666
  | 3 => 0x422000422110422110422110c32110c72110cc2630852630cc2630c52660552630552630552630552630c52630852630852630c52660852660
  | 4 => 0x111666111666111666111666322666322666422666322666422666422666422666422666422666422666422666422666422666422666422666
  | 5 => 0xc90000550666550666550666c90666850666550666550666550666852666cc4666ccc666ccc666866666996666cc8666ccc666c96666866666
  | 6 => 0x441661441641441641441641441641441641441641441641441641c41641c41641741641741641741641741641c41661741661741661741661
  | 7 => 0x311000311111311611311621311621311621311621311621311621b21661721621721621c61621cc1641b81641721641741641cc1641cc1641
  | 8 => 0x311666311666311666311666311666311666311666311666311666311666311666311666311666311666311666311666311666311666311666
  | 9 => 0x000600000666000666000666000666000666000666000666000666211666211666211666211666211666311666211666211666211666311666
  | 10 => 0x741666883666cc3666cc7666ccc666ccc666b85666755666755666755666883666cc3666cc7666ccc666ccc666b85666755666755666755666
  | 11 => 0xccc000cb8110a74110333660544660644660644660644660644660644660cb8660a74660333660544660644660644660644660644660644660
  | 12 => 0xc30652630652c30652630652630652630652630652630652630652630652630652c30662630662630662630662630662630662630662630662
  | 13 => 0x330000330662330662330652330652330652330652330652330652330652330652330652330652330652330652330652330652330652330652
  | 14 => 0xa10662610632610632610632610632630632c50632cc0652cc0652a70652610652610652610652610652630652c50652cc0652cc0652770652
  | 15 => 0x200000200111200111200222200222200622200622200632200632200662200632200632200632200632200632200632200632200632200632
  | 16 => 0x200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666
  | 17 => 0x200000200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666200666
  | 18 => 0x100666100666100666100666100666100666100666100666100666200666100666100666100666100666100666100666100666100666200666
  | _ => 0

def entry (a b : Nat) := (heights a >>> (24*b)) % 16777216
def past (z i : Nat) := (z >>> (4*i)) % 16
def future (z i : Nat) := past z (i+3)
def bank (x : Nat) := entry (A x) (B x)

def supported (a z : Nat) :=
  normal a || each 3 (fun i => each (3-i) fun j => past z i < 6 || future z j < 12)

def covers (z y u : Nat) :=
  each (3-u) fun i =>
    min 6 (past z i + 1) ≤ past y (i+u) &&
    min 12 (future y i + 1) ≤ future z (u+i)

def test (a b h : Nat) :=
  let s := up b h
  let q := one a s
  let r := two a b h
  let u := cost a q (up a s)
  covers (entry a b) (entry q r) u && (!normal a || !normal q || u == 0)

def cell (a b : Nat) := supported a (entry a b) && each 2 (test a b)

theorem checked : each 18 (fun i => each 19 (cell (i+1))) = true := by
  decide +kernel

theorem actual (hx : 0<x) :
    supported (A x) (bank x)=true ∧
    covers (bank x) (bank (T x)) (fee x)=true ∧
    (!normal (A x) || !normal (A (T x)) || fee x == 0) = true := by
  have d := Deficit.eachA (f:=fun a => each 19 (cell a)) checked hx
  have f := extract d (qBound x 1)
  simp only [cell,Bool.and_eq_true] at f
  refine ⟨f.1,?_⟩
  have e := extract f.2 (hiBound x 2)
  simp only [test,Bool.and_eq_true] at e
  unfold bank fee
  rw [stepA hx,stepB hx,Deficit.gate hx,(highEq x 1 hx).1]
  exact e

theorem arrive (hx : 0<x) (h : run x n < 3) :
    min 6 n ≤ past (bank (O x n)) (run x n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [last] at h ⊢
    have e := extract (actual (at_pos hx n)).2.1 (show run x n < 3-fee (O x n) by omega)
    have d := ih (by omega)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    change min 6 (n+1) ≤ past (bank (T (O x n))) _
    omega

theorem leave (hx : 0<x) (h : run x n < 3) :
    min 12 n ≤ future (bank x) (run x n) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [run] at h ⊢
    have e := extract (actual hx).2.1 (show run (T x) n < 3-fee x by omega)
    have d := ih (pos hx) (by omega)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    omega

theorem center (hx : 0<x) (h : run x n < 3) (l : 6≤i) (r : i+12≤n) :
    normal (A (O x i))=true := by
  have w := monotone x r
  rw [plus] at w
  have a := arrive hx (show run x i<3 by omega)
  have b := leave (at_pos hx i) (show run (O x i) 12<3 by omega)
  have d := (actual (at_pos hx i)).1
  simp only [supported,Bool.or_eq_true] at d
  rcases d with d|d
  · exact d
  have e := extract (extract d (show run x i<3 by omega))
    (show run (O x i) 12 < 3 - run x i by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  omega

theorem zero (hx : 0<x) (h : run x n < 3) (l : 6≤i) (r : i+1+12≤n) :
    fee (O x i)=0 := by
  have a := center hx h l (by omega)
  have b : normal (A (T (O x i)))=true := center hx h (i:=i+1) (by omega) r
  have e := (actual (at_pos hx i)).2.2
  simpa only [a,b,Bool.not_true,Bool.false_or,beq_iff_eq] using e

/-- Every four consecutive additions inside the interval gain one digit. -/
def stripe (x n : Nat) :=
  ∀ i, i+4≤n → W (O x (i+4)) = W (O x i)+1

theorem protectedFour (hx : 0<x) (h : run x n<3) (l : 6≤i) (r : i+4+12≤n) :
    W (O x (i+4))=W (O x i)+1 := by
  let c := fun j => A (O x j)
  have a (j : Nat) (p : i≤j) (q : j≤i+4) :
      normal (A (O x j))=true := center hx h (by omega) (by omega)
  have step (j : Nat) (p : i≤j) (q : j<i+4) :
      (c j=1 ∧ c (j+1)=2) ∨ (c j=2 ∧ c (j+1)=5) ∨
      (c j=5 ∧ c (j+1)=10) ∨ (c j=10 ∧ c (j+1)=1) :=
    circle (at_pos hx j) (a j p (by omega)) (a (j+1) (by omega) q)
      (zero hx h (by omega) (by omega))
  have back : c (i+4)=c i := by
    have b := step i (by omega) (by omega)
    have d := step (i+1) (by omega) (by omega)
    have e := step (i+2) (by omega) (by omega)
    have f := step (i+3) (by omega) (by omega)
    rw [show i+1+1=i+2 by omega] at d
    rw [show i+2+1=i+3 by omega] at e
    rw [show i+3+1=i+4 by omega] at f
    omega
  unfold c at back
  have e := balance (at_pos hx i) 4
  have u : run (O x i) 4=0 := allZero (fun j hj => by
    rw [shift]; exact zero hx h (by omega) (by omega))
  rw [shift,back,u] at e
  omega

theorem protectedStripe (hx : 0<x) (h : run x (6+n+12)<3) :
    stripe (O x 6) n := by
  intro i hi
  rw [shift,shift,←Nat.add_assoc]
  exact protectedFour hx h (by omega) (by omega)

end DecimalRead.Quarter.Band

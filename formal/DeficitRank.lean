import DeficitCost

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- For pairs outside the alternating cycle, a decreasing integer rank. -/
def table : Nat → Nat
  | 2 => 0x0000000004468861111
  | 3 => 0xacc531111aaaa331111
  | 4 => 0x3333557575000000000
  | 5 => 0x68a836aa33222222222
  | 6 => 0x9922997222000000000
  | 7 => 0xb942bb4422000000000
  | 9 => 0x2222222224444464446
  | 10 => 0x1111111111111111111
  | 11 => 0x1155799722155799722
  | 12 => 0x222bbbb44222bbbb442
  | 13 => 0x6868611111868611111
  | 14 => 0x47bb4433337bb443333
  | 15 => 0x3aa8333111aa8333111
  | 16 => 0x53cc5533113cc553311
  | 18 => 0x3333333335333333335
  | _ => 0

def height (a b : Nat) := (table a >>> (4*b))%16

def side (a : Nat) := a != 8 && a != 17

def verifies (a b u : Nat) : Bool :=
  let h := up b u
  let r := one a h
  let s := two a b u
  (height a b ≤ 12) && (!side a || payment a r (up a h) != 0 ||
    (side r && height r s < height a b))

theorem data : each 18 (fun i => each 19 (fun b => each 2 (verifies (i+1) b)))=true := by
  decide +kernel

theorem triple (hx : 0<x) : height (A x) (B x) ≤ 12 ∧
    (side (A x) = true → tax x = 0 → side (A (T x))=true ∧
      height (A (T x)) (B (T x)) < height (A x) (B x)) := by
  have h := extract (extract
    (eachA (f:=fun a => each 19 (fun b => each 2 (verifies a b))) data hx)
    (qBound x 1)) (hiBound x 2)
  simp only [verifies,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,bne_iff_ne] at h
  unfold tax
  rw [stepA hx,stepB hx,gate hx,(highEq x 1 hx).1]
  refine ⟨h.1,?_⟩
  intro z f
  rcases h.2 with (h|h)|h
  · simp [z] at h
  · exact False.elim (h f)
  · exact h

theorem limit (hx : 0<x) (q : side (A x)=true) (r : run x n=0) : n≤height (A x) (B x) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [run] at r
    obtain ⟨b,z⟩ := (triple hx).2 q (by omega)
    have f := ih (pos hx) b (by omega)
    omega

/-- On three pairs, try both possible carries. The two-pair rank
cuts off branches that are too short. -/
def stops : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n+1,a,b,c =>
    let go := fun d =>
      let h := up c d
      let j := up b h
      payment a (one a j) (up a j) != 0 ||
        stops n (one a j) (two a b h) (three a b c d)
    height a b < n+1 || (go 0 && go 1)

theorem follows (hx : 0<x) (q : side (A x)=true) (r : run x n=0) :
    stops n (A x) (B x) (C x)=false := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have z := limit hx q r
    rw [run] at r
    have m : tax x=0 := by omega
    have h := ih (pos hx) (((triple hx).2 q m).1) (by omega)
    have u : upper ten x 1 = up (B x) (upper ten x 2) := (highEq x 1 hx).1
    have v : upper ten x 2 = up (C x) (upper ten x 3) := (highEq x 2 hx).1
    rw [stepA hx,stepB hx,stepC hx,u,v] at h
    unfold tax at m
    rw [stepA hx,gate hx,u,v] at m
    rw [stops,Bool.or_eq_false_iff]
    refine ⟨by simp only [decide_eq_false_iff_not];omega,?_⟩
    rcases Middle.bit ten (n:=x) (j:=3) with t|t <;> rw [t] at h m <;> simp [m,h]

theorem all : each 18 (fun a => each 19 (fun b => each 19 (stops 12 (a+1) b))) = true := by
  decide +kernel

theorem twelve (hx : 0<x) (r : run x 12=0) : A x=8 ∨ A x=17 := by
  by_cases a : side (A x) = true
  · have z := extract (extract
      (eachA (f:=fun i => each 19 (fun b => each 19 (stops 12 i b))) all hx)
      (qBound x 1)) (qBound x 2)
    rw [follows (n:=12) hx a r] at z
    contradiction
  simp [side] at a
  omega

theorem eleven : A 300169 = 12 ∧ run 300169 11 = 0 ∧ tax (O 300169 11) = 1 := by
  decide +kernel

end DecimalRead.Deficit

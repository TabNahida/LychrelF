import StripChain

/-! Interpret both cut equations on ordinary decimal integers.
All positions are indexed from zero at the two ends. -/
namespace DecimalStrip
open Middle (low high pair upper lower next width)
set_option maxHeartbeats 800000
abbrev ten : 1 < 10 := by decide
abbrev O := Ordinary.orbit 10
abbrev W := width ten
def factor (x : Nat) := if upper ten x 0=1 then 10 else 1

def cut (x j : Nat) : Gate :=
  ⟨(if upper ten x 0=1 then high ten (next 10 x) j else 0)+1-upper ten x j,lower ten x j⟩

def sums (x j : Nat) : Pair := ⟨pair ten x j,pair ten x (j+1)⟩

def observed (x j : Nat) := (factor x,cut x j,cut x (j+2))

variable {x y j k t : Nat}

theorem factor_cases (x : Nat) : factor x=1 ∨ factor x=10 := by
  unfold factor; split <;> simp

theorem valid (x j : Nat) : (cut x j).good (factor x) := by
  have a : high ten (next 10 x) j < 10 := Middle.small ten _ _
  have b := Middle.either ten (n:=x) (j:=j)
  unfold Gate.good cut factor
  dsimp only
  split <;> omega

theorem at_cell (lt : j<W x) :
    Cell (factor x) (cut x j) (cut x (j+1)) (pair ten x j)
      (high ten (next 10 x) j) (low ten (next 10 x) j) := by
  have h : high ten (next 10 x) j < 10 := Middle.small ten _ _
  have l : low ten (next 10 x) j < 10 := Middle.small ten _ _
  have h' : high ten x j < 10 := Middle.small ten _ _
  have l' : low ten x j < 10 := Middle.small ten _ _
  have q : pair ten x j ≤ 18 := by unfold pair; omega
  have a := Middle.low_column ten x j
  have b := Middle.high_column ten x j lt
  have c := Middle.bit ten (n:=x) (j:=j)
  have d := Middle.bit ten (n:=x) (j:=j+1)
  refine ⟨q,by omega,by omega,?_,?_⟩
  · unfold cut factor
    dsimp only
    rcases Middle.bit ten (n:=x) (j:=0) with g|g <;>
      simp only [g,Nat.zero_ne_one,↓reduceIte,Nat.add_zero] at b ⊢ <;> omega
  · change pair ten x j+lower ten x j = _ + 10*lower ten x (j+1)
    omega

theorem true_move (size : j+2≤W x) :
    Move (factor x) (cut x j) (cut x (j+1)) (cut x (j+2))
      (sums x j) (sums (next 10 x) j) := by
  refine ⟨valid _ _,valid _ _,valid _ _,_,_,_,_,
    at_cell (by omega),at_cell (by omega),?_,?_⟩ <;>
    simp only [sums,pair,Nat.add_comm]

theorem pos (hx : 0<x) (i : Nat) : 0<O x i := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    change 0<O x i + Ordinary.rev 10 (O x i)
    omega

theorem room (hx : 0<x) (i : Nat) : W x≤W (O x i) :=
  (Middle.growth ten hx (k:=4) (by decide) i).1

def D (x i : Nat) := factor (O x i)
def X (x j i : Nat) := sums (O x i) j

theorem recorded (hx : 0<x) (hy : 0<y) (a : j+2≤W x) (b : k+2≤W y)
    (h : observed (O x t) j=observed (O y t) k) :
    Track (D x) (X x j) (X y k) t := by
  have m := room hx t
  have n := room hy t
  have e := true_move (x:=O x t) (j:=j) (by omega)
  have f := true_move (x:=O y t) (j:=k) (by omega)
  simp only [observed,Prod.mk.injEq] at h
  rw [←h.1,←h.2.1,←h.2.2] at f
  exact ⟨factor_cases _,_,_,_,_,e,f⟩

abbrev lead (x t : Nat) := pair ten (O x t) 0

theorem lead_bound (x t : Nat) : lead x t ≤ 18 := by
  have a : low ten (O x t) 0 < 10 := Middle.small ten _ _
  have b : high ten (O x t) 0 < 10 := Middle.small ten _ _
  unfold lead pair; omega

theorem double (hx : 0<x) (i : Nat) (h : D x i≠10) :
    2*lead x i ≤ lead x (i+1) := by
  have e := (Middle.grows ten (O x i) (pos hx _)).1
  rcases Middle.bit ten (n:=O x i) (j:=0) with z|z
  · rw [z,Nat.add_zero] at e
    exact Middle.outer ten (pos hx _) e
  · exact False.elim (h (by simp only [D,factor,z,↓reduceIte]))

theorem next_gain (hx : 0<x) (t : Nat) : ∃ n, n≤4 ∧ D x (t+n)=10 := by
  apply Classical.byContradiction
  intro no
  have dbl (i : Nat) (le : i≤4) : 2*lead x (t+i) ≤ lead x (t+(i+1)) :=
    double hx (t+i) (fun e => no ⟨i,le,e⟩)
  have one : 0<lead x (t+0) := Middle.outer_pos ten (pos hx _)
  have cap := lead_bound x (t+5)
  have a := dbl 0 (by decide)
  have b := dbl 1 (by decide)
  have c := dbl 2 (by decide)
  have d := dbl 3 (by decide)
  have e := dbl 4 (by decide)
  simp only [Nat.reduceAdd] at a b c d e
  omega

theorem loss (hx : 0<x) (i : Nat) : lead x i ≤ lead x (i+1)+9 := by
  have q := Middle.low_column ten (O x i) 0
  have a := Middle.either ten (n:=O x i) (j:=0+1)
  have b := Middle.leading ten (pos hx (i+1))
  change 0<Middle.high ten (next 10 (O x i)) 0 at b
  change pair ten (O x i) 0 ≤ low ten (next 10 (O x i)) 0 +
    high ten (next 10 (O x i)) 0+9
  omega

theorem twice (hx : 0<x) : ∃ i j, i<j ∧ j<9 ∧ D x i=10 ∧ D x j=10 := by
  by_cases early : ∃ i, i≤3 ∧ D x i=10
  · obtain ⟨i,a,b⟩ := early
    obtain ⟨n,c,d⟩ := next_gain hx (i+1)
    exact ⟨i,i+1+n,by omega,by omega,b,d⟩
  have flat (i : Nat) (a : i≤3) := double hx i (fun f => early ⟨i,a,f⟩)
  obtain ⟨n,hn,e⟩ := next_gain hx 0
  rw [Nat.zero_add] at e
  have n4 : n=4 := by
    by_cases t : n≤3
    · exact False.elim (early ⟨n,t,e⟩)
    omega
  subst n
  by_cases g : D x 5=10
  · exact ⟨4,5,by decide,by decide,e,g⟩
  by_cases f : D x 6=10
  · exact ⟨4,6,by decide,by decide,e,f⟩
  have z : 0<lead x 0 := Middle.outer_pos ten hx
  have a := flat 0 (by decide)
  have b := flat 1 (by decide)
  have c := flat 2 (by decide)
  have d := flat 3 (by decide)
  have v := loss hx 4
  have u := double hx 5 g
  have w := double hx 6 f
  have p := lead_bound x 7
  simp only [Nat.reduceAdd] at a b c d v u w
  omega

end DecimalStrip

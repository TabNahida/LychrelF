import QuarterWalk

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 75000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

def options (a : Nat) := if a<10 then 2 else 1

theorem available (x : Nat) :
    ∃ h, h<options (A x) ∧ one (A x) h=one (A x) (upper ten x 1) ∧
      up (A x) h=up (A x) (upper ten x 1) := by
  have low := hiBound x 1
  have high : A x<19 := qBound x 0
  by_cases e : A x<10
  · exact ⟨upper ten x 1,by simp [options,e,low], rfl, rfl⟩
  have u : up (A x) 0=1 := by unfold up;omega
  have v : up (A x) (upper ten x 1)=1 := by unfold up;omega
  exact ⟨0,by simp [options,e],by simp [one,top,u,v],u.trans v.symm⟩

/-- Search one closed turn of the outer sum. Start at a positive
contribution. Branches with the wrong total or endpoint are immaterial. -/
def search (p s : Nat) : Nat → Nat → Nat → Seq → Bool
  | 0,a,k,w => k != 0 || a != s || reject p s w
  | n+1,a,k,w =>
    each (options a) fun h =>
      let b := one a h
      let u := cost a b (up a h)
      (w.isEmpty && u==0) || k<u || search p s n b (k-u) (w++[a])

def closed (p k : Nat) :=
  each 18 fun i => search p (i+1) p (i+1) k []

theorem transfer (hx : 0<x) (w : Seq)
    (coin : w.isEmpty=true → 0<fee x)
    (back : A (O x n)=s)
    (input : search p s n (A x) (run x n) w=true) :
    reject p s (w++word x n)=true := by
  induction n generalizing x w with
  | zero =>
    change A x=s at back
    simp [search,run,word,back] at input ⊢
    exact input
  | succ n ih =>
    rw [search] at input
    obtain ⟨j,hj,y,z⟩ := available x
    have d := extract input hj
    dsimp only at d
    rw [y,z,←stepA hx,←Deficit.gate hx,run] at d
    have ne : (w.isEmpty && fee x==0)=false := by
      by_cases h : w.isEmpty=true
      · have := coin h
        simp [h,show fee x≠0 by omega]
      · simp [h]
    change ((w.isEmpty && fee x==0) || decide (fee x+run (T x) n<fee x) ||
      search p s n (A (T x)) (fee x+run (T x) n-fee x) (w++[A x]))=true at d
    rw [ne,Nat.add_sub_cancel_left,decide_eq_false (by omega : ¬fee x+run (T x) n<fee x),
      Bool.false_or,Bool.false_or] at d
    rw [←along] at back
    have f := ih (pos hx) (w++[A x]) (by simp) back d
    simpa only [word,List.append_assoc,List.singleton_append] using f

theorem needed (hx : 0<x) (r : Repeats G x 0 p) (hp : 0<p) (h : 0<fee x) :
    closed p (run x p)≠true := by
  intro e
  have a := (same_period hx).mp r
  have v := (a 0 (Nat.zero_le _)).symm
  rw [Nat.zero_add] at v
  have d := Deficit.eachA (f:=fun i => search p i p i (run x p) []) e hx
  exact realCycle hx a hp (transfer hx [] (fun _ => h) v d)

theorem hasFee (b : 0<run x p) : ∃ i, 0<fee (O x i) := by
  apply Classical.byContradiction
  intro h
  have c := allZero (x:=x) (n:=p) (fun i _ => by
    have f : ¬0<fee (O x i) := fun u => h ⟨i,u⟩
    omega)
  omega

theorem noClose (hx : 0<x) (r : Repeats G x 0 p) (hp : 0<p) (h : 0<run x p) :
    closed p (run x p)≠true := by
  obtain ⟨i,j⟩ := hasFee h
  have a := needed (at_pos hx i) (after r i) hp j
  rw [rotate hx r] at a
  exact a

theorem reject3 : closed 3 1=true := by decide +kernel
theorem reject7 : closed 7 1=true := by decide +kernel
theorem reject6 : closed 6 2=true := by decide +kernel
theorem reject10 : closed 10 2=true := by decide +kernel
theorem reject14 : closed 14 2=true := by decide +kernel
theorem reject18 : closed 18 2=true := by decide +kernel

end DecimalRead.Quarter

import ExtensionFront

namespace DecimalExtension
open DecimalStrip (Gate Cell ten W O cut factor)
open DecimalPanel (Fits first gain)
open Middle (pair high low upper lower next)
set_option maxHeartbeats 1400000
variable {x i j k t n m a b r d h l q v u : Nat}
variable {s e : Gate} {G : Nat → Gate} {p : Nat → Nat}

variable {U : Grid}

/-- Zero-based time of the (j+1)-st gain. -/
def event (j : Nat) := 53*(j/21)+phase (j%21)

theorem event_bound (a : j<21*n) : event j<53*n := by
  have h := (table (k:=j%21) (by omega)).1
  unfold event
  omega

theorem event_count (j : Nat) : count (event j)=j := by
  rw [event,count_period,rounds,(table (k:=j%21) (by omega)).2.1]
  omega

theorem event_later (t : j<k) : event j<event k := by
  by_cases d : j/21=k/21
  · have e : j%21<k%21 := by omega
    have s : (List.range 21).all (fun i => (List.range i).all
        (fun l => decide (phase l<phase i)))=true := by decide +kernel
    have q := List.all_eq_true.mp s (k%21) (List.mem_range.mpr (by omega))
    have r := of_decide_eq_true (List.all_eq_true.mp q (j%21) (List.mem_range.mpr e))
    unfold event
    omega
  have s := (table (k:=j%21) (by omega)).1
  unfold event
  omega

theorem pivot (p : 0<x) (g : Board x n U) (a : j<21*n) :
    Fresh U (event j) (W x+j) := by
  have z := profile p g (r:=j/21) (k:=j%21) (by omega) (by omega)
  rwa [show W x+21*(j/21)+j%21=W x+j by omega] at z

/-- Different depths cannot share the same low history, even before
taking any quotient or imposing a condition on palindromes. -/
theorem separated (p : 0<x) (g : Board x n U) (a : j<k) (b : k<21*n) :
    ∃ t, t<53*n ∧ (U t (W x+j)).c=1 ∧ (U t (W x+k)).c=0 :=
  ⟨event j,event_bound (by omega),(pivot p g (by omega : j<21*n)).1,
    (pivot p g b).2 _ (event_later a)⟩

def Repeats (U : Grid) (j t d n : Nat) :=
  ∀ i, t≤i → i+d<53*n → (U (i+d) j).c=(U i j).c

theorem lag (p : 0<x) (g : Board x n U) (a : j<21*n) (h : 0<d)
    (rep : Repeats U (W x+j) t d n) : event j<t+d := by
  have e := pivot p g a
  have u := event_bound a
  by_cases z : t+d≤event j
  · have w := rep (event j-d) (by omega) (by omega)
    rw [show event j-d+d=event j by omega,e.1,e.2 _ (by omega)] at w
    omega
  omega

theorem no_uniform_lag (p : 0<x) (u : Checks x U) (t d : Nat) (h : 0<d) :
    ∃ j i, W x≤j ∧ t≤i ∧ (U (i+d) j).c≠(U i j).c := by
  let j := 21*(t+d)
  have b : j<21*(t+d+1) := by unfold j;omega
  have v : t+d≤event j := by unfold event j;omega
  have e := pivot p (u.board _) b
  refine ⟨W x+j,event j-d,by omega,by omega,?_⟩
  rw [show event j-d+d=event j by omega,e.1,e.2 _ (by omega)]
  decide

end DecimalExtension

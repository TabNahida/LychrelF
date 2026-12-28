import DecimalImbalance

/-!
From four pairs onward a single even sum prevents attainment of
the odd-width maximum with a same-width predecessor.
-/
namespace DecimalAncestor.Rise
set_option maxHeartbeats 1200000

theorem contribution (w : List Bool) (m : Nat) (s : Four)
    (u : s.total=fib (m+1)) (v : s.c+s.d=fib m) :
    (w.foldl Four.turn s).total = fib (w.count true+m+1) := by
  induction w generalizing m s with
  | nil => simpa using u
  | cons b w ih =>
    rw [List.foldl_cons]
    cases b with
    | false =>
      have r := ih m (s.turn false)
      simp only [Four.total,Four.equal] at u v
      simpa using r
        (by simp only [Four.total,Four.equal,Four.turn]; omega)
        (by simp only [Four.turn];omega)
    | true =>
      have r := ih (m+1) (s.turn true)
      simp only [Four.total,Four.equal] at u v
      have y := r (by rw [fibStep];simp only [Four.total,Four.equal,Four.turn];omega)
        (by simp only [Four.turn];omega)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using y

theorem fullClock (qs : List Nat) (long : 4 ≤ qs.length)
    (pop : (score (clock qs)).total=fib (qs.length+1)) :
    clock qs=List.replicate qs.length true ∧ qs.sum%2=qs.length%2 := by
  have t := contribution (clock qs) 0 start (by decide) (by decide)
  rw [Nat.add_zero] at t
  unfold score at pop
  have h : qs.length ≤ (clock qs).count true := by
    apply Classical.byContradiction
    intro small
    have a := monotone (show (clock qs).count true+1 ≤ qs.length by omega)
    have b := positive (show 1 ≤ qs.length-1 by omega)
    have r := fibStep (qs.length-1)
    rw [show qs.length-1+2=qs.length+1 by omega,show qs.length-1+1=qs.length by omega] at r
    omega
  clear t pop long
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    have l := List.count_le_length (a:=true) (l:=clock qs)
    rw [show (clock qs).length=qs.length by simp [clock]] at l
    rw [show clock (q::qs)=bit q::clock qs from rfl,List.length_cons] at h
    by_cases e : q%2=0
    · simp [bit,e] at h
      omega
    · simp [bit,e] at h
      have ⟨p,r⟩ := ih (by omega)
      rw [show clock (q::qs)=bit q::clock qs from rfl,p,List.length_cons,List.replicate_succ]
      exact ⟨by simp [bit,e],by rw [List.sum_cons];omega⟩

theorem noEven (w : List Bool) (long : 4 ≤ w.length)
    (peak : boundOdd w.length ≤ max (score w).fromZero (score w).fromOne) :
    (score w).total = fib (w.length+1) := by
  obtain ⟨m,e,sz,inv⟩ := invariants w
  have t := inv.pop
  by_cases h : e=0
  · rw [show w.length=m by omega]
    exact t
  unfold boundOdd Four.fromZero Four.fromOne at peak
  unfold Four.total Four.equal at t
  have recu := fibStep (w.length-1)
  rw [show w.length-1+2=w.length+1 by omega,show w.length-1+1=w.length by omega] at recu
  by_cases one : e=1
  · have b := inv.almost one
    unfold Balanced at b
    rw [show m+1=w.length by omega] at t
    by_cases four : w.length=4
    · rw [four] at t peak
      have : fib 4=3 := by decide
      have : fib (4+1)=5 := by decide
      omega
    · have z := monotone (show 4 ≤ w.length-1 by omega)
      have : fib 4=3 := by decide
      omega
  · have small := monotone (show m+1 ≤ w.length-1 by omega)
    have p := positive (show 1 ≤ w.length-2 by omega)
    have r := fibStep (w.length-2)
    rw [show w.length-2+2=w.length by omega,show w.length-2+1=w.length-1 by omega] at r
    omega

theorem fullNecessary (qs : List Nat) (d : D) (long : 4 ≤ qs.length)
    (peak : (cover (some d) qs .a).length=boundOdd qs.length) :
    score (clock qs)=full qs.length ∧ qs.sum%2=qs.length%2 := by
  rw [size] at peak
  have len : (clock qs).length=qs.length := by simp [clock]
  have f := noEven (clock qs) (by omega) (by
    rw [len,← peak]
    simp only [finish]
    split <;> omega)
  rw [len] at f
  obtain ⟨p,h⟩ := fullClock qs long f
  exact ⟨by rw [p];rfl,h⟩

#print axioms fullNecessary
end DecimalAncestor.Rise

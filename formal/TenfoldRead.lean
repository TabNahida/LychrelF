import TenfoldCount

/-! At the middle cut, either half of a solution determines the whole
input. The two digit orders share the same run decoder. -/
namespace Tenfold
open PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {A B : List Nat} {z y r t a n e : Nat} {u v : List Nat} {s w : Strip} {p : Mode}

/-- Alternate blocks and runs. The last block has no following run. -/
def emit (A B : List Nat) (z y : Nat) : List Nat → List Nat
  | [] => A
  | g::l => A ++ List.replicate g z ++ emit B A y z l

theorem emitEq (A B : List Nat) (s : Strip) : emit A B 9 0 (params s)=word A B s := by
  induction s with
  | tip g => simp [emit,params,word,packet,RadixShift.run]
  | add g h s ih =>
    rw [params,emit,emit,ih]
    simp [word,packet,RadixShift.run,blank]

def front (A B : List Nat) (z y r : Nat) : List Nat → List Nat
  | [] => A ++ List.replicate r z
  | g::l => A ++ List.replicate g z ++ front B A y z r l

theorem frontSize (ha : A.length=a) (hb : B.length=a) (z y r : Nat) (u : List Nat) :
    (front A B z y r u).length=a+cost a u+r := by
  induction u generalizing A B z y with
  | nil => simp [front,cost,ha]
  | cons g u ih =>
    simp only [front,List.length_append,List.length_replicate,ha,consCost,ih hb ha]
    omega

theorem frontPart (A B : List Nat) (z y r t : Nat) (u v : List Nat) :
    ∃ l, emit A B z y (u++(r+t)::v) = front A B z y r u ++ l := by
  induction u generalizing A B z y with
  | nil =>
    refine ⟨List.replicate t z ++ emit B A y z v,?_⟩
    have ep : List.replicate (r+t) z=List.replicate r z ++ List.replicate t z := by
      induction r <;> simp_all [Nat.succ_add,List.replicate_succ]
    simp only [List.nil_append,emit,front,ep,List.append_assoc]
  | cons g u ih =>
    obtain ⟨l,h⟩ := ih B A y z
    refine ⟨l,?_⟩
    simp only [List.cons_append,emit,front,h,List.append_assoc]

theorem middle (ha : A.length=a) (hb : B.length=a) (ok : cost a u ≤ n) (e : Nat) :
    (emit A B 9 0 (complete a n e u)).take (a+n) = front A B 9 0 (n-cost a u) u := by
  obtain ⟨l,h⟩ := frontPart A B 9 0 (n-cost a u) (n-cost a u+e) u u.reverse
  have f := frontSize ha hb 9 0 (n-cost a u) u
  have g : (front A B 9 0 (n-cost a u) u).length = a+n := by omega
  unfold complete
  rw [show 2*(n-cost a u)+e=n-cost a u+(n-cost a u+e) by omega,h,←g,List.take_left]

def Marker (z : Nat) (A : List Nat) := ∀ l, streak z (A++l)=0

theorem first (m : Marker z B) (y r : Nat) (v : List Nat) :
    streak z (front B A y z r v)=0 := by
  cases v <;> simp only [front,List.append_assoc] <;> apply m

theorem notShort (m : Marker z B) (y t : Nat) (v : List Nat) :
    ∀ r, List.replicate r z ≠ front B A y z t v := by
  intro r h
  have a := first (A:=A) m y t v
  have q : streak z (List.replicate r z)=r := by
    simpa [streak] using countStreak z r []
  rw [← h,q] at a
  subst r
  have b : B≠[] := by
    rintro rfl
    have := m [z]
    simp [streak] at this
  cases v <;> simp [front,b] at h

theorem shorter (m : Marker z B) (i : Nat) (y t : Nat) (v : List Nat) (r : Nat) :
    front A B z y r [] ≠ front A B z y t (i::v) := by
  intro eq
  simp only [front,List.append_assoc,List.append_cancel_left_eq] at eq
  have h := congrArg (streak z) eq
  have q : streak z (List.replicate r z)=r := by
    simpa [streak] using countStreak z r []
  rw [q,countStreak,first m,Nat.add_zero] at h
  rw [h] at eq
  have e := List.append_cancel_left ((List.append_nil _).trans eq)
  exact notShort (A:=A) m y t v 0 e

theorem decodeFront (ma : Marker y A) (mb : Marker z B)
    (eq : front A B z y r u = front A B z y t v) : u=v := by
  induction u generalizing A B z y v with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v => exact False.elim (shorter mb _ _ _ _ _ eq)
  | cons i u ih =>
    cases v with
    | nil => exact False.elim (shorter mb _ _ _ _ _ eq.symm)
    | cons j v =>
      simp only [front,List.append_assoc,List.append_cancel_left_eq] at eq
      have h := congrArg (streak z) eq
      rw [countStreak,countStreak,first mb,first mb] at h
      have : i=j := by omega
      subst j
      rw [ih mb ma (List.append_cancel_left eq)]

end Tenfold

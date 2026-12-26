import EndAgreement

/-! Reappearance of both original halves at every eighth step.
Midpoints are allowed to grow. The ordinary orbit continues after a palindrome.
This checks the examples, not the optimality of the finite-state search. -/
namespace DecimalInsertions
open EndAgreement RunCertificate Ordinary
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def Fits (w a c x m : Nat) : Bool :=
  decide ((a*10^m+x/10^w%10^m)*10^w+c = x)

def scan (d w a c t x : Nat) : List Nat → Bool
  | [] => true
  | n::ns =>
    if 0 < n ∧ n ≤ 2^d ∧ 10^(n-1) ≤ x ∧ x < 10^n ∧
       x ≠ fixedReverse 10 d n x ∧ (t%8 = 0 → Fits w a c x (n-2*w) = true)
    then scan d w a c (t+1) (x+fixedReverse 10 d n x) ns
    else false

theorem startNext (x t : Nat) :
    orbit 10 x (t+1) = orbit 10 (x+rev 10 x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit, ih]; rfl

theorem checkedScan {d w a c t x : Nat} {ns : List Nat}
    (h : scan d w a c t x ns = true) :
    ∀ i < ns.length, let y := orbit 10 x i
                     y ≠ rev 10 y ∧ ((t+i)%8 = 0 → ∃ m, Fits w a c y m = true) := by
  induction ns generalizing t x with
  | nil => simp
  | cons n ns ih =>
    rw [scan] at h
    split at h
    · rename_i ok
      obtain ⟨pos,wide,lo,hi,avoid,fit⟩ := ok
      have one : orbit 10 x 1 = x + fixedReverse 10 d n x := by
        apply sound (by decide : 1 < 10) (d:=d) (ns:=[n])
        rw [march, ite_eq_left ⟨pos,wide,lo,hi⟩]
        rfl
      change x + rev 10 x = _ at one
      have r := Nat.add_left_cancel one
      rw [← r] at h avoid
      intro i lt
      cases i with
      | zero => exact ⟨avoid,fun e => ⟨n-2*w,fit e⟩⟩
      | succ i =>
        rw [startNext]
        have z := ih h i (by simpa using lt)
        rw [show t+1+i = t+(i+1) by omega] at z
        exact z
    · contradiction

def Returns (w x k : Nat) : Prop :=
  (∀ j ≤ k, Agree (by decide : 1 < 10) w x (orbit 10 x (8*j))) ∧
  (∀ t ≤ 8*k, orbit 10 x t ≠ rev 10 (orbit 10 x t))

theorem valid {d w a c x k : Nat} {ns : List Nat}
    (outside : 0 < w ∧ 10^(w-1) ≤ a ∧ a < 10^w ∧ c < 10^w)
    (long : 8*k < ns.length)
    (h : scan d w a c 0 x ns = true) : Returns w x k := by
  have tests := checkedScan h
  constructor
  · intro j hj
    obtain ⟨m, inX⟩ := (tests 0 (by omega)).2 rfl
    obtain ⟨n, outY⟩ := (tests (8*j) (by omega)).2 (by omega)
    apply common (by decide : 1 < 10) (m:=m) (n:=n) (u:=x/10^w%10^m)
      (v:=orbit 10 x (8*j)/10^w%10^n) outside
    · exact ⟨Nat.mod_lt _ (by exact Nat.pow_pos (by decide)),Nat.mod_lt _ (by exact Nat.pow_pos (by decide))⟩
    · exact of_decide_eq_true inX
    · exact of_decide_eq_true outY
  · exact fun t ht => (tests t (by omega)).1

theorem even : Returns 8 1771317979703177 10 :=
  valid (d:=6) (a:=17713179) (c:=79703177)
    (ns:=[16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23,
          24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31,
          32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39,
          40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47,
          48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55,
          56]) (by decide) (by decide) (by decide +kernel)

theorem odd : Returns 34 977272135692441028630588492327209665802833184886125930144186532273768 18 :=
  valid (d:=8) (a:=9772721356924410286305884923272096) (c:=5802833184886125930144186532273768)
    (ns:=[69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77,
          77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85,
          85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 92, 92, 93,
          93, 94, 94, 95, 95, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101,
          101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 108, 108, 109,
          109, 110, 110, 111, 111, 112, 112, 113, 113, 114, 114, 115, 115, 116, 116, 117,
          117, 118, 118, 119, 119, 120, 120, 121, 121, 122, 122, 123, 123, 124, 124, 125,
          125, 126, 126, 127, 127, 128, 128, 129, 129, 130, 130, 131, 131, 132, 132, 133,
          133, 134, 134, 135, 135, 136, 136, 137, 137, 138, 138, 139, 139, 140, 140, 141,
          141]) (by decide) (by decide) (by decide +kernel)

#print axioms even
#print axioms odd
end DecimalInsertions

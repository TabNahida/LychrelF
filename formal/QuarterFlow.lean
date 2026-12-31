import QuarterTable

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

def point (x : Nat) := read (A x) (B x) (C x)

def Here (p i : Nat) := p.testBit i=true

theorem Here.take (h : Here m i) (e : i<n) : Here (m%2^n) i := by
  simp [Here,Nat.testBit_mod_two_pow,e,show m.testBit i=true from h]

theorem push (c : keeps p q u=true) (h : Here p i) (f : i+u<6) : Here q (i+u) := by
  have eq := beq_iff_eq.mp c
  have r : Here (p <<< u) (i+u) := by
    rw [Nat.add_comm]
    simp [Here,Nat.testBit_shiftLeft,show p.testBit i=true from h]
  have w : Here ((p <<< u)%2^6) (i+u) := by
    exact r.take f
  have z : Here (((p <<< u)%64) ||| q) (i+u) := by
    simp [Here,Nat.testBit_or,show ((p <<< u)%64).testBit (i+u)=true from w]
  rwa [eq] at z

theorem actual (hx : 0<x) :
    fits (A x) (point x)=true ∧ edge (point x) (point (T x)) (fee x)=true := by
  have a := Deficit.eachA (f:=row) certificate hx
  have e := extract (extract a (qBound x 1)) (qBound x 2)
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp e
  refine ⟨u,?_⟩
  have step := extract v (hiBound x 3)
  unfold point fee
  rw [stepA hx,stepB hx,stepC hx,Deficit.gate hx,(highEq x 1 hx).1,(highEq x 2 hx).1]
  exact step

theorem monotonicity (hx : 0<x) :
    (fee x = 0 → min 9 (down (point x)+1) ≤ down (point (T x)) ∧
      min 9 (upTo (point (T x))+1) ≤ upTo (point x)) ∧
    keeps (left (point x)) (left (point (T x))) (fee x)=true ∧
    keeps (right (point (T x))) (right (point x)) (fee x)=true := by
  have h := (actual hx).2
  simp only [edge,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  exact ⟨fun eq => h.1.1.resolve_left (by omega),h.1.2,h.2⟩

theorem free (hx : 0<x) (h : run x n=0) :
    min 9 n ≤ down (point (O x n)) ∧ min 9 n ≤ upTo (point x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have l := monotone x (show n≤n+1 by omega)
    have d := (ih hx (by omega)).1
    rw [last] at h
    have a := (monotonicity (at_pos hx n)).1 (by omega)
    have b : run x (n+1)=0 := by rw [last]; exact h
    rw [run] at b
    have c := (monotonicity hx).1 (by omega)
    have u := (ih (x:=T x) (pos hx) (by omega)).2
    change min 9 (n+1) ≤ down (point (T (O x n))) ∧ _
    omega

theorem fromPast (hx : 0<x) (h : run x 9=0) :
    Here (left (point (O x 9))) 0 := by
  have f := (actual (at_pos hx 9)).1
  have d := (free hx h).1
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  exact f.1.1.resolve_left (by omega)

theorem toFuture (hx : 0<x) (h : run x 9=0) : Here (right (point x)) 0 := by
  have f := (actual hx).1
  have d := (free hx h).2
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  exact f.1.2.resolve_left (by omega)

theorem downPath (hx : 0<x) (h : Here (left (point x)) 0) (s : run x n<6) :
    Here (left (point (O x n))) (run x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [last] at s ⊢
    exact push (monotonicity (at_pos hx n)).2.1 (ih (by omega)) s

theorem upPath (hx : 0<x) (h : Here (right (point (O x n))) 0) (s : run x n<6) :
    Here (right (point x)) (run x n) := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [run,Nat.add_comm] at s ⊢
    rw [←along] at h
    exact push (monotonicity hx).2.2 (ih (pos hx) h (by omega)) s

theorem atCut (hx : 0<x) (a : run x 9=0)
    (b : run (O (O x 9) (i+j)) 9=0) (s : run (O x 9) (i+j)<6) :
    let y := O x 9
    let z := O y i
    allow (A z) (run y i) (run z j)=true := by
  let y := O x 9
  let z := O y i
  have hy := at_pos hx 9
  have hz := at_pos hy i
  have r : run y i+run z j<6 := by rw [plus] at s; exact s
  have l : Here (left (point z)) (run y i) := downPath hy (fromPast hx a) (by omega)
  have w : run (O z j) 9=0 := by unfold z;rw [shift];exact b
  have f := upPath hz (toFuture (at_pos hz j) w) (show run z j<6 by omega)
  have q := (actual hz).1
  simp only [fits,Bool.and_eq_true] at q
  have p := extract q.2 (show run y i<6 by omega)
  rw [show (left (point z)).testBit (run y i)=true from l] at p
  have o := extract (by simpa only [Bool.not_true,Bool.false_or] using p :
    each (6-run y i) (fun k => !(right (point z)).testBit k || allow (A z) (run y i) k) = true)
      (show run z j<6-run y i by omega)
  rw [show (right (point z)).testBit (run z j)=true from f] at o
  exact o

theorem gap (hx : 0<x) (a : run x 9=0) (b : run (O (O x 9) n) 9=0) :
    run (O x 9) n = 0 ∨ run (O x 9) n = 3 ∨ 5 ≤ run (O x 9) n := by
  by_cases h : 5 ≤ run (O x 9) n
  · exact Or.inr (Or.inr h)
  have e := atCut (i:=0) (j:=n) hx a (by rw [Nat.zero_add];exact b)
    (by rw [Nat.zero_add];omega)
  change allow (A (O x 9)) 0 (run (O x 9) n)=true at e
  have aux (c t : Nat) (u : allow c 0 t=true) : t=0 ∨ t=3 ∨ t=5 := by
    unfold allow at u
    split at u <;> simp_all
  have f := aux _ _ e
  omega

end DecimalRead.Quarter

import MiddleDigits

/-! A finite row of coefficients, read from the low end. Transfer carries
without any digit restrictions, then identify the normalized expansion. -/
namespace ColumnTape
open Coded Middle
set_option maxHeartbeats 1700000
variable {b d n x i : Nat} {u v c : Nat → Nat}

def num (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | d+1, u => u 0 + b * num b d (fun i => u (i+1))

def Legal (b d : Nat) (u : Nat → Nat) := ∀ i, i<d → u i<b

def mirror (d : Nat) (u : Nat → Nat) (i : Nat) := u (d-1-i)

theorem equal (h : ∀ i, i<d → u i = v i) : num b d u=num b d v := by
  induction d generalizing u v with
  | zero => rfl
  | succ d ih =>
    rw [num,num,h 0 (by omega),ih (u:=fun i => u (i+1)) (v:=fun i => v (i+1))
      (fun i hi => h _ (by omega))]

theorem plus (b d : Nat) (u v : Nat → Nat) :
    num b d (fun i => u i + v i)=num b d u + num b d v := by
  induction d generalizing u v with
  | zero => rfl
  | succ d ih =>
    simp only [num,ih (fun i => u (i+1)) (fun i => v (i+1)),Nat.mul_add]
    omega

theorem times (b d k : Nat) (u : Nat → Nat) :
    num b d (fun i => k*u i)=k*num b d u := by
  induction d generalizing u with
  | zero => simp [num]
  | succ d ih =>
    rw [num,num,ih (fun i => u (i+1)),Nat.mul_add k,Nat.mul_left_comm b k]

theorem transfer (h : ∀ i, i<d → u i + c i = v i + b*c (i+1)) :
    num b d u + c 0 = num b d v + b^d*c d := by
  induction d generalizing u v c with
  | zero => simp [num]
  | succ d ih =>
    have s := ih (u:=fun i => u (i+1)) (v:=fun i => v (i+1))
      (c:=fun i => c (i+1)) (fun i hi => h _ (by omega))
    have y := congrArg (b*·) s
    simp only [Nat.mul_add,← Nat.mul_assoc] at y
    rw [num,num,Nat.pow_succ']
    have z := h 0 (by omega)
    omega

theorem shift (b d : Nat) (u : Nat → Nat) :
    num b (d+1) u = num b d u + b^d*u d := by
  induction d generalizing u with
  | zero => simp [num]
  | succ d ih =>
    conv => rhs; rw [num]
    rw [num,ih (fun i => u (i+1)),Nat.mul_add,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem extract (w : Word b) :
    num b w.length (atPos w) = fromLow w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,num,fromLow]
    change a.val + b * _ = _
    have p : (fun i => atPos (a::w) (i+1)) = atPos w := by
      funext i
      simp [atPos]
    rw [p,ih]

theorem represent (hb : 1<b) (n : Nat) :
    num b (width hb n) (low hb n) = n :=
  (extract (digits hb n)).trans (EndpointGrowth.standard_form hb n).1

theorem opposite (hb : 1<b) (n : Nat) :
    num b (width hb n) (high hb n) = Ordinary.rev b n := by
  have z := extract (digits hb n).reverse
  rw [List.length_reverse] at z
  rw [Ordinary.reversal hb]
  exact z

theorem exactDigits (hb : 1<b) (ok : Legal b d u) (top : 0<u (d-1)) (size : 0<d) :
    width hb (num b d u)=d ∧ ∀ i, i<d → low hb (num b d u) i = u i := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    have pos : 0 < num b (d+1) u := by
      rw [shift]
      have t : 0 < b^d*u d := Nat.mul_pos (Nat.pow_pos (n:=d) (show 0<b by omega)) top
      omega
    have dig : digits hb (num b (d+1) u) =
        ⟨u 0,ok 0 (by omega)⟩ :: digits hb (num b d (fun i => u (i+1))) := by
      rw [digits,dite_eq_right (by omega),num]
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ok 0 (by omega)),
        Nat.add_mul_div_left _ _ (show 0<b by omega),Nat.div_eq_of_lt (ok 0 (by omega)),
        Nat.zero_add]
    have g : width hb (num b d (fun i => u (i+1)))=d ∧
        ∀ i, i<d → low hb (num b d (fun i => u (i+1))) i = u (i+1) := by
      cases d with
      | zero => simp [num,width,digits]
      | succ d =>
        exact ih (u:=fun i => u (i+1)) (fun i hi => ok _ (by omega)) top (by omega)
    unfold width low at *
    rw [dig]
    refine ⟨by simp only [List.length_cons,g.1],?_⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [atPos,List.getElem?_cons_succ] using g.2 i (by omega)

theorem reverseNum (hb : 1<b) (ok : Legal b d u) (top : 0<u (d-1)) (size : 0<d) :
    Ordinary.rev b (num b d u)=num b d (mirror d u) := by
  obtain ⟨w,g⟩ := exactDigits hb ok top size
  rw [←opposite hb,w]
  apply equal
  intro i hi
  unfold high
  have t := reflected (digits hb (num b d u)) (j:=i) (by change i<width hb _; omega)
  rw [show (digits hb (num b d u)).length=d from w] at t
  exact t.trans (g _ (by omega))

theorem palDigits (hb : 1<b) (ok : Legal b d u) (top : 0<u (d-1)) (size : 0<d)
    (pal : Ordinary.rev b (num b d u)=num b d u) :
    ∀ i, i<d → u i = u (d-1-i) := by
  obtain ⟨w,g⟩ := exactDigits hb ok top size
  let a := digits hb (num b d u)
  have p : a.reverse=a := by
    apply Ordinary.same_digits hb (by simp)
    exact ((Ordinary.reversal hb _).symm.trans pal).trans
      (EndpointGrowth.standard_form hb _).1.symm
  intro i hi
  have q := reflected a (j:=i) (by change i<width hb _; omega)
  rw [p,show a.length=d from w] at q
  exact (g i hi).symm.trans (q.trans (g _ (by omega)))

end ColumnTape

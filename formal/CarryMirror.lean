import ColumnTape

/-! A symmetric row of raw digit sums with positive ends below the base
is palindromic after normalization exactly when it has no carries.
An overflow forces opposite ends 1 and b-1. -/
namespace ColumnTape
set_option maxHeartbeats 1700000
variable {b m : Nat} {u : Nat → Nat}

def incoming (b : Nat) (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (u i + incoming b u i)/b

def digit (b : Nat) (u : Nat → Nat) (i : Nat) := (u i + incoming b u i)%b

theorem normalized (b : Nat) (u : Nat → Nat) (i : Nat) :
    u i + incoming b u i = digit b u i + b*incoming b u (i+1) :=
  (Nat.mod_add_div _ _).symm

theorem bit (hb : 1<b) (bound : ∀ i, i<m → u i+2≤2*b) (i : Nat) (hi : i≤m) :
    incoming b u i≤1 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [incoming]
    have := bound i (by omega)
    have := ih (by omega)
    have z : (u i+incoming b u i)/b<2 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (by omega)
    omega

theorem noFlow (hb : 1<b) (sym : ∀ i, i<m → u i=u (m-1-i))
    (last : incoming b u m=0)
    (pal : ∀ i, i<m → digit b u i=digit b u (m-1-i)) : Legal b m u := by
  have h (i : Nat) (hi : i≤m) :
      incoming b u i=0 ∧ incoming b u (m-i)=0 := by
    induction i with
    | zero => exact ⟨rfl,last⟩
    | succ i ih =>
      obtain ⟨lo,up⟩ := ih (by omega)
      have a := normalized b u i
      have z := normalized b u (m-1-i)
      rw [lo,sym i (by omega),pal i (by omega)] at a
      rw [show m-1-i+1=m-i by omega,up,Nat.mul_zero] at z
      have x : b*incoming b u (i+1)=0 := by omega
      rw [show m-(i+1)=m-1-i by omega]
      exact ⟨(Nat.mul_eq_zero.mp x).resolve_left (by omega),by omega⟩
  intro i hi
  have f := normalized b u i
  rw [(h i (by omega)).1,(h (i+1) hi).1,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at f
  exact f ▸ (Nat.mod_lt _ (by omega : 0<b))

theorem palindrome (hb : 2<b) (size : 0<m) (sym : ∀ i, i<m → u i=u (m-1-i))
    (bound : ∀ i, i<m → u i+2≤2*b) (pos : 0<u 0) (lo : u 0<b) :
    Ordinary.rev b (num b m u)=num b m u ↔ Legal b m u := by
  have hb' : 1<b := by omega
  have high : u (m-1)=u 0 := (sym 0 size).symm
  have dn : Legal b m (digit b u) := fun _ _ => Nat.mod_lt _ (by omega)
  have f := transfer (d:=m) (u:=u) (v:=digit b u) (c:=incoming b u)
    (fun i _ => normalized b u i)
  rw [incoming,Nat.add_zero] at f
  constructor
  · intro hit
    have last := bit hb' bound m (by omega)
    have z := normalized b u (m-1)
    rw [show m-1+1=m by omega,high] at z
    by_cases h : incoming b u m=0
    · rw [h,Nat.mul_zero] at z f
      rw [Nat.add_zero] at f
      rw [f] at hit
      exact noFlow hb' sym h (palDigits hb' dn (by omega) size hit)
    · have c : incoming b u m=1 := by omega
      have bit' := bit hb' bound (m-1) (by omega)
      rw [c,Nat.mul_one] at f z
      let v := fun i => if i<m then digit b u i else 1
      have eq : num b (m+1) v = num b m u := by
        rw [shift,equal (d:=m) (u:=v) (v:=digit b u) (fun i hi => ite_eq_left hi),f]
        simp [v]
      have ok : Legal b (m+1) v := by
        intro i hi
        unfold v
        split
        · exact dn i (by assumption)
        · exact hb'
      rw [←eq] at hit
      have p := palDigits hb' ok (by simp [v]) (by omega) hit 0 (by omega)
      simp [v,digit,incoming,size,Nat.mod_eq_of_lt lo] at p
      omega
  · intro ok
    rw [reverseNum hb' ok (by omega) size]
    exact equal (fun i hi => (sym i hi).symm)

#print axioms palindrome
end ColumnTape

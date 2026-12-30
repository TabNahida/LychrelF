import SyntheticQuotient

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {R : Type} [CommRing R]
variable {x y z u a b c h s t : R} {f g : Nat → R} {w : List Int}

namespace Term
variable {n : Nat}

theorem bound (p : 0<n) : 0<B^n ∧ 3*B^n<A^n := by
  have t : 0<B := by decide
  have l : B<A := by decide
  cases n with
  | zero => omega
  | succ n =>
    clear p
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [Int.pow_succ B (n+1),Int.pow_succ A (n+1),
        ←Int.mul_assoc]
      have r : 0<A^(n+1) := by omega
      exact ⟨Int.mul_pos ih.1 t,
        Int.lt_trans (Int.mul_lt_mul_of_pos_right ih.2 t) (Int.mul_lt_mul_of_pos_left l r)⟩

theorem bracket (p : 0<n) :
    0<N n ∧ N n<A^n ∧ A^n<K n ∧ K n<2*N n := by
  have := bound p
  unfold K N
  omega

theorem denN (p : 0<n) : Bez den (N n) := by
  obtain ⟨a,b,h⟩ := ((DecimalSignal.base.pow n).sym.pow n).sym
  have r : Bez (A^n) (N n) := ⟨a+b,-b,by rw [N]; grind⟩
  have s : Bez (B^n) (N n) := ⟨a+b,a,by rw [N];grind⟩
  cases n with
  | zero => omega
  | succ n =>
    exact (r.of_dvd (c:=A) (by rw [Int.pow_succ];simp)).times
      (s.of_dvd (c:=B) (by rw [Int.pow_succ];simp))

theorem clear_root (n : Nat) : root^n*(B:Rat)^n=(↑(A^n:Int):Rat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (by decide +kernel : root*(B:Rat)=(A:Rat))
    rw [Rat.pow_succ,Rat.pow_succ,Int.pow_succ]
    grind

theorem scale_B (n : Nat) (q v : Rat) :
    ideal q v ↔ ideal (q*(B:Rat)^n) v := by
  have r : Local (1/(B:Rat)) := ⟨1,A,by decide +kernel⟩
  refine ideal_equiv ((Local.int B).pow n) (r.pow n) ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have := (by decide +kernel : (B:Rat)*(1/(B:Rat))=1)
    rw [Rat.pow_succ,Rat.pow_succ]
    grind

theorem periodic (p : 0<n) : Index (root^n-1) (N n) := by
  apply (normal (denN p) (bracket p).1).change
  intro y
  rw [scale_B n (root^n-1),show (root^n-1)*(B:Rat)^n=
    root^n*(B:Rat)^n-1*(B:Rat)^n by grind,clear_root,Rat.one_mul,N,
    Rat.intCast_sub,Ring.intCast_pow B]

theorem antiperiodic (p : 0<n) : Index (root^n+1) (K n) := by
  have g := (DecimalSignal.unit_A p).times (DecimalSignal.unit_B p)
  have := bracket p
  apply (normal (m:=K n) g (by omega)).change
  intro y
  rw [scale_B n (root^n+1),Rat.add_mul,clear_root,Rat.one_mul,K,
    Rat.intCast_add,Ring.intCast_pow B]

theorem double (p : 0<n) : N (2*n)=N n*K n ∧ Bez (N n) (K n) := by
  refine ⟨?_,(DecimalSignal.disjoint p).of_dvd (by simp)⟩
  rw [Nat.two_mul,N,N,K,Int.pow_add,Int.pow_add]
  grind

theorem jump_index : Index (val jump) (N 1) := by
  apply (normal (denN (by decide : 0<1)) (bracket (by decide)).1).change
  intro y
  have h : Local (-1/(A:Rat)) := ⟨1,-B,by decide +kernel⟩
  rw [ideal_equiv (q:=((↑(-A:Int)):Rat)) (Local.int _) h (by decide +kernel),
    show val jump*(↑(-A:Int):Rat)=(↑(N 1):Rat) by decide +kernel]

theorem proper : ¬ideal (val jump) 1 := by
  intro h
  apply (by decide +kernel : ¬N 1∣1-0)
  apply (jump_index.2.2 1 0).mp
  rw [Rat.intCast_one,Rat.intCast_zero,show (1:Rat)-0=1 by grind]
  exact h

end Term

end DecimalSynthetic

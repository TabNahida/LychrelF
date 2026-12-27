import CarryMirror

/-! The difference between a normalized symmetric row and its reversal
encodes all carries, in reverse order. Leading zero padding is retained. -/
namespace ColumnTape
open Ordinary
set_option maxHeartbeats 2200000
variable {b d : Nat} {u v c : Nat → Nat}

def back (b d : Nat) (c : Nat → Nat) := num b (d+1) (fun i => c (d-i))

theorem digitsEq (hb : 1<b) (a : Legal b d u) (f : Legal b d v)
    (z : num b d u=num b d v) : ∀ i, i<d → u i=v i := by
  induction d generalizing u v with
  | zero => intro i hi; omega
  | succ d ih =>
    rw [num,num] at z
    intro i hi
    cases i with
    | zero =>
      have e := congrArg (·%b) z
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a 0 (by omega)),
        Nat.mod_eq_of_lt (f 0 (by omega))] using e
    | succ i =>
      have e := congrArg (·/b) z
      simp only [Nat.add_mul_div_left _ _ (show 0<b by omega),Nat.div_eq_of_lt (a 0 (by omega)),
        Nat.div_eq_of_lt (f 0 (by omega)),Nat.zero_add] at e
      exact ih (u:=fun i => u (i+1)) (v:=fun i => v (i+1))
        (fun i hi => a _ (by omega)) (fun i hi => f _ (by omega)) e i (by omega)

theorem offset (lo : c 0=0) (hi : c (d+1)=0) (b : Nat) :
    num b (d+1) (fun i => c (d-i+1)) = b*back b d c := by
  have a : back b d c = num b d (fun i => c (d-i)) := by
    unfold back
    rw [shift,Nat.sub_self,lo,Nat.mul_zero,Nat.add_zero]
  rw [num,Nat.sub_zero,hi,Nat.zero_add,a]
  exact congrArg (b*·) (equal (fun i h => by rw [show d-(i+1)+1=d-i by omega]))

theorem difference (hb : 1<b) (sym : ∀ i, i≤d → u i=u (d-i))
    (ok : Legal b (d+1) v) (top : 0<v d) (lo : c 0=0) (hi : c (d+1)=0)
    (norm : ∀ i, i≤d → u i+c i=v i+b*c (i+1)) :
    num b (d+1) u = rev b (num b (d+1) u)+(b*b-1)*back b d c := by
  have a := transfer (b:=b) (d:=d+1) (u:=u) (v:=v) (c:=c)
    (fun i k => norm i (by omega))
  simp only [hi,Nat.mul_zero,lo,Nat.add_zero] at a
  have g : num b (d+1) u+back b d c=rev b (num b (d+1) u)+b*(b*back b d c) := by
    conv => rhs; rw [a,reverseNum hb ok (by simpa using top) (by omega)]
    rw [←offset lo hi,←times,←plus]
    unfold back
    rw [←plus]
    apply equal
    intro i hi
    rw [sym i (by omega)]
    exact norm _ (by omega)
  have f : (b*b-1)*back b d c+back b d c=b*(b*back b d c) := by
    rw [←Nat.succ_mul,show (b*b-1).succ=b*b by
      have := Nat.mul_pos (show 0<b by omega) (show 0<b by omega);omega,Nat.mul_assoc]
  omega

theorem resolved (hb : 2<b) (sym : ∀ i, i≤d → u i=u (d-i))
    (bound : ∀ i, i<d+1 → u i+2≤2*b) (start : 0<u 0) (short : u 0+1<b) :
    incoming b u (d+1)=0 ∧ 0<digit b u d ∧
    num b (d+1) u=rev b (num b (d+1) u)+(b*b-1)*back b d (incoming b u) := by
  have hb' : 1<b := by omega
  have z := bit hb' bound d (by omega)
  have h := normalized b u d
  rw [sym d (by omega),Nat.sub_self] at h
  have a : incoming b u (d+1)=0 := by
    rw [incoming,sym d (by omega),Nat.sub_self]
    exact Nat.div_eq_of_lt (by omega)
  rw [a,Nat.mul_zero] at h
  have p : 0<digit b u d := by omega
  exact ⟨a,p,difference hb' sym (v:=digit b u) (fun _ _ => Nat.mod_lt _ (by omega))
    p rfl a (fun i _ => normalized b u i)⟩

theorem force (hb : 2<b) (sym : ∀ i, i≤d → u i=u (d-i))
    (bound : ∀ i, i<d+1 → u i+2≤2*b) (start : 0<u 0) (short : u 0+1<b)
    (bits : ∀ i, c i≤1) (hi : c (d+1)=0)
    (eq : num b (d+1) u=rev b (num b (d+1) u)+(b*b-1)*back b d c) :
    ∀ i, i≤d → b*c (i+1) ≤ u i+c i ∧ u i+c i<b*c (i+1)+b := by
  obtain ⟨h,_,a⟩ := resolved hb sym bound start short
  have k : 1<b*b := by
    have := Nat.mul_le_mul (show 2≤b by omega) (show 2≤b by omega)
    omega
  have e := Nat.eq_of_mul_eq_mul_left (show 0<b*b-1 by omega) (Nat.add_left_cancel (a.symm.trans eq))
  have small : 1<b := by omega
  have diff : ∀ i, i≤d+1 → incoming b u i=c i := by
    intro i li
    by_cases q : i=d+1
    · rw [q,h,hi]
    have j := digitsEq small (d:=d+1) (u:=fun i => incoming b u (d-i))
      (v:=fun i => c (d-i)) (fun j _ => Nat.lt_of_le_of_lt (bit small bound _ (by omega)) small)
      (fun j _ => Nat.lt_of_le_of_lt (bits _) small) e (d-i) (by omega)
    rwa [show d-(d-i)=i by omega] at j
  intro i li
  have n := normalized b u i
  have p : digit b u i<b := Nat.mod_lt _ (by omega)
  rw [diff i (by omega),diff (i+1) (by omega)] at n
  omega

#print axioms force
end ColumnTape

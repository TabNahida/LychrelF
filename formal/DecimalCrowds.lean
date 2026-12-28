import CrowdHarvest

/-!
The power in the earlier root bound can be increased from 1/2 to
11/21. The proof uses ordinary base-ten addition and natural numbers.
There is no distribution assumption on an orbit.
-/
namespace DecimalCrowds
open DecimalRoots
open VanLandingham (append_at)
variable {x n k t l i s a : Nat}

/-- Integer condition for a group of more than k active positions in
the first n columns, sometime during the next 10*n rows. -/
def Enough (n k : Nat) : Prop :=
  (11*k-1)^10*(12*k)^11 < 10^10*(n-k)^11

theorem timescale (p : 0<x) (room : 2*n+2≤W x) (size : 0<k)
    (budget : Enough n k) :
    ∃ t, t<10*n ∧ k < tally n (hole (O x t) 0) := by
  unfold Enough at budget
  have kn : k<n := by
    apply Classical.byContradiction
    intro z
    rw [show n-k=0 by omega] at budget
    simp at budget
  apply Classical.byContradiction
  intro absent
  have few (s : Nat) (u : s<10*n) : tally n (hole (O x s) 0) ≤ k :=
    Nat.le_of_not_lt (fun v => absent ⟨s,u,v⟩)
  have lower : 5*n*(n-k) ≤ surplus x n (10*n) k := by
    unfold surplus
    have := cleared p room few
    rw [Nat.mul_sub, Nat.mul_right_comm 5 n k]
    omega
  have upper : 6*totalAt x n (10*n) 0 hole ≤ 5*n*(12*k) := by
    have z := Nat.mul_le_mul_left 6 (sparse few)
    rw [← Nat.mul_assoc 6,← Nat.mul_assoc 6] at z
    rw [← Nat.mul_assoc, Nat.mul_right_comm 5 n 12]
    exact z
  have h := energy p (show n+k≤W x by omega) (10*n) size
  have c : (5*n)^11 * (10^10*(n-k)^11) ≤ (5*n)^11 * ((11*k-1)^10*(12*k)^11) := by
    calc
      _ = 10^10*(5*n*(n-k))^11 := by rw [Nat.mul_pow (5*n) (n-k)]; ac_rfl
      _ ≤ 10^10*(surplus x n (10*n) k)^11 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower 11)
      _ ≤ _ := h
      _ ≤ (11*k-1)^10*(5*n*(12*k))^11 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 11)
      _ = _ := by rw [Nat.mul_pow (5*n) (12*k)]; ac_rfl
  exact Nat.not_le_of_gt budget (Nat.le_of_mul_le_mul_left c (Nat.pow_pos (by omega)))

theorem scales (sp : 0<s) (ceiling : k≤s^11) (wide : 15*s^21≤n) : Enough n k := by
  have sk : k≤s^21 := Nat.le_trans ceiling (Nat.pow_le_pow_right sp (by decide))
  have a : 11*k-1≤11*s^11 := by omega
  have b : 12*k≤12*s^11 := by omega
  have d : 14*s^21≤n-k := by omega
  have e : 11^10*12^11 < 10^10*14^11 := by decide
  calc
    (11*k-1)^10*(12*k)^11 ≤ (11*s^11)^10*(12*s^11)^11 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left a 10) (Nat.pow_le_pow_left b 11)
    _ = (11^10*12^11)*s^(21*11) := by
      rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
          show 21*11=11*10+11*11 by decide,Nat.pow_add]
      ac_rfl
    _ < (10^10*14^11)*s^(21*11) := Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos sp)
    _ = 10^10*(14*s^21)^11 := by rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]
    _ ≤ 10^10*(n-k)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 11)

theorem batch (p : 0<x) (room : 2*n+2≤W x) (budget : Enough n (k+3)) :
    ∃ t f, t≤10*n+1 ∧ Family (O x t) k f := by
  obtain ⟨t,le,a⟩ := timescale p room (by omega) budget
  have u := (width_between x t).1
  have m := obtainMany (n:=n) (x:=O x t) (k:=k+2) (by omega) (by omega)
  obtain ⟨s,b,ms,r⟩ := prepare (ow _ t p) (by omega) m
  obtain ⟨f,g⟩ := many_roots ms r
  have h : O x (t+s) = O (O x t) s := append_at ten rfl _
  exact ⟨t+s,f,by omega,h.symm ▸ g⟩

theorem stronger (p : 0<x) (room : 30*s^21+2≤W x) (ks : k+3≤s^11) :
    ∃ t f, t≤150*s^21+1 ∧ Family (O x t) k f := by
  have sp : 0<s := by
    by_cases z : s=0
    · rw [z] at ks
      simp at ks
    omega
  obtain ⟨t,f,le,b⟩ := batch (n:=15*s^21) p (by omega) (scales sp ks (by omega))
  exact ⟨t,f,by omega,b⟩

theorem conditional (p : VanLandingham.Lychrel 10 x) (room : 30*s^21+2≤W x)
    (ks : k+3≤s^11) :
    ∃ t f, t≤150*s^21+1 ∧ Family (O x t) k f ∧
      ∀ i, Coded.Lychrel ten (f i) := by
  obtain ⟨t,f,u,h⟩ := stronger p.1 room ks
  exact ⟨t,f,u,h,fun i => transfer p (h.2 i).2.2 (h.2 i).2.1⟩

#print axioms timescale
#print axioms scales
#print axioms batch
#print axioms stronger
#print axioms conditional
end DecimalCrowds

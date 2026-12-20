import ExactSound

/-! Time required to achieve j positive-time visits. Each added
step can increase the credit by at most two units. The charge for
zero outstanding visits is fixed at 106. -/
namespace FourPhase.Prefix.Exacts
open Orbit Numeric

variable {root t : Tree} {d n : Nat} {f : Nat → Tree}

def Charged (root : Tree) (n k p : Nat) :=
  ∃ b : Bool, hit (next n) ≤ b.toNat ∧
    paid p (advance (read root (seg (q (next n)) 0 k)) b) (δ n) = true

theorem pay {k p : Nat} (pos : 0 < n)
    (ok : scan root d (.leaf p) k (low (q n) 0 k) (big (q n) 0 k) = true) :
    Charged root n k p := by
  obtain ⟨b,x,z⟩ := projected pos root k
  refine ⟨b,x,?_⟩
  rw [←z,← grow_exact pos k]
  cases d <;> rw [scan] at ok <;> obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  all_goals
    have e : h n k ≤ 1 := bit_bound _ _
    rcases show h n k=0 ∨ h n k=1 by omega with s|s
    · rw [s,Nat.add_zero]; exact u
    · rw [s]; exact v

theorem descend (pos : 0 < n) (j : Nat)
    (ok : scan root d t j (low (q n) 0 j) (big (q n) 0 j) = true) :
    ∃ l, j ≤ l ∧ l ≤ j+d ∧ Charged root n l (read t (seg (q n) j d)) := by
  induction d generalizing t j with
  | zero =>
    cases t with
    | leaf p => exact ⟨j, Nat.le_refl _, Nat.le_refl _, pay pos ok⟩
    | fork => simp [scan] at ok
  | succ d ih =>
    cases t with
    | leaf p =>
      rw [leaf_read]
      exact ⟨j, Nat.le_refl _, by omega, pay pos ok⟩
    | fork p f =>
      have a := (split_node ok n j).2
      have e := low_succ (q n) 0 j
      have r := big_succ (q n) 0 j
      rw [Nat.zero_add] at e r
      rw [←e,←r] at a
      obtain ⟨l,u,v,x⟩ := ih (j+1) a
      rw [seg,read]
      exact ⟨l, by omega, by omega, x⟩

def fee (f : Nat → Tree) (d n : Nat) := read (f (q n 0)) (seg (q n) 1 d)

theorem start (ok : Valid d f) (pos : 0 < n) :
    Cheaper (f (q n 0)).cap initial ∧
    scan (.fork initial f) d (f (q n 0)) 1 (q n 0) (q n 0) = true := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (first pos))
  exact ⟨child h.1,h.2⟩

theorem charge (ok : Valid d f) (pos : 0 < n) :
    Cheaper (fee f d n) initial ∧
    ∃ b : Bool, hit (next n) ≤ b.toNat ∧ ∀ j, 0 < j → j ≤ 12 →
        step (cost (fee f d n) j) (cost (fee f d (next n)) (j-b.toNat)) (b.toNat+2*δ n) := by
  have init := start ok pos
  refine ⟨fun i hi => Nat.le_trans (under init.2 n 1 d i hi) (init.1 i hi),?_⟩
  have z₁ : scan (.fork initial f) d (f (q n 0)) 1 (low (q n) 0 1) (big (q n) 0 1) = true := by
    simp only [low,Numeric.big,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero]; exact init.2
  obtain ⟨l,u,v,b,hb,z⟩ := descend (d:=d) (t:=f (q n 0)) pos 1 z₁
  have c := (start ok (n:=next n) (by unfold next; omega)).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have e := refine c (next n) 1 k (d-k)
  rw [show k+(d-k) = d by omega] at e
  rw [seg,read] at z
  refine ⟨b,hb,?_⟩
  intro j hj ub
  exact smaller (charged z hj ub) (e (j-b.toNat) (by omega))

theorem shift_orbit (n t : Nat) :
    Ordinary.orbit 10 n (t+1) = Ordinary.orbit 10 (next n) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Ordinary.orbit,ih,Ordinary.orbit.eq_2]

theorem shift_hits (n t : Nat) :
    hits n (t+1) = hit (next n) + hits (next n) t := by
  induction t with
  | zero => simp only [hits,Ordinary.orbit,next,Nat.zero_add,Nat.add_zero]
  | succ t ih => rw [hits,ih,shift_orbit,hits.eq_2 (next n),Nat.add_assoc]

theorem clock (ok : Valid d f) (pos : 0 < n) (t j : Nat) (hj : j ≤ 12) (att : j ≤ hits n t) :
    106 ≤ 2*t + cost (fee f d n) j := by
  induction t generalizing n j with
  | zero =>
    rw [hits] at att
    rw [show j=0 by omega,cost]; omega
  | succ t ih =>
    by_cases e : j=0
    · rw [e,cost]; omega
    obtain ⟨b,hb,hp⟩ := (charge ok pos).2
    rw [shift_hits] at att
    have a := ih (n:=next n) (by unfold next; omega) (j-b.toNat) (by omega) (by omega)
    have z := (hp j (by omega) hj).1
    omega

theorem lower (ok : Valid d f) (pos : 0 < n) (t j : Nat) (hj : j ≤ 12) (att : j ≤ hits n t) :
    106 ≤ 2*t + cost initial j := by
  have := clock ok pos t j hj att
  have := (charge ok pos).1 j hj
  omega

#print axioms FourPhase.Prefix.Exacts.charge
#print axioms FourPhase.Prefix.Exacts.shift_hits
#print axioms FourPhase.Prefix.Exacts.clock
#print axioms FourPhase.Prefix.Exacts.lower
end FourPhase.Prefix.Exacts

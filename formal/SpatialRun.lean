import SpatialWall

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

def Repeats (x p t : Nat) := ∀ i, i≤t → Period hb (orbit b x i) p

def Short (x : Nat) := ∃ p, 2*p ≤ width hb x ∧ Period hb x p

theorem up (x t : Nat) : width hb x ≤ width hb (orbit b x t) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (Middle.length_step hb _).1

theorem jump (x i : Nat) :
    width hb (orbit b x i) ≤ width hb (orbit b x (i+1)) := (Middle.length_step hb _).1

theorem cap (h : Repeats hb x p t) (wide : p<width hb x)
    (wall : p ∣ m) (start : width hb x≤m) : width hb (orbit b x t) ≤ m := by
  induction t with
  | zero => exact start
  | succ i ih =>
    have u := ih (fun j hj => h j (by omega))
    have a := up hb x i
    have r := (Middle.length_step hb (orbit b x i)).2
    change width hb (next b (orbit b x i))≤m
    by_cases z : width hb (orbit b x i)=m
    · have g := no_cross hb (h i (by omega)) (h (i+1) (by omega)) (by rwa [z]) (by omega)
      rw [(Middle.grows hb _ (Middle.positive hb (by omega))).1,g,z,Nat.add_zero]
      exact Nat.le_refl _
    omega

theorem near_multiple (q : 0<p) (w : Nat) :
    ∃ m, p ∣ m ∧ w≤m ∧ m<w+p := by
  by_cases z : w%p=0
  · exact ⟨w,Nat.dvd_of_mod_eq_zero z,Nat.le_refl _,by omega⟩
  have a := Nat.mod_lt w q
  have r := Nat.mod_add_div w p
  refine ⟨p*(w/p+1),⟨_,rfl⟩,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem span (h : Repeats hb x p t) (wide : p<width hb x) :
    width hb (orbit b x t)<width hb x+p := by
  obtain ⟨m,l,u,hp⟩ := near_multiple (h 0 (Nat.zero_le _)).1 (width hb x)
  exact Nat.lt_of_le_of_lt (cap hb h wide l u) hp

theorem retain (base : 3 ≤ b) (h : Period hb x p) (small : 2*p ≤ width hb x)
    (all : ∀ i, i≤t → Short hb (orbit b x i)) :
    Repeats hb x p t := by
  intro i hi
  induction i with
  | zero => exact h
  | succ i ih =>
    have u := ih (by omega)
    obtain ⟨e,sz,g⟩ := all _ hi
    have v := up hb x (i+1)
    by_cases eq : p=e
    · exact eq.symm ▸ g
    exact passes hb base u g (show p+e<width hb (orbit b x (i+1)) by omega)

theorem long_row (base : 3 ≤ b) (h : Period hb x p) (small : 2*p≤width hb x)
    (rise : width hb x+p≤width hb (orbit b x t)) :
    ∃ i, i≤t ∧ ¬Short hb (orbit b x i) := by
  apply Classical.byContradiction
  intro f
  have all (i : Nat) (hi : i≤t) : Short hb (orbit b x i) := by
    apply Classical.byContradiction
    exact fun z => f ⟨i,hi,z⟩
  exact (Nat.not_lt_of_le rise) (span hb (retain hb base h small all) (by have := h.1; omega))

theorem long_again (base : 3≤b) (pos : 0<x) (s : Nat) :
    ∃ j, s ≤ j ∧ ¬Short hb (orbit b x j) := by
  let y := orbit b x s
  have py : 0<y := (Ordinary.increasing hb pos s).1
  by_cases f : Short hb y
  · obtain ⟨p,r,h⟩ := f
    let l := (b-1).log2+1
    have u : b ≤ 2^l+1 := by have : b-1 < 2^l := Nat.lt_log2_self; omega
    let t := (l+2)*p
    have m := Middle.wait_bound hb py u t
    have gain : width hb y+p ≤ width hb (orbit b y t) := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a:=l+2)
      rw [Nat.mul_add,Nat.add_comm]
      exact m
    obtain ⟨i,_,e⟩ := long_row hb base h r gain
    refine ⟨s+i,by omega,?_⟩
    rw [Middle.shift]
    exact e
  exact ⟨s,Nat.le_refl _,f⟩

end Spatial

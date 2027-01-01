import PellTotal
import SeparatedCopies

/-! The count concerns actual starting integers. Their first three rows
are nonpalindromic and the later rows have the schedule of 196 up to
the width bound. No assertion about an unbounded orbit of one copy. -/
namespace PellOrbit
open PellFront (T W target)
open Guard.Budget (ten)
open DecimalDelay (out seen different)
open Ordinary (rev orbit)
open Separated (twin)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {x n r i : Nat}

def clean (q : List Nat) :=
  q.headD 0 % 2 = 1 ∧ ∀ a ∈ [0,1], ∀ b ∈ [0,1],
    different q a = true ∧ different (out q a) b = true

instance (q : List Nat) : Decidable (clean q) := by unfold clean; infer_instance

private theorem test : clean [7,13,12] ∧ clean [7,13,17] ∧ clean [7,18,2] ∧
    clean [7,18,7] ∧ clean [1,13,7,16] := by decide +kernel

private theorem early (p : 0 < x) (k : Nat) (h : clean (seen x (k+1))) :
    x ≠ rev 10 x ∧ T x ≠ rev 10 (T x) ∧ T (T x) ≠ rev 10 (T (T x)) := by
  have bit (u : Nat) : Middle.upper ten u (k+1) ∈ [0,1] := by
    have := Middle.hi_bit ten u (k+1)
    simp; omega
  obtain ⟨r,s⟩ := h.2 _ (bit x) _ (bit (T x))
  obtain ⟨e,z⟩ := DecimalDelay.output p (k+1)
  rw [e] at s
  have q : 0 < T x := Nat.add_pos_left p _
  refine ⟨?_,z r,(DecimalDelay.output q _).2 s⟩
  intro eq
  have a := (Ordinary.palindrome ten _).mp eq
  have b : Middle.low ten x = Middle.high ten x := by
    unfold Middle.low Middle.high; rw [← a]
  have c : Middle.pair ten x 0 % 2 = 1 := h.1
  rw [Middle.pair,b] at c
  omega

theorem before (p : 0 < x) (h : T (T (T x))=target n) :
    x ≠ rev 10 x ∧ T x ≠ rev 10 (T x) ∧ T (T x) ≠ rev 10 (T (T x)) := by
  obtain ⟨a,b,c,d,e⟩ := test
  rcases (PellFront.front p h).2 with ⟨_,q,_⟩|⟨_,u⟩
  · exact early p 3 (by rw [q]; exact e)
  rcases u with ⟨q,_⟩|⟨q,_⟩|⟨q,_⟩|⟨q,_⟩
  · exact early p 2 (by rw [q]; exact a)
  · exact early p 2 (by rw [q]; exact b)
  · exact early p 2 (by rw [q]; exact c)
  · exact early p 2 (by rw [q]; exact d)

theorem start : orbit 10 196 3 = 7436 := by decide +kernel

theorem offset (u i : Nat) : orbit 10 u (3+i) = orbit 10 (orbit 10 u 3) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,orbit,ih,orbit.eq_2 10 (orbit 10 u 3)]

theorem schedule (h : T (T (T x))=target n) (room : W (orbit 10 196 r) ≤ n+4)
    (lo : 3 ≤ i) (hi : i ≤ r) :
    orbit 10 x i = orbit 10 196 i*(10^(n+4)+1) ∧
    W (orbit 10 x i) = W (orbit 10 196 i)+(n+4) ∧
    (orbit 10 x i = rev 10 (orbit 10 x i) ↔ orbit 10 196 i = rev 10 (orbit 10 196 i)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
  have z : orbit 10 x 3 = twin 10 7436 (n+4) := by
    change T (T (T x)) = _
    rw [h,target,twin,Nat.mul_add,Nat.mul_one]
  rw [offset,start] at room
  rw [offset,offset 196,z,start]
  have p : 0 < 7436 := by decide
  have s := Separated.twin_preserves ten p room (show d ≤ t by omega)
  refine ⟨?_,s.1,s.2.2⟩
  rw [Separated.twin_orbit ten p room (show d ≤ t by omega),twin,Nat.mul_add,Nat.mul_one]

theorem all_steps (p : 0 < x) (h : T (T (T x))=target n)
    (room : W (orbit 10 196 r) ≤ n+4) (hi : i ≤ r) :
    orbit 10 x i = rev 10 (orbit 10 x i) ↔ orbit 10 196 i = rev 10 (orbit 10 196 i) := by
  by_cases lo : 3 ≤ i
  · exact (schedule h room lo hi).2.2
  obtain ⟨a,b,c⟩ := before p h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact iff_of_false a (by decide +kernel)
  · exact iff_of_false b (by decide +kernel)
  · exact iff_of_false c (by decide +kernel)

end PellOrbit

import DecimalBothWidths

/-!
Splitting by intermediate length cannot increase the maximum
when we fix the width of the target only.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1200000

theorem byLength {w : W} {n : Nat} (p : 0<lead w) (pr : Proper (n+1) (mirrorSum w)) :
    w.length=n ∨ w.length=n+1 := by
  have a := canonicalWidth p
  have b := mirrorBound w
  obtain ⟨l,u⟩ := pr
  rw [Nat.add_sub_cancel] at l
  by_cases h : w.length < n
  · have e := Nat.pow_le_pow_right (by decide : 0<10) h
    rw [Nat.pow_succ] at e
    omega
  by_cases h' : n+1 < w.length
  · have e := Nat.pow_le_pow_right (by decide : 0<10) (show n+1≤w.length-1 by omega)
    unfold mirrorSum at u
    omega
  omega

theorem onlyWide {ys : List W} {n N : Nat} (nd : ys.Nodup)
    (ok : ∀ y ∈ ys, y.length=n ∧ mirrorSum y=N ∧ Reached y) :
    ys.length ≤ maximum n := upperWords nd ok

theorem onlyShort {ys : List W} {n N : Nat} (large : 2 ≤ n) (nd : ys.Nodup)
    (ok : ∀ y ∈ ys, y.length=n ∧ mirrorSum y=N ∧ Real .c 1 y) :
    ys.length ≤ extra n := by
  cases ys with
  | nil => exact Nat.zero_le _
  | cons y ys =>
    obtain ⟨l,h,_⟩ := ok y (by simp)
    obtain ⟨z,q,p⟩ := hasProfile y
    have zlen := (profileWidth p).symm.trans l
    have pos : 1 ≤ q.length := by
      cases z <;> simp [span,middle] at zlen <;> omega
    obtain ⟨v,u,_,inc⟩ := upperCover z q pos .c 1
    have sub : y::ys ⊆ v := by
      intro w i
      obtain ⟨a,b,c⟩ := ok w i
      exact inc w (sameProfile p (a.trans l.symm) (b.trans h.symm)) (tail c)
    rw [extraPairs (by rw [zlen];assumption),zlen] at u
    exact Nat.le_trans (nd.length_le_of_subset sub) u

theorem mixedWords {ys : List W} {n N : Nat} (nd : ys.Nodup)
    (pr : Proper (n+1) N)
    (ok : ∀ y ∈ ys, 0<lead y ∧ mirrorSum y=N ∧ Parent y) :
    ys.length ≤ joint (n+1) := by
  have lengths (y : W) (i : y ∈ ys) : y.length=n ∨ y.length=n+1 :=
    byLength (ok y i).1 (by rw [(ok y i).2.1];assumption)
  by_cases hasV : ∃ v ∈ ys, v.length=n
  · obtain ⟨v,iv,lv⟩ := hasV
    by_cases hasU : ∃ u ∈ ys, u.length=n+1
    · obtain ⟨u,iu,lu⟩ := hasU
      have use (w : W) (iw : w ∈ ys) (a : w.length=n+1)
          (x : W) (ix : x ∈ ys) (b : x.length=n) :=
        mixed (ok w iw).1 (ok x ix).1 a b
          ((ok w iw).2.1.trans (ok x ix).2.1.symm) (ok w iw).2.2 (ok x ix).2.2
      have hn := (use u iu lu v iv lv).1
      let s := ys.filter (fun w => w.length==n)
      let t := ys.filter (fun w => w.length==n+1)
      have sub : ys ⊆ s++t := by
        intro w i
        rcases lengths w i with a|a <;> simp [s,t,a,i]
      have small : s.length ≤ maximum n := by
        apply onlyWide (N:=N) (nd.filter _)
        intro w i
        obtain ⟨j,e⟩ := List.mem_filter.mp i
        have f := eq_of_beq e
        exact ⟨f,(ok w j).2.1,(use u iu lu w j f).2.2⟩
      have big : t.length ≤ extra (n+1) := by
        apply onlyShort (N:=N) (by omega) (nd.filter _)
        intro w i
        obtain ⟨j,e⟩ := List.mem_filter.mp i
        have f := eq_of_beq e
        exact ⟨f,(ok w j).2.1,(use w j f v iv lv).2.1⟩
      have a := nd.length_le_of_subset sub
      rw [List.length_append] at a
      exact Nat.le_trans (Nat.le_trans a (Nat.add_le_add small big)) (adjacent n hn)
    · have hn : 1≤n := by
        by_cases e : n=0
        · have p := (ok v iv).1
          rw [List.length_eq_zero_iff.mp (lv.trans e)] at p
          simp [lead] at p
        omega
      apply Nat.le_trans _ (Rise.monotone n hn)
      apply wordUpper (N:=N) nd
      intro y iy
      exact ⟨(lengths y iy).resolve_right (fun k => hasU ⟨y,iy,k⟩),(ok y iy).2⟩
  · apply wordUpper (N:=N) nd
    intro y iy
    exact ⟨(lengths y iy).resolve_left (fun k => hasV ⟨y,iy,k⟩),(ok y iy).2⟩

#print axioms mixedWords
end DecimalAncestor.Rise

import QuadLink

/-! Necessary six sums before the last possible arrival. -/
namespace Quaternary
open Table Middle Shift Slow

theorem lastPair {x : Tape} (e : Accept p14 x) : Head 5 x ∨ Head 6 x := by
  by_cases l : 2≤x.length
  · obtain ⟨a,u,b,rfl⟩ := split x l
    have g := inSums a b
    rw [Accept.pair_iff] at e
    simp only [sums,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with v|v|v|v|v|v|v <;> rw [v] at e <;> first
    | exact False.elim (never _ e)
    | exact Or.inl ⟨a,u,b,rfl,v⟩
    | exact Or.inr ⟨a,u,b,rfl,v⟩
  match x with
  | [] => exact False.elim (Bool.false_ne_true (Accept.nil_iff.mp e))
  | [a] =>
    have q := Accept.one_iff.mp e
    change Nat.testBit 0 (a.val+1)=true at q
    simp at q
  | _::_::_ => simp at l

def Six (x : Tape) := Tag [6,3,4,2,4,5] x ∨ Tag [6,3,4,2,4,6] x

theorem six {w : Nat → Tape} (h : Runs w) (e : ¬ Head 3 (w 8)) : Six (w 0) := by
  have g (i : Nat) (l : i≤8) : Accept p12 (w i) :=
    pass (fun m => e (hold h m l)) (notBad (h.later i))
  have r10 := sound start10 (h 10) (always _) (always _)
  have r9 := sound start9 (h 9) (always _) r10
  have r8 := sound start8 (h 8) (g 8 (by decide)) r9
  have r7 := sound start7 (h 7) (g 7 (by decide)) r8
  have r6 := sound start6 (h 6) (g 6 (by decide)) r7
  have r5 := sound start5 (h 5) (g 5 (by decide)) r6
  have r4 := sound start4 (h 4) (g 4 (by decide)) r5
  have r3 := sound start3 (h 3) (g 3 (by decide)) r4
  have r2 := sound start2 (h 2) (g 2 (by decide)) r3
  have r1 := sound start1 (h 1) (g 1 (by decide)) r2
  have r0 := sound start0 (h 0) (g 0 (by decide)) r1
  change Accept (need 6 (need 3 (need 4 (need 2 (need 4 p14))))) (w 0) at r0
  simp only [need_iff] at r0
  obtain ⟨a,b,c,d,f,u⟩ := r0
  rcases lastPair u with p|p
  · exact Or.inl ⟨a,b,c,d,f,p,True.intro⟩
  · exact Or.inr ⟨a,b,c,d,f,p,True.intro⟩

theorem needed {n : Nat} (a : Regime base 2 n)
    (l : ∀ x, sample 4 2 n 8 ≠ num 0 (pad x)) : ∃ x, n=num 0 x ∧ Six x := by
  obtain ⟨w,f,h⟩ := track a
  refine ⟨w 0,f 0,six h ?_⟩
  intro d
  exact l _ ((f 8).trans (congrArg (num 0) (padded (h 7) d)))

#print axioms needed
end Quaternary

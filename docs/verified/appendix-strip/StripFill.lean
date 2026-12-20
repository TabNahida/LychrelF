import StripWords

/-! Realize an arbitrary finite placement, including an arbitrary
number of extra zeros after the 21 compulsory ones in a long gap. -/
namespace FourPhase.Strip
open Early

variable {f : Seq} {i k m : Nat}

theorem skip (a : Zeroes f i (k+1)) (b : Trail f 0 (i+(k+1))) : Trail f 2 i := by
  have w : Matches f i [0] := (zeros_iff _ _ 1).mpr (fun j x y => a j x (by omega))
  induction k generalizing i with
  | zero =>
    exact Trail.push (d:=0) (by unfold allowed; decide) w b
  | succ k ih =>
    apply Trail.push (d:=2) (by unfold allowed; decide) w
    change Trail f 2 (i+1)
    have h : Zeroes f (i+1) (k+1) := fun j x y => a j (by omega) (by omega)
    rw [show i+(k+1+1)=i+1+(k+1) by omega] at b
    exact ih h b ((zeros_iff _ _ 1).mpr (fun j x y => h j x (by omega)))

theorem enter {d : Nat} (m0 : m < 2) (d0 : d < 3) (b : Block f i)
    (z : Zeroes f (i+5) (if d=1 then 19 else 21))
    (e : Trail f d (i+5+(if d=1 then 19 else 21))) : Trail f m i := by
  refine Trail.push (m:=m) (d:=d) (by unfold allowed; omega)
    ((block_case (by omega)).mpr ⟨b,z⟩) ?_
  rw [run_length (by omega),← Nat.add_assoc]
  exact e

theorem to_trail (e : Placement f i) (a : m<2) : Trail f m i := by
  induction e generalizing m with
  | @last i b z =>
    exact enter (d:=2) a (by decide) b (fun j l _ => z _ l)
      (Trail.done (fun j l => z _ (by omega)))
  | @more i k b g z _ ih =>
    rcases g with rfl|l
    · exact enter (d:=1) a (by decide) b z (ih (by decide))
    have u : Zeroes f (i+5) 21 := fun j x y => z j x (by omega)
    by_cases s : k=21
    · subst k; exact enter (d:=0) a (by decide) b u (ih (by decide))
    have t := ih (m:=0) (by decide)
    rw [show i+5+k=i+5+21+(k-22+1) by omega] at t
    exact enter (d:=2) a (by decide) b u
      (skip (i:=i+5+21) (k:=k-22) (fun j l h => z j (by omega) (by omega)) t)

theorem path_rule (ok : Complete) (b : Bits f) (p : f 0=1) (u : ∃ k, ZeroFrom f k) :
    PathFrom f 0 (mode 0) ↔ Placement f 0 := by
  constructor
  · rintro ⟨v,l,_,h⟩
    obtain ⟨k,z⟩ := u
    have read : Reads v f := fun j => by
      have a := h j
      dsimp only at a
      rw [Nat.zero_add] at a
      exact a
    exact (from_trail (necessary ok read b z l (by decide) p)).2 (by decide)
  · intro t
    exact sufficient (to_trail t (by decide : 0 < 2))

#print axioms FourPhase.Strip.skip
#print axioms FourPhase.Strip.to_trail
#print axioms FourPhase.Strip.path_rule
end FourPhase.Strip

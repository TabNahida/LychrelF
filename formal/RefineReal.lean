import RefineExact
import CopyBudget
import CopyBuild

namespace DecimalRead.Refinement
open Guard (Copies)
open Guard.Budget (ten hiBound highEq zeros price center refCode potential midCode)
open Middle (pair upper low high)
set_option maxHeartbeats 3000000
variable {x y d h n m k : Nat} {q : Word}

/-- A word with a full copy followed by k zero pairs and enough room
for the three further sums used by the price. -/
structure Buffer (q : Word) (x k d : Nat) : Prop where
  pos : 0 < x
  room : W x + k + 3 ≤ d
  small : Small q d
  stop : trim d q = q
  fit : Fits q x (W x+k)

def fee (q : Word) (x k : Nat) :=
  let i := W x+k
  price (refCode x) (center (q i) (q (i+1)) (q (i+2)))

theorem fee_eq (r : W x+k+3 ≤ d) :
    fee (read n d) x k = potential n x k := by
  dsimp only [fee,potential,midCode]
  rw [inside n (by omega),inside n (by omega),inside n (by omega)]

/-- Choose a temporary integer for a single transition. An extra pair
of zeros or nines realizes the prescribed incoming bit exactly. -/
theorem Buffer.real (a : Buffer q x k d) (b : h<2) :
    ∃ n, 0<n ∧ read n d=q ∧ upper ten n d=h ∧ Copies ten n x k := by
  let left := fun i => if i<W x then high ten x i else if i<d then min (q i) 9 else 9*h
  let right := fun i => if i<W x then low ten x i else if i<d then q i-9 else 9*h
  have w : 0<W x := Middle.width_pos ten a.pos
  have size := a.room
  have first : 0<left 0 := by
    simp only [left,w,↓reduceIte]
    exact Middle.leading ten a.pos
  obtain ⟨n,hp,len,ends⟩ := Guard.Budget.Pattern.create (d:=d+1) left right
    (by omega) first (by
      intro i
      have f : high ten x i < 10 := Middle.small ten _ _
      unfold left
      split
      · exact f
      split <;> omega) (by
      intro i
      have f : low ten x i < 10 := Middle.small ten _ _
      unfold right
      split
      · exact f
      split
      · rename_i l
        have := a.small i l
        omega
      · omega)
  have same : Guard.Same ten n x (W x) := by
    intro i l
    obtain ⟨t,u⟩ := ends i (by omega)
    simp only [t,u,left,right,l,↓reduceIte,and_self]
  have sums : ∀ i, i<d → pair ten n i = q i := by
    intro i l
    by_cases z : i<W x
    · rw [Guard.Same.pairs ten same z,a.fit i (by omega)]
    obtain ⟨t,u⟩ := ends i (by omega)
    have := a.small i l
    simp only [pair,t,u,left,right,z,l,↓reduceIte]
    omega
  refine ⟨n,hp,?_,?_,a.pos,by change W x+k≤Middle.width ten n; omega,same,?_⟩
  · calc
      read n d = trim d q := by
        funext i
        unfold read trim
        split
        · exact sums _ ‹_›
        · rfl
      _ = q := a.stop
  · obtain ⟨t,u⟩ := ends d (by omega)
    have c := hiBound n (d+1)
    rw [(highEq n d hp).1,pair,t,u]
    simp only [left,right,show ¬d<W x by omega,Nat.lt_irrefl,↓reduceIte]
    omega
  · intro j l r
    change W x≤j at l
    change j<W x+k at r
    obtain ⟨t,u⟩ := zeros x j l
    rw [sums j (by omega),a.fit j r,pair,t,u]

theorem buffered (c : Copies ten n x k) (r : W x+k+3≤d) :
    Buffer (read n d) x k d := by
  refine ⟨c.pos,r,?_,shorter n (Nat.le_refl d),?_⟩
  · intro i l
    rw [inside n l]
    exact Guard.Budget.qBound n i
  intro i l
  rw [inside n (by omega)]
  by_cases z : i<W x
  · exact Guard.Same.pairs ten c.same z
  have bound : Middle.width ten x ≤ i := Nat.le_of_not_gt z
  obtain ⟨t,u⟩ := zeros x i bound
  rw [c.blank i bound l,pair,t,u]

end DecimalRead.Refinement

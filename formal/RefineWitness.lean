import RefineBudget
import DecimalEcho

namespace DecimalRead.Refinement
open Guard.Budget (ten zeros)
open DecimalEcho (Pal zero_middle)
open Middle (pair)
set_option maxHeartbeats 3000000
variable {x y t k d n w : Nat}

/-- Enough sums to test additions 1 through n. -/
def threshold (x n : Nat) := W x + (3*(n-1)+initialFee x)/5 + 3
def Hit (x t : Nat) := Pal (O x t)
def Prefix (x d y : Nat) := 0<y ∧ 2*d≤W y ∧ read y d=read x d
def Possible (x d k : Nat) :=
  ∃ q h, h<2 ∧ reachable (free d) (read x d) k q ∧ aligned q d h

theorem small_threshold (hx : 0<x) :
    threshold x n ≤ W x + (3*(n-1)+6)/5 + 3 := by
  unfold threshold
  have := start_bound hx
  omega

theorem threshold196 : threshold 196 n = (3*(n-1)+4)/5 + 6 := by
  have w : W 196 = 3 := by decide +kernel
  rw [threshold,w,start196]
  omega

/-- An actual mark always projects to the free graph, including when
the two readings overlap. -/
theorem possible_of_hit (hy : 0<y) (e : read y d=read x d) (p : Hit y (k+1)) :
    Possible x d k := by
  have a := (valid x d (k+1)) y hy e k (Nat.lt_succ_self k) p
  exact ⟨_,_,Guard.Budget.hiBound (O y k) d,a.2.1,a.2.2.1⟩

/-- For this horizon every apparent time is a real time of the same x. -/
theorem possible_iff (hx : 0<x) (r : threshold x n≤d) (l : k<n) :
    Possible x d k ↔ Hit x (k+1) := by
  refine ⟨?_,possible_of_hit hx rfl⟩
  rintro ⟨q,h,b,p,a⟩
  unfold threshold at r
  obtain ⟨u,_,c,_⟩ := budget_path hx r (t:=k) (by omega) p
  have := c.room
  apply enough (at_pos hx k) c.small b a (by omega)
  intro i _ e
  exact c.fit i (by omega)

/-- Use the all-zero middle to attain the entire visit pattern at once.
Only this construction needs the freedom to choose a sufficiently long gap. -/
theorem repeated (hx : 0<x) (r : W x + d ≤ w) (s : 2*W x+n ≤ w) :
    ∃ y, 0<y ∧ W y=w ∧ read y d=read x d ∧
       ∀ t, t≤n → (Hit y t ↔ Hit x t) := by
  obtain ⟨y,hp,z⟩ := zero_middle hx (w-2*W x)
  have sz := z.size
  refine ⟨y,hp,by omega,?_,?_⟩
  · funext i
    by_cases inside : i<d
    · rw [Refinement.inside y inside,Refinement.inside x inside]
      by_cases j : i<W x
      · exact Guard.Same.pairs ten z.parts.same j
      have b : Middle.width ten x ≤ i := Nat.le_of_not_gt j
      have c : i<W x+(w-2*W x) := by omega
      obtain ⟨f,g⟩ := zeros x i b
      rw [z.parts.blank i b c,pair,f,g]
    simp only [read,trim,inside,↓reduceIte]
  intro t l
  obtain ⟨j,_,h⟩ := z.later (t:=t) (by omega)
  exact h.transfer

/-- The maximum set of palindrome times among all completions of the
same width is attained by a single one. No other completion, even of
different width, adds a time. -/
theorem exact_times (hx : 0<x) (r : threshold x n≤d) (u : 2*d≤w) :
    ∃ y, Prefix x d y ∧ W y=w ∧ ∀ k, k<n →
       (Hit y (k+1) ↔ Hit x (k+1)) ∧
       (∀ z, Prefix x d z → Hit z (k+1) → Hit y (k+1)) := by
  have m := r
  unfold threshold at m
  obtain ⟨y,hp,e,word,hits⟩ := repeated hx (d:=d) (n:=n) (w:=w) (by omega) (by omega)
  refine ⟨y,⟨hp,by omega,word⟩,e,?_⟩
  intro k l
  have h := hits (k+1) l
  exact ⟨h,fun z a p => h.mpr ((possible_iff hx r l).mp (possible_of_hit a.1 a.2.2 p))⟩

end DecimalRead.Refinement

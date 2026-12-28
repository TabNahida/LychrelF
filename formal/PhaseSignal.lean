import PhaseOddRatio

/-! Clear all earlier denominators. The only data left at the first
changing layer are its growth bits and the parity of its depth. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

def word (a : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => a*word a f i+f (i+1)

def signal (a g j : Nat) (f : Nat → Int) : Int :=
  ((a-1:Nat):Int)^j*word a f g+(-1)^j*(series a g:Int)

namespace Rail
variable (v : Rail F)

theorem steady (dep : j<d) (turn : F.Turn (j+1) 1) :
    ((a:Int)-1)*F.x (j+1) 0 =
      m*(2*v.R j 0+v.f j 1) - a*F.x j 0 := by
  have s := v.simple dep ((F.good v.borders dep).2 (by omega)) 0
  rw [(v.repeats dep turn).x 0] at s
  grind

include v in
theorem residue (dep : j≤d) (pos : 0<j) (turn : F.Turn j 1) :
    ∃ z : Int, -((a:Int)*(((a:Int)-1)^j*F.x j 0)) =
      m*(((a:Int)-1)*z+(-1)^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j=0
    · subst j
      refine ⟨-1,?_⟩
      rw [Int.pow_one,Int.pow_one,F.first]
      grind
    obtain ⟨z,e⟩ := ih (by omega) (by omega) (fun u i p => turn u i (by omega))
    let c := 2*v.R j 0+v.f j 1
    have b : ((a:Int)-1)^j=((a:Int)-1)^((j-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
    obtain ⟨w,hw⟩ : ((a:Int)-1) ∣ ((a:Int)-1)^j := by
      rw [b,Int.pow_succ]
      exact Int.dvd_mul_left ..
    have u : ((a:Int)-1)^j.succ*F.x (j+1) 0 =
        m*(((a:Int)-1)*(w*c+z)+(-1)^j) := by
      rw [Int.pow_succ,Int.mul_assoc,v.steady dep turn]
      unfold c
      rw [hw] at e ⊢
      grind
    refine ⟨-((a:Int)*(w*c+z))-(-1)^j,?_⟩
    rw [u,Int.pow_succ]
    grind

theorem unroll (dep : j<d) (turn : F.Turn j 1) (r : Nat) :
    (a:Int)^r*F.x (j+1) 0 = F.x (j+1) r +
      (m*(2*v.R j 0)-a*F.x j 0)*(series a r:Int)+m*word a (v.f j) r := by
  induction r with
  | zero => simp [series,word]
  | succ r ih =>
    have prev := v.repeats (Nat.le_of_lt dep) turn
    have same (z : Nat → Int) (cy : Cyclic 1 z) : z r=z 0 :=
      by simpa using cy.roll 0 r
    have e := v.simple dep ((F.good v.borders dep).2 (by omega)) r
    rw [same _ prev.x,same _ prev.r] at e
    rw [Int.pow_succ',Int.mul_assoc,ih,series,word,Int.natCast_add,Int.natCast_one,
      Int.natCast_mul]
    grind

theorem equation (dep : j<d) (pos : 0<j) (turn : F.Turn j 1) :
    ∃ z : Int, (span a g:Int)*(((a-1:Nat):Int)^j*F.x (j+1) 0) =
      m*((span a g:Int)*z+signal a g j (v.f j)) := by
  obtain ⟨k,h⟩ := v.residue (Nat.le_of_lt dep) pos turn
  have e := v.unroll dep turn g
  have c := F.cyclic (j+1) 0 dep
  rw [Nat.zero_add] at c
  rw [c] at e
  have p : (span a g:Int)*F.x (j+1) 0 =
      (m*(2*v.R j 0)-a*F.x j 0)*(series a g:Int)+m*word a (v.f j) g := by
    rw [spanInt F.base]
    grind
  obtain ⟨w,hw⟩ : ((a:Int)-1) ∣ ((a:Int)-1)^j := by
    cases j with
    | zero => omega
    | succ j => rw [Int.pow_succ]; exact Int.dvd_mul_left ..
  refine ⟨k+w*(2*v.R j 0),?_⟩
  unfold signal
  rw [Int.mul_left_comm,p,seriesProduct F.base,Int.natCast_mul,
    Int.natCast_sub (by have := F.large; omega),Int.natCast_one]
  rw [hw] at h ⊢
  grind

end Rail
end Cadence.Uniform

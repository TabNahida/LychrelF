import PellRows

/-! All positive third preimages of 7436 · (10^(n+4)+1), without
any input width restriction. The two possible widths are counted separately. -/
namespace PellTotal
open PellMiddle
open PellRows (source mark marked A B C D0 E)
open PellInverse (Nines)
open PellSources (Full)
open Coded (lead value digits)
open PellFront (T target)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- One canonical word for each positive preimage. -/
theorem unique {n x : Nat} (pos : 0 < x) (h : T (T (T x))=target n) :
    ∃ w : W, source n w ∧ value w=x ∧ (w.length=n+7 ∨ w.length=n+8) ∧
      ∀ v : W, source n v → value v=x → v=w := by
  let w := (digits PellMiddle.ten x).reverse
  obtain ⟨a,b⟩ := EndpointGrowth.standard_form PellMiddle.ten x
  have eq : value w=x := by simpa [w,value] using a
  have sz : w.length=PellFront.W x := by simp [w,PellFront.W,Middle.width]
  refine ⟨w,⟨b pos,by rw [eq,h]⟩,eq,?_,?_⟩
  · rcases (PellFront.front pos h).2 with ⟨s,_⟩|⟨s,_⟩ <;> omega
  · intro v p r
    have u := (Coded.correct PellMiddle.ten v p.1).2
    rw [r] at u
    simp [w,u]

theorem only {n d : Nat} (a : d ≠ n+7) (b : d ≠ n+8) : tally d (source n) = 0 := by
  rw [← empty d]
  apply PellCount.congr
  intro w h
  simp only [iff_false]
  intro e
  obtain ⟨s,p,_⟩ := PellRows.size e.1
  rcases (PellFront.front p e.2).2 with ⟨u,_⟩|⟨u,_⟩ <;> omega

theorem counts (n : Nat) :
    tally (n+7) (source n) = 294*tally (n+1) Nines + 84*tally (n+1) (Pass 1 0) +
      21*tally (n+1) Full + 56*(1+tally (n+1) (Pass 0 0)) ∧
    tally (n+8) (source n) = 144*tally n (Pass 1 0) := by
  obtain ⟨f,g,h,i,j⟩ := PellRows.weights
  have dis {r s : List Nat} {P Q : W → Prop} {w : W} (size : w.length=n+7)
      (u : mark r P w) (v : mark s Q w) (a : r ≠ s) (b : r.length=s.length) (c : r.length=3) : False := by
    have l := ((PellRows.fits r P w (by omega)).mp u.2).1
    have t := ((PellRows.fits s Q w (by omega)).mp v.2).1
    rw [b] at l
    exact a (l.symm.trans t)
  have abcd : tally (n+7) (source n) =
      tally (n+7) A + (tally (n+7) B + (tally (n+7) C + tally (n+7) D0)) := by
    rw [PellCount.congr _ (source n) _ (PellRows.short n)]
    rw [PellCount.split _ A (fun w => B w ∨ C w ∨ D0 w),
        PellCount.split _ B (fun w => C w ∨ D0 w),PellCount.split _ C D0]
    · intro w sz u v
      exact dis sz u v (by decide) rfl rfl
    · rintro w sz u (v|v) <;> exact dis sz u v (by decide) rfl rfl
    · rintro w sz u (v|v|v) <;> exact dis sz u v (by decide) rfl rfl
  constructor
  · have a := marked (n+1) 7 [13,12] Nines
    have b := marked (n+1) 7 [13,17] (Pass 1 0)
    have c := marked (n+1) 7 [18,2] Full
    have d := marked (n+1) 7 [18,7] (fun w => PellInverse.Zero w ∨ Pass 0 0 w)
    rw [f] at a
    rw [g] at b
    rw [h] at c
    rw [i,PellCount.fourth] at d
    rw [abcd]
    change tally (n+7) A = _ at a
    change tally (n+7) B = _ at b
    change tally (n+7) C = _ at c
    change tally (n+7) D0 = _ at d
    rw [a,b,c,d]
    omega
  · rw [PellCount.congr _ (source n) E (PellRows.long n),← j]
    exact marked n 1 [13,7,16] (Pass 1 0)

noncomputable def total (n : Nat) := tally (n+7) (source n) + tally (n+8) (source n)

theorem initial : total 0 = 77 := by
  rw [total,(counts 0).1,(counts 0).2,PellCount.single,
      show tally 1 Nines=0 from PellCount.nines_odd 0,
      show tally 1 (Pass 1 0)=0 from (odd_count 0).2.2.2,
      show tally 1 (Pass 0 0)=0 from (odd_count 0).1,
      show tally 0 (Pass 1 0)=0 from (even_count 0).2.2.2]

theorem odd (k : Nat) : total (2*k+1) =
    56+294*10^(k+1)+5^(k+1)*(84*pell (k+1)+56*pell k) := by
  rw [total,(counts _).1,(counts _).2,PellCount.full,(odd_count k).2.2.2,
      show 2*k+1+1=2*(k+1) by omega,PellCount.nines_even,(even_count _).2.2.2,
      (even_count _).1,diagonal,off]
  grind

theorem even (k : Nat) : total (2*(k+1)) = 56+144*5^(k+1)*pell (k+1) := by
  rw [total,(counts _).1,(counts _).2,PellCount.nines_odd,(odd_count _).2.2.2,
      (odd_count _).1,(even_count _).2.2.2,off]
  have e : tally (2*(k+1)+1) Full = 0 := by
    rw [show 2*(k+1)+1=2*k+1+2 by omega,PellCount.full]
  rw [e]
  grind

end PellTotal

import QuadArrival

/-! The same 48-digit orbit witnesses every lower bound from depth three on. -/
namespace Quaternary
open Coded Middle Shift Slow
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
variable {n t j k : Nat} {x y : Tape}

def AtLeast (n k t : Nat) := ∃ x, sample 4 2 n t=num 0 (pads x k)

theorem stepPads (h : Step G (pads x k) y) : ∃ z, y=pads z k := by
  induction k generalizing y with
  | zero => exact ⟨y,rfl⟩
  | succ k ih =>
    have a : Head 3 (pads x (k+1)) := ⟨3,_,0,rfl,rfl⟩
    obtain ⟨e,f⟩ := next3 (Or.inl rfl) a h
    rw [pads,pad,corePair] at f
    obtain ⟨z,g⟩ := ih f
    exact ⟨z,(padded h e).trans (congrArg pad g)⟩

theorem AtLeast.keep (a : AtLeast n k t) (b : Regime base 2 n) (l : t≤j) : AtLeast n k j := by
  obtain ⟨w,e,h⟩ := track b
  induction l with
  | refl => exact a
  | step l ih =>
    rename_i i
    obtain ⟨z,r⟩ := ih
    have d := h i
    rw [numUnique ((e i).symm.trans r)] at d
    obtain ⟨u,q⟩ := stepPads d
    exact ⟨u,(e _).trans (congrArg (num 0) q)⟩

theorem pairTest (a : Test base 2 1 (num 0 x)) :
    sample 4 2 (num 0 x) 2 = num 0 (pad x) := by
  have e := a.2.2
  unfold Match at e
  rw [widthNum _ (by decide)] at e
  change sample 4 2 (num 0 x) 2 + 5*4^(x.length+4-2)*4 =
    4*((4*4^x.length+value x)*16+0)+5*4^(x.length+4-2)*4*4 at e
  change _=(4*4^(pad x).length+value (pad x))*16+0
  rw [pad,frameLen,frameVal,show (3:Digit).val=3 by rfl,show (0:Digit).val=0 by rfl,
    Nat.pow_add 4 x.length 2]
  rw [show x.length+4-2=x.length+2 by omega,Nat.pow_add 4 x.length 2] at e
  omega

def thirdSeed := 23605523388080941025623210992

theorem affineThirteen : Test base 2 1 (sample 4 2 thirdSeed 13) := by
  unfold Test Match
  decide +kernel

theorem thirdExample : Regime base 2 thirdSeed := by
  refine enter (by decide +kernel) ?_ affineThirteen
  unfold Held
  decide +kernel

theorem times (n t j : Nat) :
    sample 4 2 n (t+j)=sample 4 2 (sample 4 2 n t) j := by
  unfold sample
  rw [Nat.add_mul,sum]

theorem liftLayer (t k : Nat) (l : 13≤t) :
    AtLeast thirdSeed (k+1) (t+2) ↔ AtLeast thirdSeed k t := by
  have a := affineThirteen.stay (by decide) (t-13)
  rw [← times,Nat.add_sub_of_le l] at a
  obtain ⟨x,e⟩ := literal thirdExample (k:=0) (j:=t) (by rw [show due 0=0 by decide];omega)
  rw [pads] at e
  rw [e] at a
  unfold AtLeast
  rw [times,e,pairTest a]
  constructor
  · rintro ⟨y,f⟩
    exact ⟨y,congrArg (num 0) (frameInj (numUnique f)).2.1⟩
  · rintro ⟨y,f⟩
    rw [numUnique f]
    exact ⟨y,rfl⟩

theorem firstTime (k : Nat) :
    AtLeast thirdSeed (k+3) (14+2*k) ∧ ¬ AtLeast thirdSeed (k+3) (13+2*k) := by
  induction k with
  | zero =>
    refine ⟨literal thirdExample (by decide),?_⟩
    rintro ⟨x,e⟩
    have h : sample 4 2 thirdSeed 13 % 4^5 ≠ 0 := by decide +kernel
    exact h (by change sample 4 2 thirdSeed (13+2*0) % 4^(0+3+2) = 0;rw [e,divisible])
  | succ k ih =>
    rw [show k+1+3=k+3+1 by omega,show 14+2*(k+1)=14+2*k+2 by omega,
        show 13+2*(k+1)=13+2*k+2 by omega,liftLayer _ _ (by omega),liftLayer _ _ (by omega)]
    exact ih

theorem thirdSharp : Lychrel base thirdSeed ∧ width base thirdSeed=48 ∧
    ∀ k, 3≤k → ∀ t, AtLeast thirdSeed k t ↔ 2*k+8≤t := by
  refine ⟨thirdExample.strict (by decide),by decide +kernel,?_⟩
  intro k g t
  obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    exact (firstTime j).2 (h.keep thirdExample (by omega))
  · exact fun l => (firstTime j).1.keep thirdExample (by omega)

#print axioms thirdSharp
end Quaternary

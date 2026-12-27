import HalfReturn
import SlowRate

/-! Binary minimum growth, as a finite test for a given phase and as an
    eventual property of arbitrary positive inputs. -/
namespace Half
open Coded Shift Middle Slow
set_option maxHeartbeats 2100000
variable {n : Nat}

def Four (n : Nat) :=
  4≤width base n ∧ atTime 2 n 4=2*n+3*2^(width base n-1)

theorem four : Four n ↔ Test base 1 1 n := by
  unfold Four Test Match
  dsimp only
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,by decide,?_⟩
    change atTime 2 n 4+3*2^(width base n-2)*2=2*n+3*2^(width base n-2)*2*2
    rw [show width base n-1=width base n-2+1 by omega,Nat.pow_succ] at b
    omega
  · rintro ⟨a,_,b⟩
    refine ⟨a,?_⟩
    change atTime 2 n 4+3*2^(width base n-2)*2=2*n+3*2^(width base n-2)*2*2 at b
    rw [show width base n-1=width base n-2+1 by omega,Nat.pow_succ]
    omega

theorem test : Regime base 1 n ↔
    4≤width base n ∧ ∃ i, i+2≤2^(width base n-2) ∧
      (∀ j, j<i → Held base (sample 2 1 n j) 1) ∧ Four (sample 2 1 n i) := by
  constructor
  · intro h
    obtain ⟨i,e,t⟩ := found h
    exact ⟨h.1,i,e,fun j _ => h.2 j,four.mpr t⟩
  rintro ⟨w,i,_,a,f⟩
  refine ⟨w,fun j => ?_⟩
  by_cases d : j<i
  · exact a j d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  unfold sample
  rw [Nat.add_mul,sum]
  exact ((four.mp f).regime (by decide)).2 k

theorem horizon (w : 4≤width base n) :
    Regime base 1 n ↔ ∀ j, j≤2^(width base n-2)+4 → Held base (sample 2 1 n j) 1 := by
  refine ⟨fun h i _ => h.2 i,?_⟩
  intro h
  let N := 2^(width base n-2)
  change ∀ j, j≤N+4 → _ at h
  have size (i : Nat) : 4≤width base (sample 2 1 n i) :=
    Nat.le_trans w (mono base n (Nat.zero_le _))
  have outer (i : Nat) (d : i≤N+2) : At base (sample 2 1 n i) 0 := by
    have a := h (i+1) (by omega)
    have b := h (i+2) (by omega)
    rw [later] at a
    rw [later,later 2 1 n i] at b
    exact three (h i (by omega)) (by decide) (by have := size i;omega) a b
  have existsWord (i : Nat) : ∃ x, i≤N+2 → sample 2 1 n i=num 0 x := by
    by_cases v : i≤N+2
    · obtain ⟨x,l⟩ := fromAt (outer i v) (size i)
      exact ⟨x,fun _ => l⟩
    · exact ⟨[],fun z => False.elim (v z)⟩
  let f (i : Nat) := Classical.choose (existsWord i)
  have g (i : Nat) (d : i≤N+2) : sample 2 1 n i=num 0 (f i) :=
    Classical.choose_spec (existsWord i) d
  have start : n=num 0 (f 0) := g 0 (Nat.zero_le _)
  have lim : 2^((f 0).length+2)=N := by
    unfold N
    rw [start,widthNum _ (by decide),show (f 0).length+4-2=(f 0).length+2 by omega]
  have p (i : Nat) (d : i≤2^((f 0).length+2)+1) : Step (f i) (f (i+1)) := by
    have l := outer (i+1) (by omega)
    rw [later] at l
    exact stepRound (size i) ⟨h i (by omega),l.2.1,l.2.2.2⟩ (g i (by omega)) (g _ (by omega))
  obtain ⟨i,k,a,m,e⟩ := finiteCollision p
  rw [lim] at m
  have ret : Test base 1 k (sample 2 1 n i) := by
    refine ⟨size i,a,?_⟩
    change Match 2 _ _ _ (sample 2 1 (sample 2 1 n i) (2*k))
    have v : sample 2 1 (sample 2 1 n i) (2*k)=sample 2 1 n (i+2*k) := by
      unfold sample;rw [Nat.add_mul,sum]
    rw [v,g i (by omega),g _ (by omega),e]
    exact padMatch _ _
  exact test.mpr ⟨w,i,by change i+2≤N;omega,fun j d => h j (by omega),
    four.mpr ((iffOne a).mp ret)⟩

theorem eventual (p : 0<n) :
    BoundedRate base 1 n ↔ ∃ t, Four (atTime 2 n t) := by
  rw [rate base (by decide) p]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,v⟩ := found h
    exact ⟨t+i*(1+1),by rw [sum];exact four.mpr v⟩
  · rintro ⟨t,g⟩
    exact ⟨t,(four.mp g).regime (by decide)⟩

theorem alternative (p : 0<n) :
    (∃ t, Four (atTime 2 n t)) ∨ Excess base 1 n :=
  (dichotomy base (r:=1) (by decide) p).imp (eventual p).mp id

theorem strict (f : Four n) : Lychrel base n := (four.mp f).strict (by decide)

#print axioms alternative
#print axioms horizon
end Half

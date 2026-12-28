import UniformBound

/-! The information from carries used by the spacing proof.
R and C pack ordinary bits in time order, most significant bit first.
B is the larger base and z its actual offset. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3600000
variable {a g d h j t l q n : Nat} {m : Int} {F : Flow a g d m}

def Cyclic (g : Nat) (z : Nat → Int) : Prop := ∀ i, z (i+g) = z i

namespace Cyclic
variable {z : Nat → Int}
theorem roll (s : Cyclic g z) (i k : Nat) : z (i+g*k)=z i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,s,ih]

theorem high (s : Cyclic g z) (pg : 0<g) : ∃ i, ∀ k, z k ≤ z i := by
  obtain ⟨i,_,v⟩ := maximum z pg
  refine ⟨i,fun k => ?_⟩
  have w := s.roll (k%g) (k/g)
  rw [Nat.mod_add_div] at w
  rw [w]
  exact v _ (Nat.mod_lt _ pg)

theorem low (s : Cyclic g z) (pg : 0<g) : ∃ i, ∀ k, z i ≤ z k := by
  have t : Cyclic g (fun i => -z i) := by intro i; dsimp; rw [s i]
  obtain ⟨i,v⟩ := t.high pg
  exact ⟨i,fun k => Int.le_of_neg_le_neg (v k)⟩

theorem diff (s : Cyclic g z) (u v : Nat) :
    Cyclic g (fun i => z (i+u) - z (i+v)) := by
  intro i
  dsimp
  rw [Nat.add_right_comm i g u,s (i+u),Nat.add_right_comm i g v,s (i+v)]

theorem compare (s : Cyclic g z) (pg : 0<g) (i t : Nat)
    (rise : ∀ k, z (i+k)<z (i+k+t)) : False := by
  obtain ⟨l,h⟩ := s.high pg
  have := Nat.mul_le_mul_right i pg
  let k := l+g*i-i
  have k1 : i+k=l+g*i := Nat.add_sub_of_le (by omega)
  have r := rise k
  rw [k1,s.roll] at r
  exact Int.not_lt.mpr (h _) r
end Cyclic

structure Rail (F : Flow a g d m) where
  even : 2∣a
  B : Int
  upper : m+2 ≤ B
  z : Nat → Nat → Int
  f : Nat → Nat → Int
  e : Nat → Nat → Int
  R : Nat → Nat → Int
  C : Nat → Nat → Int
  start : ∀ i, z 0 i=0 ∧ f 0 i=1 ∧ e 0 i=0 ∧ R 0 i=0 ∧ C 0 i=0
  wrap : ∀ h, h ≤ d → Cyclic g (z h)
  outer : ∀ j, j < d → Cyclic g (f j) ∧ Cyclic g (e (j+1))
  bounds : ∀ h i, h ≤ d → -1≤z h i ∧ z h i<B ∧ bit (e h i) ∧
    0≤R h i ∧ R h i<a ∧ 0≤C h i ∧ C h i<a
  grows : ∀ h i, h<d → bit (f h i)
  offset : ∀ h i, h<d →
    z (h+1) (i+1) = (a:Int)*(z (h+1) i+z h i) +
      (a*(e h i+f h i)+C h i+R (h+1) i) -
      B*(a*(e (h+1) i-f h i)+C (h+1) i+R h i+f h (i+1))
  change : ∀ h i, h<d →
    F.x (h+1) (i+1) = (a:Int)*(F.x (h+1) i+F.x h i) -
      m*(a*(e (h+1) i-f h i)+C (h+1) i+R h i+f h (i+1))
  badGrowth : ∀ h i, h<d → e (h+1) i ≠ f h i → m ∣ F.x (h+1) i
  badRow : ∀ h i, h<d → C (h+1) i ≠ R h i →
    F.x (h+1) i+F.x h i+m*(f h i-e (h+1) i)=m ∧ m ∣ F.x (h+1) (i+1)

namespace Rail
variable (v : Rail F)
def gamma (j i : Nat) := F.x (j+1) i+F.x j i+m*(v.f j i-v.e (j+1) i)

theorem cycle (dep : j<d) : Cyclic g (v.gamma j) := by
  intro i
  rw [gamma,gamma,F.cyclic _ _ dep,F.cyclic _ _ (by omega),(v.outer j dep).1,(v.outer j dep).2]

theorem aligned (dep : j<d) (nz : ∀ i, ¬ m ∣ F.x (j+1) i) (i : Nat) :
    v.e (j+1) i=v.f j i ∧ v.C (j+1) i=v.R j i := by
  constructor
  · apply Classical.byContradiction
    exact fun h => nz _ (v.badGrowth j i dep h)
  · apply Classical.byContradiction
    exact fun h => nz _ (v.badRow j i dep h).2

theorem ordinary (dep : j<d) {i : Nat} (ok : v.C (j+1) i=v.R j i) :
    (a:Int)*v.gamma j i = v.gamma j (i+1) - F.x j (i+1) +
       m*(v.e (j+1) (i+1)+2*v.R j i) := by
  have := v.change j i dep
  unfold gamma
  grind

structure Repeats (j t : Nat) : Prop where
  x : Cyclic t (F.x j)
  z : Cyclic t (v.z j)
  r : Cyclic t (v.R j)
  e : Cyclic t (v.e j)
  c : Cyclic t (v.C j)

theorem outermost (t : Nat) : v.Repeats 0 t :=
  ⟨fun i => by simp [F.empty],fun i => by rw [(v.start _).1,(v.start _).1],
   fun i => by rw [(v.start _).2.2.2.1,(v.start _).2.2.2.1],
   fun i => by rw [(v.start _).2.2.1,(v.start _).2.2.1],
   fun i => by rw [(v.start _).2.2.2.2,(v.start _).2.2.2.2]⟩
end Rail
end Cadence.Uniform

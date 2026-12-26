import EndFrames

/-!
The two boundary equations leave only a change in the middle. In
a free step the first pair of blocks forces the required high carry
regardless of the words between the blocks.
-/
namespace EndFrames
open Coded
variable {p q : Row} {g r d : Nat} {m n : W}

def middle (m n : W) (g r d : Nat) : Prop :=
  n.length = m.length+g ∧
  value m + value m.reverse + r*10^m.length + d = value n + 10^m.length

instance (m n : W) (g r d : Nat) : Decidable (middle m n g r d) := by
  unfold middle; infer_instance

private theorem assemble (a b c e f i j l r d t s z : Nat)
    (hi : a+b+1=s*c+r) (lo : e+f=i+t*d) (mid : j+r*z+d=l+z) :
    (a*z*t+e)+(b*z*t+f)+j*t = c*(z*s)*t+l*t+i := by grind

theorem transition (e : link p q g r d) (ok : middle m n g r d) (k : Nat) :
    add ten (num p k m) = num q k n := by
  have a := (lengths e.1 k)
  have h := (lengths e.2.1 k)
  have hh : (high p k).length = (low p k).length := by rw [a.1,a.2.1]
  have l : (low q k).length = (low p k).length := by
    rw [h.2.1,a.2.1,e.2.2.1,e.2.2.2.1]
  have t := extend e k
  have eq := assemble _ _ _ _ _ _ _ _ _ _ _ _ _ t.1 t.2 ok.2
  have spec := (actual e.1 k m).2
  have rev := congrArg List.reverse spec
  rw [List.reverse_reverse] at rev
  rw [add,rev]
  simp only [num,word,value_append,List.reverse_append,List.length_reverse,
    List.length_append,hh,l,ok.1,Nat.pow_add]
  grind

def free (p q : Row) (g r d : Nat) : Prop :=
  link p q g r d ∧ d ≤ 1 ∧
  10^p.u.length ≤ value p.u + value p.v.reverse + r*10^p.u.length ∧
  value p.u + value p.v.reverse + r*10^p.u.length + 2 ≤
    (10^g+1)*10^p.u.length

instance (p q : Row) (g r d : Nat) : Decidable (free p q g r d) := by
  unfold free; infer_instance

private theorem bound (a b c e h j r d B P s : Nat)
    (low : B ≤ a+b+r*B) (high : a+b+r*B+2 ≤ (s+1)*B)
    (hd : d ≤ 1) (hc : c < B) (he : e < B) (hh : h < P) (hj : j < P) :
    let T := (a*P+h)*B+c+((b*P+j)*B+e)+r*(B*P*B)+d
    B*P*B ≤ T ∧ T < B*P*B*s+B*P*B := by
  have f := Nat.mul_le_mul_right (P*B) low
  have g := Nat.mul_le_mul_right (P*B) high
  have h₁ := Nat.mul_le_mul_right B (show h+1 ≤ P from hh)
  have h₂ := Nat.mul_le_mul_right B (show j+1 ≤ P from hj)
  simp only
  constructor <;> grind

theorem fit (e : free p q g r d) (z : W) :
    ∃ y, middle (surround p z) y g r d := by
  obtain ⟨leg,hd,lo,hi⟩ := e
  have hv := leg.1.2.2.1
  have hh := EndpointGrowth.word_bound ten p.v
  have hu := EndpointGrowth.word_bound ten p.u.reverse
  have hz := EndpointGrowth.word_bound ten z.reverse
  rw [← hv] at hh
  rw [List.length_reverse] at hu hz
  have b := bound _ _ _ _ _ _ _ _ _ _ _ lo hi hd hh hu
    (EndpointGrowth.word_bound ten z) hz
  let m := surround p z
  let T := value m + value m.reverse + r*10^m.length+d
  have eq : 10^m.length ≤ T ∧ T < 10^m.length*10^g+10^m.length := by
    simp only [m,T,surround,value_append,List.reverse_append,List.length_reverse,
      List.length_append,← hv,Nat.pow_add]
    simp only at b
    constructor <;> grind
  have small : T-10^m.length < 10^(m.length+g) := by rw [Nat.pow_add]; omega
  obtain ⟨y,ly,vy⟩ := EndpointGrowth.fixed_width ten _ _ small
  refine ⟨y,ly,?_⟩
  rw [vy]
  exact (Nat.sub_add_cancel eq.1).symm

theorem freeStep (e : free p q g r d) (k : Nat) (z : W) :
    ∃ y, add ten (num p (k+1) z) = num q k y := by
  obtain ⟨y,hy⟩ := fit e z
  refine ⟨y,?_⟩
  have h : num p (k+1) z = num p k (surround p z) := by
    simp [num,word,high,low,surround]
  rw [h,transition e.1 hy]

end EndFrames

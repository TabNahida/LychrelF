import DecimalInitial

/-! The sharp envelope, including observations starting at time zero. -/
namespace FourPhase.Prefix.Numeric
open Orbit Ordinary

theorem envelope7 {H t a b c : Nat} (u : H ≤ t)
    (v : 8*H ≤ 5*t+12) (w : 3*H ≤ t+15) (z : 7*H ≤ t+59)
    (lim : b ≤ 7*a) (h₄ : 4*b ≤ 4*a+c) (h₁₂ : 9*b ≤ 12*a+c)
    (h₁₈ : 11*b ≤ 18*a+c) : b*H ≤ a*t+c := by
  have s : 6*H ≤ t+48 := by omega
  by_cases e : b ≤ 6*a
  · exact envelope u v w s e h₄ h₁₂ h₁₈
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le lim
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show 6*a ≤ b by omega)
  have f := Nat.mul_le_mul_left x s
  have g := Nat.mul_le_mul_left y z
  have eh : x*(6*H)+y*(7*H) = b*H := by
    rw [←Nat.mul_assoc x,←Nat.mul_assoc y,←Nat.add_mul,show x*6+y*7=b by omega]
  have et : x*(t+48)+y*(t+59) = a*t+(48*x+59*y) := by
    rw [Nat.mul_add,Nat.mul_add y,Nat.add_add_add_comm,←Nat.add_mul,
        show x+y=a by omega,Nat.mul_comm y 59,Nat.mul_comm x 48]
  omega

theorem inclusive_hits :
    hit 10001 = 1 ∧ hits 10001 3 = 3 ∧ hits 10001 11 = 8 ∧ hits 10001 17 = 10 := by
  simp [hits,hit,orbit,rev,revAcc]

theorem both {f : Nat → Tree} {d a b c : Nat} (ok : Valid 1 7 d 59 f) (lim : b ≤ 7*a) :
    ((∀ n t, 0 < n → b*hits n t ≤ a*t+c) ↔
      4*b ≤ 4*a+c ∧ 9*b ≤ 12*a+c ∧ 11*b ≤ 18*a+c) ∧
    ((∀ n t, 0 < n → b*(hit n + hits n t) ≤ a*t+c) ↔
      b ≤ c ∧ 4*b ≤ 3*a+c ∧ 9*b ≤ 11*a+c ∧ 11*b ≤ 17*a+c) := by
  constructor
  · constructor
    · intro bound
      have u := bound 10000 4 (by decide)
      have v := bound 10000 12 (by decide)
      have w := bound 10000 18 (by decide)
      rw [leading_hits.1,Nat.mul_comm b 4,Nat.mul_comm a 4] at u
      rw [leading_hits.2.1,Nat.mul_comm b 9,Nat.mul_comm a 12] at v
      rw [leading_hits.2.2,Nat.mul_comm b 11,Nat.mul_comm a 18] at w
      exact ⟨u,v,w⟩
    · rintro ⟨u,v,w⟩ n t hn
      have h := frequency ok hn t
      rw [Nat.one_mul] at h
      exact envelope7 (simple n t) (quick hn t).1 (quick hn t).2 h lim u v w
  · constructor
    · intro bound
      have p := bound 10001 0 (by decide)
      have u := bound 10001 3 (by decide)
      have v := bound 10001 11 (by decide)
      have w := bound 10001 17 (by decide)
      obtain ⟨i,j,k,l⟩ := inclusive_hits
      rw [i,hits.eq_1,Nat.add_zero,Nat.mul_one,Nat.mul_zero,Nat.zero_add] at p
      rw [i,j,Nat.mul_comm b,Nat.mul_comm a] at u
      rw [i,k,Nat.mul_comm b,Nat.mul_comm a] at v
      rw [i,l,Nat.mul_comm b,Nat.mul_comm a] at w
      exact ⟨p,u,v,w⟩
    · rintro ⟨p,u,v,w⟩ n t hn
      have z : hit n + hits n t ≤ t+1 := by
        have := simple n t
        have h : hit n ≤ 1 := by unfold hit; split <;> omega
        omega
      by_cases e : b ≤ a
      · have m := Nat.mul_le_mul_left b z
        have r := Nat.mul_le_mul_right t e
        rw [Nat.mul_succ] at m
        omega
      have x := inclusive CardsEight.checked hn t
      have y := inclusive CardsThree.checked hn t
      have h := inclusive ok hn t
      rw [Nat.one_mul] at y h
      have h₀ := envelope7 (c:=c-a) z x y h lim (by omega) (by omega) (by omega)
      rw [Nat.mul_succ] at h₀
      omega

#print axioms FourPhase.Prefix.Numeric.envelope7
#print axioms FourPhase.Prefix.Numeric.inclusive_hits
#print axioms FourPhase.Prefix.Numeric.both
end FourPhase.Prefix.Numeric

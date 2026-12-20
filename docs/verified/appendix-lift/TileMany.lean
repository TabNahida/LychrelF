import TileGaps

/-! At every sufficiently large exact width there are exponentially
many positive starting values that realize the same finite pattern
of palindrome visits, including any visit at time zero. -/
namespace Ordinary.Tiles

variable {b k n z a f r M T : Nat}

theorem symmetric (hb : 1 < b) (hk : 0 < k) (p : Pattern b k a f r)
    (le : a ≤ M) (space : 2*M+k ≤ z) :
    ∃ c, Pattern b k z c c ∧ c%b^(M+1)=f := by
  let g := z-a-a
  have gap : k ≤ g := by unfold g; omega
  have t := Pattern.pair g p (turn p) gap
  rw [show a+g+a=z by unfold g; omega] at t
  refine ⟨_,t,?_⟩
  have e : a+g=M+1+(a+g-(M+1)) := by unfold g; omega
  have h := Nat.lt_of_lt_of_le (fits hb hk p)
    (Nat.pow_le_pow_right (by omega : 0 < b) (show a+1 ≤ M+1 by omega))
  rw [e,Nat.pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

/-- An injection from m independent d-way choices into the starting
values of width W with exactly the specified finite trace. -/
theorem many (hb : 1 < b) (pos : 0 < n) (hk : width b (orbit b n T) ≤ k)
    (m d W : Nat) (space : 2*(m*(k+d-1))+k+width b n ≤ W) :
    ∃ v : (Fin m → Fin d) → Nat, Separated v ∧
       ∀ x, 0 < v x ∧ width b (v x)=W ∧ Agrees b (v x) n T := by
  have kpos := Nat.lt_of_lt_of_le (length_pos hb (increasing hb pos T).1) hk
  obtain ⟨u,uniq,H⟩ := codes hb kpos m d
  let M := m*(k+d-1)
  let z := W-width b n
  have extend (x : Fin m → Fin d) : ∃ c, Pattern b k z c c ∧ c%b^(M+1)=u x := by
    obtain ⟨a,r,le,p⟩ := H x
    exact symmetric hb kpos p le (by unfold z; omega)
  let c := fun x => Classical.choose (extend x)
  have cert (x) : Pattern b k z (c x) (c x) ∧ c x%b^(M+1)=u x :=
    Classical.choose_spec (extend x)
  refine ⟨fun x => c x*n,?_,?_⟩
  · intro x y eq
    have e : c x = c y := Nat.eq_of_mul_eq_mul_right pos eq
    apply uniq
    rw [←(cert x).2,←(cert y).2,e]
  · intro x
    obtain ⟨h,w,e⟩ := pattern hb pos hk (cert x).1
    rw [show z+width b n=W by unfold z; omega] at w
    exact ⟨h,w,e⟩

theorem every_width (hb : 1 < b) (pos : 0 < n) (T W : Nat)
    (space : width b (orbit b n T) + width b n ≤ W) :
    ∃ y, 0 < y ∧ width b y=W ∧ Agrees b y n T := by
  have e := two hb pos (show width b (orbit b n T) ≤ W-width b n by omega)
  exact ⟨_,e.1,e.2.1.trans (by omega),e.2.2⟩

#print axioms Ordinary.Tiles.symmetric
#print axioms Ordinary.Tiles.many
#print axioms Ordinary.Tiles.every_width
end Ordinary.Tiles

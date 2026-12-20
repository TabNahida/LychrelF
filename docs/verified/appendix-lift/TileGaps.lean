import TileOrbit

/-! Encode an arbitrary sequence of gap choices. The first offset
is recoverable because the residual multiplier is 1 modulo b. -/
namespace Ordinary.Tiles

variable {b k n a f r d m : Nat}

theorem unit (hb : 1 < b) (hk : 0 < k) (p : Pattern b k a f r) : f%b=1 := by
  induction p with
  | one => exact Nat.mod_eq_of_lt hb
  | @pair a c f r h s g l v gap ih _ =>
    have u : 0 < a+g := by omega
    obtain ⟨z,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt u)
    rw [e,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact ih

theorem gap_unique (hb : 1 < b) {a c u v : Nat} (hu : u%b=1) (hv : v%b=1)
    (eq : b^a*u = b^c*v) : a=c ∧ u=v := by
  have impossible {i j w z : Nat} (h : w%b=1) (lt : i < j) (e : b^i*w=b^j*z) : False := by
    rw [show j=i+((j-i-1)+1) by omega,Nat.pow_add,Nat.pow_succ',
        Nat.mul_assoc,Nat.mul_assoc] at e
    have y := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < b)) e
    rw [y,Nat.mul_mod_right] at h
    omega
  have p : a=c := by
    have u : ¬ a < c := fun h => impossible hu h eq
    have v : ¬ c < a := fun h => impossible hv h eq.symm
    omega
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) eq⟩

def Separated {α : Sort _} (u : α → Nat) := ∀ x y, u x = u y → x=y

theorem codes (hb : 1 < b) (hk : 0 < k) (m d : Nat) :
    ∃ u : (Fin m → Fin d) → Nat, Separated u ∧
       ∀ x, ∃ a r, a ≤ m*(k+d-1) ∧ Pattern b k a (u x) r := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, ?_, fun _ => ⟨0,1,Nat.zero_le _,.one⟩⟩
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨u,uniq,H⟩ := ih
    let rest := fun (x : Fin (m+1) → Fin d) (i : Fin m) => x i.succ
    let g := fun (x : Fin (m+1) → Fin d) => k+(x 0).val
    refine ⟨fun x => 1+b^(g x)*u (rest x),?_,?_⟩
    · intro x y eq
      obtain ⟨a,r,_,p⟩ := H (rest x)
      obtain ⟨c,s,_,q⟩ := H (rest y)
      have e := gap_unique hb (unit hb hk p) (unit hb hk q)
        (Nat.add_left_cancel (show 1+b^(g x)*u (rest x)=1+b^(g y)*u (rest y) from eq))
      have first : x 0 = y 0 := Fin.ext (Nat.add_left_cancel e.1)
      have last := uniq _ _ e.2
      funext i
      exact Fin.cases first (fun j => congrFun last j) i
    · intro x
      obtain ⟨a,r,h,p⟩ := H (rest x)
      have v := Pattern.pair (g x) (.one : Pattern b k 0 1 1) p
        (show k ≤ g x by unfold g; omega)
      rw [Nat.zero_add] at v
      refine ⟨g x+a,_,?_,v⟩
      rw [Nat.succ_mul]
      unfold g
      omega

#print axioms Ordinary.Tiles.gap_unique
#print axioms Ordinary.Tiles.codes
end Ordinary.Tiles

import DecimalTurns

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

/-- Unrestricted integer forcing. Sign chosen so that the matrix is
diag(d+1) minus diag(d) times the forward shift. -/
def raw : List Int → (Nat → Int) → Int
  | [],_ => 0
  | d::w,x => H w*x 0+d*raw w (rest x)

def Net (m : Int) : List Int → (Nat → Int) → Int → Int → Prop
  | [],_,p,q => p=q
  | d::w,x,p,q => ∃ z, m ∣ (d+1)*p-d*z-x 0 ∧ Net m w (rest x) z q

theorem Net.weaken (g : Net 0 w x a b) (m : Int) : Net m w x a b := by
  induction w generalizing a x with
  | nil => exact g
  | cons d w ih =>
    obtain ⟨z,e,g⟩ := g
    exact ⟨z,Int.dvd_trans (Int.dvd_zero _) e,ih g⟩

theorem Net.relation (g : Net 0 w x a b) : H w*a-D w*b=raw w x := by
  induction w generalizing a x with
  | nil => unfold Net at g; simp [H,D,raw,g]
  | cons d w ih =>
    obtain ⟨z,e,g⟩ := g
    rw [Int.zero_dvd] at e
    have h := ih g
    rw [H,D,raw]
    grind

theorem Light.modes (g : Light w) : Alphabet w := by
  induction w with
  | nil => simp [Alphabet]
  | cons d w ih =>
    obtain ⟨h,_,g⟩ := g
    intro v t
    rcases List.mem_cons.mp t with q|q
    · rwa [q]
    exact ih g v q

theorem Light.bound (g : Light w) : demand w≤3 := by
  cases w with
  | nil => decide
  | cons => exact g.2.1

theorem modLift (l : Light (d::w)) (r : (2:Int)^demand (d::w) ∣ a-s)
    (f : 8∣(d+1)*s-d*t-k) (h : (d+1)*a-d*b=k) :
    (2:Int)^demand w ∣ b-t := by
  obtain ⟨p,m,y⟩ := l
  have n := y.bound
  rw [demand] at r m
  rcases p with rfl|rfl <;>
    rcases (show demand w=0 ∨ demand w=1 ∨ demand w=2 ∨ demand w=3 by omega)
      with l|l|l|l <;>
    simp only [l,↓reduceIte,show (1:Int)≠10 by decide] at r m ⊢ <;>
    simp [Int.pow_succ] at r m ⊢ <;> omega

theorem modFive (g : Light w) (p : H (10::w)*a-D (10::w)*b=raw (10::w) x) :
    (11*a-x 0)%5=0 := by
  apply no_five g.modes
  rw [H,D,raw] at p
  rw [show H w*(11*a-x 0)=10*(D w*b+raw w (rest x)) by grind]
  omega

theorem divisible (l : Light (d::w)) (p : H (d::w)*a-D (d::w)*b=raw (d::w) x)
    (r : (2:Int)^demand (d::w) ∣ a-s) (f : 8∣(d+1)*s-d*t-x 0) :
    d∣(d+1)*a-x 0 := by
  obtain ⟨m,u,g⟩ := l
  rcases m with rfl|rfl
  · simp
  have e := modFive g p
  simp only [demand,↓reduceIte,Int.pow_succ] at r
  obtain ⟨z,h⟩ := r
  rw [Int.mul_right_comm] at h
  omega

/-- Recover the entire integer solution from a single endpoint equation
and an open modulo-eight solution with matching entrance parity. -/
theorem integral (l : Light w) (p : H w*a-D w*b=raw w x)
    (r : (2:Int)^demand w ∣ a-s) (g : Net 8 w x s t) :
    Net 0 w x a b ∧ 2∣b-t := by
  induction w generalizing a x s with
  | nil =>
    unfold Net at g ⊢
    simp only [H,D,raw,Int.one_mul] at p
    simp only [demand,Int.pow_one] at r
    omega
  | cons d w ih =>
    obtain ⟨z,f,y⟩ := g
    obtain ⟨c,h⟩ := divisible l p r f
    have h' : (d+1)*a-d*c=x 0 := by omega
    have u : H w*c-D w*b=raw w (rest x) := by
      apply Int.eq_of_mul_eq_mul_left (show d≠0 from by rcases l.1 with rfl|rfl <;> decide)
      rw [H,D,raw] at p
      grind
    have v := ih l.2.2 u (modLift l r f h') y
    exact ⟨⟨c,by simp [h'],v.1⟩,v.2⟩

end DecimalSignal

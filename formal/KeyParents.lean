import KeyGuard

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

variable {f : Nat → Nat}

/-- Paired digits from one parent column have cyclic distance at most one. -/
def near (a b : Nat) := a=b ∨ a=b+1 ∨ b=a+1 ∨ a=b+9 ∨ b=a+9

theorem aligned (h : i<W y) : near (H (T y) (i+U y 0)) (L (T y) i) := by
  have := cols h
  have := bits y i
  have := bits y (i+1)
  have := digits (T y) (i+U y 0)
  have := digits (T y) i
  unfold near
  omega

def Root (x : Nat) :=
  0<x ∧ x≠Ordinary.rev 10 x ∧ ∀ y, 0<y → T y≠x

def Close (w : Nat) (s : Bool) (x : Nat) :=
  H x 0=(if s then 1 else 5) ∧
  ∀ i, 0<i → i<w/2 → near (H x i) (if s then L x (i-1) else L x i)

theorem split_bad (v : 2≤w) (m : Match w f x) (b : ¬ Root x) :
    Close w false x ∨ Close w true x := by
  have len := m.1
  have e : L x 0+H x 0=10 := m.2.1
  have a := digits x 0
  have pos := Middle.positive ten (by omega : 0<W x)
  by_cases p : x=Ordinary.rev 10 x
  · left
    simp only [Close,Bool.false_eq_true,↓reduceIte]
    exact ⟨by have := mirrored p 0; omega,fun i _ _ => Or.inl (mirrored p i).symm⟩
  have q : ∃ y, 0<y ∧ T y=x := by
    apply Classical.byContradiction
    intro no
    exact b ⟨pos,p,fun y py e => no ⟨y,py,e⟩⟩
  obtain ⟨y,py,rfl⟩ := q
  have wy : 0<W y := Middle.width_pos ten py
  have le := gain wy
  rcases (show U y 0=0 ∨ U y 0=1 from Middle.bit ten) with h|h
  · left
    have k := aligned wy
    rw [h,Nat.zero_add] at k
    unfold near at k
    refine ⟨by simp; omega,?_⟩
    intro i _ small
    simpa [h] using aligned (by omega : i<W y)
  · right
    refine ⟨(Middle.grows ten y py).2 h,?_⟩
    intro i hi u
    have k := aligned (by omega : i-1<W y)
    rw [h,Nat.sub_add_cancel hi] at k
    exact k

def radix (s : Bool) := if s then 4 else 3

def letter (s : Bool) (f : Nat → Nat) (x j : Nat) :=
  let i := j+1
  if s then
    if H x i=f i ∧ L x i=9 then 3 else (H x i+11-L x j)%10
  else H x i+1-L x i

def ok (r h l : Nat) := 1≤r ∧ r≤8 ∧ h≤9 ∧ l≤9 ∧ (l+h=r ∨ l+h=r+9)

theorem local_ok (d : Label w f) (m : Match w f x) (v : i<w) :
    ok (f i) (H x i) (L x i) := by
  have h := d.small i v
  have k := digits x i
  exact ⟨h.1,h.2,k.2,k.1,m.2.2 i v⟩

theorem close_flat {h l : Nat} (v : ok r h l) (u : near h l) :
    h≤l+1 ∧ l≤h+1 := by
  unfold ok at v
  unfold near at u
  omega

theorem close_gain {h l : Nat} (_h1 : h≤9) (_l1 : l≤9) (u : near h l) :
    (h+11-l)%10<3 := by
  unfold near at u
  omega

theorem bound (d : Label w f) (m : Match w f x) {s : Bool} (c : Close w s x)
    (h : j+1<w/2) : letter s f x j<radix s := by
  have a := c.2 (j+1) (by omega) h
  have p := local_ok d m (by omega : j+1<w)
  cases s <;> simp only [letter,radix,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel] at a ⊢
  · have := close_flat p a; omega
  · split
    · decide
    · exact Nat.lt_succ_of_lt (close_gain (digits x _).2 (digits x _).1 a)

theorem flat_unique {h l i j : Nat} (p : ok r h l) (q : ok r i j)
    (a : near h l) (b : near i j) (e : h+1-l=i+1-j) : h=i ∧ l=j := by
  have := close_flat p a
  have := close_flat q b
  unfold ok at p q
  omega

theorem rise_unique {h l i j k : Nat} (p : ok r h l) (q : ok r i j) (l0 : k≤9)
    (a : near h k) (b : near i k)
    (e : (if h=r ∧ l=9 then 3 else (h+11-k)%10)=
         (if i=r ∧ j=9 then 3 else (i+11-k)%10)) : h=i ∧ l=j := by
  have := close_gain p.2.2.1 l0 a
  have := close_gain q.2.2.1 l0 b
  unfold ok at p q
  split at e <;> split at e <;> omega

#print axioms split_bad
#print axioms rise_unique

end DecimalKeys

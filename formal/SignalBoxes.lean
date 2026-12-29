import SignalProject

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

open DecimalStrip (Gate Cell)
variable {l g : Nat → Gate} {o p : Gate}

def loss (d : Int) (o p : Gate) : Int :=
  (p.a : Int) + 9 - 10*(o.a : Int) + d*(10*p.c - (o.c : Int))

def payload (w : List Int) (l g : Nat → Gate) (i : Nat) :=
  loss (w[i]?.getD 1) (l i) (g i)

def inward (l : Nat → Gate) (i : Nat) := l (i+1)

theorem later_loss : rest (payload (d::w) l g) = payload w (inward l) (inward g) := by
  funext j
  simp [rest,payload,inward]

def place (d : Int) (o p : Gate) (a : Int) :=
  0≤a ∧ a≤18 ∧ 0≤a+10*o.a-p.a-9 ∧ a+10*o.a-p.a-9≤9*d ∧
  0≤a+o.c-10*p.c ∧ a+o.c-10*p.c≤9

def actualCell (d : Int) (o p : Gate) (a b : Int) :=
  ∃ q h l : Nat, Cell d.toNat o p q h l ∧ a=q ∧ b=(h+l : Nat)

theorem digits_test (e : d=1 ∨ d=10) :
    actualCell d o p a b ↔ place d o p a ∧ (d+1)*a-d*b=loss d o p := by
  let y := a+o.c-10*p.c
  constructor
  · rintro ⟨q,h,l,⟨m,r,s,u,v⟩,ha,hb⟩
    rcases e with rfl|rfl <;> simp [place,loss] at * <;> omega
  rintro ⟨m,r⟩
  refine ⟨a.toNat,(b-y).toNat,y.toNat,?_⟩
  rcases e with rfl|rfl <;> simp [y,Cell,place,loss] at * <;> omega

def legal : List Int → (Nat → Gate) → (Nat → Gate) → Int → Int → Prop
  | [],_,_,a,b => a=b
  | d::w,l,g,a,b => ∃ q, actualCell d (l 0) (g 0) a q ∧ legal w (inward l) (inward g) q b

/-- Only inequalities, evaluated along the forward floor recursion.
Separate conditions will ensure that every division was exact. -/
def box : List Int → (Nat → Gate) → (Nat → Gate) → Int → Prop
  | [],_,_,_ => True
  | d::w,l,g,a => place d (l 0) (g 0) a ∧ box w (inward l) (inward g)
       (((d+1)*a-loss d (l 0) (g 0))/d)

theorem legal_test (e : Alphabet w) :
    legal w l g a b ↔ box w l g a ∧ Net 0 w (payload w l g) a b := by
  induction w generalizing l g a with
  | nil => simp [legal,box,Net]
  | cons d w ih =>
    have m := e d List.mem_cons_self
    have t : Alphabet w := fun i h => e i (List.mem_cons_of_mem _ h)
    have r : payload (d::w) l g 0=loss d (l 0) (g 0) := rfl
    have u {v : Int} (h : (d+1)*a-d*v=loss d (l 0) (g 0)) :
        ((d+1)*a-loss d (l 0) (g 0))/d=v := by
      rcases m with rfl|rfl <;> omega
    rw [legal,box,Net,later_loss,r]
    constructor
    · rintro ⟨q,h,y⟩
      obtain ⟨j,k⟩ := (digits_test m).mp h
      obtain ⟨e,f⟩ := (ih t).mp y
      rw [u k]
      exact ⟨⟨j,e⟩,q,by simp [k],f⟩
    rintro ⟨⟨p,t'⟩,q,h,z⟩
    rw [Int.zero_dvd,Int.sub_eq_zero] at h
    rw [u h] at t'
    exact ⟨q,(digits_test m).mpr ⟨p,h⟩,(ih t).mpr ⟨t',z⟩⟩

end DecimalSignal

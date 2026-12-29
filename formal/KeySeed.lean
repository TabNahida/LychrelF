import KeyLabel

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

variable {f : Nat → Nat}

def lo (f : Nat → Nat) (a i : Nat) :=
  if i=0 then 9-a%9 else digit (f i) (stream (a/9) (i-1))
def hi (f : Nat → Nat) (a i : Nat) :=
  if i=0 then a%9+1 else split (f i) (stream (a/9) (i-1))
def tape (w : Nat) (f : Nat → Nat) (a i : Nat) :=
  if 2*i+1=w then mid (f i) else
  if 2*i+2≤w then lo f a i else hi f a (w-1-i)
def seed (w : Nat) (f : Nat → Nat) (a : Nat) := num 10 w (tape w f a)

theorem sides (v : 2*i+2≤w) :
    tape w f a i=lo f a i ∧ tape w f a (w-1-i)=hi f a i := by
  unfold tape
  simp only [ite_eq_right (by omega : ¬ 2*i+1=w),ite_eq_left v,
    ite_eq_right (by omega : ¬ 2*(w-1-i)+1=w),ite_eq_right (by omega : ¬ 2*(w-1-i)+2≤w),
    show w-1-(w-1-i)=i by omega]
  simp

theorem valid (d : Label w f) (g : 2≤w) (a : Nat) :
    W (seed w f a)=w ∧ ∀ i, i<w → L (seed w f a) i=tape w f a i := by
  have legal : Legal 10 w (tape w f a) := by
    intro i v
    have h := d.small i v
    unfold tape
    split
    · have := mid_ok h.1 h.2; omega
    split
    · unfold lo
      split
      · omega
      · exact Nat.lt_succ_of_le (split_ok h.1 h.2 (symbol _ _)).2.1
    · have p := d.small (w-1-i) (by omega)
      unfold hi
      split
      · omega
      · exact Nat.lt_succ_of_le (split_ok p.1 p.2 (symbol _ _)).1
  have top : 0<tape w f a (w-1) := by
    rw [←Nat.sub_zero (w-1),(sides (a:=a) (f:=f) (by omega : 2*0+2≤w)).2]
    simp [hi]
  exact ColumnTape.exactDigits ten legal top (by omega)

theorem both (d : Label w f) (a : Nat) (v : 2*i+2≤w) :
    L (seed w f a) i=lo f a i ∧ H (seed w f a) i=hi f a i := by
  obtain ⟨len,h⟩ := valid d (by omega) a
  rw [flip (by omega : i<W (seed w f a)),len,h i (by omega),h _ (by omega)]
  exact sides v

theorem matched (d : Label w f) (g : 2≤w) (a : Nat) : Match w f (seed w f a) := by
  let x := seed w f a
  have len : W x=w := (valid d g a).1
  have start : Q x 0=10 := by
    obtain ⟨u,v⟩ := both d a (show 2*0+2≤w from g)
    change L (seed w f a) 0+H (seed w f a) 0=10
    rw [u,v]; simp [lo,hi]; omega
  have half (j : Nat) (l : 2*j+2≤w) : Q x j=f j ∨ Q x j=f j+9 := by
    by_cases z : j=0
    · subst j; rw [start,d.top]; decide
    have p := d.small j (by omega)
    obtain ⟨u,v⟩ := both d a l
    have := split_ok p.1 p.2 (symbol (a/9) (j-1))
    change L (seed w f a) j+H (seed w f a) j=f j ∨ L (seed w f a) j+H (seed w f a) j=f j+9
    rw [u,v]
    simp only [lo,hi,ite_eq_right z]; omega
  refine ⟨len,start,?_⟩
  intro i v
  by_cases mid0 : 2*i+1=w
  · have p := d.small i v
    have h : L x i=mid (f i) := by
      change L (seed w f a) i=_
      rw [(valid d g a).2 i v,tape,ite_eq_left mid0]
    have b : Q x i=mid (f i)+mid (f i) := by
      change L x i + H x i=_
      rw [flip (by omega : i<W x),show W x-1-i=i by omega,h]
    change Q x i=_ ∨ Q x i=_
    rw [b]; exact (mid_ok p.1 p.2).2
  by_cases c : 2*i+2≤w
  · exact half i c
  have u := half (w-1-i) (by omega)
  have e : Q x (w-1-i)=Q x i := by rw [←len]; exact mirror (by omega)
  rw [e,d.reflect _ v] at u
  exact u

theorem code (d : Label w f) (a : Nat) (v : 2*(i+1)+2≤w) :
    key (seed w f a) (i+1)=stream (a/9) i := by
  have p := d.small (i+1) (by omega)
  have y := normal d (matched d (by omega) a) (show i+1<w by omega)
  obtain ⟨l,h⟩ := both d a v
  have z : L (seed w f a) (i+1)+H (seed w f a) (i+1)=
      f (i+1)+9*U (seed w f a) (i+1) := y.2
  have := split_ok p.1 p.2 (symbol (a/9) i)
  simp only [lo,hi,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at l h
  unfold key; omega

theorem address_seed (len : w/2=m+1) (d : Label w f) (a : Nat) (ha : a<9*11^m) :
    address m (seed w f a)=a := by
  have e : num 11 m (fun i => key (seed w f a) (i+1))=num 11 m (stream (a/9)) :=
    ColumnTape.equal fun i l => code d a (by omega : 2*(i+1)+2≤w)
  rw [address,e,value (show a/9<11^m by omega),
    (both d a (by omega : 2*0+2≤w)).2]
  simp only [hi,↓reduceIte]; omega

#print axioms address_seed

end DecimalKeys

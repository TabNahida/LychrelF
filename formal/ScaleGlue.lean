import ScaleData

/-! Glue two exterior blocks and an independently evolving center, with
arbitrary additional zero separations. No bounded-width assumption is used. -/
namespace ScaleDigits
open Coded

variable {a b k n : Nat} {u v x y h r z w : Row} {e : Beat}

def pad (k : Nat) : Row := List.replicate k 0
def wrap (k : Nat) (x : Row) := pad k ++ x ++ pad k
def fill (a k : Nat) (u x : Row) := u.take a ++ (wrap k x ++ u.drop a)

theorem split_fill (len : h.length = a) (k : Nat) (r x : Row) :
    fill a k (h++r) x = h ++ (wrap k x ++ r) := by
  rw [←len,fill,List.take_left,List.drop_left]

@[simp] theorem pad_len (k : Nat) : (pad k).length = k := List.length_replicate ..
@[simp] theorem wrap_len (k : Nat) (x : Row) :
    (wrap k x).length = k+x.length+k := by simp [wrap,Nat.add_assoc]

theorem fill_len (a k : Nat) (u x : Row) :
    (fill a k u x).length = u.length + x.length + 2*k := by
  simp only [fill,List.length_append,wrap_len,List.length_take,List.length_drop]
  omega

theorem pos_append (h : Row) (len : 0 < h.length) (x : Row) :
    positive (h++x) ↔ positive h := by
  cases h with
  | nil => simp at len
  | cons => rfl

theorem pos_fill (len : u.length = a+a) (ha : 0<a) (k : Nat) (x : Row) :
    positive (fill a k u x) ↔ positive u := by
  have w : 0<(u.take a).length := by rw [List.length_take];omega
  rw [fill,pos_append _ w,←pos_append _ w (u.drop a),List.take_append_drop]

theorem low_fill (len : u.length = a+a) (ha : 0<a) (k : Nat) (x : Row) :
    positive (fill a k u x).reverse ↔ positive u.reverse := by
  have w : 0<(u.drop a).reverse.length := by
    rw [List.length_reverse,List.length_drop];omega
  rw [fill,List.reverse_append,List.reverse_append,List.append_assoc,pos_append _ w,
      ←pos_append _ w (u.take a).reverse,←List.reverse_append,List.take_append_drop]

theorem pal_middle (len : h.length=r.length) :
    reflect (h ++ (x++r)) ↔ reflect (h++r) ∧ reflect x := by
  unfold reflect
  rw [List.reverse_append,List.reverse_append,List.append_assoc,List.reverse_append]
  constructor
  · intro q
    obtain ⟨l,t⟩ := List.append_inj q (by simp [len])
    obtain ⟨s,a⟩ := List.append_inj t (by simp)
    exact ⟨congrArg (·++r) l |>.trans (congrArg (r.reverse++·) a),s⟩
  · rintro ⟨q,t⟩
    obtain ⟨l,a⟩ := List.append_inj q (by simp [len])
    exact congrArg (·++(x++r)) l |>.trans (congrArg (r.reverse++·)
      ((congrArg (·++r) t).trans (congrArg (x.reverse++·) a)))

theorem pal_fill (len : u.length=a+a) (k : Nat) (x : Row) :
    reflect (fill a k u x) ↔ reflect u ∧ reflect x := by
  have w : (u.take a).length = (u.drop a).length := by
    rw [List.length_take,List.length_drop];omega
  rw [fill,pal_middle w,List.take_append_drop,wrap,List.append_assoc,pal_middle rfl]
  have padPal : reflect (pad k ++ pad k) := by simp [reflect,pad]
  simp [padPal]

theorem legal_fill (hb : 1<b) (vu : legal b u) (vx : legal b x) (a k : Nat) :
    legal b (fill a k u x) := by
  have p : legal b (pad k) := by
    intro d m
    have := List.eq_of_mem_replicate m
    omega
  intro d m
  simp only [fill,wrap,List.mem_append] at m
  rcases m with hi|(((l|v)|r)|lo)
  · exact vu d (List.mem_of_mem_take hi)
  · exact p d l
  · exact vx d v
  · exact p d r
  · exact vu d (List.mem_of_mem_drop lo)

theorem number_append (b : Nat) (x y : Row) :
    number b (x++y) = number b x * b^y.length + number b y := by
  simp only [number,List.reverse_append,read_append,List.length_reverse]
  grind

@[simp] theorem pad_zero (b k : Nat) : readLow b (pad k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show pad (k+1) = 0 :: pad k from rfl,readLow,ih,Nat.mul_zero]

@[simp] theorem number_pad (b k : Nat) : number b (pad k) = 0 := by
  simp only [number,pad,List.reverse_replicate]
  exact pad_zero b k

theorem inner_wrap (c : Inner b e x y) (k : Nat) :
    Inner b e (wrap k x) (wrap k y) := by
  obtain ⟨w,val⟩ := c
  constructor
  · rw [wrap_len,wrap_len,w]; omega
  · simp only [wrap,number_append,read_append,number_pad,pad_zero,pad_len]
    rw [←val]
    grind

theorem glue (f : Outer b a e u v) (g : Inner b e x y) (k : Nat) :
    number b (fill a k u x) + readLow b (fill a k u x) = number b (fill a k v y) := by
  obtain ⟨h,r,j,s,rfl,rfl,lh,lr,lj,ls,_,_,hi,lo⟩ := f
  obtain ⟨lm,mid⟩ := inner_wrap g k
  rw [split_fill lh,split_fill lj]
  simp only [number_append,read_append,List.length_append,lh,lr,ls,lm,Nat.pow_add]
  rw [←lo,←mid]
  grind

theorem glued_step (hb : 1<b) (f : Outer b a e u v) (g : Inner b e x y)
    (ok : legal b u) (inside : legal b x) (pos : positive u) (ha : 0<a) (k : Nat) :
    add hb (number b (fill a k u x)) = number b (fill a k v y) := by
  have len : u.length = a+a := by
    obtain ⟨h,r,_,_,q,_,lh,lr,_⟩ := f
    rw [q,List.length_append,lh,lr]
  have c := canonical hb (legal_fill hb ok inside a k) ((pos_fill len ha k x).mpr pos)
  rw [reverseAdd,c.1]
  exact glue f g k

end ScaleDigits

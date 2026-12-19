import PowerBases

/-!
The full backward orbit of the first seven-digit word A_1. Numerals in
the statement are in the usual most-significant-first order. The proofs
peel the addition from the units column. No cutoff on the number of
inverse steps is assumed.
-/

namespace PowerAncestors
open Coded Ordinary PowerBases

variable {b n i j t r : Nat} {xs ys zs : List Nat}

def canonical (b : Nat) (ds : List Nat) : Prop :=
  allowed b ds ∧ 0 < ds.head?.getD 0

def low (b : Nat) : List Nat → Nat
  | [] => 0
  | x::ds => x + b * low b ds

theorem low_eq (hb : 1 < b) (h : allowed b xs) :
    low b xs = fromLow (asWord hb xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq := ih (fun _ mem => h _ (List.mem_cons_of_mem _ mem))
    have ha := h a (by simp)
    simp only [asWord,List.map_cons,low,fromLow,Nat.mod_eq_of_lt ha] at eq ⊢
    rw [eq]

theorem low_reverse (hb : 1 < b) (ok : allowed b xs) :
    low b xs.reverse = read b xs := by
  have h : allowed b xs.reverse := by simpa [allowed] using ok
  rw [low_eq hb h,← read_word hb ok]
  simp [value,asWord]

theorem word_of (hb : 1 < b) (hn : 0 < n) :
    ∃ xs, canonical b xs ∧ n = read b xs ∧ rev b n = low b xs := by
  obtain ⟨num,leadN⟩ := EndpointGrowth.standard_form hb n
  let w := (digits hb n).reverse
  let xs := w.map Fin.val
  have valid : allowed b xs := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact z.isLt
  have id : asWord hb xs = w := by
    have aux (v : Word b) : asWord hb (v.map Fin.val) = v := by
      induction v with
      | nil => rfl
      | cons a v ih =>
        simp only [asWord,List.map_cons,Nat.mod_eq_of_lt a.isLt] at ih ⊢
        rw [ih]
    exact aux w
  refine ⟨xs,⟨valid,by simpa [lead,xs,w] using leadN hn⟩,?_,?_⟩
  · rw [← read_word hb valid,id]
    simpa [value,w] using num.symm
  · rw [low_eq hb valid,id,reversal hb]; rfl

theorem bound (hb : 1 < b) (h : allowed b xs) :
    read b xs < b^xs.length ∧ low b xs < b^xs.length := by
  have a := EndpointGrowth.word_bound hb (asWord hb xs)
  have z := EndpointGrowth.word_bound hb (asWord hb xs).reverse
  rw [read_word hb h] at a
  rw [value,List.reverse_reverse,← low_eq hb h] at z
  simpa [asWord] using And.intro a z

theorem leading (h : canonical b xs) : b^(xs.length-1) ≤ read b xs := by
  cases xs with
  | nil => simp [canonical] at h
  | cons a xs =>
    have ha : 1 ≤ a := h.2
    have le := Nat.mul_le_mul_right (b^xs.length) ha
    simp only [List.length_cons,Nat.add_sub_cancel,PowerBases.read,Nat.one_mul] at le ⊢
    omega

theorem parent (hb : 1 < b) (hn : 0 < n) (valid : canonical b ys)
    (step : n + rev b n = read b ys) :
    ∃ xs, canonical b xs ∧ n = read b xs ∧
      (xs.length = ys.length ∨ xs.length+1 = ys.length) ∧
      low b xs.reverse + low b xs + 0 = low b ys.reverse := by
  obtain ⟨xs,good,val,rv⟩ := word_of hb hn
  rw [val] at step
  rw [val] at rv
  rw [rv] at step
  refine ⟨xs,good,val,?_,by rw [Nat.add_zero,low_reverse hb good.1,low_reverse hb valid.1,step]⟩
  obtain ⟨hx,hr⟩ := bound hb good.1
  have hy := (bound hb valid.1).1
  have lx := leading good
  have ly := leading valid
  have gt := Nat.mul_le_mul_left (b^xs.length) hb
  have l : b^(xs.length-1) < b^ys.length := by omega
  have u : b^(ys.length-1) < b^(xs.length+1) := by rw [Nat.pow_succ]; omega
  rw [Nat.pow_lt_pow_iff_right hb] at l u
  have : 0 < xs.length := by cases xs <;> simp_all [canonical]
  omega

def col (b a c i d j : Nat) : Prop :=
  (j = 0 ∧ a+c+i = d) ∨ (j = 1 ∧ a+c+i = d+b)

theorem peel {a c d : Nat} (hb : 1 < b) (ha : a < b) (hc : c < b) (hd : d < b)
    (hi : i ≤ 1) (eq : low b (a::xs) + low b (c::ys) + i = low b (d::zs)) :
    ∃ j, j ≤ 1 ∧ col b a c i d j ∧ low b xs + low b ys + j = low b zs := by
  obtain ⟨e,j,hj,sum⟩ := EndpointGrowth.column (n:=a+c+i) hb (by omega)
  have val : e.val+b*(low b xs+low b ys+j) = d+b*low b zs := by
    simp only [low] at eq
    grind
  have same := congrArg (· % b) val
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e.isLt,Nat.mod_eq_of_lt hd] at same
  rw [same] at val sum
  exact ⟨j,hj,EndpointGrowth.digit_cases hj sum,
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel val)⟩

theorem splitS (len : xs.length = n+1) :
    ∃ x tail, xs = x::tail ∧ tail.length = n := by
  cases xs with
  | nil => simp at len
  | cons x xs => exact ⟨x,xs,rfl,Nat.succ.inj len⟩

theorem split4 (len : xs.length = 4) :
    ∃ a c d e, xs = [a,c,d,e] := by
  obtain ⟨a,xs,rfl,h1⟩ := splitS len
  obtain ⟨c,xs,rfl,h2⟩ := splitS h1
  obtain ⟨d,xs,rfl,h3⟩ := splitS h2
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp h3
  exact ⟨_,_,_,_,rfl⟩

theorem split5 (len : xs.length = 5) :
    ∃ a c d e f, xs = [a,c,d,e,f] := by
  obtain ⟨a,xs,rfl,h1⟩ := splitS len
  obtain ⟨c,d,e,f,rfl⟩ := split4 h1
  exact ⟨_,_,_,_,_,rfl⟩

theorem split6 (len : xs.length = 6) :
    ∃ a c d e f g, xs = [a,c,d,e,f,g] := by
  obtain ⟨a,xs,rfl,h1⟩ := splitS len
  obtain ⟨c,d,e,f,g,rfl⟩ := split5 h1
  exact ⟨_,_,_,_,_,_,rfl⟩

theorem split7 (len : xs.length = 7) :
    ∃ a c d e f g h, xs = [a,c,d,e,f,g,h] := by
  obtain ⟨a,xs,rfl,h1⟩ := splitS len
  obtain ⟨c,d,e,f,g,h,rfl⟩ := split6 h1
  exact ⟨_,_,_,_,_,_,_,rfl⟩

def start (b : Nat) := [1,0,b-1,b-2,b-1,0,0]

theorem start_value (b : Nat) :
    read b (start b) = (a b).num b 0 := by
  simp [start,a,Frame.num,Frame.calc,Frame.turn,Frame.run,PowerBases.read]
  grind

def layer (b : Nat) : Nat → Nat → Prop
  | 0, n => n = read b (start b)
  | 1, n => ∃ u v w x y z, canonical b [u,v,w,x,y,z] ∧
      n = read b [u,v,w,x,y,z] ∧ u+z = b ∧ v+y+1 = b ∧ w+x+2 = b
  | j+2, n => ∃ t u v w z, b = t*2^j ∧ canonical b (five b u v w z) ∧
      n = read b (five b u v w z) ∧ u+z+1 = t ∧ v+w+t+1 = 2*b

theorem index (power : b = 2^(r+1)) (size : b = t*2^j) (ht : 2 ≤ t) :
    j ≤ r ∧ t = 2^(r+1-j) ∧ (∃ x, t = 2*x) ∧ (t = b ∨ 2*t ≤ b) := by
  have le : 2^(j+1) ≤ 2^(r+1) := by
    rw [← power,size,Nat.pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_right _ ht
  rw [Nat.pow_le_pow_iff_right (by decide)] at le
  have eq : t = 2^(r+1-j) := by
    apply Nat.mul_right_cancel (Nat.two_pow_pos j)
    rw [← size,power,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  refine ⟨by omega,eq,⟨2^(r-j),?_⟩,?_⟩
  · rw [eq,show r+1-j = (r-j)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  cases j with
  | zero => left; simpa using size.symm
  | succ j =>
    right
    rw [size,Nat.pow_succ]
    have := Nat.mul_le_mul_left t (Nat.two_pow_pos j)
    rw [← Nat.mul_assoc]; omega

local macro "take_column " hb:ident " at " h:ident : tactic =>
  `(tactic| (obtain ⟨_,_,_,rest⟩ := peel $hb (by omega) (by omega) (by omega) (by omega) $h
             clear $h
             have $h := rest))

theorem before_start (hb : 1 < b) (hn : 0 < n) (step : layer b 0 (n + rev b n)) :
    layer b 1 n := by
  have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
  obtain ⟨ds,ok,val,len,h⟩ := parent hb hn valid step
  simp only [start,List.length_cons,List.length_nil] at len
  rcases len with h7|h6
  · obtain ⟨a,c,d,e,f,g,x,rfl⟩ := split7 h7
    simp [canonical,allowed] at ok
    simp only [start,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at h
    iterate 7 take_column hb at h
    simp only [low,Nat.zero_add] at h
    unfold col at *
    omega
  · obtain ⟨a,c,d,e,f,g,rfl⟩ := split6 (by omega : ds.length = 6)
    refine ⟨a,c,d,e,f,g,ok,val,?_⟩
    simp [canonical,allowed] at ok
    simp only [start,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at h
    iterate 6 take_column hb at h
    simp only [low,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at h
    unfold col at *
    omega

theorem before_six (hb : 1 < b) (even : b%2 = 0) (hn : 0 < n)
    (step : layer b 1 (n + rev b n)) : layer b 2 n := by
  obtain ⟨u,v,w,x,y,z,valid,st,s0,s1,s2⟩ := step
  obtain ⟨ds,ok,val,len,h⟩ := parent hb hn valid st
  simp [canonical,allowed] at valid
  simp only [List.length_cons,List.length_nil] at len
  rcases len with h6|h5
  · obtain ⟨a,c,d,e,f,g,rfl⟩ := split6 h6
    simp [canonical,allowed] at ok
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at h
    iterate 6 take_column hb at h
    simp only [low,Nat.zero_add] at h
    unfold col at *
    omega
  · obtain ⟨a,c,d,e,f,rfl⟩ := split5 (by omega : ds.length = 5)
    simp only [List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at h
    simp [canonical,allowed] at ok
    iterate 5 take_column hb at h
    simp only [low,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at h
    unfold col at *
    have mid : d = b-1 := by omega
    refine ⟨b,a,c,e,f,by simp,?_,?_,?_⟩
    · simp [five,canonical,allowed]; omega
    · rw [five,← mid]; exact val
    · omega

theorem before_five (hb : 1 < b) (even : b%2 = 0) (hn : 0 < n)
    (step : layer b (j+2) (n + rev b n)) : layer b (j+1+2) n := by
  obtain ⟨t,u,v,w,z,size,valid,st,s0,s1⟩ := step
  obtain ⟨ds,ok,val,len,h⟩ := parent hb hn valid st
  simp [five,canonical,allowed] at valid
  have either : t = b ∨ 2*t ≤ b := by
    cases j with
    | zero => left; simpa using size.symm
    | succ j =>
      right
      rw [size,Nat.pow_succ,← Nat.mul_assoc]
      have := Nat.mul_le_mul_left t (Nat.two_pow_pos j)
      omega
  simp only [five,List.length_cons,List.length_nil] at len
  rcases len with h5|h4
  · obtain ⟨a,c,d,e,f,rfl⟩ := split5 h5
    simp [canonical,allowed] at ok
    simp only [five,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at h
    iterate 5 take_column hb at h
    simp only [low,Nat.zero_add] at h
    unfold col at *
    have mid : d = b-1 := by omega
    have hq : t = 2*(a+f+1) := by omega
    refine ⟨a+f+1,a,c,e,f,?_,?_,?_,?_⟩
    · rw [size,hq,Nat.pow_succ]; ac_rfl
    · simp [five,canonical,allowed]; omega
    · rw [five,← mid]; exact val
    · omega
  · obtain ⟨a,c,d,e,rfl⟩ := split4 (by omega : ds.length = 4)
    simp [canonical,allowed] at ok
    simp only [five,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append] at h
    iterate 4 take_column hb at h
    simp only [low,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at h
    unfold col at *
    omega

theorem encoded (hb : 1 < b) (h : canonical b xs) :
    (digits hb (read b xs)).reverse = asWord hb xs := by
  have first := leading_word hb h.1 h.2
  rw [← read_word hb h.1,(correct hb _ first).2,List.reverse_reverse]

theorem same_word (hb : 1 < b) (x : canonical b xs) (y : canonical b ys)
    (eq : read b xs = read b ys) : xs = ys := by
  rw [← decode_word hb x.1,← decode_word hb y.1,← encoded hb x,← encoded hb y,eq]

theorem reverse (hb : 1 < b) (h : canonical b xs) :
    rev b (read b xs) = read b xs.reverse := by
  rw [reversal hb,← read_reverse hb h.1,← encoded hb h,List.reverse_reverse]

local macro "normalize_sum" : tactic =>
  `(tactic| (apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul]
             grind))

theorem six_sum {u v w x y z : Nat} (outer : u+z = b) (middle : v+y+1 = b)
    (inner : w+x+2 = b) :
    read b [u,v,w,x,y,z] + read b [z,y,x,w,v,u] = read b (start b) := by
  rw [start,show b-1 = v+y by omega,show b-2 = w+x by omega]
  simp [PowerBases.read]
  grind

theorem forward (hb : 1 < b) (h : layer b (t+1) n) : layer b t (n + rev b n) := by
  match t with
  | 0 =>
    obtain ⟨u,v,w,x,y,z,valid,rfl,s0,s1,s2⟩ := h
    rw [reverse hb valid]
    exact six_sum s0 s1 s2
  | 1 =>
    obtain ⟨t,u,v,w,z,size,valid,rfl,s0,s1⟩ := h
    simp only [Nat.pow_zero,Nat.mul_one] at size
    rw [reverse hb valid,five_sum s0 s1,← size]
    refine ⟨1,0,0,b-2,b-1,b-1,?_,?_,by omega,by omega,by omega⟩
    · simp [canonical,allowed]; omega
    · simp [PowerBases.read]
      normalize_sum
  | j+2 =>
    obtain ⟨t,u,v,w,z,size,valid,rfl,s0,s1⟩ := h
    rw [reverse hb valid,five_sum s0 s1]
    have size' : b = 2*t*2^j := by rw [size,Nat.pow_succ]; ac_rfl
    have le := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos j)
    have ht : 2 ≤ t := by simp [five,canonical] at valid; omega
    refine ⟨2*t,t,b-t,b-1-t,t-1,size',?_,?_,by omega,by omega⟩
    · simp [five,canonical,allowed]; omega
    · simp [five,PowerBases.read]
      normalize_sum

theorem backward (hb : 1 < b) (even : b%2 = 0) (hn : 0 < n)
    (h : layer b t (n + rev b n)) : layer b (t+1) n := by
  match t with
  | 0 => exact before_start hb hn h
  | 1 => exact before_six hb even hn h
  | j+2 => exact before_five hb even hn h

theorem positive (hb : 1 < b) (h : layer b t n) : 0 < n := by
  have pos {ds : List Nat} (valid : canonical b ds) : 0 < read b ds :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading valid)
  match t with
  | 0 =>
    rw [show n = read b (start b) from h]
    exact pos (by simp [canonical,allowed,start]; omega)
  | 1 =>
    obtain ⟨_,_,_,_,_,_,valid,rfl,_⟩ := h
    exact pos valid
  | j+2 =>
    obtain ⟨_,_,_,_,_,_,valid,rfl,_⟩ := h
    exact pos valid

theorem reaches (hb : 1 < b) (h : layer b t n) : orbit b n t = (a b).num b 0 := by
  induction t generalizing n with
  | zero => simpa [orbit,layer,start_value] using h
  | succ t ih =>
    rw [orbit_eq hb,iterate,add,← reversal hb,← orbit_eq hb]
    exact ih (forward hb h)

theorem even_ancestors (hb : 1 < b) (even : b%2 = 0) (hn : 0 < n) (t : Nat) :
    orbit b n t = (a b).num b 0 ↔ layer b t n := by
  refine ⟨?_,reaches hb⟩
  induction t generalizing n with
  | zero => simp [orbit,layer,start_value]
  | succ t ih =>
    rw [orbit_eq hb,iterate,add,← reversal hb,← orbit_eq hb]
    exact fun h => backward hb even hn (ih (by omega) h)

/-- Exact classification by the time of arrival, including time zero. -/
theorem ancestors (power : b = 2^(r+1)) (hn : 0 < n) (t : Nat) :
    orbit b n t = (a b).num b 0 ↔ layer b t n := by
  exact even_ancestors (by rw [power,Nat.pow_succ]; have := Nat.two_pow_pos r; omega)
    (by rw [power,Nat.pow_succ]; omega) hn t

theorem safe (hb : 1 < b) (power : b = 2^(r+1)) (h : layer b t n) : Lychrel hb n := by
  match t with
  | 0 =>
    rw [show n = read b (start b) from h,start_value]
    exact family power 0
  | 1 =>
    obtain ⟨u,v,w,x,y,z,ok,rfl,s0,s1,s2⟩ := h
    apply earlier ok.1 ok.2 _ _ (family power 0)
    · have even : b = 2*2^r := by rw [power,Nat.pow_succ]; omega
      simp; omega
    · rw [← start_value]; exact six_sum s0 s1 s2
  | j+2 =>
    obtain ⟨t,u,v,w,z,size,ok,rfl,s0,s1⟩ := h
    simp [canonical,five,allowed] at ok
    have even := (index power size (by omega)).2.2.1
    exact five_family power j t u v w z size even (by omega) (by omega) (by omega) s0 s1

theorem depth (power : b = 2^(r+1)) (h : layer b t n) : t ≤ r+2 := by
  match t with
  | 0 | 1 => omega
  | j+2 =>
    obtain ⟨t,u,v,w,z,size,ok,_,s0,_⟩ := h
    have pos : 0 < u := ok.2
    have := (index power size (by omega)).1
    omega

theorem lower (hb : 1 < b) (h : layer b t n) : seed b ≤ n := by
  have small : b^3 ≤ b^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have big := Nat.mul_le_mul_left (b^4) hb
  have le : seed b ≤ b^5 := by rw [Nat.pow_succ,seed]; omega
  match t with
  | 0 =>
    rw [show n = read b (start b) from h]
    have hs : canonical b (start b) := by simp [canonical,allowed,start]; omega
    exact Nat.le_trans le (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 6))
        (leading hs))
  | 1 =>
    obtain ⟨_,_,_,_,_,_,ok,rfl,_⟩ := h
    exact Nat.le_trans le (leading ok)
  | j+2 =>
    obtain ⟨t,u,v,w,z,size,ok,rfl,s0,s1⟩ := h
    have lim : t ≤ b := by
      rw [size]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
    simp [canonical,allowed,five] at ok
    by_cases e : u = 1 ∧ v = 0
    · rw [e.1,e.2,show z = b-2 by omega,show w = b-1 by omega,seed_value hb]
      exact Nat.le_refl _
    simp only [five,PowerBases.read,List.length_cons,List.length_nil,Nat.reduceAdd,seed]
    have eu : u = 1 ∨ 2 ≤ u := by omega
    rcases eu with first|larger
    · rw [first,Nat.one_mul]
      have g := Nat.mul_le_mul_right (b^3) (show 1 ≤ v by omega)
      rw [Nat.one_mul] at g
      omega
    · have := Nat.mul_le_mul_right (b^4) larger
      omega

/-- The minimum here is over positive ancestors of A_1. A smaller
integer could, for instance, merge at a later phase without visiting A_1. -/
theorem minimum (r : Nat) :
    let b := 2^(r+1)
    let s := b^4+b^3-2
    let goal := read b [1,0,b-1,b-2,b-1,0,0]
    0 < s ∧ orbit b s 2 = goal ∧
    ∀ n t, 0 < n → orbit b n t = goal →
      s ≤ n ∧ t ≤ r+2 ∧ ∀ i, orbit b n i ≠ rev b (orbit b n i) := by
  let b := 2^(r+1)
  have hb : 1 < b := by unfold b; rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
  have eq : b = 2^(r+1) := rfl
  have entry : read b [1,0,b-1,b-2,b-1,0,0] = (a b).num b 0 := start_value b
  refine ⟨(five_seed (hb:=hb) eq).1,(entrance hb).trans entry.symm,?_⟩
  intro n t hn meet
  have h := (ancestors eq hn t).mp (meet.trans entry)
  exact ⟨lower hb h,depth eq h,((equivalence hb _).mp (safe hb eq h)).2⟩

#print axioms PowerAncestors.even_ancestors
#print axioms PowerAncestors.ancestors
#print axioms PowerAncestors.safe
#print axioms PowerAncestors.depth
#print axioms PowerAncestors.minimum

end PowerAncestors

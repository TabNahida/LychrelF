import ScaleRun

/-! A statement in terms of ordinary base-b digits. The two inputs are
observationally identical on the exterior, even at the palindrome. -/
namespace ScaleDigits
open Coded
open scoped Classical

variable {a b k t l L D x y n : Nat} {u r s : Row}

def rises (L t : Nat) := ∃ j, 1≤j ∧ j≤8 ∧ t=j*L+1

def sides (w : Nat) (x y : Row) :=
  ∃ h r p q : Row, h.length=w ∧ r.length=w ∧ x=h++p++r ∧ y=h++q++r

def count (hb : 1<b) (x t : Nat) := (digits hb (iterate hb x t)).length

def palindrome (hb : 1<b) (x t : Nat) :=
  digits hb (iterate hb x t) = (digits hb (iterate hb x t)).reverse

structure View (hb : 1<b) (L D w x y t : Nat) : Prop where
  first : count hb x t = D + gains (plan L) t
  second : count hb y t = D + gains (plan L) t
  shared : sides w (spell hb (iterate hb x t)) (spell hb (iterate hb y t))
  visit : palindrome hb x t ↔ t=2*L
  avoids : ¬ palindrome hb y t
  last : rises L t →
    positive (spell hb (iterate hb x t)).reverse ∧ positive (spell hb (iterate hb y t)).reverse

theorem same_sides (size : u.length=a+a) (k : Nat) (r s : Row) :
    sides (a+k) (fill a k u r) (fill a k u s) := by
  refine ⟨u.take a ++ pad k,pad k ++ u.drop a,r,s,?_,?_,?_,?_⟩
  · simp [size]
  · simp [size,Nat.add_comm]
  · simp [fill,wrap]
  · simp [fill,wrap]

theorem tone_hit (hl : 5≤L) (t : Nat) :
    tone .quiet (plan L) t = .land ↔ t=2*L := by
  cases t with
  | zero => simp [tone];omega
  | succ t =>
    have h := plan_land hl t
    rw [tone]
    cases eq : (plan L)[t]? <;> simp [eq] at h ⊢ <;> exact h

theorem tone_rise (hl : 5≤L) (t : Nat) :
    tone .quiet (plan L) t = .gain ↔ rises L t := by
  cases t with
  | zero => simp [tone,rises]
  | succ t =>
    have h := plan_gain hl t
    rw [tone]
    cases eq : (plan L)[t]? <;> simp [eq,rises] at h ⊢ <;> exact h

theorem rows_view (hb : 1<b) (hl : 5≤L) (ha : 0<a)
    (st : State b a (tone .quiet (plan L) t) u r s)
    (len : u.length+r.length+2*k = D+gains (plan L) t)
    (ux : spell hb (iterate hb x t) = fill a k u r)
    (uy : spell hb (iterate hb y t) = fill a k u s) : View hb L D (a+k) x y t := by
  constructor
  · have h := congrArg List.length ux
    rw [fill_len,len] at h
    simpa [count,spell] using h
  · have h := congrArg List.length uy
    rw [fill_len,←st.size,len] at h
    simpa [count,spell] using h
  · rw [ux,uy]
    exact same_sides st.span k r s
  · rw [palindrome,←spelled,ux]
    change reflect (fill a k u r) ↔ _
    rw [pal_fill st.span,st.main,←tone_hit hl]
    exact ⟨And.left,fun h => ⟨h,st.left h⟩⟩
  · rw [palindrome,←spelled,uy]
    change ¬ reflect (fill a k u s)
    rw [pal_fill st.span,st.main]
    exact fun h => st.right h.1 h.2
  · intro rise
    rw [ux,uy,low_fill st.span ha,low_fill st.span ha]
    have last := st.low ((tone_rise hl t).mpr rise)
    exact ⟨last,last⟩

structure Twins (hb : 1<b) (L D w x y : Nat) : Prop where
  px : 0<x
  py : 0<y
  observe : ∀ t, t ≤ 8*L+1 → View hb L D w x y t
  steps : ∀ t, t ≤ 8*L →
    count hb x (t+1) = count hb x t + if rises L (t+1) then 1 else 0

theorem simultaneous (hb : 1<b) (hl : 5≤L) (ha : 0<a)
    (start : State b a .quiet u r s) (k : Nat) (width : u.length+r.length+2*k=D)
    (fo : ∃ v, Line b (edge a) u (plan L) v)
    (fl : ∃ v, Line b (tile true) r (plan L) v)
    (fr : ∃ v, Line b (tile false) s (plan L) v) :
    Twins hb L D (a+k) (number b (fill a k u r)) (number b (fill a k u s)) := by
  obtain ⟨v,f⟩ := fo
  obtain ⟨p,g⟩ := fl
  obtain ⟨q,h⟩ := fr
  have view : ∀ t, t ≤ 8*L+1 →
      View hb L D (a+k) (number b (fill a k u r)) (number b (fill a k u s)) t := by
    intro t ht
    obtain ⟨z,c,d,st,len,aa,bb⟩ := along hb ha k start f g h (t:=t) (by rwa [plan_len hl])
    apply rows_view hb hl ha st _ aa bb
    have := st.span
    have := start.span
    omega
  have pr := (canonical hb (legal_fill hb start.vu start.vx a k)
    ((pos_fill start.span ha k _).mpr start.hi)).2
  have ps := (canonical hb (legal_fill hb start.vu start.vy a k)
    ((pos_fill start.span ha k _).mpr start.hi)).2
  rw [fill_len] at pr ps
  have := start.span
  refine ⟨by omega,by omega,view,?_⟩
  intro t ht
  rw [(view (t+1) (by omega)).first,(view t (by omega)).first,gains_step,←Nat.add_assoc]
  have hiff : (plan L)[t]? = some .gain ↔ rises L (t+1) := by
    rw [plan_gain hl];simp [rises]
  simp only [hiff]

end ScaleDigits

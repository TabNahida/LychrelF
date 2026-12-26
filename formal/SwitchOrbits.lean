import SwitchRead

/-! Equal lengths at every time suffice to synchronize a meeting. -/
namespace SwitchOrbits
open Coded SwitchLayer SwitchStep SwitchRead
set_option maxHeartbeats 2000000

variable {b x y t s : Nat}

theorem bound_time (hb : 1 < b) (hx : 0 < x) (t : Nat) :
    t < b^(digits hb (iterate hb x t)).length := by
  have grow : ∀ t, t < iterate hb x t := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      have h := (Ordinary.increasing hb hx k).2
      rw [Ordinary.orbit_eq hb,Ordinary.orbit_eq hb] at h
      omega
  have u := EndpointGrowth.word_bound hb (digits hb (iterate hb x t)).reverse
  rw [List.length_reverse,value,List.reverse_reverse,
    (EndpointGrowth.standard_form hb (iterate hb x t)).1] at u
  exact Nat.lt_trans (grow t) u

def same (hb : 1 < b) (x y : Nat) :=
  ∀ n, (digits hb (iterate hb x n)).length = (digits hb (iterate hb y n)).length

theorem no_later (hb : 1 < b) (hx : 0 < x) (len : same hb x y)
    (eq : iterate hb x t = iterate hb y s) : s ≤ t := by
  apply Classical.byContradiction
  intro h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
  have repeat_len (k : Nat) : (digits hb (iterate hb x (t+d*k))).length =
      (digits hb (iterate hb x t)).length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm (d*k),← Nat.add_assoc,len,iterate_sum,
        ← eq,← iterate_sum,ih]
  let N := b^(digits hb (iterate hb x t)).length
  have u := bound_time hb hx (t+d*N)
  rw [repeat_len N] at u
  have le : N ≤ d*N := Nat.le_mul_of_pos_left N (by omega)
  change t+d*N < N at u
  omega

theorem synchronize (hb : 1 < b) (hx : 0 < x) (hy : 0 < y) (len : same hb x y)
    (eq : iterate hb x t = iterate hb y s) : t = s :=
  Nat.le_antisymm (no_later hb hy (fun n => (len n).symm) eq.symm) (no_later hb hx len eq)

def Good (f : Nat → Row b) : Prop := ∀ i, (f i).ok ∧ (f i).next (f (i+1))

def pads (f : Nat → Row b) : Nat → Nat
  | 0 => 0
  | i+1 => pads f i + bit ((f i).low (f (i+1)))

def expand (n : Nat) (w : List Bool) := List.replicate n false ++ w

def depth (r : Row b) := 2*r.edge.w+r.mid.word.length

variable {f : Nat → Row b}

theorem avoid (hb : 1 < b) (ok : Good f) (u : List Bool) :
    Lychrel hb ((f 0).num hb u) :=
  every_code hb f (·+1) ok 0 u

theorem trace (hb : 1 < b) (ok : Good f) (u : List Bool) (t : Nat) :
    iterate hb ((f 0).num hb u) t = (f t).num hb (expand (pads f t) u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_sum,ih]
    change add hb _ = _
    rw [step hb (ok t).1 (ok t).2,pads]
    cases z : (f t).low (f (t+1)) <;> simp [push,bit,expand,List.replicate_succ]

theorem constant_width (ok : Good f) (t : Nat) :
    (f t).mid.width = (f 0).mid.width := by
  induction t with
  | zero => rfl
  | succ t ih => exact (ok t).2.2.1.symm.trans ih

theorem length_at (hb : 1 < b) (ok : Good f) (u : List Bool) (t : Nat) :
    (digits hb (iterate hb ((f 0).num hb u) t)).length =
      depth (f t) + 2*(pads f t + weight (f 0).mid.width u) := by
  rw [trace hb ok,size hb (ok t).1,expand,weight_add,weight_zeros,constant_width ok]
  rfl

theorem adjacent (ok : Good f) (t : Nat) :
    depth (f (t+1)) + 2*pads f (t+1) = depth (f t) + 2*pads f t +
      (if (f t).mid.long = (f (t+1)).mid.long then 0 else 1) := by
  have h1 := (ok t).2.1
  have h2 := (ok t).2.2.1
  cases u : (f t).mid.long <;> cases v : (f (t+1)).mid.long <;>
    simp [Center.width,u,v,depth,pads,bit,Row.low] at h2 ⊢ <;> omega

theorem more (hb : 1 < b) (ok : Good f) (t : Nat) :
    ∃ k, (f (t+k)).mid.long = true := by
  apply Classical.byContradiction
  intro h
  have short (k : Nat) : (f (t+k)).mid.long = false :=
    Bool.eq_false_iff.mpr (fun e => h ⟨k,e⟩)
  let x := (f 0).num hb []
  let D := (digits hb (iterate hb x t)).length
  have full (k : Nat) : (digits hb (iterate hb x (t+k))).length = D := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have thenext := adjacent ok (t+k)
      rw [short k,show t+k+1 = t+(k+1) by omega,short (k+1)] at thenext
      simp only [x,length_at hb ok] at ih ⊢
      simp only [ite_true,Nat.add_zero] at thenext
      omega
  have bad := bound_time hb (avoid hb ok []).1 (t+b^D)
  rw [full] at bad
  omega
theorem separate_orbits (hb : 1 < b) (ok : Good f) (pos : 0 < (f 0).mid.width)
    {u v : List Bool} (len : weight (f 0).mid.width u = weight (f 0).mid.width v)
    (eq : iterate hb ((f 0).num hb u) t = iterate hb ((f 0).num hb v) s) :
    t = s ∧ u = v := by
  have together : same hb ((f 0).num hb u) ((f 0).num hb v) := by
    intro i
    rw [length_at hb ok,length_at hb ok,len]
  have e := synchronize hb (avoid hb ok _).1 (avoid hb ok _).1 together eq
  subst s
  obtain ⟨k,long⟩ := more hb ok t
  have nz : 0 < (f (t+k)).mid.word.length := by
    rw [← constant_width ok (t+k)] at pos
    simpa only [Center.width,long,ite_true,Nat.add_zero] using pos
  have h : iterate hb ((f 0).num hb u) (t+k) = iterate hb ((f 0).num hb v) (t+k) := by
    rw [iterate_sum,iterate_sum hb ((f 0).num hb v),eq]
  rw [trace hb ok,trace hb ok] at h
  have he := read hb (ok (t+k)).1 long nz h
  exact ⟨rfl,List.append_cancel_left he⟩

theorem lengths (hb : 1 < b) (ok : Good f) (u : List Bool) (D : Nat)
    (le : depth (f 0)+2*weight (f 0).mid.width u ≤ D) :
    ∃ t, (digits hb (iterate hb ((f 0).num hb u) t)).length = D := by
  let x := (f 0).num hb u
  have enough : D ≤ (digits hb (iterate hb x (b^D))).length := by
    have lt := bound_time hb (avoid hb ok u).1 (b^D)
    apply Nat.le_of_not_lt
    intro bad
    exact (Nat.not_le_of_gt lt) (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt bad))
  generalize b^D = t at enough
  induction t with
  | zero =>
    refine ⟨0,?_⟩
    simp only [x,length_at hb ok,pads] at enough ⊢
    omega
  | succ t ih =>
    by_cases h : D ≤ (digits hb (iterate hb x t)).length
    · exact ih h
    · refine ⟨t+1,?_⟩
      have a := adjacent ok t
      simp only [x,length_at hb ok] at enough h ⊢
      split at a <;> omega

theorem suffix (hb : 1 < b) (ok : Good f) (u : List Bool) (n : Nat) :
    Lychrel hb (iterate hb ((f 0).num hb u) n) := by
  refine ⟨?_,?_⟩
  · rw [trace hb ok]
    exact (numeral hb (ok n).1 _).1
  · intro t
    rw [← iterate_sum]
    exact (avoid hb ok u).2 _

end SwitchOrbits

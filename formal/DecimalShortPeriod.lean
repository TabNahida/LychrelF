import ShortList

namespace DecimalRead.ShortPeriod
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 12500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- A sharp finite-word obstruction. If at least two full copies fit,
a primitive block gives the ordinary least period. -/
theorem genuine (r : Matches x p w n) (room : 2*p≤n) (hp : 0<p)
    (hw : w<2^p) (u : primitive p w=true) : Least x p n := by
  have a : Period x p n := by
    intro i hi
    rw [r _ (by omega),r _ hi]
    simp [digit]
  have init : bits x p=w := by
    have g (k : Nat) (hk : k≤p) : bits x k = w/2^(p-k) := by
      induction k with
      | zero => simp [bits,Nat.div_eq_of_lt hw]
      | succ k ih =>
        rw [extra,ih (by omega),r _ (by omega),digit,Nat.mod_eq_of_lt (show k<p by omega)]
        rw [show p-1-k=p-(k+1) by omega,show p-k=p-(k+1)+1 by omega,
          Nat.pow_succ,←Nat.div_div_eq_div_mul]
        omega
    simpa using g p (Nat.le_refl _)
  refine ⟨hp,a,fun q hq hs b => ?_⟩
  have eq : Same G x (O x q) p := by
    intro i hi
    rw [shift,Nat.add_comm q i]
    apply b
    omega
  have t := rotation a (Nat.le_of_lt hs) room
  rw [←bits_eq eq,init] at t
  have f := extract u (show p-q-1<p-1 by omega)
  rw [show p-q-1+1=p-q by omega,show p-(p-q)=q by omega] at f
  exact bne_iff_ne.mp f t.symm

def Sharp (p t : Nat) := (∀ x n, 0<x → Least x p n → n≤t) ∧
    ∃ x, 0<x ∧ Least x p t

theorem exact_duration (h : Maximum p t) (hp : 0<p) (ht : 2*p≤t) : Sharp p t := by
  constructor
  · intro x n hx r
    by_cases hn : 2*p≤n
    · exact bound h hn hx r
    omega
  obtain ⟨x,w,hx,hw,u,r⟩ := h.2
  exact ⟨x,hx,genuine r ht hp hw u⟩

theorem all_bounds : Sharp 1 4 ∧ Sharp 3 13 ∧ Sharp 5 40 ∧ Sharp 6 19 ∧
    Sharp 8 19 ∧ Sharp 10 38 := by
  exact ⟨exact_duration constant (by decide) (by decide),
    exact_duration best3 (by decide) (by decide),
    exact_duration best5 (by decide) (by decide),
    exact_duration best6 (by decide) (by decide),
    exact_duration best8 (by decide) (by decide),
    exact_duration best10 (by decide) (by decide)⟩

theorem forty : Least 100000019084039 5 40 :=
  genuine (w:=0b10001) (recorded.mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel)

/-- A shorter period of a long enough prefix of an infinite periodic
tail is already a period of the same whole tail. -/
theorem extendsFrom (hp : 0<p) (rp : Repeats G x s p) (qle : q≤p)
    (occ : Period (O x s) q (2*p)) : Repeats G x s q := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lt : i<s+p
    · have f := occ (i-s) (by omega)
      rw [shift,shift,←Nat.add_assoc,Nat.add_sub_of_le hi] at f
      exact f
    have a := rp (i-p) (by omega)
    have b := rp (i-p+q) (by omega)
    rw [show i-p+p=i by omega] at a
    rw [show i-p+q+p=i+q by omega] at b
    exact a.symm.trans ((ih _ (by omega : i-p<i) (by omega)).trans b)

def Fundamental (f : Nat → Nat) (x p : Nat) :=
  0<p ∧ (∃ s, Repeats f x s p) ∧ ∀ q, 0<q → q<p → ¬ ∃ s, Repeats f x s q

theorem eventual_list (hx : 0<x) (small : p≤10) (h : Fundamental G x p) :
    p=2 ∨ p=4 ∨ p=7 ∨ p=9 := by
  obtain ⟨hp,⟨s,rp⟩,low⟩ := h
  apply short_list (at_pos hx s) (n:=41) _ (by decide) small
  refine ⟨hp,?_,?_⟩
  · intro i _
    rw [shift,shift,←Nat.add_assoc]
    exact rp _ (by omega)
  intro q hq lt a
  apply low q hq lt
  exact ⟨s,extendsFrom hp rp (by omega) (fun i hi => a i (by omega))⟩

theorem all_records (hx : 0<x) (small : p≤10)
    (h : Fundamental G x p ∨ Fundamental A x p ∨ Fundamental H x p ∨ Fundamental L x p) :
    p=2 ∨ p=4 ∨ p=7 ∨ p=9 := by
  apply eventual_list hx small
  have cv {f : Nat → Nat}
      (same : ∀ i, (∃ s, Repeats G x s i) ↔ ∃ s, Repeats f x s i)
      (t : Fundamental f x p) : Fundamental G x p :=
    ⟨t.1,(same p).mpr t.2.1,fun i a b r => t.2.2 i a b ((same i).mp r)⟩
  rcases h with z|z|z|z
  · exact z
  · exact cv (fun i => (eventual hx i).1) z
  · exact cv (fun i => (eventual hx i).2.1) z
  exact cv (fun i => (eventual hx i).2.2) z

end DecimalRead.ShortPeriod

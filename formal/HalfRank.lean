import HalfTriple

/-! A bounded potential for the length after removing all outer 1...0 pairs. -/
namespace Half
open Coded
set_option maxHeartbeats 3600000
variable {x y z : Bits} {k : Nat}

def Bare (x : Bits) := ∀ u, x≠pad u

theorem reduce (x : Bits) : ∃ u k, Bare u ∧ x=pads u k := by
  by_cases t : Bare x
  · exact ⟨x,0,t,rfl⟩
  have h : ∃ u, x=pad u := by
    apply Classical.byContradiction
    exact fun n => t fun u e => n ⟨u,e⟩
  obtain ⟨u,rfl⟩ := h
  obtain ⟨z,k,p,rfl⟩ := reduce u
  exact ⟨z,k+1,p,rfl⟩
termination_by x.length
decreasing_by simp_all [pad,frame] <;> omega

theorem Step.wide (p : Step x y) (q : Step y z) : 3≤x.length := by
  have short {u v : Bits} (r : Step u v) : u.length≠2 := by
    intro len
    obtain ⟨w,_,d,i,j⟩ := r
    have l := i.len.trans len
    have b := small w
    have e := i.eq
    have t := j.eq
    rw [j.len,l] at b
    simp only [len,l,show (0:Bit).val=0 by rfl,show (1:Bit).val=1 by rfl,
      Nat.zero_mul,Nat.one_mul,show (2:Nat)^2=4 by decide] at e t b
    have f : mirrorSum u=0 ∨ mirrorSum u=3 ∨ mirrorSum u=6 := by
      match u with
      | [] => simp at len
      | [_] => simp at len
      | [a,b] =>
        exact (by decide : ∀ a b : Bit, mirrorSum [a,b]=0 ∨
          mirrorSum [a,b]=3 ∨ mirrorSum [a,b]=6) a b
      | _::_::_::_ => simp at len
    have m : d=[1,0] := Half.unique (y:=[1,0]) l (by change Coded.value d=2;omega)
    rw [m,show mirrorSum [(1:Bit),0]=3 by rfl] at t
    omega
  have a := short p
  have b := short q
  have e := p.size
  by_cases h : x.length=0
  · rw [List.length_eq_zero_iff.mp h] at p
    obtain ⟨_,_,_,i,_⟩ := p
    have t := i.eq
    simp [mirrorSum,Coded.value,fromLow] at t
    omega
  omega

theorem Step.odd (p : Step x y) (h : Bare x) (l : 3≤x.length) : back x%2=1 := by
  obtain ⟨a,u,b,rfl⟩ := split x (by omega)
  have t : b=1 := by
    by_cases e : b=1
    · exact e
    have d : b=0 := (by decide : ∀ v : Bit, v ≠ 1 → v=0) b e
    subst b
    have v : a≠1 := fun m => h u (by rw [m])
    have g : a=0 := (by decide : ∀ v : Bit, v ≠ 1 → v=0) a v
    subst a
    obtain ⟨_,_,_,i,_⟩ := p
    have m := i.eq
    rw [frameSum,frameLen,Nat.pow_add,show (2:Nat)^2=4 by decide,show (0:Bit).val=0 by rfl,
      show (1:Bit).val=1 by rfl,Nat.zero_add,Nat.zero_mul,Nat.one_mul] at m
    have w := small u
    have r := small u.reverse
    rw [List.length_reverse] at r
    unfold mirrorSum at m
    omega
  rw [back,frameVal,t,show (1:Bit).val=1 by rfl]
  omega

-- Rows give the three high bits, columns use the odd low triples 1,3,5,7.
def score (h l : Nat) : Nat :=
  if h<4 then 0 else if h=7 then 1 else
    (if h=6 then 1 else 0)+(if l%4≥2 then 1 else 0)+(if h=5 ∧ l=7 then 1 else 0)
def rank (x : Bits) := score (front x) (back x)

theorem limit (x : Bits) : rank x≤2 := by
  unfold rank score
  repeat' first | omega | split

def goal (h l a b : Nat) :=
  (b%2=1 → score h l+1≤score a b) ∧
  (score h l=2 → (a=7 ∧ (b=0 ∨ b=2 ∨ b=6)) ∨ (a=6 ∧ b=6))

theorem table : ∀ h l : Fin 8, ∀ i j : Bit,
    let s := h.val+turn l.val+i.val
    let t := (l.val+turn h.val)%8
    let u := s%8+turn t+j.val
    let v := (t+turn (s%8)+1)%8
    l.val%2=1 → s/8=1 → u<8 → goal h.val l.val (4+u/2) v := by
  unfold goal
  decide +kernel

theorem transition (p : Step x y) (h : Bare x) (l : 3≤x.length) :
    goal (front x) (back x) (front y) (back y) := by
  have o := p.odd h l
  obtain ⟨w,rfl,d,t,u⟩ := p
  obtain ⟨i,a,b⟩ := t.triple l
  have ld := Nat.le_trans l (Nat.le_of_eq t.len.symm)
  obtain ⟨j,c,e⟩ := u.triple ld
  rw [show (0:Bit).val=0 by rfl,Nat.add_zero] at b
  rw [show (1:Bit).val=1 by rfl,Nat.mul_one] at a
  rw [show (0:Bit).val=0 by rfl,Nat.mul_zero,Nat.zero_add] at c
  rw [show (1:Bit).val=1 by rfl] at e
  have lw := Nat.le_trans ld (Nat.le_of_eq u.len.symm)
  have f := (triple ld).1
  have g := (triple lw).1
  have z := table ⟨front x,(triple l).1⟩ ⟨back x,Nat.mod_lt _ (by decide)⟩ i j
  dsimp only at z
  rw [show (front x+turn (back x)+i.val)%8=front d by omega,← b,c,← e] at z
  rw [(frontFirst lw).1,(frontFirst lw).2]
  exact z o (by omega) g

theorem Step.bound (p : Step x (pads y k)) (q : Bare x)
    (a : 3≤x.length) (b : 3≤y.length) (d : back y%2=1) :
    y.length+rank x≤x.length+rank y := by
  have g := transition p q a
  have t := p.size
  rw [padsLen] at t
  have m := limit x
  rcases k with _|_|k
  · have j := g.1 d
    change rank x+1≤rank y at j
    omega
  · by_cases h : rank x=2
    · have u := g.2 h
      have l : 3≤(y++[(0:Bit)]).length := by simp;omega
      change ((front ((1:Bit)::(y++[0]))=7 ∧ _) ∨ _) at u
      simp only [pads,pad,frame,List.cons_append,(frontFirst l).1,(frontFirst l).2,
        (frontLast b).1,(frontLast b).2] at u
      have z := (triple b).1
      have w : back y<8 := Nat.mod_lt _ (by decide)
      have r : 1≤rank y := by
        unfold rank score
        repeat' first | omega | split
      omega
    omega
  · omega

#print axioms Step.bound
end Half

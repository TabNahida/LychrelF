import HistoryChoices

/-! A certificate for passing from an accepted later tape to an earlier tape.
A table entry above zero names an earlier node (index plus one), including
the empty language. Zero entries need no proof and cannot be followed. -/
namespace History

structure Pass where
  G : Net
  H : Net
  g : Nat
  tab : Nat

namespace Pass

def link (P : Pass) (i a c : Nat) :=
  field P.tab (2*((i-1)*(10^P.g+1)+a)+c)

def matchStop (P : Pass) (i z a c : Nat) :=
  let h := P.G
  let r := P.H
  if h.tags i = 0 then true else
    decide (h.tip i 11=true → r.tip z 11=true) &&
    if P.g = 0 then
      decide (a+c=1 → h.tip i 10=true → r.tip z 10=true) &&
      allN 10 (fun x =>
        let y := 2*x+10*a+c-10
        decide (10 ≤ 2*x+10*a+c → y < 10 → h.tip i y=true → r.tip z x=true))
    else
      decide (0 < a+c → a+c ≤ 10 → h.tip i (a+c-1)=true → r.tip z 10=true)

def matchTwo (P : Pass) (l z a c p : Nat) :=
  if P.g = 1 ∧ P.G.tip l 10=true then
    allN 10 fun x =>
      let y := 2*x+10*a+c-10
      decide (10 ≤ 2*x+10*a+c → y < 100 → y/10+y%10=p → P.H.tip z x=true)
  else true

def matchNext (P : Pass) (first : Bool) (l z a c p v : Nat) :=
  checkMove first P.g a c p v fun q u =>
    let r := P.link l u v
    decide (0<r) && (decide (r=1) || P.H.has z q (r-1))

def row (P : Pass) (first : Bool) (i z a c : Nat) :=
  P.matchStop i z a c &&
  allN (P.G.degree i) fun j =>
    let l := P.G.arc i j/32
    let p := P.G.arc i j%32
    P.matchTwo l z a c p && allN 2 (P.matchNext first l z a c p)

def check (P : Pass) :=
  allN P.G.size fun j => allN (10^P.g+1) fun a => allN 2 fun c =>
    let u := P.link (j+1) a c
    decide (u=0) || P.row false (j+1) (u-1) a c

variable {P : Pass} {i z a c g p q u v x y : Nat}
  {s t : Tape} {first : Bool}

theorem follow (cert : P.check=true) (r : P.G.reads t i)
    (ok : 0<P.link i a c) (b : a ≤ 10^P.g) (l : c ≤ 1) :
    P.row false i (P.link i a c-1) a c = true := by
  obtain ⟨lo,hi⟩ := Net.bound r
  unfold check at cert
  have h := get (get (get cert (show i-1<P.G.size by omega)) (show a<10^P.g+1 by omega))
    (show c<2 by omega)
  simp only [Nat.sub_add_cancel lo,Bool.or_eq_true,decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

theorem nonzero (r : P.G.tip i x=true) : P.G.tags i ≠ 0 := by
  intro e
  simp [Net.tip,e] at r

theorem applyRow (cert : P.check=true) (eg : g=P.g)
    (sh : Shift first g a c s t) (r : P.G.reads t i)
    (h : P.row first i z a c=true) : P.H.reads s z := by
  induction sh generalizing i z with
  | openEnd =>
    rw [Net.reads] at r ⊢
    simp only [row,Bool.and_eq_true] at h
    have b := h.1
    simp only [matchStop,ite_eq_right (nonzero r),Bool.and_eq_true,decide_eq_true_eq] at b
    exact b.1 r
  | @empty a c e =>
    rw [Net.reads] at r ⊢
    simp only [row,Bool.and_eq_true] at h
    have b := h.1
    simp only [matchStop,ite_eq_right (nonzero r),ite_eq_left eg.symm,Bool.and_eq_true,
      decide_eq_true_eq] at b
    exact b.2.1 e r
  | @grow a c y e hy =>
    rw [Net.reads] at r ⊢
    simp only [row,Bool.and_eq_true] at h
    have b := h.1
    simp only [matchStop,ite_eq_right (nonzero r),ite_eq_right (show P.g≠0 by omega),
      Bool.and_eq_true,decide_eq_true_eq] at b
    exact b.2 (by omega) (by omega) (by rwa [show a+c-1=y by omega])
  | @digit x a c y e hx hy =>
    rw [Net.reads] at r ⊢
    simp only [row,Bool.and_eq_true] at h
    have b := h.1
    simp only [matchStop,ite_eq_right (nonzero r),ite_eq_left eg.symm,Bool.and_eq_true] at b
    have k := of_decide_eq_true (get b.2.2 hx)
    rw [show 2*x+10*a+c-10=y by omega] at k
    exact k (by omega) hy r
  | @both x a c y e hx hy =>
    simp only [Net.reads] at r ⊢
    obtain ⟨j,b,f,r⟩ := r
    rw [row,Bool.and_eq_true] at h
    have k0 := get h.2 b
    simp only [Bool.and_eq_true] at k0
    have k := k0.1
    simp only [matchTwo,ite_eq_left (And.intro eg.symm r)] at k
    have w := of_decide_eq_true (get k hx)
    rw [show 2*x+10*a+c-10=y by omega] at w
    exact w (by omega) hy f.symm
  | @more first g a c q p u v s t col sh ih =>
    rw [Net.reads] at r
    obtain ⟨j,b,f,r⟩ := r
    rw [row,Bool.and_eq_true] at h
    have k0 := get h.2 b
    simp only [Bool.and_eq_true] at k0
    have k := k0.2
    subst g
    subst p
    have next := pass col (get k (show v<2 by have := col.2.2.1; omega))
    rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq] at next
    have e := follow cert r next.1 col.2.1 col.2.2.1
    have w := ih rfl r e
    have pos := (Net.bound w).1
    exact Net.more (next.2.resolve_left (by omega)) w

end Pass
end History

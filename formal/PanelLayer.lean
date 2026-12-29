import PanelRestore

namespace DecimalPanel
open DecimalStrip (Gate Cell ten W cut factor O)
set_option maxHeartbeats 1500000
variable {x y i j k n a b c f h l t u v : Nat}

open Middle (pair high low next upper lower)
variable {d : Nat} {G : Nat → Gate} {p : Nat → Nat}

structure Chart where
  width : Nat → Nat
  step : Nat → Nat
  boundary : Nat → Nat → Gate

def column (S : Chart) (j i : Nat) : Record :=
  ⟨S.step i,S.boundary i j,S.boundary i (j+1)⟩

def Reads (S : Chart) (i j a : Nat) := ∃ p, Window (column S j) i 5 p ∧ p 0=a

variable {S : Chart}

theorem Reads.unique (s : Reads S i j a) (r : Reads S i j b) : a=b := by
  obtain ⟨p,t,h⟩ := s
  obtain ⟨q,u,g⟩ := r
  exact h.symm.trans ((five t u).trans g)

/-- Only a finite neighbourhood in time is used for each condition.
At growth the newly exposed position reflects the first output pair. -/
structure Coherent (x : Nat) (S : Chart) : Prop where
  length : S.width 0=W x
  sizes : ∀ i, S.width (i+1)=S.width i+gain (S.step i)
  start : ∀ i, S.boundary i 0=first
  finish : ∀ i a, Reads S i 0 a → S.boundary i (S.width i)=last (S.step i) a
  initial : ∀ j, j<W x → Reads S 0 j (pair ten x j)
  expand : ∀ i a, S.step i=10 → Reads S (i+1) 0 a → Reads S (i+1) (S.width i) a
  windows : ∀ i j, j<S.width i → ∃ p, Window (column S j) i 6 p

def State (S : Chart) (i x : Nat) :=
  S.width i=W x ∧ ∀ j, j<W x → Reads S i j (pair ten x j)

theorem Coherent.sums (u : Coherent x S) (e : State S i y) (r : j<W y) :
    ∃ b, Fits (column S j i) (pair ten y j) b ∧ Reads S (i+1) j b := by
  obtain ⟨z,h⟩ := u.windows i j (by rw [e.1]; exact r)
  obtain ⟨v,g,b⟩ := e.2 j r
  have t := h 0 (by decide)
  rw [five h.front g,b] at t
  exact ⟨z 1,t,dropOne z,h.tail,rfl⟩

theorem Coherent.handoff (u : Coherent x S) (pos : 0<y) (e : State S i y) :
    ∃ p, GoodRow y (S.step i) (S.boundary i) p ∧
      ∀ j, j<W y → Reads S (i+1) j (p j) := by
  have claim (j : Nat) :
      ∃ b, j<W y → Fits (column S j i) (pair ten y j) b ∧ Reads S (i+1) j b := by
    by_cases r : j<W y
    · obtain ⟨b,t⟩ := u.sums e r
      exact ⟨b,fun _ => t⟩
    exact ⟨0,fun h => False.elim (r h)⟩
  let p j := Classical.choose (claim j)
  have h (j) (r : j<W y) := Classical.choose_spec (claim j) r
  refine ⟨p,⟨u.start i,?_,fun j r => (h j r).1⟩,fun j r => (h j r).2⟩
  rw [←e.1]
  exact u.finish _ _ (e.2 0 (Middle.width_pos ten pos))

theorem Coherent.advance (u : Coherent x S) (pos : 0<y) (e : State S i y) :
    S.step i=factor y ∧ (∀ j, j≤W y → S.boundary i j=cut y j) ∧
      State S (i+1) (next 10 y) := by
  obtain ⟨p,g,l⟩ := u.handoff pos e
  have h := g.mode pos
  rw [h] at g
  have w : W (next 10 y)=W y+gain (factor y) := by
    rw [gain_value]; exact (Middle.grows ten y pos).1
  refine ⟨h,fun _ r => g.restore pos r,by rw [u.sizes,e.1,h,w],?_⟩
  intro j r
  by_cases a : j<W y
  · rw [←g.output pos a]
    exact l _ a
  have d : factor y=10 := by
    rcases DecimalStrip.factor_cases y with m|m
    · rw [m,show gain 1=0 by decide] at w; omega
    exact m
  rw [d,show gain 10=1 by decide] at w
  rw [show j=W y by omega,new_pair w,←g.output pos (Middle.width_pos ten pos),←e.1]
  exact u.expand i _ (h.trans d) (l 0 (Middle.width_pos ten pos))

theorem Coherent.readback (u : Coherent x S) (pos : 0<x) (i : Nat) :
    State S i (O x i) := by
  induction i with
  | zero => exact ⟨u.length,u.initial⟩
  | succ i ih => exact (u.advance (DecimalStrip.pos pos i) ih).2.2

end DecimalPanel

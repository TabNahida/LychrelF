import SwitchCount

/-! A family of compatible centers. Each wrapping step may choose
a different center, even when their lengths differ. -/
namespace Mixed
open Coded SwitchLayer SwitchStep SwitchOrbits
set_option maxHeartbeats 2400000
variable {b : Nat} {ι : Type}

inductive Code (ι : Type) where
  | stop (i : ι)
  | pad (u : Code ι)
  | wrap (i : ι) (u : Code ι)
  deriving Repr, DecidableEq

structure Phase (b : Nat) (ι : Type) where
  outer : Row b
  core : ι → Center b
  aligned : ∀ i, (core i).high = outer.mid.high ∧ (core i).long = outer.mid.long

namespace Phase
variable {r s : Phase b ι}

def body (r : Phase b ι) (hb : 1<b) : Code ι → Word b
  | .stop i => (r.core i).word
  | .pad u => (r.outer.mid.pad hb).wrap (r.body hb u)
  | .wrap i u => ((r.core i).sides hb).wrap (bar (r.body hb u))

def row (r : Phase b ι) (hb : 1<b) (u : Code ι) : Row b :=
  {r.outer with mid := {r.outer.mid with word := r.body hb u}}

def extra : Code ι → (ι → Nat) → Nat
  | .stop i, m => m i
  | .pad u, m => extra u m + 2
  | .wrap i u, m => extra u m + 2*m i

def cost (r : Phase b ι) (u : Code ι) := extra u (fun i => (r.core i).width)

theorem length (hb : 1<b) (r : Phase b ι) (u : Code ι) :
    (r.row hb u).mid.width=r.cost u := by
  change (r.body hb u).length + (if r.outer.mid.long then 0 else 1)=_
  induction u with
  | stop i => simp [body,cost,extra,Center.width,(r.aligned i).2]
  | pad u ih =>
    simp only [body,Pair.wrap,List.length_append,Center.pad,List.length_singleton,cost,extra] at *
    omega
  | wrap i u ih =>
    have h := side_width hb (r.core i)
    simp only [body,Pair.wrap,List.length_append,bar_len,h.1,h.2.1,cost,extra] at *
    omega

structure Goes (r s : Phase b ι) : Prop where
  outer : r.outer.next s.outer
  joint : ∀ i, (r.core i).width=(s.core i).width ∧
    Fits (r.outer.up s.outer) (down b (r.outer.low s.outer)) s.outer.mid.high
      (r.core i).word (s.core i).word

theorem Goes.agrees (h : r.Goes s) (u : Code ι) : r.cost u=s.cost u := by
  have eq : (fun i => (r.core i).width)=(fun i => (s.core i).width) :=
    funext fun i => (h.joint i).1
  exact congrArg (extra u) eq

theorem Goes.body (hb : 1<b) (h : r.Goes s) (u : Code ι) :
    Fits (r.outer.up s.outer) (down b (r.outer.low s.outer)) s.outer.mid.high
      (r.body hb u) (s.body hb u) := by
  induction u with
  | stop i => exact (h.joint i).2
  | pad u ih => exact layer (stay hb r.outer.mid s.outer.mid _ _) ih
  | wrap i u ih =>
    obtain ⟨same,fit⟩ := h.joint i
    have mode := h.outer.2.2.1
    have f : r.outer.up s.outer*(s.core i).factor =
        down b (r.outer.low s.outer)*(r.core i).factor := by
      simpa only [Center.factor,(r.aligned i).2,(s.aligned i).2] using mode
    rw [← (s.aligned i).1] at fit ih ⊢
    exact layer (change hb same f fit) (invert ih)

theorem Goes.step (hb : 1<b) (h : r.Goes s) (u : Code ι) :
    (r.row hb u).next (s.row hb u) := by
  have n := h.outer
  exact ⟨n.1, by rw [length,length,h.agrees],n.2.2.1,h.body hb u,n.2.2.2.2⟩
end Phase

def Valid (f : Nat → Phase b ι) : Prop :=
  ∀ t, (f t).outer.ok ∧ (f t).Goes (f (t+1))

variable {f : Nat → Phase b ι}

theorem Valid.rows (hb : 1<b) (ok : Valid f) (u : Code ι) :
    Good (fun i => (f i).row hb u) :=
  fun i => ⟨(ok i).1,(ok i).2.step hb u⟩

def seed (hb : 1<b) (f : Nat → Phase b ι) (u : Code ι) := ((f 0).row hb u).num hb []

theorem strict (hb : 1<b) (ok : Valid f) (u : Code ι) :
    Lychrel hb (seed hb f u) := avoid hb (ok.rows hb u) []

#print axioms strict
end Mixed

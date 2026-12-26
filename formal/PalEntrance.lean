import PositiveSteps

/-!
An explicit palindrome followed by ordinary non-palindromic steps to
a specified phase of a two-run family. Widths only guide the fast
reversal check. Each width is tested against both powers of the base.
-/
namespace PalEntrance
open Coded Ordinary RunCertificate
variable {b : Nat}

def phase (x : Row) : List Row → Nat → Row
  | _, 0 => x
  | [], _ => x
  | y :: ys, t+1 => phase y ys t

theorem along (hb : 1 < b) {x first : Row} {xs : List Row} {h : Nat}
    (path : chain b h first x xs = true) (k t : Nat) (le : t ≤ xs.length) :
    iterate hb (x.num b k) t = (phase x xs t).num b k ∧
    (phase x xs t).legal b := by
  induction t generalizing x xs with
  | zero => exact ⟨by simp [phase,iterate],by simpa [phase] using legal path⟩
  | succ t ih =>
    cases xs with
    | nil => simp at le
    | cons y ys =>
      simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
      have e := follows hb path.1.1 (legal path.2) path.1.2 k
      rw [Nat.add_zero] at e
      rw [iterate,e,phase]
      exact ih path.2 (by simpa using le)

theorem phase_safe (hb : 1 < b) {x : Row} {xs : List Row} {h : Nat}
    (path : chain b h x x xs = true) (k t : Nat) (le : t ≤ xs.length) :
    Lychrel hb ((phase x xs t).num b k) := by
  obtain ⟨eq,ok⟩ := along hb path k t le
  refine ⟨(meaning hb ok k).1, fun i => ?_⟩
  rw [← eq,← iterate_sum]
  exact (checked hb path k).2 _

def sized (b d w x : Nat) : Bool :=
  decide (0 < w ∧ w ≤ 2^d ∧ b^(w-1) ≤ x ∧ x < b^w)

theorem sized_ok (hb : 1 < b) {d w x : Nat} (ok : sized b d w x = true) :
    0 < x ∧ width b x = w ∧ rev b x = fixedReverse b d w x := by
  simp only [sized,decide_eq_true_eq] at ok
  obtain ⟨p,h,l,u⟩ := ok
  obtain ⟨a,la,va⟩ := EndpointGrowth.fixed_width hb w x u
  have front := leading hb a (by omega) (by rwa [la,va])
  obtain ⟨lower,digs⟩ := correct hb _ front
  have f := fixed_correct hb h a la
  rw [va] at digs lower f
  rw [width_eq hb,reversal hb,digs,List.length_reverse,la,f]
  exact ⟨by omega,rfl,rfl⟩

def route (b d y : Nat) : List Nat → Nat → Bool
  | [], x => x == y
  | w :: ws, x =>
    let r := fixedReverse b d w x
    sized b d w x && decide (x ≠ r) && route b d y ws (x+r)

theorem route_ok (hb : 1 < b) {d x y : Nat} {ws : List Nat}
    (ok : route b d y ws x = true) (later : Lychrel hb y) :
    orbit b x ws.length = y ∧ Lychrel hb x := by
  induction ws generalizing x with
  | nil =>
    simp only [route,beq_iff_eq] at ok
    subst x
    exact ⟨rfl,later⟩
  | cons w ws ih =>
    simp only [route,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ⟨pos,_,r⟩ := sized_ok hb ok.1.1
    obtain ⟨hit,good⟩ := ih ok.2
    rw [List.length_cons,VanLandingham.shift,r,hit]
    exact ⟨rfl,prior hb ⟨pos,by rw [r]; exact ok.1.2,by rw [r]⟩ good⟩

def certify (b d x y w : Nat) (ws : List Nat) : Bool :=
  sized b d w x && (x == fixedReverse b d w x) && route b d y ws (x+x)

theorem arrival (hb : 1 < b) {d x y w : Nat} {ws : List Nat}
    (ok : certify b d x y w ws = true) (later : Lychrel hb y) :
    width b x = w ∧ x = rev b x ∧ orbit b x (ws.length+1) = y ∧
    VanLandingham.Lychrel b x ∧ ¬Lychrel hb x := by
  simp only [certify,Bool.and_eq_true,beq_iff_eq] at ok
  have ⟨pos,sz,r⟩ := sized_ok hb ok.1.1
  have eq := ok.1.2.trans r.symm
  have ⟨hit,good⟩ := route_ok hb ok.2 later
  refine ⟨sz,eq,?_,?_,fun e => (VanLandingham.strict_iff hb |>.mp e).2 eq⟩
  · rw [VanLandingham.shift,← eq,hit]
  · rw [VanLandingham.next_iff hb pos,← eq]
    exact good

#print axioms PalEntrance.along
#print axioms PalEntrance.phase_safe
#print axioms PalEntrance.sized_ok
#print axioms PalEntrance.route_ok
#print axioms PalEntrance.arrival
end PalEntrance

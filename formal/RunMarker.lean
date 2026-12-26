import RunInvariant

/-!
A fixed suffix can mark the first phase of a returning family. Once
two trajectories meet, the marker synchronizes all their later returns.
-/
namespace RunMarker
open Coded RunCertificate RunInvariant
variable {b h m tag : Nat} {x first : Row} {xs : List Row}

def mark (b d n : Nat) := (b-1)*n % b^d

def label (b d : Nat) (x : Row) := mark b d x.y

def absent (b m tag : Nat) (x : Row) :=
  decide (m ≤ x.w) && decide (label b m x ≠ tag)

theorem suffix (hb : 1 < b) (ok : x.legal b) (le : m ≤ x.w) (k : Nat) :
    mark b m (x.num b k) = label b m x := by
  unfold label mark
  rw [← (meaning hb ok k).2.2.1]
  let t := b^x.w
  let v := (b-1)*(x.x*b^x.l+x.z)
  let r := ((b-1)*x.x+x.r)*b^x.l
  let z := b^k-1
  have factor : t = b^m*b^(x.w-m) := by rw [← Nat.pow_add,Nat.add_sub_of_le le]
  change (v*t+(b-1)*x.y+(v+r+x.s)*t*z+r*t*z*z) % b^m = _
  rw [Nat.add_comm (v*t),Nat.mul_right_comm (v+r+x.s) t z,
    Nat.mul_right_comm r t z,Nat.mul_right_comm (r*z) t z,
    Nat.add_assoc,Nat.add_assoc ((b-1)*x.y),
    ← Nat.add_mul,← Nat.add_mul,factor,← Nat.mul_assoc, Nat.mul_right_comm _ (b^m)]
  exact Nat.add_mul_mod_self_right _ _ _

theorem no_mark (hb : 1 < b) (p : chain b h first x xs = true)
    (a : (x::xs).all (absent b m tag) = true)
    (k t : Nat) (ht : t ≤ xs.length) :
    mark b m (iterate hb (x.num b k) t) ≠ tag := by
  induction xs generalizing x t with
  | nil =>
    have e : t = 0 := by simpa using ht
    simp only [List.all_cons,absent,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [e,iterate,suffix hb (legal p) a.1.1]
    exact a.1.2
  | cons y ys ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    cases t with
    | zero =>
      have bnd := a.1
      simp only [absent,Bool.and_eq_true,decide_eq_true_eq] at bnd
      rw [iterate,suffix hb (legal p) bnd.1]
      exact bnd.2
    | succ t =>
      simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at p
      rw [iterate,follows hb p.1.1 (legal p.2) p.1.2,Nat.add_zero]
      exact ih p.2 a.2 _ (by simpa using ht)

theorem return_at_mark (hb : 1 < b) (p : chain b h first first xs = true)
    (a : xs.all (absent b m tag) = true) (k t : Nat)
    (found : mark b m (iterate hb (first.num b k) t) = tag) :
    ∃ j, iterate hb (first.num b k) t = first.num b (k+j*h) := by
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    by_cases small : t ≤ xs.length
    · cases t with
      | zero => exact ⟨0, by simp [iterate]⟩
      | succ t =>
        cases xs with
        | nil => simp at small
        | cons y ys =>
          simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at p
          rw [iterate,follows hb p.1.1 (legal p.2) p.1.2,Nat.add_zero] at found
          exact False.elim (no_mark hb p.2 a k t (by simpa using small) found)
    · have ret := (traverse hb (legal p) p k).1
      have eq : iterate hb (first.num b k) t =
          iterate hb (first.num b (k+h)) (t-(xs.length+1)) := by
        rw [← ret, ← iterate_sum,Nat.add_sub_of_le (by omega)]
      rw [eq] at found ⊢
      obtain ⟨j,hj⟩ := ih _ (by omega) (k+h) found
      exact ⟨j+1, by rw [hj,Nat.succ_mul,Nat.add_assoc k h,Nat.add_comm h]⟩

theorem rounds (hb : 1 < b) (p : chain b h first first xs = true) (k j : Nat) :
    iterate hb (first.num b k) (j*(xs.length+1)) = first.num b (k+j*h) := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    rw [Nat.succ_mul,iterate_sum,ih,(traverse hb (legal p) p _).1,Nat.succ_mul,Nat.add_assoc]

structure Loop where
  first : Row
  rest : List Row

def Loop.valid (p : Loop) (b h m tag : Nat) :=
  chain b h p.first p.first p.rest && decide (m ≤ p.first.w) &&
    decide (label b m p.first = tag) && p.rest.all (absent b m tag)

def Loop.separated (p q : Loop) (b : Nat) :=
  let d := min p.first.w q.first.w
  decide (label b d p.first ≠ label b d q.first) ||
    decide (size p.first % 2 ≠ size q.first % 2)

theorem meet (hb : 1 < b) {p q : Loop}
    (hp : p.valid b h m tag = true) (hq : q.valid b h m tag = true)
    (k l t s : Nat) (eq : iterate hb (p.first.num b k) t = iterate hb (q.first.num b l) s) :
    ∃ i j, p.first.num b (k+i*h) = q.first.num b (l+j*h) := by
  simp only [Loop.valid,Bool.and_eq_true,decide_eq_true_eq] at hp hq
  have r := rounds hb hp.1.1.1 k t
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm,iterate_sum,eq,← iterate_sum] at r
  obtain ⟨j,hj⟩ := return_at_mark hb hq.1.1.1 hq.2 l _ (m:=m) (tag:=tag)
    (by rw [r,suffix hb (legal hp.1.1.1) hp.1.1.2,hp.1.2])
  exact ⟨t,j,r.symm.trans hj⟩

theorem apart (hb : 1 < b) {p q : Loop}
    (hp : p.valid b h m tag = true) (hq : q.valid b h m tag = true)
    (diff : p.separated q b = true) (k l t s : Nat) :
    iterate hb (p.first.num b k) t ≠ iterate hb (q.first.num b l) s := by
  intro eq
  obtain ⟨i,j,e⟩ := meet hb hp hq k l t s eq
  simp only [Loop.valid,Bool.and_eq_true] at hp hq
  have px := legal hp.1.1.1
  have qx := legal hq.1.1.1
  simp only [Loop.separated,Bool.or_eq_true,decide_eq_true_eq] at diff
  rcases diff with bad|bad
  · apply bad
    rw [← suffix hb px (Nat.min_le_left _ _) (k+i*h),
        ← suffix hb qx (Nat.min_le_right _ _) (l+j*h),e]
  · have w := congrArg (width hb) e
    rw [row_width hb px,row_width hb qx] at w
    omega

theorem residue (hb : 1 < b) {p : Loop}
    (hp : p.valid b h m tag = true) (k l t s : Nat)
    (eq : iterate hb (p.first.num b k) t = iterate hb (p.first.num b l) s) :
    k % h = l % h := by
  obtain ⟨i,j,e⟩ := meet hb hp hp k l t s eq
  simp only [Loop.valid,Bool.and_eq_true] at hp
  have px := legal hp.1.1.1
  have w := congrArg (width hb) e
  rw [row_width hb px,row_width hb px] at w
  have same : k+i*h = l+j*h := by omega
  have := congrArg (fun z => z % h) same
  simpa using this

end RunMarker

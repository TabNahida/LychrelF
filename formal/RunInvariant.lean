import RunCertificate

/-! A sum of consecutive digit lengths distinguishes ordinary orbits even when
one is allowed to move different numbers of steps along the two trajectories. -/
namespace RunInvariant
open Coded RunCertificate

variable {b : Nat}

def width (hb : 1 < b) (n : Nat) := (digits hb n).length

def window (hb : 1 < b) (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => width hb n + window hb (add hb n) t

theorem slide (hb : 1 < b) (n p : Nat) :
    width hb n + window hb (add hb n) p =
      window hb n p + width hb (iterate hb n p) := by
  induction p generalizing n with
  | zero => simp [window,iterate]
  | succ t ih =>
    simp only [window,iterate]
    rw [ih,Nat.add_assoc]

/-- Sliding by one step adds exactly the growth of one period. -/
theorem linear (hb : 1 < b) {n p g : Nat}
    (shift : ∀ t, width hb (iterate hb n (t+p)) = width hb (iterate hb n t)+g)
    (t : Nat) :
    window hb (iterate hb n t) p = window hb n p + t*g := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    have h := shift t
    rw [iterate_sum] at h
    have eq := slide hb (iterate hb n t) p
    rw [iterate_sum, Nat.add_mul, Nat.one_mul]
    change window hb (add hb (iterate hb n t)) p = _
    omega

/-- The same calculation works with distinct growths and any common divisor. -/
theorem obstruction (hb : 1 < b) {n m p g f : Nat}
    (one : ∀ t, width hb (iterate hb n (t+p)) = width hb (iterate hb n t)+g)
    (two : ∀ t, width hb (iterate hb m (t+p)) = width hb (iterate hb m t)+f)
    {d : Nat} (u : d ∣ g) (v : d ∣ f)
    (different : window hb n p % d ≠ window hb m p % d)
    (t s : Nat) : iterate hb n t ≠ iterate hb m s := by
  intro eq
  have h := congrArg (fun z => window hb z p) eq
  change window hb (iterate hb n t) p = window hb (iterate hb m s) p at h
  rw [linear hb one,linear hb two] at h
  obtain ⟨j,rfl⟩ := u
  obtain ⟨l,rfl⟩ := v
  have h' := congrArg (fun z => z % d) h
  simp only [Nat.mul_left_comm t d, Nat.mul_left_comm s d, Nat.add_mul_mod_self_left] at h'
  exact different h'

def size (x : Row) := 2*x.w+x.l
def total (xs : List Row) := (xs.map size).sum

theorem row_width (hb : 1 < b) {p : Row} (ok : p.legal b) (k : Nat) :
    width hb (p.num b k) = size p + 2*k := by
  obtain ⟨pos,_,_,big,hx,hz,hy,hr,hs,_⟩ := ok
  obtain ⟨x,lx,vx⟩ := EndpointGrowth.fixed_width hb p.w p.x hx
  obtain ⟨z,lz,vz⟩ := EndpointGrowth.fixed_width hb p.l p.z hz
  obtain ⟨y,ly,vy⟩ := EndpointGrowth.fixed_width hb p.w p.y hy
  let r : Fin b := ⟨p.r,hr⟩
  let s : Fin b := ⟨p.s,hs⟩
  have hw := evaluate hb p x z y r s vx vz vy rfl rfl lz ly k
  have eq : p.num b k = value (word x z y r s k) := by
    rw [Row.num,hw,Nat.mul_comm,Nat.mul_div_cancel _ (by omega)]
  have first : 0 < lead x := leading hb _ (by omega) (by rwa [lx,vx])
  have front : 0 < lead (word x z y r s k) := by
    unfold word
    exact lead_append _ _ (lead_append _ _ (lead_append _ _ (lead_append _ _ first)))
  rw [width,eq,(correct hb _ front).2,List.length_reverse]
  simp only [size,word,List.length_append,List.length_replicate]
  omega

variable {x first : Row} {h : Nat} {xs : List Row}

theorem initial (hb : 1 < b) (path : chain b h first x xs = true) (k : Nat) :
    window hb (x.num b k) (xs.length+1) = total (x::xs) + (xs.length+1)*(2*k) := by
  induction xs generalizing x with
  | nil => simp [window,row_width hb (legal path),total]
  | cons y ys ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    have step := follows hb path.1.1 (legal path.2) path.1.2 k
    rw [Nat.add_zero] at step
    rw [List.length_cons,window,step,ih path.2,row_width hb path.1.1,
        Nat.succ_mul (ys.length+1) (2*k)]
    simp only [total,List.map_cons,List.sum_cons]
    omega

theorem agree (hb : 1 < b) (path : chain b h first x xs = true)
    (k t : Nat) (ht : t ≤ xs.length) :
    width hb (iterate hb (x.num b (k+h)) t) =
      width hb (iterate hb (x.num b k) t)+2*h := by
  induction xs generalizing x t with
  | nil =>
    have e : t = 0 := by simpa using ht
    simp only [e,iterate,row_width hb (legal path)]
    omega
  | cons y ys ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at path
    cases t with
    | zero =>
      simp only [iterate,row_width hb path.1.1]
      omega
    | succ t =>
      have step := follows hb path.1.1 (legal path.2) path.1.2
      simp only [iterate,step,Nat.add_zero]
      exact ih path.2 _ (by simpa using ht)

theorem periodic (hb : 1 < b) (path : chain b h first first xs = true) (k t : Nat) :
    width hb (iterate hb (first.num b k) (t+(xs.length+1))) =
      width hb (iterate hb (first.num b k) t)+2*h := by
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    have ret := (traverse hb (legal path) path k).1
    rw [Nat.add_comm t,iterate_sum,ret]
    by_cases ok : t ≤ xs.length
    · exact agree hb path k t ok
    have l : xs.length+1 ≤ t := by omega
    have eq : iterate hb (first.num b k) t =
        iterate hb (first.num b (k+h)) (t-(xs.length+1)) := by
      rw [← ret, ← iterate_sum,Nat.add_sub_of_le l]
    rw [eq]
    have rec' := ih (t-(xs.length+1)) (by omega) (k+h)
    rwa [Nat.sub_add_cancel l] at rec'

/-- Parity of the sum over a full period separates all parameter choices. -/
theorem disjoint (hb : 1 < b) {other : Row} {ys : List Row} {j : Nat}
    (one : chain b h first first xs = true)
    (two : chain b j other other ys = true)
    (len : xs.length = ys.length)
    (diff : total (first::xs) % 2 ≠ total (other::ys) % 2)
    (k l t s : Nat) :
    iterate hb (first.num b k) t ≠ iterate hb (other.num b l) s := by
  have p := periodic hb two l
  rw [← len] at p
  refine obstruction hb (periodic hb one k) p (d:=2) ⟨h,rfl⟩ ⟨j,rfl⟩ ?_ t s
  rw [initial hb one,len,initial hb two]
  simp only [Nat.mul_left_comm (ys.length+1) 2, Nat.add_mul_mod_self_left]
  exact diff

end RunInvariant

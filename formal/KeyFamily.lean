import KeySeed

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

variable {f : Nat → Nat}

def target (w : Nat) (f : Nat → Nat) := T (T (seed w f 0))

def starters (w : Nat) (f : Nat → Nat) :=
  (List.range (9*11^(w/2-1))).map (seed w f)

theorem in_family (v : 2≤w) (d : Label w f) (a : Nat) :
    Family w (target w f) (seed w f a) := by
  have m := matched d v a
  exact ⟨m.1,rise (by omega) m,double d m (matched d v 0) (by omega)⟩

theorem membership (v : 2≤w) (d : Label w f) (x : Nat) :
    x ∈ starters w f ↔ Family w (target w f) x := by
  have len : w/2=w/2-1+1 := by omega
  constructor
  · intro u
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp u
    exact in_family v d _
  · intro h
    let a := address (w/2-1) x
    have b : a<9*11^(w/2-1) := range _ _
    exact List.mem_map.mpr ⟨a,List.mem_range.mpr b,
      injective len (in_family v d _) h (address_seed len d a b)⟩

theorem fullness (v : 2≤w) (d : Label w f) :
    (starters w f).Nodup ∧ (starters w f).length=9*11^(w/2-1) ∧
    ∀ x ∈ starters w f, Match w f x := by
  have len : w/2=w/2-1+1 := by omega
  refine ⟨?_,by simp [starters],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j h k lt e
    have a := address_seed len d i (List.mem_range.mp h)
    have b := address_seed len d j (List.mem_range.mp k)
    rw [e] at a
    omega
  · intro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact matched d v a

theorem separate {g : Nat → Nat} (v : 2≤w) (d : Label w f) (h : Label w g)
    (e : target w f=target w g) (i : Nat) (l : i<w) : f i=g i := by
  have u := in_family v d 0
  rw [e] at u
  have m := invariance u (in_family v h 0) (show i+1≤w from l) (by omega)
  rw [marked d (matched d v 0) l,marked h (matched h v 0) l] at m
  omega

theorem maximum (v : 2≤w) : ∃ z xs, (xs : List Nat).Nodup ∧ xs.length=9*11^(w/2-1) ∧
    (∀ x, x ∈ xs ↔ Family w z x) ∧
    ∀ z' (ys : List Nat), ys.Nodup → (∀ y ∈ ys, Family w z' y) → ys.length ≤ xs.length := by
  let f := fun (_ : Nat) => 1
  have d : Label w f := ⟨rfl,fun _ _ => by unfold f; decide,fun _ _ => rfl⟩
  obtain ⟨a,l,_⟩ := fullness v d
  refine ⟨target w f,starters w f,a,l,membership v d,?_⟩
  intro z' ys nd all
  rw [l]
  exact upper (by omega : w/2=w/2-1+1) nd all

#print axioms maximum
#print axioms separate

end DecimalKeys

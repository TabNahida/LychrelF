import KeyTransfer

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

theorem bounded {u : Nat → Nat} (h : Legal 11 n u) : num 11 n u<11^n := by
  induction n generalizing u with
  | zero => simp [num]
  | succ n ih =>
    have r := ih (u:=fun i => u (i+1)) (fun i hi => h _ (by omega))
    have := h 0 (by omega)
    rw [num,Nat.pow_succ,Nat.mul_comm (11^n)]
    omega

theorem recover {u v : Nat → Nat} (a : Legal 11 n u) (b : Legal 11 n v)
    (h : num 11 n u=num 11 n v) (i : Nat) (l : i<n) : u i=v i := by
  induction n generalizing i u v with
  | zero => omega
  | succ n ih =>
    rw [num,num] at h
    have := a 0 (by omega)
    have := b 0 (by omega)
    cases i with
    | zero => omega
    | succ i =>
      exact ih (u:=fun j => u (j+1)) (v:=fun j => v (j+1))
        (fun j hj => a _ (by omega)) (fun j hj => b _ (by omega)) (by omega) i (by omega)

def address (m x : Nat) := H x 0-1 + 9 * num 11 m (fun i => key x (i+1))

theorem range (m x : Nat) : address m x<9*11^m := by
  have u := bounded (n:=m) (u:=fun i => key x (i+1)) (fun i _ => key_range x _)
  have := digits x 0
  unfold address
  omega

theorem injective (len : w/2=m+1) (a : Family w z x) (b : Family w z y)
    (h : address m x=address m y) : x=y := by
  have wx := a.1
  have wy := b.1
  have f : 0<H x 0 := Middle.leading ten (Middle.positive ten (show 0<W x by omega))
  have g : 0<H y 0 := Middle.leading ten (Middle.positive ten (show 0<W y by omega))
  have := digits x 0
  have := digits y 0
  unfold address at h
  apply determined a b
  rintro (_|i) v
  · unfold key; rw [a.2.1,b.2.1]; omega
  · exact recover (u:=fun i => key x (i+1)) (v:=fun i => key y (i+1))
      (n:=m) (fun i _ => key_range x _) (fun i _ => key_range y _) (by omega) i (by omega)

theorem upper (len : w/2=m+1) {xs : List Nat} (d : xs.Nodup)
    (f : ∀ x ∈ xs, Family w z x) : xs.length ≤ 9*11^m := by
  have nd : (xs.map (address m)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ d
    intro i j h k ne eq
    exact ne (injective len (f i h) (f j k) eq)
  have sub : xs.map (address m) ⊆ List.range (9*11^m) := by
    intro a h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (range _ _)
  simpa using nd.length_le_of_subset sub

#print axioms upper

end DecimalKeys

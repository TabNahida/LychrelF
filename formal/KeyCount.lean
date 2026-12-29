import KeyParents

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

variable {f : Nat → Nat}

variable {s : Bool}

theorem boundedR {u : Nat → Nat} (h : Legal (radix s) n u) : num (radix s) n u<(radix s)^n := by
  induction n generalizing u with
  | zero => simp [num]
  | succ n ih =>
    have r := ih (u:=fun i => u (i+1)) (fun i hi => h _ (by omega))
    have := h 0 (by omega)
    rw [num,Nat.pow_succ,Nat.mul_comm ((radix s)^n)]
    cases s <;> simp only [radix,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem recoverR {u v : Nat → Nat} (a : Legal (radix s) n u) (b : Legal (radix s) n v)
    (h : num (radix s) n u=num (radix s) n v) (i : Nat) (l : i<n) : u i=v i := by
  induction n generalizing i u v with
  | zero => omega
  | succ n ih =>
    rw [num,num] at h
    have := a 0 (by omega)
    have := b 0 (by omega)
    cases i with
    | zero => cases s <;> simp only [radix,Bool.false_eq_true,↓reduceIte] at * <;> omega
    | succ i =>
      exact ih (u:=fun j => u (j+1)) (v:=fun j => v (j+1))
        (fun j hj => a _ (by omega)) (fun j hj => b _ (by omega)) (by cases s <;> simp only [radix,Bool.false_eq_true,↓reduceIte] at * <;> omega) i (by omega)


def pack (s : Bool) (m : Nat) (f : Nat → Nat) (x : Nat) := num (radix s) m (letter s f x)

theorem pack_same (h : w/2=m+1) (d : Label w f) (a : Match w f x) (b : Match w f y)
    (p : Close w s x) (q : Close w s y) (e : pack s m f x=pack s m f y) :
    x=y := by
  have t := recoverR (n:=m) (s:=s) (u:=letter s f x) (v:=letter s f y)
    (fun i hi => bound d a p (by omega : i+1<w/2))
    (fun i hi => bound d b q (by omega : i+1<w/2)) e
  have step (i : Nat) (hi : i<w/2) : H x i=H y i ∧ L x i=L y i := by
    induction i with
    | zero =>
      have u : L x 0+H x 0=10 := a.2.1
      have v : L y 0+H y 0=10 := b.2.1
      have := p.1
      have := q.1
      omega
    | succ i ih =>
      have r := (ih (by omega)).2
      have u := p.2 _ (by omega) hi
      have v := q.2 _ (by omega) hi
      have z := t i (by omega)
      have A := local_ok d a (by omega : i+1<w)
      have B := local_ok d b (by omega : i+1<w)
      cases s <;> simp only [letter,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel] at u v z
      · exact flat_unique A B u v z
      · rw [r] at u z
        exact rise_unique A B (digits y i).1 u v z
  have g : 0<w := by omega
  have fx : Family w (T (T x)) x := ⟨a.1,rise g a,rfl⟩
  have fy : Family w (T (T x)) y := ⟨b.1,rise g b,double d b a g⟩
  apply determined fx fy
  intro i hi
  obtain ⟨u,v⟩ := step i hi
  have r := (alternatives fx fy (by omega : i<w)).2
  change L x i+H x i+9*U y i=L y i+H y i+9*U x i at r
  unfold key
  omega

theorem few (h : w/2=m+1) (d : Label w f) {xs : List Nat} (nd : xs.Nodup)
    (a : ∀ x ∈ xs, Match w f x) (b : ∀ x ∈ xs, Close w s x) :
    xs.length≤(radix s)^m := by
  have uniq : (xs.map (pack s m f)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j r t ne eq
    exact ne (pack_same h d (a i r) (a j t) (b i r) (b j t) eq)
  have sub : xs.map (pack s m f) ⊆ List.range ((radix s)^m) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (boundedR (s:=s) (u:=letter s f x) (n:=m)
      (fun i hi => bound d (a x hx) (b x hx) (by omega : i+1<w/2)))
  simpa using uniq.length_le_of_subset sub

#print axioms few

end DecimalKeys

import MaximumTime

/-! The central split at width 2D-1 is exact in every base. -/
namespace Maximum
open Coded
open Middle (width low Flat Split)
open Ordinary (orbit)

variable {b : Nat} (hb : 1 < b)

theorem interior {u D j : Nat} (hd : 0 < D) (lo : width hb u ≤ j) (hi : j < D) :
    low hb (multiple b D u) j = b-1 := by
  have m : width hb u ≤ D := by omega
  rw [low,canonical hb hd m,pack,List.reverse_append,List.reverse_append]
  rw [List.append_assoc]
  have k : ((prefixWord hb u).map flip).reverse.length = width hb u := by
    simp [prefixWord,width]
  unfold Middle.atPos
  rw [List.getElem?_append_right (by omega),k]
  simp only [fill,List.reverse_replicate]
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_replicate,ite_eq_left (by omega)]
  rfl

theorem boundary {u D : Nat} (hd : 0 < D) (fit : width hb u ≤ D) (p : 0 < width hb u) :
    low hb (multiple b D u) (width hb u-1) < b-1 := by
  have h : 0 < lead (prefixWord hb u) :=
    (EndpointGrowth.standard_form hb u).2 (Middle.positive hb p)
  have len : (prefixWord hb u).length = width hb u := List.length_reverse
  rw [low,canonical hb hd fit,pack,List.reverse_append,List.reverse_append,List.append_assoc]
  unfold Middle.atPos
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_reverse (by simp;omega),
      List.length_map,len,show width hb u-1-(width hb u-1) = 0 by omega]
  cases eq : prefixWord hb u with
  | nil => rw [eq] at h; simp [lead] at h
  | cons x xs =>
    rw [eq] at h
    simp [lead] at h
    simp [flip]
    omega

theorem before {D t : Nat} (hd : 0 < D) (small : width hb (term b D t) < 2*D) :
    term b D t = multiple b D (coefficient hb t) ∧
    width hb (term b D t) = D+width hb (coefficient hb t) := by
  have bound : term b D t < seed b (2*D) := by
    apply Classical.byContradiction
    intro h
    have len := (seed_length hb (D:=2*D) (by omega)).1
    have ht := Middle.within hb (term b D t)
    have u := Middle.length_limit hb (n:=seed b (2*D)) (k:=width hb (term b D t)) (by omega)
    omega
  obtain ⟨e,f⟩ := below hb hd bound
  exact ⟨e,by rw [e,size hb hd f]⟩

theorem flat {D t : Nat} (hd : 2 ≤ D) (early : width hb (term b D t)+2 ≤ 2*D) :
    Flat hb (term b D t) ∧ Middle.digit hb (term b D t) = b-1 := by
  obtain ⟨e,f⟩ := before hb (D:=D) (t:=t) (by omega) (by omega)
  have get (j : Nat) (lo : 2*j ≤ width hb (term b D t)+1)
      (hi : width hb (term b D t) ≤ 2*j+3) : low hb (term b D t) j = b-1 := by
    rw [e]
    exact interior hb (by omega) (by omega) (by omega)
  have mid : Middle.digit hb (term b D t) = b-1 :=
    get (width hb (term b D t)/2) (by omega) (by omega)
  exact ⟨⟨by omega,fun j x y => (get j x y).trans mid.symm⟩,mid⟩

theorem broken {D t : Nat} (hd : 2 ≤ D) (atTime : width hb (term b D t)+1 = 2*D) :
    Split hb (term b D t) := by
  obtain ⟨e,f⟩ := before hb (D:=D) (t:=t) (by omega) (by omega)
  refine ⟨by omega,width hb (coefficient hb t)-1,by omega,by omega,?_⟩
  unfold Middle.digit
  rw [show width hb (term b D t) / 2 = D-1 by omega,e,interior hb (j:=D-1) (by omega) (by omega) (by omega)]
  exact Nat.ne_of_lt (boundary hb (by omega) (by omega) (by omega))

theorem first_split {D : Nat} (hd : 2 ≤ D) :
    ∃ t, width hb (term b D t)+1 = 2*D ∧ Split hb (term b D t) ∧
      ∀ u, u < t → Flat hb (term b D u) ∧ Middle.digit hb (term b D u) = b-1 := by
  have pos := positive hb (D:=D) (by omega)
  have start := (seed_length hb (D:=D) (by omega)).1
  have seek (N : Nat) (h : 2*D ≤ width hb (term b D N)+1) :
      ∃ t, t ≤ N ∧ width hb (term b D t)+1 = 2*D ∧
        ∀ u, u < t → width hb (term b D u)+2 ≤ 2*D := by
    induction N with
    | zero =>
      have : width hb (term b D 0) = D := start
      omega
    | succ N ih =>
      by_cases a : 2*D ≤ width hb (term b D N)+1
      · obtain ⟨t,s,e,v⟩ := ih a
        exact ⟨t,by omega,e,v⟩
      have h1 : width hb (term b D (N+1)) ≤ width hb (term b D N)+1 :=
        (Middle.length_step hb (term b D N)).2
      refine ⟨N+1,by omega,by omega,?_⟩
      intro u hu
      have long : width hb (term b D u) ≤ width hb (term b D N) := by
        have g := (Middle.growth hb (Ordinary.increasing hb pos u).1
          (k:=b.log2+1) (by have := Nat.lt_log2_self (n:=b); omega) (N-u)).1
        rw [←Middle.shift,Nat.add_sub_of_le (show u ≤ N by omega)] at g
        exact g
      omega
  have beyond : ∃ N, 2*D ≤ width hb (term b D N)+1 := by
    let N := (b.log2+1+2)*(2*D)
    have len := Middle.wait_bound hb pos (k:=b.log2+1)
      (by have := Nat.lt_log2_self (n:=b); omega) N
    refine ⟨N,?_⟩
    apply Classical.byContradiction
    intro short
    have s := Nat.mul_le_mul_left (b.log2+1+2)
      (show width hb (term b D N)+1 ≤ 2*D by omega)
    change _ ≤ N at s
    unfold term at s
    omega
  obtain ⟨n,h⟩ := beyond
  obtain ⟨t,_,e,a⟩ := seek n h
  exact ⟨t,e,broken hb hd e,fun u hu => flat hb hd (a u hu)⟩

#print axioms Maximum.first_split
end Maximum

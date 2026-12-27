import ScalePlan

/-! Position zero in the list is the first addition. Position L is the
first increase. Position 2L−1 is the only designated palindrome test. -/
namespace ScaleDigits

variable {L n i : Nat} {e : Beat} {es fs : List Beat}

def gains (es : List Beat) (t : Nat) := ((es.take t).map Beat.up).sum

theorem gains_step (es : List Beat) (i : Nat) :
    gains es (i+1) = gains es i + if es[i]? = some .gain then 1 else 0 := by
  unfold gains
  rw [List.take_add_one,List.map_append,List.sum_append]
  cases es[i]? with
  | none => simp
  | some q => cases q <;> simp [Beat.up]

theorem at_append (es fs : List Beat) (i : Nat) (e : Beat) :
    (es ++ fs)[i]? = some e ↔ es[i]? = some e ∨
      es.length ≤ i ∧ fs[i-es.length]? = some e := by
  rw [List.getElem?_append]
  split
  · rename_i h
    simp [Nat.not_le.mpr h]
  · rename_i h
    have q := Nat.le_of_not_gt h
    simp [q]

theorem gap_len (h : 2≤L) (k : Nat) (hk : k≤1) : (gap L k).length = L := by
  simp [gap]
  omega

theorem reg (h : 2≤L) (i : Nat) :
    ((gap L 0)[i]? = some .gain ↔ i=L-1) ∧ (gap L 0)[i]? ≠ some .land := by
  simp only [ne_eq,gap,at_append,List.getElem?_replicate,List.getElem?_singleton,
    List.length_append,List.length_replicate]
  grind

theorem second (h : 2≤L) (i : Nat) :
    ((gap L 1)[i]? = some .gain ↔ i=L-1) ∧
    ((gap L 1)[i]? = some .land ↔ i=L-2) := by
  simp only [gap,at_append,List.getElem?_replicate,List.getElem?_singleton,
    List.length_append,List.length_replicate]
  grind

theorem rounds_len (h : 2≤L) (n : Nat) : (rounds L n).length = n*L := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => rw [rounds,List.length_append,gap_len h 0 (by decide),ih,Nat.succ_mul,Nat.add_comm]

theorem rounds_land (h : 2≤L) (n i : Nat) : (rounds L n)[i]? ≠ some .land := by
  induction n generalizing i with
  | zero => simp [rounds]
  | succ n ih => simp [rounds,at_append,(reg h _).2,ih]

theorem rounds_gain (h : 2≤L) (n i : Nat) :
    (rounds L n)[i]? = some .gain ↔ ∃ k, k<n ∧ i+1=(k+1)*L := by
  induction n generalizing i with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,at_append,gap_len h 0 (by decide),(reg h _).1,ih]
    constructor
    · rintro (q|⟨a,k,hk,hq⟩)
      · exact ⟨0,by omega,by simp;omega⟩
      · refine ⟨k+1,by omega,?_⟩
        rw [Nat.succ_mul]
        omega
    · rintro ⟨k,hk,q⟩
      cases k with
      | zero => simp at q;exact .inl (by omega)
      | succ k =>
        rw [Nat.succ_mul] at q
        have lo : L ≤ (k+1)*L := Nat.le_mul_of_pos_left _ (by omega)
        exact .inr ⟨by omega,k,by omega,by omega⟩

theorem plan_len (h : 5≤L) : (plan L).length = 8*L+1 := by
  rw [plan,List.length_append,List.length_append,gap_len (L:=L+1) (by omega) _ (by omega),
    gap_len (by omega) _ (by omega),rounds_len (by omega)]
  omega

theorem plan_land (h : 5≤L) (i : Nat) : (plan L)[i]? = some .land ↔ i+1=2*L := by
  have q : 2≤L := by omega
  rw [plan,at_append,at_append,gap_len (L:=L+1) (by omega) 0 (by decide),
    (second q _).2]
  simp only [(reg (L:=L+1) (by omega) i).2,rounds_land q,false_or,and_false,or_false]
  omega

theorem plan_gain (h : 5≤L) (i : Nat) :
    (plan L)[i]? = some .gain ↔ ∃ k, 1≤k ∧ k≤8 ∧ i=k*L := by
  have q : 2≤L := by omega
  rw [plan,at_append,at_append,List.length_append,gap_len (L:=L+1) (by omega) _ (by decide),
    gap_len q 1 (by decide),(reg (L:=L+1) (by omega) _).1,(second q _).1,rounds_gain q]
  constructor
  · rintro ((u|⟨v,w⟩)|⟨lo,k,hk,r⟩)
    · exact ⟨1,by decide,by decide,by rw [Nat.one_mul];omega⟩
    · exact ⟨2,by decide,by decide,by omega⟩
    · refine ⟨k+1+2,by omega,by omega,?_⟩
      rw [Nat.add_mul]
      omega
  · rintro ⟨k,lo,hi,r⟩
    rcases k with _|_|_|k
    · omega
    · exact .inl (.inl (by omega))
    · exact .inl (.inr ⟨by omega,by omega⟩)
    · rw [show k+1+1+1=k+1+2 by omega,Nat.add_mul] at r
      have : L ≤ (k+1)*L := Nat.le_mul_of_pos_left _ (by omega)
      exact .inr ⟨by omega,k,by omega,by omega⟩

end ScaleDigits

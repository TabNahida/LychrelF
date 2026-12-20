import StripBridge

/-! The complete binary covers describe what every valid path must do
at a block boundary, with one symbol of lookahead. -/
namespace FourPhase.Strip
open Middle Prefix Early

def Reads (u f : Seq) :=
  ∀ j, u (j+1) ∈ Middle.advance plan (u j) (2*f j)

def Matches (f : Seq) (i : Nat) (xs : List Nat) :=
  seg f i xs.length = xs

def Jump (f u : Seq) (i m : Nat) :=
  ∃ d, allowed m d ∧ Matches f i (run m d) ∧
      u (i+(run m d).length) = mode d ∧ f (i+(run m d).length) = letter d

variable {f u : Seq} {i j k m d : Nat}

theorem piece (a : Reads u f) (i k : Nat) :
    Chain plan (u i) (sums (seg f i k)) (u (i+k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [seg,sums,List.map_cons,Chain]
    exact ⟨_,a i,by rw [show i+k.succ=i+1+k by omega]; exact ih _⟩

theorem short (a : Bits f) (i k : Nat) : Small (sums (seg f i k)) := by
  induction k generalizing i with
  | zero => exact fun _ h => by contradiction
  | succ k ih =>
    intro x h
    rw [seg,sums,List.map_cons,List.mem_cons] at h
    rcases h with rfl|h
    · have := a i; omega
    · exact ih (i+1) _ h

theorem take_part (f : Seq) (i : Nat) {k r : Nat} (h : k ≤ r) :
    (seg f i r).take k = seg f i k := by
  induction k generalizing i r with
  | zero => rfl
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r => rw [seg,List.take_succ_cons,seg,ih _ (by omega)]

theorem drop_part (f : Seq) (i : Nat) {k r : Nat} (h : k ≤ r) :
    (seg f i r).drop k = seg f (i+k) (r-k) := by
  induction k generalizing i r with
  | zero => simp
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [seg,List.drop_succ_cons,ih _ (by omega),show i+1+k=i+k.succ by omega]
      rw [show r+1-(k+1) = r-k by omega]

theorem extend_match {p : List Nat} (h : Matches f i p) :
    Matches f i (p++[f (i+p.length)]) := by
  unfold Matches at *
  rw [List.length_append,List.length_singleton,Prefix.extend,h]

theorem at_first {p : List Nat} {b : Nat} (h : seg f i (p.length+1) = p++[b]) :
    Matches f i p ∧ f (i+p.length) = b := by
  rw [Prefix.extend] at h
  have e := congrArg (List.take p.length) h
  have l : (seg f i p.length).length = p.length := len ..
  rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (Nat.le_refl _),
      List.take_of_length_le (by omega),List.take_of_length_le (Nat.le_refl _)] at e
  rw [e] at h
  exact ⟨e,by simpa using h⟩

theorem starting (e : m<3) : Ready plan (mode m) := by
  rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with rfl|rfl|rfl
  · exact basic.2.2.2.1
  · exact basic.2.2.2.2.1
  · exact basic.2.2.2.2.2

theorem tested (h : Reads u f) (b : Bits f) (s : u i = mode m) (v : m < 3)
    (n : 0 < k) (e : test m d (seg f i k) = true) : Jump f u i m := by
  rw [test] at e
  split at e
  · have z := piece h i k
    rw [s] at z
    have p : sums (seg f i k) ≠ [] := by
      intro c; have r := congrArg List.length c
      rw [sums,List.length_map,len,List.length_nil] at r; omega
    have a := sound (starting v) z (show Chain plan (u (i+k)) [] (u (i+k)) from rfl)
      p (short b i k) (by intro x a; contradiction) (precise _) (precise []) e
    exact False.elim (Bool.false_ne_true a.1)
  · dsimp only at e
    obtain ⟨y,z⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨good,left⟩ := of_decide_eq_true y
    have l : (run m d).length+1 ≤ k := by
      have w := congrArg List.length left
      rw [List.length_take,len,List.length_append,List.length_singleton] at w
      omega
    rw [take_part f _ l] at left
    obtain ⟨a,r⟩ := at_first left
    have p : 0 < (run m d).length := by unfold run; split <;> simp
    have z1 := piece h i (run m d).length
    rw [s] at z1
    have z2 := piece h (i+(run m d).length) (k-(run m d).length)
    rw [take_part f i (by omega : (run m d).length ≤ k),drop_part f i (by omega : (run m d).length ≤ k)] at z
    have pos : sums (seg f i (run m d).length) ≠ [] := by
      intro c; have u := congrArg List.length c
      rw [sums,List.length_map,len,List.length_nil] at u; omega
    exact ⟨d,good,a,(sound (starting v) z1 z2 pos (short b _ _) (short b _ _)
      (precise _) (precise _) z).2,r⟩

theorem covered {p : List Nat} {c : Cover} (h : Reads u f) (b : Bits f)
    (s : u i = mode m) (v : m < 3) (x : Matches f i p) (n : 0 < p.length)
    (a : check m p c = true) : Jump f u i m := by
  induction c generalizing p with
  | leaf d =>
    exact tested (d:=d) h b s v n (by rw [show seg f i p.length = p from x]; exact a)
  | branch l r ih il =>
    rw [check,Bool.and_eq_true] at a
    have e := extend_match x
    rcases (show f (i+p.length)=0 ∨ f (i+p.length)=1 by have := b (i+p.length); omega) with z|z
    · rw [z] at e; exact ih e (by simp) a.1
    · rw [z] at e; exact il e (by simp) a.2

#print axioms FourPhase.Strip.piece
#print axioms FourPhase.Strip.tested
#print axioms FourPhase.Strip.covered
end FourPhase.Strip

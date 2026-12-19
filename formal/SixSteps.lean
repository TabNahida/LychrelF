import SixDigits
import PositiveSteps

/-!
Separate the first palindrome on an incoming path from the unknown
fate of the seven-digit target. The six-digit test needs only an
initial comparison of the reflected sums, in every base.
-/
namespace SixSteps
open Ordinary PowerBases PowerAncestors EvenEntrance Mersenne SixDigits VanLandingham
variable {b d x y z X Y Z t n i u v w p q r : Nat}

/-- No palindrome in the first t additions. The input is unrestricted. -/
def clearPath (b n t : Nat) :=
  ∀ i, 0 < i → i ≤ t → orbit b n i ≠ rev b (orbit b n i)

theorem continue_iff (hb : 1 < b) (hn : 0 < n)
    (hit : orbit b n t = read b (start b)) :
    VanLandingham.Lychrel b n ↔ clearPath b n t ∧ Coded.Lychrel hb (read b (start b)) := by
  constructor
  · intro h
    have hn' : 0 < read b (start b) := hit ▸ (increasing hb hn t).1
    refine ⟨fun i hi _ => h.2 i hi,(strict_iff hb).mpr ⟨⟨hn',?_⟩,target_diff hb⟩⟩
    intro i hi
    rw [← append_at hb hit]
    exact h.2 _ (by omega)
  · rintro ⟨path,good⟩
    refine ⟨hn,?_⟩
    intro i hi
    by_cases early : i ≤ t
    · exact path i hi early
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ i)
    rw [append_at hb hit]
    exact ((equivalence hb _).mp good).2 u

theorem prepend {s : Nat} (eq : n + rev b n = s)
    (diff : s ≠ rev b s) (path : clearPath b s t) : clearPath b n (t+1) := by
  rintro (_|i) hi le
  · omega
  rw [shift,eq]
  cases i with
  | zero => exact diff
  | succ i => exact path _ (by omega) (by omega)

theorem prefix_clear (h : clearPath b n t) (f : First b n i) (lt : i ≤ t) : False :=
  h _ f.1 lt f.2.1

theorem flip {xs : List Nat} (hb : 1 < b) (ok : canonical b xs)
    (pal : read b xs = rev b (read b xs)) : xs = xs.reverse := by
  have e := (palindrome hb _).mp pal
  have val := encoded hb ok
  rw [val] at e
  rw [e] at val
  have bad := congrArg (List.map Fin.val) val
  rw [List.map_reverse,decode_word hb ok.1] at bad
  exact bad.symm

/-- Among the admitted rows these are R, A, B and the first E. -/
def passes (b x y z : Nat) :=
  y+1 = b ∨ y = 3*(b/2)+1 ∨ (2*x = b/2 ∧ y = 3*x ∧ z = 5*x)

/-- Every pair sums to a base digit. -/
def quiet (b x y z : Nat) := x < b ∧ y < b ∧ z < b

theorem first_of_quiet (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r])
    (small : quiet b (u+r) (v+q) (w+p)) :
    First b (read b [u,v,w,p,q,r]) 1 := by
  let next := [u+r,v+q,w+p,w+p,v+q,u+r]
  have valid : canonical b next := by
    simp [canonical,allowed,next]
    have h : 0 < u := ok.2
    unfold quiet at small
    omega
  have eq : orbit b (read b [u,v,w,p,q,r]) 1 = read b next := by
    rw [orbit,orbit,reverse hb ok]
    simp [PowerBases.read,next]
    grind
  exact ⟨by decide,by rw [eq,reverse hb valid]; rfl,by omega⟩

/-- If a six-digit addition has a six-digit palindromic result,
the reflected sums were already below the radix. -/
theorem quiet_of_first {a c e f g h : Nat} (hb : 1 < b)
    (step : sameSix b x y z (a+h) (c+g) (e+f))
    (ok : canonical b [a,c,e,f,g,h]) (pal : read b [a,c,e,f,g,h] = rev b (read b [a,c,e,f,g,h])) :
    quiet b x y z := by
  have eq := flip hb ok pal
  simp at eq
  simp [canonical,allowed] at ok
  unfold sameSix at step
  unfold quiet
  omega

set_option maxHeartbeats 800000

theorem stable (base : b = 2*d+1) (hx : 0 < x)
    (row : Row d (t+2) x y z) (pass : passes b x y z)
    (bound : Y ≤ 4*d ∧ Z ≤ 4*d) (step : sameSix b x y z X Y Z) :
    ¬quiet b x y z ∧ passes b X Y Z := by
  have lim := row_limit row
  simp only [quiet,passes,sameSix] at *
  cases row with
  | ab size shape => omega
  | c size shape => have := SixDigits.half size; omega
  | de size shape => have := SixDigits.half size; omega
  | f size shape => have := SixDigits.half size; omega

theorem fails (base : b = 2*d+1) (hx : 0 < x)
    (row : Row d (t+2) x y z) (fail : ¬passes b x y z) (big : ¬quiet b x y z)
    (bound : Y ≤ 4*d ∧ Z ≤ 4*d) (step : sameSix b x y z X Y Z) :
    quiet b X Y Z := by
  have lim := row_limit row
  simp only [quiet,passes,sameSix] at *
  cases row with
  | ab size shape => omega
  | c size shape => have := SixDigits.half size; omega
  | @de k _ _ _ size shape =>
    cases k with
    | zero => simp at size; omega
    | succ k =>
      have := SixDigits.half (show d = (x*2)*2^(k+1) by rw [size,Nat.pow_succ]; ac_rfl)
      omega
  | f size shape => have := SixDigits.half size; omega

def outcome (b n t x y z : Nat) :=
  (passes b x y z ∧ clearPath b n t) ∨
  (¬passes b x y z ∧
    ((quiet b x y z ∧ 1 ≤ t ∧ First b n 1) ∨
     (¬quiet b x y z ∧ 2 ≤ t ∧ First b n 2)))

theorem decision (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r])
    (hit : orbit b (read b [u,v,w,p,q,r]) t = read b (start b)) :
    outcome b (read b [u,v,w,p,q,r]) t (u+r) (v+q) (w+p) := by
  induction t generalizing u v w p q r with
  | zero =>
    have valid : canonical b (start b) := by simp [canonical,allowed,start]; omega
    have bad := same_word hb ok valid hit
    simp [start] at bad
  | succ t ih =>
    cases t with
    | zero =>
      have shape := (SixDigits.direct hb ok).mp hit
      refine Or.inl ⟨Or.inl shape.2.1,?_⟩
      intro i hi le
      rw [show i=1 by omega,hit]
      exact target_diff hb
    | succ t =>
      have base : b = 2*(b/2)+1 := by
        by_cases even : b%2 = 0
        · have bad := ((even_rows hb even ok (t+2)).mp hit).1
          omega
        omega
      have row := (odd_rows hb base ok (t+2)).mp hit
      have pos : 0 < u+r := by have : 0 < u := ok.2; omega
      have lim := row_limit row
      obtain ⟨a,c,e,f,g,h,valid,eq,step⟩ :=
        transition hb ok (no_growth hb ok (by omega))
      have bound : c+g ≤ 4*(b/2) ∧ e+f ≤ 4*(b/2) := by
        simp [canonical,allowed] at valid
        omega
      have tail : orbit b (read b [a,c,e,f,g,h]) (t+1) = read b (start b) := by
        rw [shift,eq] at hit
        exact hit
      by_cases pass : passes b (u+r) (v+q) (w+p)
      · obtain ⟨big,next⟩ := stable base pos row pass bound step
        have diff := fun pal => big (quiet_of_first hb step valid pal)
        obtain good|bad := ih valid tail
        · exact Or.inl ⟨pass,prepend eq diff good.2⟩
        exact False.elim (bad.1 next)
      right
      refine ⟨pass,?_⟩
      by_cases small : quiet b (u+r) (v+q) (w+p)
      · exact Or.inl ⟨small,by omega,first_of_quiet hb ok small⟩
      have next := fails base pos row pass small bound step
      have pal := (first_of_quiet hb valid next).2.1
      refine Or.inr ⟨small,by omega,by decide,?_,?_⟩
      · rw [shift,eq]
        exact pal
      · intro i hi le
        rw [show i=1 by omega,shift,eq]
        exact fun pal => small (quiet_of_first hb step valid pal)

theorem clear_iff (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r])
    (hit : orbit b (read b [u,v,w,p,q,r]) t = read b (start b)) :
    clearPath b (read b [u,v,w,p,q,r]) t ↔ passes b (u+r) (v+q) (w+p) := by
  rcases decision hb ok hit with ⟨pass,h⟩|⟨fail,h⟩
  · exact iff_of_true h pass
  apply iff_of_false _ fail
  intro clear
  rcases h with ⟨_,le,pal⟩|⟨_,le,pal⟩ <;> exact prefix_clear clear pal le

theorem survival (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r])
    (meet : visitsA b (read b [u,v,w,p,q,r])) :
    VanLandingham.Lychrel b (read b [u,v,w,p,q,r]) ↔
    passes b (u+r) (v+q) (w+p) ∧ Coded.Lychrel hb (read b (start b)) := by
  obtain ⟨pos,t,hit⟩ := meet
  rw [continue_iff hb pos hit,clear_iff hb ok hit]

/-- The first two steps, capped at the arrival time, suffice. -/
theorem two_steps (hb : 1 < b) (ok : canonical b [u,v,w,p,q,r])
    (hit : orbit b (read b [u,v,w,p,q,r]) t = read b (start b)) :
    clearPath b (read b [u,v,w,p,q,r]) t ↔
    clearPath b (read b [u,v,w,p,q,r]) (min t 2) := by
  refine ⟨fun path i hi le => path i hi (by omega),?_⟩
  intro short
  rcases decision hb ok hit with ⟨_,good⟩|⟨_,h⟩
  · exact good
  rcases h with ⟨_,le,pal⟩|⟨_,le,pal⟩ <;>
    exact False.elim (prefix_clear short pal (by omega))

#print axioms SixSteps.continue_iff
#print axioms SixSteps.quiet_of_first
#print axioms SixSteps.decision
#print axioms SixSteps.clear_iff
#print axioms SixSteps.survival
#print axioms SixSteps.two_steps

end SixSteps

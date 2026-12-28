import DecimalLifetime

/-! Two ends agree at each twelfth addition. They can include more digits
at a later comparison. A central word may be replaced by any other word
of the same length and the same sum with its fixed-width reversal. -/
namespace DecimalTracking
open Coded EndPattern EndAgreement DecimalLifetime

def Tracks (M : Nat) : Nat → Nat → Prop
  | 0,_ => True
  | r+1,n =>
    0 < n ∧ (∃ d m : Nat, 71 ≤ d ∧ m ≤ M ∧ Ordinary.width 10 n = 2*d + m ∧
      Agree ten d n (Ordinary.orbit 10 n 12)) ∧
    (∀ t, t ≤ 12 → Ordinary.orbit 10 n t ≠ Ordinary.rev 10 (Ordinary.orbit 10 n t)) ∧
    Tracks M r (Ordinary.orbit 10 n 12)

-- The list stores only the intermediate central values. The final word
-- is given separately so the agreements can be checked by concatenation.
def ends (target : Word 10) : List (Action 10) → List Nat → Nat → Nat → Bool
  | [],_,_,_ => false
  | e::es,[],w,s =>
      decide (es.length = 0 ∧ target.length = w+e.g ∧
        s + e.r*10^w + e.d = value target+10^w)
  | e::es,y::ys,w,s =>
      let u := w+e.g
      decide (u ≤ 64 ∧ y < 10^u ∧ s + e.r*10^w + e.d = y+10^w) &&
        ends target es ys u (y + RunCertificate.fixedReverse 10 6 u y)

theorem follow {first p : Row 10} {t : Nat} {es : List (Action 10)}
    {ys : List Nat} {x target : Word 10}
    (edge : exterior first 12 p t es = true)
    (steps : ends target es ys x.length (total x) = true)
    (stop : t + es.length = 12) (k : Nat) :
    iterate ten (num p k x) es.length = num first k target ∧
    ∀ j, j ≤ es.length →
      let v := iterate ten (num p k x) j
      v ≠ Ordinary.rev 10 v := by
  induction es generalizing p x t ys with
  | nil => simp [ends] at steps
  | cons e es ih =>
    simp only [exterior,Bool.and_eq_true,decide_eq_true_eq] at edge
    have start := distinct ten edge.1.1.1 edge.1.1.2.1 k x
    rw [List.length_cons] at stop ⊢
    cases ys with
    | nil =>
      simp only [ends,decide_eq_true_eq] at steps
      have emp := List.length_eq_zero_iff.mp steps.1
      have md : middle x target e.g e.r e.d := steps.2
      subst es
      simp only [exterior,decide_eq_true_eq] at edge
      have last := edge.2.2.2 (by simp at stop; omega)
      have move := transition ten edge.1.2 md k
      refine ⟨by rw [iterate, move, last]; rfl, ?_⟩
      intro j hj
      have : j=0 ∨ j=1 := by simp at hj; omega
      rcases this with rfl | rfl
      · exact start
      · rw [iterate,move]
        exact distinct ten edge.2.1 edge.2.2.1 k target
    | cons y ys =>
      simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at steps
      obtain ⟨z,len,val⟩ := EndpointGrowth.fixed_width ten _ y steps.1.2.1
      have md : middle x z e.g e.r e.d :=
        ⟨len, by rw [val]; exact steps.1.2.2⟩
      have cert : ends target es ys z.length (total z) = true := by
        have back := RunCertificate.fixed_correct ten (d:=6) steps.1.1 z len
        rw [val] at back
        rw [len,total,val,←back]
        exact steps.2
      obtain ⟨eq,avoid⟩ := ih edge.2 cert (by omega)
      refine ⟨by rw [iterate,transition ten edge.1.2 md]; exact eq, ?_⟩
      intro j hj
      cases j with
      | zero => exact start
      | succ j =>
        rw [iterate,transition ten edge.1.2 md]
        exact avoid j (by omega)

def combined (a b : Word 10) (w s : Nat) : Nat :=
  (value a + value b.reverse)*10^w*10^b.length + s*10^b.length +
    (value b + value a.reverse)

theorem combine (a b x : Word 10) (h : a.length = b.length) :
    total (a ++ x ++ b) = combined a b x.length (total x) := by
  simp only [total,combined,value_append,List.reverse_append,List.length_append,
    List.length_reverse,h,Nat.pow_add]
  grind

theorem step {p : Row 10} {k M r u s : Nat} {es : List (Action 10)}
    {a b x : Word 10} (z : Word 10) (ys : List Nat)
    (edge : exterior p 12 p 0 es = true)
    (shape : p.good ∧ es.length = 12 ∧ a.length = b.length ∧ u ≤ M)
    (depth : 71 ≤ p.h.length+p.u.length*k+a.length)
    (width : x.length = u) (sum : total x = s)
    (eq : ends (a ++ z ++ b) es ys (a.length+u+b.length) (combined a b u s) = true)
    (next : Tracks M r (num p k (a ++ z ++ b))) :
    Tracks M (r+1) (num p k (a ++ x ++ b)) := by
  obtain ⟨leg,sz,same,small⟩ := shape
  have steps : ends (a ++ z ++ b) es ys (a ++ x ++ b).length (total (a ++ x ++ b)) = true := by
    rw [combine _ _ _ same, List.length_append,List.length_append,width,sum]
    exact eq
  obtain ⟨eq,avoid⟩ := follow edge steps (by omega) k
  rw [sz] at eq avoid
  rw [Tracks, Ordinary.orbit_eq ten,eq]
  obtain ⟨positive,spec⟩ := actual ten leg k (a ++ x ++ b)
  obtain ⟨highLen,lowLen,_⟩ := lengths leg k
  refine ⟨positive,⟨_,u,depth,small,?_,?_⟩,?_,next⟩
  · rw [Ordinary.width_eq ten,← List.length_reverse,spec]
    simp only [word,List.length_append]
    omega
  · refine ⟨high p k ++ a,b ++ low p k,x,z,?_,?_,?_,?_⟩
    · rw [List.length_append,highLen]
      omega
    · rw [List.length_append,List.length_append,highLen,lowLen,same]
      omega
    · rw [spec]; simp only [word,List.append_assoc]
    · rw [(actual ten leg k _).2]; simp only [word,List.append_assoc]
  · intro t ht
    rw [Ordinary.orbit_eq ten]
    exact avoid t ht

theorem enough {a b c : Nat} (h : 71 ≤ a + b * 3 + c) (k : Nat) :
    71 ≤ a + b * (3+k) + c := by
  rw [Nat.mul_add]
  omega

#print axioms follow
#print axioms step
end DecimalTracking

import ShareVisits

/-! A simultaneous bound for one node and for two linked nodes.
A two-way split turns the two bounds into consecutive Fibonacci numbers. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def Limits (f : Node → Nat) (a b : Nat) :=
  (∀ i, f i≤a) ∧ (∀ i j, link i j → f i+f j≤b)

def lift (q : Nat) (f : Node → Nat) (i : Node) :=
  ((choices i q).map f).sum

variable {f : Node → Nat} {x y : Nat}

theorem always (ok : Limits f x y) (h : x≤y) (q : Nat) (i : Node) :
    lift q f i≤y := by
  unfold lift
  rcases one_or_two i q with (e|⟨j,e⟩)|⟨j,p,e,g,_⟩
  · simp [e]
  · simpa [e] using (Nat.le_trans (ok.1 j) h)
  · simpa [e] using ok.2 j p g

theorem forced (ok : Limits f x y) (h : x≤y) (s : q=0 ∨ q=18) :
    Limits (lift q f) x y := by
  have single (i : Node) :
      (lift q f i=0) ∨ ∃ j, step q i j ∧ lift q f i=f j := by
    unfold lift
    rcases one_or_two i q with (e|⟨j,e⟩)|⟨_,_,_,_,d,_⟩
    · exact .inl (by simp [e])
    · exact .inr ⟨j,(possible i j q).mp (by simp [e]),by simp [e]⟩
    · omega
  constructor
  · intro i
    rcases single i with e|⟨j,_,e⟩
    · omega
    · rw [e];exact ok.1 j
  · intro i j g
    rcases single i with e|⟨a,u,e⟩
    · rw [e,Nat.zero_add];exact always ok h _ _
    rcases single j with d|⟨b,v,d⟩
    · rw [d,Nat.add_zero];exact always ok h _ _
    rw [e,d]
    exact ok.2 a b (preserve u v g s)

theorem branch (ok : Limits f x y) (h : x≤y) (s : q=1 ∨ q=17) :
    Limits (lift q f) y (x+y) := by
  have big (i : Node) (lt : x<lift q f i) : residue i=high i+(if q=1 then 0 else 8) := by
    unfold lift at lt
    rcases one_or_two i q with (e|⟨j,e⟩)|⟨_,_,_,_,_,d⟩
    · simp [e] at lt
    · simp [e] at lt; exact (Nat.not_le_of_lt lt (ok.1 j)).elim
    · exact d s
  refine ⟨always ok h q,?_⟩
  intro i j g
  have := always ok h q i
  have := always ok h q j
  by_cases a : x<lift q f i
  · by_cases b : x<lift q f j
    · have := big i a
      have := big j b
      unfold link at g
      omega
    omega
  omega

theorem multiple (ok : Limits f x y) (h : x≤y) (h' : y≤2*x) (q : Nat) :
    Limits (lift q f) (2*x) (2*y) := by
  constructor
  · exact fun i => Nat.le_trans (always ok h q i) h'
  · intro i j _
    have := always ok h q i
    have := always ok h q j
    omega

def options (q : Nat) := if q=0 ∨ q=18 then 1 else if q=1 ∨ q=17 then 2 else 3
def binary (qs : List Nat) := (qs.filter fun q => options q == 2).length
def large (qs : List Nat) := (qs.filter fun q => options q == 3).length
def cap (qs : List Nat) (d : Nat) := 2^large qs*fib (binary qs+d)

theorem advance (q : Nat) (qs : List Nat) (f : Node → Nat)
    (good : Limits f (cap qs 2) (cap qs 3)) :
    Limits (lift q f) (cap (q::qs) 2) (cap (q::qs) 3) := by
  have h : cap qs 2≤cap qs 3 := Nat.mul_le_mul_left _ (increasing _)
  have h' : cap qs 3≤2*cap qs 2 := by
    unfold cap
    rw [Nat.mul_left_comm 2]
    apply Nat.mul_le_mul_left
    rw [fibStep (binary qs+1)]
    have a : fib (binary qs+1)≤fib (binary qs+2) := increasing _
    change fib (binary qs+1)+fib (binary qs+2)≤_
    omega
  by_cases z : q=0 ∨ q=18
  · simpa [cap,binary,large,options,z] using forced good h z
  by_cases t : q=1 ∨ q=17
  · have e : cap (q::qs) 2=cap qs 3 := by simp [cap,binary,large,options,z,t]
    have u : cap (q::qs) 3=cap qs 2+cap qs 3 := by
      have j : binary (q::qs)=binary qs+1 := by simp [binary,options,z,t]
      have k : large (q::qs)=large qs := by simp [large,options,z,t]
      unfold cap
      rw [j,k,fibStep (binary qs+2),Nat.mul_add]
    rw [e,u]
    exact branch good h t
  have e (d : Nat) : cap (q::qs) d=2*cap qs d := by
    have j : binary (q::qs)=binary qs := by simp [binary,options,z,t]
    have k : large (q::qs)=large qs+1 := by simp [large,options,z,t]
    unfold cap
    rw [j,k,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  rw [e,e]
  exact multiple good h h' q

theorem bound (qs : List Nat) (v : W) :
    Limits (visits (flank qs [v])) (cap qs 2) (cap qs 3) := by
  induction qs with
  | nil =>
    have h (i : Node) : visits (flank [] [v]) i≤1 := by
      rw [flank,starts];unfold flag;split <;> decide
    exact ⟨h,fun i j _ => Nat.add_le_add (h i) (h j)⟩
  | cons q qs ih =>
    have e : visits (flank (q::qs) [v])=lift q (visits (flank qs [v])) :=
      funext (next_row q qs v)
    rw [e]
    exact advance q qs _ ih

#print axioms bound
end DecimalShare

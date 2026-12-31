import DeficitTwo

/-!
Repeatable parts of a deterministic sweep. The concrete carry tables and
boundary comparisons are checked outside Lean. A row may contain an
arbitrary amount of data, including a mask and a list of outgoing edges.
-/
namespace DecimalRead.Deficit.Sweep

variable {α β γ σ : Type}

def copies (b : List α) : Nat → List α
  | 0 => []
  | n+1 => b ++ copies b n

theorem tailCopies (b : List α) (n : Nat) :
    copies b (n+1) = copies b n ++ b := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change b ++ copies b (n+1) = (b ++ copies b n) ++ b
    rw [ih, List.append_assoc]

theorem backwards (b : List α) (n : Nat) :
    (copies b n).reverse=copies b.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tailCopies,List.reverse_append,ih,copies]

structure Strip (α : Type) where
  left : List α
  block : List α
  right : List α

def expand (a : Strip α) (n : Nat) :=
  a.left ++ copies a.block n ++ a.right

def flip (a : Strip α) : Strip α :=
  ⟨a.right.reverse,a.block.reverse,a.left.reverse⟩

theorem flipped (a : Strip α) (n : Nat) :
    (expand a n).reverse=expand (flip a) n := by
  simp [expand,flip,backwards]

def preserves (f : List α → List β) (a : Strip α) (b : Strip β) : Prop :=
  ∀ n, f (expand a n)=expand b n

theorem thenPass {f : List α → List β} {g : List β → List γ}
    {a : Strip α} {b : Strip β} {c : Strip γ}
    (h : preserves f a b) (k : preserves g b c) :
    preserves (fun l => g (f l)) a c := by
  intro n
  change g (f (expand a n)) = _
  rw [h n,k n]

theorem reversePass {f : List α → List β} {a : Strip α} {b : Strip β}
    (h : preserves f (flip a) (flip b)) :
    preserves (fun l => (f l.reverse).reverse) a b := by
  intro n
  change (f (expand a n).reverse).reverse = _
  rw [flipped,h n,← flipped,List.reverse_reverse]

def scan (step : σ → α → σ × β) : σ → List α → σ × List β
  | s,[] => (s,[])
  | s,x::xs =>
    let (t,b) := step s x
    let (z,tail) := scan step t xs
    (z,b::tail)

variable {f : σ → α → σ × β} {s t u : σ}

theorem joined {l r : List α} {a b : List β}
    (h : scan f s l = (t,a)) (k : scan f t r = (u,b)) :
    scan f s (l++r)=(u,a++b) := by
  induction l generalizing s a with
  | nil =>
    simp [scan] at h
    rw [h.1,h.2]
    exact k
  | cons x xs ih =>
    generalize eq : f s x = p
    obtain ⟨v,c⟩ := p
    generalize st : scan f v xs = pair
    obtain ⟨w,d⟩ := pair
    simp [scan,eq,st] at h
    rw [List.cons_append,scan,eq]
    rw [h.1] at st
    simp [ih st,← h.2]

theorem loop {b : List α} {v : List β}
    (h : scan f s b=(s,v)) (n : Nat) :
    scan f s (copies b n)=(s,copies v n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact joined h ih

/-- The accumulator entering and leaving the middle block agrees.
Every copy emits the same output rows, including on a nonfinal sweep. -/
theorem insertion {a : Strip α} {b : Strip β}
    (h : scan f s a.left=(t,b.left))
    (middle : scan f t a.block=(t,b.block))
    (k : scan f t a.right=(u,b.right)) :
    preserves (fun l => (scan f s l).2) a b ∧
      ∀ n, (scan f s (expand a n)).1=u := by
  have e (n : Nat) : scan f s (expand a n)=(u,expand b n) :=
    joined (joined h (loop middle n)) k
  exact ⟨fun n => congrArg Prod.snd (e n),fun n => congrArg Prod.fst (e n)⟩

theorem reject {f : List α → List β} {a : Strip α} {b : Strip β}
    (h : preserves f a b) (empty : β) (stop : empty ∈ f (expand a 1)) (n : Nat) :
    empty ∈ f (expand a (n+1)) := by
  rw [h 1] at stop
  rw [h (n+1)]
  simp [expand,copies] at stop ⊢
  grind

end DecimalRead.Deficit.Sweep

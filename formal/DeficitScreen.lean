import DeficitInsert

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

variable {l : Nat}

/-- d is the distance between payments, not the distance
between the two pairs of equal growth bits. -/
def admissible (d p : Nat) : Prop :=
  (d=5 ∧ p%8=0 ∧ (p=64 ∨ 88≤p)) ∨
  (d=19 ∧ p%8=0 ∧ 256≤p) ∨
  (d=21 ∧ p%8=2 ∧ 162≤p)

/-- Finite tables and the constant-boundary insertion check are external.
For d=5, the first 00 is two steps after the first payment. Put the
origin at p-4, six steps before the next copy of that double zero. -/
def observed (x p i : Nat) := Visit (O x (p-4+i))

def PairScreen : Prop := ∀ x d l, 0<x → 54≤d+l → d≤l → d≤131 →
  PaidTwice x d l → pairShape x d l →
    admissible d (d+l) ∧ (∀ i, 16000≤i → observed x (d+l) i →
      d=5 ∧ 96≤d+l ∧ (i%(d+l)=0 ∨ i%(d+l)=4 ∨ i%(d+l)=9))

/-- Three simultaneous-mark tests. They concern two positions in
the same cluster, not arbitrary occurrences of those two phases. -/
def Separate : Prop := ∀ x l, 0<x → 96≤5+l → PaidTwice x 5 l → pairShape x 5 l →
    ∀ i j, 16000≤i → observed x (5+l) i → observed x (5+l) (i+j) →
      ¬ ((i%(5+l)=0 ∧ (j=4 ∨ j=9)) ∨ (i%(5+l)=4 ∧ j=5))

theorem roomForTwo (hi : i%p=0 ∨ i%p=4 ∨ i%p=9)
    (hj : (i+j)%p=0 ∨ (i+j)%p=4 ∨ (i+j)%p=9) (pos : 0<j)
    (avoid : ¬ ((i%p=0 ∧ (j=4 ∨ j=9)) ∨ (i%p=4 ∧ j=5))) :
    p≤j+9 := by
  by_cases h : p≤j+9
  · exact h
  have e : (i+j)%p=i%p+j := by
    have a := Nat.add_mod i j p
    rw [Nat.mod_eq_of_lt (by omega : j<p),Nat.mod_eq_of_lt (by omega : i%p+j<p)] at a
    exact a
  omega

theorem fewHits (hx : 0<x) (hp : 54≤p) (r : Repeats G x 0 p)
    (e : 2*W (O x p)+2=2*W x+p) (u : NoBreak) (v : PairScreen) (w : Separate) :
    ∃ a, (∀ i, Visit (O x (a+i)) → p%8=0 ∧ 96≤p) ∧
      ∀ i j, 0<j → Visit (O x (a+i)) → Visit (O x (a+i+j)) → p≤j+9 := by
  obtain ⟨t,d,l,rfl,le,bound,s,h⟩ := pairBound hx (by omega) r e u
  obtain ⟨ad,m⟩ := v _ _ _ (at_pos hx t) hp le bound s h
  refine ⟨t+(d+l-4+16000),?_,?_⟩
  · intro i hit
    have a : observed (O x t) (d+l) (16000+i) := by
      unfold observed
      rw [shift]
      simpa only [Nat.add_assoc] using hit
    obtain ⟨f,g,_⟩ := m _ (by omega) a
    unfold admissible at ad
    omega
  intro i j pj first nextHit
  have a : observed (O x t) (d+l) (16000+i) := by
    unfold observed
    rw [shift]
    simpa only [Nat.add_assoc] using first
  have b : observed (O x t) (d+l) (16000+i+j) := by
    unfold observed
    rw [shift]
    simpa only [Nat.add_assoc] using nextHit
  obtain ⟨f,g,p1⟩ := m _ (by omega) a
  obtain ⟨_,_,p2⟩ := m _ (by omega) b
  subst d
  exact roomForTwo p1 p2 pj (w _ _ (at_pos hx t) g s h _ _ (by omega) a b)

theorem coldTail (hx : 0<x) (hp : 54≤p) (r : Repeats G x 0 p)
    (e : 2*W (O x p)+2=2*W x+p) (u : NoBreak) (v : PairScreen) (w : Separate)
    (cold : p%8≠0 ∨ p<96) :
    ∃ a, VanLandingham.Lychrel 10 (O x a) ∧ Coded.Lychrel ten (O x (a+1)) := by
  obtain ⟨a,y,_⟩ := fewHits hx hp r e u v w
  refine ⟨a,clearTail (at_pos hx a) ?_⟩
  intro i b
  rw [shift] at b
  have := y i b
  omega

/-- If n+1 late marks occur, add the loss of nine only once, even
when their successive offsets vary. Work with their turn indices. -/
theorem clusters {b : Nat → Nat} (hp : 54≤p)
    (h : ∀ i, i≤n → b i%p≤9)
    (k : ∀ i, i<n → p+b i≤b (i+1)+9) :
    p*n+b 0≤b n+9 := by
  have v : p*n+p*(b 0/p)≤p*(b n/p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have l := ih (fun i hi => h i (by omega)) (fun i hi => k i (by omega))
      have a := k n (by omega)
      have c := h (n+1) (by omega)
      have e := Nat.div_add_mod (b n) p
      have f := Nat.div_add_mod (b (n+1)) p
      have g : b n/p+1≤b (n+1)/p := by
        by_cases z : b n/p+1≤b (n+1)/p
        · exact z
        have := Nat.mul_le_mul_left p (show b (n+1)/p≤b n/p by omega)
        omega
      have j := Nat.mul_le_mul_left p g
      rw [Nat.mul_succ] at j ⊢
      omega
  have a := Nat.div_add_mod (b 0) p
  have c := Nat.div_add_mod (b n) p
  have e := h 0 (by omega)
  omega

theorem spanHits (hx : 0<x) (hp : 54≤p) (r : Repeats G x 0 p)
    (e : 2*W (O x p)+2=2*W x+p) (u : NoBreak) (v : PairScreen) (w : Separate) :
    ∃ a, ∀ (b : Nat → Nat) n, (∀ j, j<n → b j<b (j+1)) →
      (∀ j, j≤n → Visit (O x (a+b j))) → p*n+b 0≤b n+9 := by
  obtain ⟨t,d,l,rfl,le,bound,s,h⟩ := pairBound hx (by omega) r e u
  obtain ⟨_,m⟩ := v _ _ _ (at_pos hx t) hp le bound s h
  refine ⟨t+(d+l-4+16000),?_⟩
  intro b n strict hits
  let c := fun i => 16000+b i
  have seen (i) (hi : i≤n) : observed (O x t) (d+l) (c i) := by
    unfold observed
    rw [shift]
    simpa only [c,Nat.add_assoc] using hits i hi
  have lower (i) : 16000≤c i := Nat.le_add_right _ _
  obtain ⟨f,g,_⟩ := m _ (lower 0) (seen 0 (by omega))
  subst d
  have rule (i) (hi : i≤n) := (m _ (lower i) (seen i hi)).2.2
  have gaps (i) (hi : i<n) : 5+l+c i≤c (i+1)+9 := by
    have gt : c i<c (i+1) := Nat.add_lt_add_left (strict i hi) _
    let j := c (i+1)-c i
    have eq : c i+j=c (i+1) := by unfold j;omega
    have a := rule i (by omega)
    have b' := rule (i+1) hi
    have z := seen (i+1) hi
    rw [←eq] at b' z
    have d' := w _ _ (at_pos hx t) g s h _ j (lower i) (seen i (by omega)) z
    have := roomForTwo a b' (by omega) d'
    omega
  have a := clusters (b:=c) hp (fun i hi => by have := rule i hi; omega) gaps
  unfold c at a
  omega

end DecimalRead.Deficit

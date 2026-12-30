import StripPadded

/-! Soundness of deleting priced sources and sinks. The graph may have
    loops, nonzero entry and exit bonuses and both edge and point scores.
    An entry or exit bonus pays for vertices outside the current graph. -/
namespace DecimalStreak

structure Graph where
  edge : Nat → Nat → Prop
  price : Nat → Nat → Nat
  mark : Nat → Nat
  enter : Nat → Nat
  leave : Nat → Nat

variable {G : Graph} {z : Nat → Nat} {B i j w : Nat}

/-- Scores include the two endpoints, excluding the external bonuses. -/
inductive Path (G : Graph) (keep : Nat → Prop) : Nat → Nat → Nat → Prop where
  | one (i : Nat) (ok : keep i) : Path G keep i i (G.mark i)
  | more {a b t : Nat} (p : Path G keep a b t) (c : Nat)
      (step : G.edge b c) (ok : keep c) :
      Path G keep a c (t + G.price b c + G.mark c)

def Bounded (G : Graph) (keep : Nat → Prop) (B : Nat) :=
  ∀ {a b t}, Path G keep a b t → G.enter a + t + G.leave b ≤ B

/-- Zones 0, 1 and 2 correspond to the discarded prefix, the part
    retained for another column and the discarded suffix. -/
structure Accounting (G : Graph) (z : Nat → Nat) (B : Nat) : Prop where
  order : ∀ {x y}, G.edge x y → z x ≤ z y
  incoming : ∀ {x y}, G.edge x y → z x=0 → z y≤1 →
      G.enter x + G.mark x + G.price x y ≤ G.enter y
  outgoing : ∀ {x y}, G.edge x y → 2≤z y →
      G.price x y + G.mark y + G.leave y ≤ G.leave x
  discarded : ∀ x, z x≠1 → G.enter x + G.mark x + G.leave x ≤ B

private def Ready (G : Graph) (z : Nat → Nat) (B j u : Nat) :=
   u + G.leave j ≤ B ∧
   (z j=0 → u≤G.enter j + G.mark j) ∧
   (z j=1 → ∃ a t, Path G (fun i => z i=1) a j t ∧ u≤G.enter a+t)

private theorem carry (A : Accounting G z B)
    (h : Bounded G (fun i => z i=1) B)
    (p : Path G (fun _ => True) i j w) : Ready G z B j (G.enter i+w) := by
  induction p with
  | one _ =>
    refine ⟨?_, fun _ => Nat.le_refl _, fun hi => ⟨i,_,.one i hi,Nat.le_refl _⟩⟩
    by_cases q : z i=1
    · exact h (.one i q)
    · exact A.discarded i q
  | @more b t p c e _ ih =>
    obtain ⟨u,v,r⟩ := ih
    have o := A.order e
    by_cases high : 2≤z c
    · have := A.outgoing e high
      exact ⟨by omega,fun g => by omega,fun g => by omega⟩
    by_cases prev : z b=0
    · have s := A.incoming e prev (by omega)
      have l := v prev
      have k : G.enter i+(t+G.price b c+G.mark c) ≤ G.enter c+G.mark c := by omega
      refine ⟨?_,fun _ => k,fun hc => ⟨c,_,.one c hc,k⟩⟩
      by_cases g : z c=1
      · have d := h (.one c g)
        omega
      · have d := A.discarded c g
        omega
    · obtain ⟨x,n,p',q⟩ := r (by omega)
      have hc : z c=1 := by omega
      have f := p'.more c e hc
      have d := h f
      exact ⟨by omega,fun g => by omega,fun _ => ⟨x,_,f,by omega⟩⟩

theorem trim (A : Accounting G z B)
    (h : Bounded G (fun i => z i=1) B) : Bounded G (fun _ => True) B :=
  fun p => (carry A h p).1

/-- For a single actual route the cloned rows and their adjacent
    equalities are witnesses. Surplus graph paths need not lift. -/
def Strip (G : Graph) (v : Nat → Nat) (n : Nat) :=
  ∀ t, t<n → G.edge (v t) (v (t+1))

def value (G : Graph) (v : Nat → Nat) : Nat → Nat
  | 0 => G.mark (v 0)
  | n+1 => value G v n + G.price (v n) (v (n+1)) + G.mark (v (n+1))

theorem route {v : Nat → Nat} {n : Nat} (run : Strip G v n) :
    Path G (fun _ => True) (v 0) (v n) (value G v n) := by
  induction n with
  | zero => exact .one _ trivial
  | succ n ih =>
    exact (ih fun i h => run i (by omega)).more _ (run n (by omega)) trivial

theorem lift {H : Graph} {v u : Nat → Nat} {n : Nat}
    (run : Strip H u n) (cap : Bounded H (fun _ => True) B)
    (ent : G.enter (v 0) ≤ H.enter (u 0))
    (ext : G.leave (v n) ≤ H.leave (u n))
    (m : ∀ t, t≤n → G.mark (v t) ≤ H.mark (u t))
    (cost : ∀ t, t<n → G.price (v t) (v (t+1)) ≤ H.price (u t) (u (t+1))) :
    G.enter (v 0) + value G v n + G.leave (v n) ≤ B := by
  have sub : ∀ j, j≤n → value G v j ≤ value H u j := by
    intro j
    induction j with
    | zero => exact m 0
    | succ j ih =>
      intro hj
      exact Nat.add_le_add (Nat.add_le_add (ih (by omega)) (cost j hj)) (m _ hj)
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ent (sub n (by omega))) ext)
    (cap (route run))

end DecimalStreak

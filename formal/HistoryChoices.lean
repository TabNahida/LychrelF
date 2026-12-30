import HistoryCarry

/-! Two possibilities per outgoing edge, indexed by the next low carry.
For fixed v the high digit and the new high correction are the quotient
and remainder on division by 10^g+1. -/
namespace History

def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allN n f

def anyN : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => f n || anyN n f

variable {n j : Nat} {f : Nat → Bool}

theorem get (h : allN n f=true) (b : j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN,Bool.and_eq_true] at h
    by_cases e : j=n
    · exact e ▸ h.1
    exact ih h.2 (by omega)

theorem found (h : anyN n f=true) : ∃ j, j<n ∧ f j=true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [anyN,Bool.or_eq_true] at h
    rcases h with a|a
    · exact ⟨n,by omega,a⟩
    obtain ⟨j,b,r⟩ := ih a
    exact ⟨j,by omega,r⟩

variable {g a c q p u v : Nat} {first : Bool}

def checkMove (first : Bool) (g a c p v : Nat) (f : Nat → Nat → Bool) :=
  let z := p+10*(a+v)-(9+c)
  let s := 10^g
  let i := z/(s+1)
  let u := z%(s+1)
  let q := p+10*v-(i+c)
  if 9+c ≤ p+10*(a+v) ∧ i < 10 ∧ i ≤ p ∧ p < i+10 ∧ i+c ≤ p+10*v ∧
      q ≤ 18 ∧ (first=true → 0<q ∧ (g=1 → i=1)) then f q u
  else true

theorem pass {f : Nat → Nat → Bool} (h : Move first g a c q p u v)
    (b : checkMove first g a c p v f=true) : f q u=true := by
  obtain ⟨hq,hu,_,i,j,hi,hj,he,ha,hb,lead⟩ := h
  have z : p+10*(a+v)-(9+c)=u+(10^g+1)*i := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  unfold checkMove at b
  dsimp only at b
  rw [z,Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt (by omega),
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
      show p+10*v-(i+c)=q by omega] at b
  rwa [ite_eq_left ⟨by omega,hi,by omega,by omega,by omega,hq,lead⟩] at b

/-- Three 16-bit fields per node, followed separately by an edge tape.
Node 0 has no terminals and no outgoing edge. -/
structure Net where
  size : Nat
  heads : Nat
  edges : Nat

def field (z i : Nat) := (z >>> (i*16))%65536

def Net.tags (G : Net) (i : Nat) :=
  if 0<i ∧ i≤G.size then field G.heads (3*(i-1)) else 0

def Net.degree (G : Net) (i : Nat) :=
  if 0<i ∧ i≤G.size then field G.heads (3*(i-1)+1) else 0

def Net.arc (G : Net) (i j : Nat) :=
  field G.edges (field G.heads (3*(i-1)+2)+j)

def Net.tip (G : Net) (i z : Nat) := decide (G.tags i / 2^z % 2=1)

def Net.has (G : Net) (i q l : Nat) :=
  anyN (G.degree i) fun j => decide (G.arc i j%32=q ∧ G.arc i j/32=l)

def Net.reads (G : Net) : Tape → Nat → Prop
  | .stop z, i => G.tip i z = true
  | .pair q t, i => ∃ j, j < G.degree i ∧ G.arc i j%32=q ∧ G.reads t (G.arc i j/32)

variable {G : Net} {i l : Nat} {t : Tape}

theorem Net.bound (r : G.reads t i) : 0<i ∧ i ≤ G.size := by
  by_cases b : 0<i ∧ i≤G.size
  · exact b
  cases t with
  | stop z => simp [reads,tip,tags,b] at r
  | pair q t => simp [reads,degree,b] at r

theorem Net.more (arc : G.has i q l=true) (r : G.reads t l) : G.reads (.pair q t) i := by
  obtain ⟨j,b,h⟩ := found arc
  have e := of_decide_eq_true h
  rw [reads]
  exact ⟨j,b,e.1,by rwa [e.2]⟩

end History

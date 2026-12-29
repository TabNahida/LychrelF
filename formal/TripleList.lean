import TripleKeys

/-! Enumerate the complete fibre of the third middle update, including
    middles that start with zero. No search over the 100,000,000 strings
    or quadratic check of distinctness is needed. -/
namespace TripleKeys
open CenterTransfer

def lefts (q : Nat) := (List.range 10).filter (fun i => decide (i ≤ q ∧ q-i < 10))
def pack (n q i x : Nat) := (i*10^n+x)*10+(q-i)
def layer (n q : Nat) (xs : List Nat) := (lefts q).flatMap fun i => xs.map (pack n q i)
def built (n s : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x < 10^n ∧ key 10 4 n x = s

theorem mem {i q : Nat} : i ∈ lefts q ↔ i < 10 ∧ i ≤ q ∧ q-i < 10 := by
  simp [lefts]

theorem count (n q : Nat) (xs : List Nat) :
    (layer n q xs).length = (lefts q).length * xs.length := by
  simp only [layer,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem build {n s : Nat} {xs : List Nat} (q : Nat) (len : n+2 ≤ 2^4)
    (h : built n s xs) : built (n+2) (q*(10^(n+1)+1)+10*s) (layer n q xs) := by
  have nd : (lefts q).Nodup := List.Pairwise.filter _ List.nodup_range
  constructor
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ h.1
      intro x y ne eq
      unfold pack at eq
      exact ne (by omega)
    · refine List.Pairwise.imp_of_mem ?_ nd
      intro i j hi hj ne x hx y hy eq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      obtain ⟨_,a,b⟩ := mem.mp hi
      obtain ⟨_,c,d⟩ := mem.mp hj
      unfold pack at eq
      omega
  · intro z hz
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    obtain ⟨lo,le,lt⟩ := mem.mp hi
    obtain ⟨sm,k⟩ := h.2 x hx
    constructor
    · have bound := Nat.mul_le_mul_right (10^n) (show i ≤ 9 by omega)
      unfold pack
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    · rw [pack,(wrap len lo lt sm).1,k,show i+(q-i)=q by omega]

theorem decompose {n z : Nat} (hz : z < 10^(n+2)) :
    ∃ q x, q < 19 ∧ x < 10^n ∧ ∀ xs, x ∈ xs → z ∈ layer n q xs := by
  let a := z/10^(n+1)
  let b := z%10
  have top : a < 10 := by
    unfold a
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm,← Nat.pow_succ]
    exact hz
  have bot : b < 10 := Nat.mod_lt _ (by decide)
  refine ⟨a+b,z/10%10^n,by omega,Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
  intro xs hx
  apply List.mem_flatMap.mpr
  refine ⟨a,mem.mpr (by omega),List.mem_map.mpr ⟨_,hx,?_⟩⟩
  rw [pack,Nat.add_sub_cancel_left]
  unfold a b
  rw [Nat.pow_succ,Nat.mul_comm (10^n),← Nat.div_div_eq_div_mul,
      Nat.mul_comm _ (10^n),Nat.div_add_mod,Nat.mul_comm,Nat.div_add_mod]

def classOf (p : Profile) :=
  layer 6 p.1 (layer 4 p.2.1 (layer 2 p.2.2.1 (layer 0 p.2.2.2 [0])))

theorem builtClass (p : Profile) : built 8 (total p) (classOf p) := by
  have z : built 0 0 [0] := by
    unfold built
    exact ⟨by decide, fun x hx => by simp at hx; subst x; decide⟩
  have e := build p.1 (by decide : 6+2 ≤ 2^4)
    (build p.2.1 (by decide : 4+2 ≤ 2^4)
      (build p.2.2.1 (by decide : 2+2 ≤ 2^4)
        (build p.2.2.2 (by decide : 0+2 ≤ 2^4) z)))
  rw [show total p = p.1*(10^7+1) + 10*(p.2.1*(10^5+1) +
      10*(p.2.2.1*(10^3+1)+10*(p.2.2.2*(10^1+1)+10*0))) by unfold total sig; omega]
  exact e

theorem cover {u : Nat} (h : u < 10^8) :
    ∃ a b c d, a < 19 ∧ b < 19 ∧ c < 19 ∧ d < 19 ∧ u ∈ classOf (a,b,c,d) := by
  obtain ⟨a,x,ha,hx,fa⟩ := decompose (n:=6) h
  obtain ⟨b,y,hb,hy,fb⟩ := decompose (n:=4) hx
  obtain ⟨c,z,hc,hz,fc⟩ := decompose (n:=2) hy
  obtain ⟨d,w,hd,hw,fd⟩ := decompose (n:=0) hz
  exact ⟨a,b,c,d,ha,hb,hc,hd, fa _ (fb _ (fc _ (fd _ (by simp; omega))))⟩

def numbers := solutions.flatMap classOf

theorem size : numbers.length = 3946 := by
  simp only [numbers,List.length_flatMap,classOf,count]
  decide +kernel

theorem distinct : numbers.Nodup := by
  have sep : solutions.Pairwise (fun p q => total p ≠ total q) := by decide +kernel
  apply List.pairwise_flatMap.mpr
  refine ⟨fun p _ => (builtClass p).1, List.Pairwise.imp_of_mem ?_ sep⟩
  intro p q _ _ h x hx y hy eq
  exact h (((builtClass p).2 x hx).2.symm.trans
    ((congrArg (key 10 4 8) eq).trans ((builtClass q).2 y hy).2))

theorem specification (u : Nat) :
    u ∈ numbers ↔ u < 10^8 ∧ g3 (key 10 4 8 u) = 477339904267 := by
  constructor
  · intro h
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨hu,k⟩ := (builtClass p).2 u hx
    have yes : solutions.all (fun q => decide (g3 (total q) = 477339904267)) := by
      decide +kernel
    rw [k]
    exact ⟨hu,of_decide_eq_true (List.all_eq_true.mp yes _ hp)⟩
  · rintro ⟨hu,goal⟩
    obtain ⟨a,b,c,d,ha,hb,hc,hd,f⟩ := cover hu
    rw [((builtClass _).2 _ f).2] at goal
    exact List.mem_flatMap.mpr ⟨_, (classified ha hb hc hd).mp goal, f⟩

theorem initial {u : Nat} (hu : u < 10^8) :
    g0 u < 10^10 ∧ key 10 4 10 (g0 u) = g1 (key 10 4 8 u) := by
  have p := wrap (by decide) (by decide : 1 < 10) (by decide : 0 < 10) hu
  rw [show g0 u = (1*10^8+u)*10+0 by unfold g0; omega,p.1]
  unfold g1
  omega

end TripleKeys

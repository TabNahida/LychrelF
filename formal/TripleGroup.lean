import TripleList

/-! A proof about all eight-digit middles from three one-step certificates
    and the three checkpoint equalities of a single trajectory. -/
namespace TripleGroup
open CenterTransfer TripleKeys EndAgreement Ordinary
variable {w a c x j : Nat}

def fibre (w a c j : Nat) : Prop :=
  ∀ u, u < 10^8 → (orbit 10 (fill 10 w a c 8 u) 3 = j ↔ u ∈ numbers)

def returns (w j x : Nat) : Prop :=
  orbit 10 x 3 = j ∧ Agree (by decide : 1 < 10) w x (orbit 10 x 53) ∧
    Agree (by decide : 1 < 10) w x (orbit 10 x 106) ∧
    Agree (by decide : 1 < 10) w x (orbit 10 x 159)

theorem widen (w a c u : Nat) :
    fill 10 (w+1) (10*a+1) c 8 u = fill 10 w a c 10 (g0 u) := by
  unfold fill
  rw [Nat.pow_succ 10 w,Nat.mul_comm (10^w),← Nat.mul_assoc]
  congr 2
  unfold g0
  omega

theorem classify {b d e f g l : Nat}
    (h0 : legal 10 w a c) (h1 : legal 10 w b d) (h2 : legal 10 w e f)
    (s0 : orbit 10 (fill 10 w a c 10 1050796960) 1 = fill 10 w b d 10 1747767461)
    (s1 : orbit 10 (fill 10 w b d 10 1747767461) 1 = fill 10 w e f 11 43395444933)
    (s2 : orbit 10 (fill 10 w e f 11 43395444933) 1 = fill 10 w g l 12 477339904267) :
    fibre (w+1) (10*a+1) c (fill 10 w g l 12 477339904267) := by
  intro u hu
  let s := key 10 4 8 u
  obtain ⟨sm,first⟩ := initial hu
  obtain ⟨t1,t2,_⟩ := widths (s:=s) (less (by decide) hu)
  have p0 : orbit 10 (fill 10 w a c 10 (g0 u)) 1 = fill 10 w b d 10 (g1 s) := by
    have z := shift (by decide : 1 < 10) h0 (by decide : 10 ≤ 2^4) sm
      (by decide : 1050796960 < 10^10) (a':=b) (c':=d) (m':=10) (r:=0)
      (by rw [s0,show 0+key 10 4 10 1050796960 = 1747767461 by decide +kernel])
    rw [Nat.zero_add,first] at z
    exact z
  have p1 : orbit 10 (fill 10 w b d 10 (g1 s)) 1 = fill 10 w e f 11 (g2 s) :=
    shift (by decide : 1 < 10) h1 (by decide : 10 ≤ 2^4) t1
      (by decide : 1747767461 < 10^10) (r:=40000000001)
      (by rw [s1,show 40000000001+key 10 4 10 1747767461 = 43395444933 by decide +kernel])
  have p2 : orbit 10 (fill 10 w e f 11 (g2 s)) 1 = fill 10 w g l 12 (g3 s) :=
    shift (by decide : 1 < 10) h2 (by decide : 11 ≤ 2^4) t2
      (by decide : 43395444933 < 10^11) (r:=400000000000)
      (by rw [s2,show 400000000000+key 10 4 11 43395444933 = 477339904267 by decide +kernel])
  have path := OrbitLiteral.follow (OrbitLiteral.follow p0 p1) p2
  rw [widen, path,specification]
  constructor
  · exact fun h => ⟨hu, CenterTransfer.injective (by decide) h⟩
  · exact fun h => congrArg (fill 10 w g l 12) h.2

theorem digits (out : legal 10 w a c) {u : Nat} (sm : u < 10^8) :
    10^(w+7+w) ≤ fill 10 w a c 8 u ∧ fill 10 w a c 8 u < 10^(w+8+w) := by
  obtain ⟨pos,lo,hi,b⟩ := out
  have nz : 0 < 10^w := Nat.pow_pos (by decide)
  rw [Nat.pow_add, Nat.pow_add 10 (w+8), ← Nat.le_div_iff_mul_le nz,
      ← Nat.div_lt_iff_lt_mul nz, fill, Nat.mul_comm _ (10^w), Nat.mul_add_div nz,
      Nat.div_eq_of_lt b, Nat.add_zero,show w+7 = w-1+8 by omega,
      Nat.pow_add,Nat.pow_add 10 w]
  omega

theorem assemble {r s t : Nat} (out : legal 10 w a c) (all : fibre w a c j)
    (first : orbit 10 x 3 = j) (bounds : r < 10^29 ∧ s < 10^50 ∧ t < 10^71)
    (a1 : orbit 10 x 53 = fill 10 w a c 29 r) (a2 : orbit 10 x 106 = fill 10 w a c 50 s)
    (a3 : orbit 10 x 159 = fill 10 w a c 71 t) :
    ∃ xs : List Nat, xs.length = 3946 ∧ xs.Nodup ∧
      ∀ y ∈ xs, (10^(w+7+w) ≤ y ∧ y < 10^(w+8+w)) ∧ returns w j y := by
  refine ⟨numbers.map (fill 10 w a c 8),by rw [List.length_map,size],?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ distinct
    intro u v h e
    exact h (CenterTransfer.injective (by decide) e)
  · intro y hy
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp hy
    have hu := ((specification u).mp f).1
    have joint := (all u hu).mpr f
    have eq := joint.trans first.symm
    exact ⟨digits out hu, joint,
      common _ out ⟨hu,bounds.1⟩ rfl ((later (t:=50) eq rfl rfl).trans a1).symm,
      common _ out ⟨hu,bounds.2.1⟩ rfl ((later (t:=103) eq rfl rfl).trans a2).symm,
      common _ out ⟨hu,bounds.2.2⟩ rfl ((later (t:=156) eq rfl rfl).trans a3).symm⟩

end TripleGroup

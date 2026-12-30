import ParentCounts
import ParentIndices
import TripleGroup

/-! Assemble exact counts across disjoint fibres of one decimal step.
Only the targets are restricted to a prescribed exterior. -/
namespace ParentForest
open CenterTransfer CenterParents ParentBands ParentCounts ParentIndices Ordinary TripleKeys
set_option maxHeartbeats 2000000

variable {w a c b e x j u v : Nat}

abbrev word (w a c : Nat) := fill 10 w a c 8

structure Data (w a c b e : Nat) : Prop where
  outside : legal 10 w a c
  before : legal 10 w b e
  min : 5*10^(w+7+w) ≤ word w a c 0
  max : word w a c 99999999 < 6*10^(w+7+w)
  last : c%10=4
  offset : orbit 10 (word w b e 0) 1+99999999*10^w = word w a c 0

theorem add_word (w a c u : Nat) :
    word w a c u = word w a c 0 + u*10^w := by
  unfold word fill
  rw [Nat.add_zero,Nat.add_mul]
  omega

theorem target (D : Data w a c b e) (h : u < 10^8) :
    forced (w+8+w) (word w a c u) ∧ 0 < word w a c u ∧ word w a c u ≠ rev 10 (word w a c u) := by
  have ok := fill_ok D.outside h
  have top : word w a c u/10^(w+7+w) = 5 := by
    have pos : 0 < 10^(w+7+w) := Nat.pow_pos (by decide)
    have bound := Nat.mul_le_mul_right (10^w) (show u ≤ 99999999 by omega)
    have lo := D.min
    have hi := D.max
    rw [add_word w a c 99999999] at hi
    have low : 5 ≤ word w a c u/10^(w+7+w) :=
      (Nat.le_div_iff_mul_le pos).mpr (by rw [add_word]; omega)
    have high : word w a c u/10^(w+7+w) < 6 :=
      (Nat.div_lt_iff_lt_mul pos).mpr (by rw [add_word]; omega)
    omega
  have last : word w a c u%10=4 := by
    obtain ⟨r,rfl⟩ : ∃ r, w=r+1 := ⟨w-1,by have := D.outside.1; omega⟩
    rw [word,fill,Nat.pow_succ 10 r,← Nat.mul_assoc,Nat.mul_comm _ 10,Nat.mul_add_mod]
    exact D.last
  have lower := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10))).mp (Nat.le_of_eq top.symm)
  refine ⟨same (by rw [show w+8+w-1=w+7+w by omega];omega) ok.2,
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) ok.1,?_⟩
  apply nonpal (n:=w+6+w)
  · rwa [show w+6+w+2=w+8+w by omega]
  · rw [show w+6+w+1=w+7+w by omega,top,last]
    decide

theorem is_four (D : Data w a c b e) (hu : u ∈ numbers) :
    parented (word w a c u) ↔ u ∈ four := by
  have h := ((specification _).mp hu).1
  have t := parents (m:=8) (f:=0) (g:=99999999+u) D.before (target D h).1
    (by omega) (by omega) (by
      rw [Nat.zero_mul,Nat.add_zero,Nat.add_mul 99999999,← Nat.add_assoc,D.offset]
      exact add_word ..)
  rw [t,Nat.sub_zero,sharp u hu]
  simp

theorem enter (D : Data w a c b e) (sm : v < 10^8) (h : key 10 4 8 v=99999999+u) :
    orbit 10 (word w b e v) 1 = word w a c u := by
  obtain ⟨_,f⟩ := affine (by decide) D.before (by decide : 8 ≤ 2^4)
  have ref := D.offset
  rw [orbit_eq (by decide),Coded.iterate,Coded.iterate,f 0 (by decide),zeroKey (by decide : 8 ≤ 2^4),
      Nat.zero_mul,Nat.add_zero] at ref
  rw [orbit_eq (by decide),Coded.iterate,Coded.iterate,f v sm,h,Nat.add_mul 99999999,← Nat.add_assoc,ref]
  exact (add_word ..).symm

def Exact (x count : Nat) :=
  ∃ xs : List Nat, xs.Nodup ∧ xs.length=count ∧
    (∀ y, y ∈ xs ↔ 0 < y ∧ orbit 10 y 1=x) ∧ ∀ y ∈ xs, root y

theorem branch {d count k p n r t : Nat} (D : Data w a c b e)
    (width : w+8+w=2*(n+1)) (wide : 0<n ∧ n ≤ 2^d)
    (len : 2*(r+k) ≤ w+8+w) (last : w+8+w=p+(2*t+2)+p)
    (hu : u < 10^8) (hv : v < 10^8) (keyed : key 10 4 8 v = 99999999+u)
    (bands : safe (w+8+w) r k p t (word w b e v))
    (size : evaluate d n (word w b e v) = count) :
    Exact (word w a c u) count := by
  have step := enter D hv keyed
  have fits := (target D hu).1
  have ok := fill_ok D.before hv
  rw [← step] at fits
  have h : proper (2*(n+1)) (word w b e v) := by rwa [← width]
  obtain ⟨xs,nd,s,m⟩ := census h (by rwa [← width])
  rw [← evaluate_eq wide,size] at s
  rw [step] at m
  refine ⟨xs,nd,s,m,?_⟩
  intro y hy
  have eq := ((m _).mp hy).2.trans step.symm
  exact root_of_bands len last (by omega) ok bands (fits _ eq) eq

def inFibre (w a c j y : Nat) :=
  ∃ u, u<10^8 ∧ y=word w a c u ∧ orbit 10 y 3=j

def inUnion (w a c : Nat) (us : List Nat) (y : Nat) :=
  0 < y ∧ ∃ u ∈ us, orbit 10 y 1 = word w a c u

def weight (u : Nat) :=
  if u=12188121 then 1296 else if u=37111173 then 1701 else if u=37388373 then 294 else 196

theorem collect {s : Nat} (us : List Nat) (nd : us.Nodup)
    (each : ∀ u ∈ us, Exact (word w a c u) (weight u*s)) :
    ∃ ys : List Nat, ys.Nodup ∧ ys.length=(us.map weight).sum*s ∧
      (∀ y, y ∈ ys ↔ inUnion w a c us y) ∧ ∀ y ∈ ys, root y := by
  induction us with
  | nil => exact ⟨[],by simp [inUnion]⟩
  | cons u us ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨xs,nx,lx,mx,rx⟩ := each u (by simp)
    obtain ⟨ys,ny,ly,my,ry⟩ := ih rest (fun v hv => each _ (List.mem_cons_of_mem _ hv))
    refine ⟨xs++ys,?_,by simp [lx,ly,Nat.add_mul],?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨nx,ny,?_⟩
      rintro x hx y hy rfl
      obtain ⟨_,v,hv,e⟩ := (my x).mp hy
      have eq := ((mx x).mp hx).2.symm.trans e
      exact notin ((CenterTransfer.injective (by decide) eq).symm ▸ hv)
    · intro y
      rw [List.mem_append,mx,my,inUnion,inUnion]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨p,e⟩|⟨p,v,hv,e⟩)
        · exact ⟨p,u,Or.inl rfl,e⟩
        · exact ⟨p,v,Or.inr hv,e⟩
      · rintro ⟨p,v,rfl|hv,e⟩
        · exact Or.inl ⟨p,e⟩
        · exact Or.inr ⟨p,v,hv,e⟩
    · intro y hy
      exact (List.mem_append.mp hy).elim (rx y) (ry y)

/-- The fixed three-step fibre is a disjoint union of 3,942 roots
and the four targets of a one-generation forest. Every unrestricted
parent in the last clause is itself a nonpalindromic root. -/
def summary (w a c j total : Nat) :=
  (∀ u, u<10^8 → orbit 10 (word w a c u) 3=j →
      (parented (word w a c u) ↔ u ∈ four)) ∧
  (∃ ys : List Nat, ys.Nodup ∧ ys.length=3942 ∧
      (∀ y, y ∈ ys ↔ inFibre w a c j y ∧ ¬parented y) ∧ ∀ y ∈ ys, root y) ∧
  (∃ zs : List Nat, zs.Nodup ∧ zs.length=total ∧
      (∀ z, z ∈ zs ↔ 0 < z ∧ inFibre w a c j (orbit 10 z 1)) ∧
      ∀ z ∈ zs, root z ∧ orbit 10 z 4=j)

theorem rem_mem : u ∈ remaining ↔ u ∈ numbers ∧ u ∉ four := by simp [remaining]

theorem finish {s : Nat} (D : Data w a c b e) (F : TripleGroup.fibre w a c j)
    (B : ∀ u ∈ four, Exact (word w a c u) (weight u*s)) :
    summary w a c j (3487*s) := by
  have belong (y : Nat) : inFibre w a c j y ↔ ∃ u ∈ numbers, y = word w a c u := by
    constructor
    · rintro ⟨u,sm,rfl,h⟩
      exact ⟨u,(F _ sm).mp h,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      have sm := ((specification _).mp hu).1
      exact ⟨u,sm,rfl,(F _ sm).mpr hu⟩
  refine ⟨fun u sm h => is_four D ((F u sm).mp h),?_,?_⟩
  · refine ⟨remaining.map (word w a c),?_,by rw [List.length_map,left_count],?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (CenterTransfer.injective (by decide) e)) left_distinct
    · intro y
      rw [belong,List.mem_map]
      simp only [rem_mem]
      constructor
      · rintro ⟨u,⟨hu,miss⟩,rfl⟩
        exact ⟨⟨u,hu,rfl⟩,fun e => miss ((is_four D hu).mp e)⟩
      · rintro ⟨⟨u,hu,rfl⟩,miss⟩
        exact ⟨u,⟨hu,fun e => miss ((is_four D hu).mpr e)⟩,rfl⟩
    · intro y hy
      obtain ⟨u,f,rfl⟩ := List.mem_map.mp hy
      simp only [rem_mem] at f
      obtain ⟨hu,miss⟩ := f
      have g := (target D ((specification _).mp hu).1).2
      exact ⟨g.1,g.2,fun e => miss ((is_four D hu).mp e)⟩
  · obtain ⟨zs,nd,len,mem,all⟩ := collect four (by decide) B
    rw [show (four.map weight).sum = 3487 by decide] at len
    refine ⟨zs,nd,len,?_,?_⟩
    · intro z
      rw [mem,belong]
      constructor
      · rintro ⟨p,u,hu,e⟩
        exact ⟨p,u,in_numbers _ hu,e⟩
      · rintro ⟨p,u,hu,e⟩
        exact ⟨p,u,(is_four D hu).mp ⟨z,p,e⟩,e⟩
    · intro z hz
      obtain ⟨_,u,hu,e⟩ := (mem _).mp hz
      have h := in_numbers _ hu
      exact ⟨all z hz, OrbitLiteral.follow e ((F _ ((specification _).mp h).1).mpr h)⟩

theorem fixed {s : Nat} (D : Data w a c b e) (F : TripleGroup.fibre w a c j)
    (B : ∀ u ∈ four, Exact (word w a c u) (weight u*s)) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length=3487 ∧ ∀ y ∈ xs, root y ∧ orbit 10 y 4=j := by
  refine ⟨starters.map (word w b e),?_,by rw [List.length_map,starter_count],?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (CenterTransfer.injective (by decide) e)) starter_distinct
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨sm,u,hu,k⟩ := entrance _ hv
    have a := enter D sm k
    obtain ⟨_,_,_,mem,all⟩ := B _ hu
    have h := in_numbers _ hu
    have p := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (fill_ok D.before sm).1
    exact ⟨all _ ((mem _).mpr ⟨p,a⟩),OrbitLiteral.follow a ((F _ ((specification _).mp h).1).mpr h)⟩

end ParentForest

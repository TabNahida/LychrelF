import PowerCount

/-! A finite, local criterion distinguishing power-of-two bases.
All iterates here continue through any palindrome.
-/
namespace EvenEntrance

open Ordinary PowerBases PowerAncestors PowerCount
variable {b n r m q t : Nat}

/-- The positive inputs that reach the seven-digit word, including itself. -/
def visitsA (b n : Nat) := 0 < n ∧ ∃ t, orbit b n t = read b (start b)

theorem decompose (hb : 0 < b) : ∃ q m : Nat, q%2 = 1 ∧ b = q*2^m := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases odd : b%2 = 1
    · exact ⟨b,0,odd,by simp⟩
    obtain ⟨q,m,hq,eq⟩ := ih (b/2) (by omega) (by omega)
    refine ⟨q,m+1,hq,?_⟩
    rw [Nat.pow_succ,← Nat.mul_assoc,← eq]
    omega

def mirror (b q : Nat) :=
  let u := q/2
  let v := b-u-1
  read b (five b u v v u)

/-- When the odd factor exceeds one there is a palindromic input.
The claim works in odd bases too, with m = 0. -/
theorem witness (hb : 1 < b) (size : b = q*2^m) (odd : q%2 = 1) (hq : 1 < q) :
    layer b (m+2) (mirror b q) ∧
    visitsA b (mirror b q) ∧ mirror b q = rev b (mirror b q) := by
  have le : q ≤ b := by rw [size]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)
  let u := q/2
  let v := b-u-1
  have ok : canonical b (five b u v v u) := by simp [canonical,allowed,five,u,v]; omega
  have h : layer b (m+2) (mirror b q) :=
    ⟨q,u,v,v,u,size,ok,rfl,by unfold u; omega,by unfold v u; omega⟩
  refine ⟨h,⟨positive hb h,m+2,(reaches hb h).trans (start_value b).symm⟩,?_⟩
  exact (reverse hb ok).symm

/-- Palindromes among the inputs enumerated by the layer equations.
In an even base those equations exhaust all ancestors. -/
theorem only_mirror (hb : 1 < b) (even : b%2 = 0) (size : b = q*2^m) (odd : q%2 = 1)
    (h : layer b t n) (pal : n = rev b n) :
    1 < q ∧ t = m+2 ∧ n = mirror b q := by
  have flip {xs : List Nat} (ok : canonical b xs) (pal : read b xs = rev b (read b xs)) :
      xs = xs.reverse := by
    have eq := (palindrome hb _).mp pal
    have val := encoded hb ok
    rw [val] at eq
    rw [eq] at val
    have e := congrArg (List.map Fin.val) val
    rw [List.map_reverse,decode_word hb ok.1] at e
    exact e.symm
  match t with
  | 0 =>
    have ok : canonical b (start b) := by simp [canonical,allowed,start]; omega
    rw [show n = read b (start b) from h] at pal
    have bad := flip ok pal
    simp [start] at bad
  | 1 =>
    obtain ⟨u,v,w,x,y,z,ok,rfl,s0,s1,s2⟩ := h
    have bad := flip ok pal
    simp at bad
    omega
  | j+2 =>
    obtain ⟨s,u,v,w,z,scale,ok,rfl,s0,s1⟩ := h
    have eq := flip ok pal
    simp [five] at eq
    have hu : 0 < u := ok.2
    obtain ⟨le,hq⟩ := factor odd (size.symm.trans scale)
    have same : j = m := by
      apply Classical.byContradiction
      intro neq
      obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m-j by omega)
      rw [e,Nat.add_comm,Nat.pow_succ,← Nat.mul_assoc] at hq
      omega
    rw [same,Nat.sub_self,Nat.pow_zero,Nat.mul_one] at hq
    refine ⟨by omega,by omega,?_⟩
    unfold mirror
    apply congrArg (PowerBases.read b)
    simp [five]
    omega

/-- Absence of even a single palindromic ancestor is a finite
characterization of power-of-two bases. This statement covers odd bases. -/
theorem no_mirror_iff (hb : 1 < b) :
    (∀ n, visitsA b n → n ≠ rev b n) ↔ ∃ r : Nat, b = 2^(r+1) := by
  constructor
  · intro none
    obtain ⟨q,m,odd,size⟩ := decompose (by omega : 0 < b)
    by_cases small : q = 1
    · rw [small,Nat.one_mul] at size
      cases m with
      | zero => simp at size; omega
      | succ r => exact ⟨r,size⟩
    obtain ⟨_,meet,pal⟩ := witness hb size odd (by omega)
    exact False.elim (none _ meet pal)
  · rintro ⟨r,power⟩ n ⟨hn,t,hit⟩
    have h := (ancestors power hn t).mp (hit.trans (start_value b))
    exact ((equivalence hb _).mp (safe hb power h)).2 0

/-- The local test also characterizes when the entire backward orbit
of A consists of Lychrel numbers. It is silent on unrelated seeds. -/
theorem all_safe_iff (hb : 1 < b) :
    (∀ n, visitsA b n → ∀ t, orbit b n t ≠ rev b (orbit b n t)) ↔
      ∃ r : Nat, b = 2^(r+1) := by
  constructor
  · intro all
    exact (no_mirror_iff hb).mp (fun n hn => all n hn 0)
  · rintro ⟨r,power⟩ n ⟨hn,t,hit⟩
    have h := (ancestors power hn t).mp (hit.trans (start_value b))
    exact ((equivalence hb _).mp (safe hb power h)).2

theorem depth_bound (size : b = q*2^m) (odd : q%2 = 1) (h : layer b t n) : t ≤ m+2 := by
  match t with
  | 0 | 1 => omega
  | j+2 =>
    obtain ⟨_,_,_,_,_,eq,_⟩ := h
    have := (factor odd (size.symm.trans eq)).1
    omega

/-- Any palindromic ancestor is necessarily at the last possible depth.
When an integer starts nonpalindromic the prefix up to A is safe. -/
theorem safe_prefix (hb : 1 < b) (even : b%2 = 0) (h : layer b t n)
    (diff : n ≠ rev b n) (i : Nat) (lt : i < t) :
    orbit b n i ≠ rev b (orbit b n i) := by
  have hn := positive hb h
  have hit : orbit b (orbit b n i) (t-i) = (a b).num b 0 := by
    rw [orbit_eq hb,orbit_eq hb,← Coded.iterate_sum,Nat.add_sub_of_le (by omega),← orbit_eq hb]
    exact reaches hb h
  have rest := (even_ancestors hb even (increasing hb hn i).1 (t-i)).mp hit
  intro eq
  obtain ⟨q,m,odd,size⟩ := decompose (by omega : 0 < b)
  have top := (only_mirror hb even size odd rest eq).2.1
  have bound := depth_bound size odd h
  rw [show i = 0 by omega] at eq
  exact diff eq

theorem survival (hb : 1 < b) (even : b%2 = 0) (meet : visitsA b n) :
    Coded.Lychrel hb n ↔ n ≠ rev b n ∧ Coded.Lychrel hb (read b (start b)) := by
  obtain ⟨hn,t,hit⟩ := meet
  have h := (even_ancestors hb even hn t).mp (hit.trans (start_value b))
  constructor
  · intro good
    have check := ((equivalence hb _).mp good).2
    refine ⟨check 0,(equivalence hb _).mpr ⟨hit ▸ (increasing hb hn t).1,?_⟩⟩
    intro i
    rw [← hit,orbit_eq hb,orbit_eq hb,← Coded.iterate_sum,← orbit_eq hb]
    exact check (t+i)
  · rintro ⟨diff,good⟩
    apply lift_segment (i:=t) _ good
    refine ⟨by rw [← orbit_eq hb]; exact hit,?_⟩
    intro i lt
    rw [← orbit_eq hb]
    exact safe_prefix hb even h diff i lt

theorem decimal_target :
    read 10 (start 10) = 1098900 ∧
    orbit 10 1098900 10 = 4964444694 ∧ rev 10 4964444694 = 4964444694 ∧
    ∀ i : Fin 10, orbit 10 1098900 i.val ≠ rev 10 (orbit 10 1098900 i.val) := by
  decide +kernel

theorem decimal_first {n t : Nat} (hn : 0 < n) (meet : orbit 10 n t = 1098900)
    (different : n ≠ 27972) :
    orbit 10 n (t+10) = 4964444694 ∧
    ∀ i < t+10, orbit 10 n i ≠ rev 10 (orbit 10 n i) := by
  have hb : 1 < 10 := by decide
  have he : 10%2 = 0 := by decide
  have hit := (even_ancestors hb he hn t).mp
    (meet.trans (decimal_target.1.symm.trans (start_value 10)))
  have diff : n ≠ rev 10 n := by
    intro pal
    exact different (only_mirror hb he (by decide : 10 = 5*2^1) (by decide) hit pal).2.2
  have rest (u : Nat) : orbit 10 n (t+u) = orbit 10 1098900 u := by
    rw [orbit_eq hb,Coded.iterate_sum,← orbit_eq hb n t,meet,← orbit_eq hb]
  refine ⟨(rest 10).trans decimal_target.2.1,?_⟩
  intro i hi
  by_cases early : i < t
  · exact safe_prefix hb he hit diff i early
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ i)
  rw [rest]
  exact decimal_target.2.2.2 ⟨u,by omega⟩

theorem decimal :
    let l := allInputs 10 5 1
    l.Nodup ∧ l.length = 921 ∧
    (∀ n, n ∈ l ↔ 0 < n ∧ ∃ t, orbit 10 n t = 1098900) ∧
    (10998 ∈ l ∧ ∀ n, n ∈ l → 10998 ≤ n) ∧
    (∀ n, n ∈ l ∧ n = rev 10 n ↔ n = 27972) ∧
    ∀ n, n ∈ l → ∃ i, i ≤ 13 ∧ orbit 10 n i = 4964444694 := by
  have hb : 1 < 10 := by decide
  have he : 10%2 = 0 := by decide
  have size : 10 = 5*2^1 := by decide
  have odd : 5%2 = 1 := by decide
  obtain ⟨un,len,mem,least⟩ := even_count hb he size odd
  have target := decimal_target.1
  change ∀ n, n ∈ allInputs 10 5 1 ↔ visitsA 10 n at mem
  refine ⟨un,by omega,?_,least,?_,?_⟩
  · intro n
    rw [mem,visitsA,target]
  · intro n
    constructor
    · rintro ⟨hn,pal⟩
      obtain ⟨_,h⟩ := (all_mem size odd).mp hn
      exact (only_mirror hb he size odd h pal).2.2
    · intro eq
      subst n
      obtain ⟨_,meet,pal⟩ := witness hb size odd (by decide)
      exact ⟨(mem _).mpr meet,pal⟩
  · intro n hn
    obtain ⟨t,h⟩ := (all_mem size odd).mp hn
    have bound := depth_bound size odd h
    refine ⟨t+10,by omega,?_⟩
    rw [orbit_eq hb,Coded.iterate_sum,← orbit_eq hb n t,reaches hb h,← start_value,
        target,← orbit_eq hb]
    exact decimal_target.2.1

#print axioms EvenEntrance.witness
#print axioms EvenEntrance.only_mirror
#print axioms EvenEntrance.no_mirror_iff
#print axioms EvenEntrance.all_safe_iff
#print axioms EvenEntrance.survival
#print axioms EvenEntrance.decimal_first
#print axioms EvenEntrance.decimal

end EvenEntrance

import DecimalRiseFan

/-!
Both inward continuations can be used at every branching step.
Their next leading digits differ, so counting concatenated lists is exact.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1200000

theorem fork {s : Cut} {x : D} {p v : Nat} {z : Option D} {q : List Nat} {n : Nat}
    (side : Side s x p) (range : 4 ≤ v ∧ v ≤ 5)
    (rec : ∀ (t : Cut) (a : D), Side t a v → Fan t a z q n) :
    Fan s x z ((p+v)::q) (2*n) := by
  obtain ⟨u,a,b,e⟩ := makeNext side range (Nat.zero_le 1)
  obtain ⟨t,c,d,f⟩ := makeNext side range (Nat.le_refl 1)
  have ne : a≠c := by
    have h : a.val+u.lo=v+u.hi := e.2.2.1
    have k : c.val+t.lo=v+t.hi := f.2.2.1
    rw [e.1,e.2.1] at h
    rw [f.1,f.2.1] at k
    intro same
    rw [same] at h
    omega
  obtain ⟨l,hl,gl⟩ := rec u a e.2.2.1
  obtain ⟨r,hr,gr⟩ := rec t c f.2.2.1
  have L := lift e (by omega) gl
  have R := lift f (by omega) gr
  refine ⟨sides x b l ++ sides x d r,by simp [sides,hl,hr,Nat.two_mul],?_,?_⟩
  · refine List.nodup_append.mpr ⟨L.1,R.1,?_⟩
    intro y i w j eq
    obtain ⟨y',hy,rfl⟩ := List.mem_map.mp i
    obtain ⟨w',hw,rfl⟩ := List.mem_map.mp j
    obtain ⟨a',ha,_⟩ := tail (gl.2 y' hy).2
    obtain ⟨c',hc,_⟩ := tail (gr.2 w' hw).2
    have same := (unwrap eq).2.2
    rw [ha,hc] at same
    exact ne (List.cons.inj same).1
  · intro w i
    rcases List.mem_append.mp i with i|i
    · exact L.2 _ i
    · exact R.2 _ i

theorem pairEnd {s : Cut} {x : D} {p v : Nat}
    (side : Side s x p) (range : 4 ≤ v ∧ v ≤ 5) :
    Fan s x none [p+v,9] 1 := by
  obtain ⟨t,a,b,e⟩ := makeNext side range (h:=5-v) (by omega)
  obtain ⟨u,l,h⟩ := lastPlain e.2.2.1 range e.1
  exact ⟨_,by simp [sides,l],lift e (by omega) h⟩

def shade (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => shade (9-v) k

theorem oddFan (k : Nat) {s : Cut} {x : D} {p v : Nat}
    (side : Side s x p) (range : 4 ≤ v ∧ v ≤ 5) :
    Fan s x (some (dig (shade v k))) ((p+v)::List.replicate k 9) (2^k) := by
  induction k generalizing s x p v with
  | zero => exact lastMiddle side range
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm,shade,List.replicate_succ]
    apply fork side range
    intro t a r
    have l := ih r (v:=9-v) (by omega)
    rw [show v+(9-v)=9 by omega] at l
    exact l

theorem evenFan (k : Nat) {s : Cut} {x : D} {p v : Nat}
    (side : Side s x p) (range : 4 ≤ v ∧ v ≤ 5) :
    Fan s x none ((p+v)::List.replicate (k+1) 9) (2^k) := by
  induction k generalizing s x p v with
  | zero => exact pairEnd side range
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm,List.replicate_succ]
    apply fork side range
    intro t a r
    have l := ih r (v:=9-v) (by omega)
    rw [show v+(9-v)=9 by omega] at l
    exact l

def sums (k : Nat) := 5::List.replicate k 9

theorem longEven (k : Nat) :
    Fan .c 1 none (sums (k+1)) (2^k) :=
  evenFan k (p:=0) (v:=5) (by unfold Side; decide) (by decide)

theorem longOdd (k : Nat) :
    Fan .c 1 (some (dig (shade 5 k))) (sums k) (2^k) :=
  oddFan k (p:=0) (v:=5) (by unfold Side; decide) (by decide)

theorem lastDigit (k : Nat) : shade 5 k = if k%2=0 then 5 else 4 := by
  suffices ∀ i, shade 5 i = (if i%2=0 then 5 else 4) ∧
      shade 4 i = (if i%2=0 then 4 else 5) from (this k).1
  intro i
  induction i with
  | zero => decide
  | succ i ih =>
    have a : (i+1)%2=0 ↔ ¬i%2=0 := by omega
    simp only [shade,show 9-5=4 by decide,show 9-4=5 by decide,ih.1,ih.2]
    split <;> split <;> omega

#print axioms longEven
#print axioms longOdd
end DecimalAncestor.Rise

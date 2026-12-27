import AltRecords
import AltStarts

/-! Exact sharp count in base three. The map to the pair of low
digits and the first high digit is injective on all ascending records. -/
namespace Ribbon.Farey.Alt
open AltCount
set_option maxHeartbeats 6000000
variable {x z v b : Nat} {s t : Record}

theorem entry (hv : 3≤v) (odd : v%2=1) (lt : x<z) (hz : z<3) :
    s ∈ sectionAt v x z ↔ s.1=x ∧ s.2.1=z ∧ Shows 3 v (2*v+extra v) s := by
  rcases s with ⟨i,j,w⟩
  rw [sectionAt,List.mem_map]
  constructor
  · rintro ⟨a,r,h⟩;cases h;exact ⟨rfl,rfl,(startsSpec hv odd lt hz).mp r⟩
  rintro ⟨e,f,g⟩
  change i=x at e;change j=z at f
  subst i;subst j;exact ⟨w,(startsSpec hv odd lt hz).mpr g,rfl⟩

theorem membership (hv : 3≤v) (odd : v%2=1) :
    s ∈ ascendingList v ↔ s.1<s.2.1 ∧ Shows 3 v (2*v+extra v) s := by
  rw [ascendingList,List.mem_append,List.mem_append,
    entry hv odd (by decide : 0<1) (by decide),
    entry hv odd (by decide : 0<2) (by decide),
    entry hv odd (by decide : 1<2) (by decide)]
  constructor
  · rintro ((⟨a,l,h⟩|⟨a,l,h⟩)|⟨a,l,h⟩) <;> exact ⟨by omega,h⟩
  rintro ⟨a,h⟩
  have := h.2.1
  by_cases e : s.1=0
  · left
    by_cases g : s.2.1=1
    · exact .inl ⟨e,g,h⟩
    exact .inr ⟨e,by omega,h⟩
  exact .inr ⟨by omega,by omega,h⟩

theorem unmap {l : List Record} (a : (l.map label).Nodup) :
    l.Nodup ∧ ∀ s ∈ l,∀ t ∈ l,label s=label t → s=t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at a
    have g (y) (e : y ∈ l) : label x≠label y :=
      fun f => a.1 (List.mem_map.mpr ⟨y,e,f.symm⟩)
    obtain ⟨u,v⟩ := ih a.2
    refine ⟨List.nodup_cons.mpr ⟨fun e => g x e rfl,u⟩,?_⟩
    simp only [List.mem_cons]
    rintro s (rfl|d) t (rfl|e) h
    · rfl
    · exact (g t e h).elim
    · exact (g s d h.symm).elim
    exact v s d t e h

theorem noRepeats (hv : 3≤v) (odd : v%2=1) : ((ascendingList v).map label).Nodup := by
  rw [quotient hv odd,labels]
  split
  · decide
  split <;> decide

theorem firstDigit (hv : 3≤v) (odd : v%2=1)
    (ls : s.1<s.2.1) (lt : t.1<t.2.1)
    (g : Shows 3 v (2*v+extra v) s) (h : Shows 3 v (2*v+extra v) t)
    (e : label s=label t) : s=t :=
  (unmap (noRepeats hv odd)).2 s ((membership hv odd).mpr ⟨ls,g⟩)
    t ((membership hv odd).mpr ⟨lt,h⟩) e

theorem ternaryCount (hv : 3≤v) (odd : v%2=1) :
    Card (Shows 3 v (2*v+extra v)) (if v%8=1 then 6 else 2) := by
  rw [show (if v%8=1 then 6 else 2 : Nat)=(labels (v%8)).length+(labels (v%8)).length by
    unfold labels;split
    · rfl
    split <;> rfl]
  apply double (by decide)
  exact ⟨ascendingList v,(unmap (noRepeats hv odd)).1,
    by rw [←quotient hv odd,List.length_map],fun _ => membership hv odd⟩

def number (b v : Nat) :=
  if b=3 then (if v%8=1 then 6 else 2) else numberWide b v

theorem allCounts (hb : 3≤b) (hv : 3≤v) (odd : v%2=1) :
    Card (Shows b v (alternatingCap b v)) (number b v) := by
  by_cases e : b=3
  · subst b;exact ternaryCount hv odd
  simpa only [alternatingCap,number,ite_eq_right e,lengthWide] using
    exactWide (by omega : 4≤b) hv odd

#print axioms allCounts
end Ribbon.Farey.Alt

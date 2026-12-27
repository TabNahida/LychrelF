import ShiftClock
import ShiftParse

/-! A single multiplication by the base after log₂(b)+1 additions
is sufficient to certify the entire forward orbit. Every such input
belongs to the moving-cut construction. -/
namespace Shift
open PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2400000
variable {b r x p k : Nat} {s : Strip}

theorem full (h : above 1 s) (p : Nat) : s.good p 1 := by
  induction s generalizing p with
  | tip => simp [good]; omega
  | add g d t ih =>
    rw [above] at h
    exact ⟨by omega,ih h.2 _⟩

theorem unshift (hb : 1 < b) (power : 2^(r+1)=b) (pos : 0 < x)
    (hit : Ordinary.orbit b x (r+2)=b*x) :
    ∃ s : Strip, s.Valid ∧ above 1 s ∧ x=s.seed b := by
  have odd : (b-1)%2=1 := by rw [← power,Nat.pow_succ]; have := Nat.two_pow_pos r; omega
  have w := readPath (schedule hb pos (r:=r+1) hit) power
  obtain ⟨d,ex,ey,h,e⟩ := parse hb odd (Or.inl rfl) w (Or.inl rfl)
  have ev : d.even=true := by
    cases k : d.even <;> simp [k,inv,E] at e ⊢
  have rev : (d.start b).reverse = d.back b 1 := by
    rw [← ex,← ey,← List.map_reverse,List.reverse_reverse]
  have mir : d.flip=d := by
    have a := backFlip hb d
    rw [ite_eq_left ev,rev] at a
    have c := backFlip hb d.flip
    rw [flipFlip,flipEven,ite_eq_left ev] at c
    exact identify hb (by rw [← List.reverse_inj,← c,rev]) a
  refine ⟨d,⟨mir,ev,full h _⟩,h,?_⟩
  have digits := (seedData hb d).2.2
  have same : (Coded.digits hb x).reverse=(Coded.digits hb (d.seed b)).reverse := by
    have decode (u v : Coded.Word b) (e : u.map Fin.val=v.map Fin.val) : u=v := by
      induction u generalizing v with
      | nil => simpa using e.symm
      | cons a u ih =>
        cases v with
        | nil => simp at e
        | cons c v =>
          simp only [List.map_cons,List.cons.injEq] at e
          rw [Fin.ext e.1,ih _ e.2]
    exact decode _ _ (ex.trans digits.symm)
  have a := (EndpointGrowth.standard_form hb x).1
  rw [List.reverse_inj.mp same] at a
  exact a.symm.trans (EndpointGrowth.standard_form hb _).1

theorem longer (_hb : 1 < b) (hp : 0 < p) (h : above 1 s) :
    (s.advance p 1).start b = s.start b ++ [if s.even then 0 else b-1] := by
  have pos (i : Nat) (g : 0 < i) : gain i=1 := by cases i <;> simp_all [gain]
  have push (g : Nat) : chunk b (g+1)=chunk b g ++ [b-1] := by
    simp only [chunk,RadixShift.run,List.append_assoc]
    conv => lhs; arg 2; rw [List.replicate_succ']
  induction s generalizing p with
  | tip g =>
    simp only [advance,start,move,pos p hp,pos 1 (by decide),even,Bool.false_eq_true,ite_false]
    rw [show g+1+1-1=g+1 by omega,push (g+1)]
  | add g d t ih =>
    rw [above] at h
    have eq : move p d g + fall d = g+d := by
      rw [move,pos p hp,pos d h.1]
      cases d <;> simp [fall] <;> omega
    rw [advance,start,eq,ih h.1 h.2,barCat,start,even,List.append_assoc]
    cases t.even <;> simp [bar]

theorem scale (hb : 1 < b) (v : s.Valid) (h : above 1 s) :
    (s.advance 1 1).seed b = b*s.seed b := by
  rw [seed,longer hb (by decide) h,ite_eq_left v.pairs,RadixShift.readAppend]
  simp [PowerBases.read,seed,Nat.mul_comm]

theorem characterization (hb : 1 < b) (power : 2^(r+1)=b) (pos : 0 < x) :
    Ordinary.orbit b x (r+2)=b*x ↔
      ∃ s : Strip, s.Valid ∧ above 1 s ∧ x=s.seed b := by
  refine ⟨unshift hb power pos,?_⟩
  rintro ⟨d,v,h,rfl⟩
  rw [Ordinary.orbit_eq hb,(round hb power v).1,scale hb v h]

theorem certificate (hb : 1 < b) (power : 2^(r+1)=b) (pos : 0 < x)
    (hit : Ordinary.orbit b x (r+2)=b*x) : Coded.Lychrel hb x := by
  obtain ⟨d,v,_,rfl⟩ := unshift hb power pos hit
  exact strict hb power v

theorem one (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) :
    Ordinary.orbit b (s.seed b) (r+2)=b*s.seed b ↔ above 1 s := by
  rw [characterization hb power (seedData hb s).1]
  refine ⟨?_,fun h => ⟨s,v,h,rfl⟩⟩
  rintro ⟨d,u,h,e⟩
  rw [(seedInj hb v u).mp e]
  exact h


def repeats (b R x k : Nat) : Prop :=
  ∀ i, i ≤ k → Ordinary.orbit b x (i*R)=b^i*x

theorem repeatsSucc (hb : 1 < b) (R : Nat) :
    repeats b R x (k+1) ↔ Ordinary.orbit b x R=b*x ∧
      repeats b R (Ordinary.orbit b x R) k := by
  have eq (i : Nat) : Ordinary.orbit b x ((i+1)*R) =
      Ordinary.orbit b (Ordinary.orbit b x R) (i*R) := by
    rw [Nat.succ_mul,Nat.add_comm,Ordinary.orbit_eq hb,Coded.iterate_sum,
        ← Ordinary.orbit_eq hb,← Ordinary.orbit_eq hb]
  constructor
  · intro h
    have a : Ordinary.orbit b x R=b*x := by simpa using h 1 (by omega)
    refine ⟨a,?_⟩
    intro i le
    rw [← eq,h _ (by omega),Nat.pow_succ,Nat.mul_assoc,a]
  · rintro ⟨a,c⟩ (_|i) le
    · rw [Nat.zero_mul,Nat.pow_zero,Nat.one_mul]; rfl
    · rw [eq,c _ (by omega),Nat.pow_succ,Nat.mul_assoc,a]

theorem aboveSucc (p : Nat) : above (k+1) s ↔ above 1 s ∧ above k (s.advance p 1) := by
  induction s generalizing p with
  | tip => simp [above,advance]
  | add g d t ih =>
    rw [above,above,advance,above,ih d]
    have e : k+1≤d ↔ 1≤d ∧ k≤fall d := by cases d <;> simp [fall]
    rw [e]
    grind

theorem many (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) :
    repeats b (r+2) (s.seed b) k ↔ above k s := by
  induction k generalizing s with
  | zero =>
    have z (u : Strip) : above 0 u := by induction u <;> simp_all [above]
    simp only [z,iff_true]
    intro i le
    rw [show i=0 by omega,Nat.zero_mul,Nat.pow_zero,Nat.one_mul]
    rfl
  | succ k ih =>
    rw [repeatsSucc hb,one hb power v,Ordinary.orbit_eq hb,(round hb power v).1,
      ih (Strip.next v),← aboveSucc 1]

theorem exact (hb : 1 < b) (power : 2^(r+1)=b) (pos : 0 < x) :
    repeats b (r+2) x (k+1) ↔ ∃ s : Strip, s.Valid ∧ above (k+1) s ∧ x=s.seed b := by
  constructor
  · intro r
    obtain ⟨d,v,_,rfl⟩ := unshift hb power pos ((repeatsSucc hb _).mp r).1
    exact ⟨d,v,(many hb power v).mp r,rfl⟩
  · rintro ⟨d,v,h,rfl⟩
    exact (many hb power v).mpr h

#print axioms characterization
#print axioms certificate
#print axioms exact

end Shift

import ThresholdSplit

/-! The whole example depends only on the next integer, restricted to one length. No initial palindrome is needed. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

variable {F : List Nat → List W}

def band (n k r : Nat) (w : W) :=
  ∃ qs∈tray n k, w∈family 18 qs (core r)

theorem exact_size (P : W → Prop) (r n k : Nat) (sm : r≤1)
    (sub : ∀ t, F t ⊆ family 18 t (core r)) (d : ∀ t, (F t).Nodup)
    (l : ∀ t∈tray n k, (F t).length=m)
    (yes : ∀ w, P w ↔ ∃ t∈tray n k, w∈F t) :
    tally (2*n+6+r) P = pick n k * 2^(n-k) * m := by
  have nd : ((tray n k).flatMap F).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun t _ => d t,?_⟩
    have h : ∀ t∈tray n k, t.length=n+2 := fun _ e => (walk e).1
    generalize ht : tray n k=ts at h ⊢
    have du := different n k
    rw [ht] at du
    clear ht
    induction ts with
    | nil => exact .nil
    | cons q qs ih =>
      obtain ⟨left,right⟩ := List.nodup_cons.mp du
      refine List.pairwise_cons.mpr ⟨?_,ih (fun t g => h t (.tail _ g)) right⟩
      intro t g x u y v eq
      subst y
      have a := (List.mem_filter.mp (sub q u)).1
      have b := (List.mem_filter.mp (sub t v)).1
      have same := apart a b (by simp [h _ (.head _),h _ (.tail q g)])
      exact left ((List.cons.inj same).2.symm ▸ g)
  have ok (w : W) : w∈(tray n k).flatMap F ↔ w.length=2*n+6+r ∧ P w := by
    rw [List.mem_flatMap,yes]
    exact ⟨fun u => by
        obtain ⟨t,g,f⟩ := u
        exact ⟨length_ok g sm (sub _ f),t,g,f⟩,
      fun u => u.2⟩
  rw [explicit nd ok,←count]
  have e {ts : List (List Nat)} (g : ∀ t∈ts, (F t).length=m) :
      (ts.flatMap F).length=ts.length*m := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,g _ (.head _),ih (fun a i => g a (.tail _ i)),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact e l

theorem lower (n k r : Nat) (sm : r≤1) :
    tally (2*n+6+r) (band n k r)=pick n k*2^(n-k)*(4*3^k) ∧
    tally (2*n+6+r) (hit (band n k r))=pick n k*2^(n-k) := by
  constructor
  · exact exact_size (F:=fun t => family 18 t (core r)) _ r n k sm (fun _ => List.Subset.refl _)
      (fun _ => family_distinct _ _ _) (fun _ p => total_size p r) (fun _ => Iff.rfl)
  · refine Eq.trans (exact_size (F:=fun t => nonroots 18 t (core r)) _ r n k sm
      (fun t {_} h => (List.mem_filter.mp h).1) (fun _ => (exact_nonroots _ _ _).1)
      (fun _ p => single_hit p r) ?_) (Nat.mul_one _)
    intro w
    simp only [hit,band,(exact_nonroots _ _ _).2]
    constructor
    · rintro ⟨⟨t,g,i⟩,p⟩
      exact ⟨t,g,i,p⟩
    rintro ⟨t,g,i,p⟩
    exact ⟨⟨t,g,i⟩,p⟩

theorem image_closed (z : band n k r w) (p : 0<lead u) (a : u.length=w.length)
    (e : mirrorSum u=mirrorSum w) : band n k r u := by
  obtain ⟨qs,t,i⟩ := z
  have pr := profile.mp (List.mem_filter.mp i).1
  have f := full pr (show Given (mirrorSum w) w.length w from ⟨leading_of i,rfl,rfl⟩)
  exact ⟨qs,t,(f u).mpr ⟨p,a,e⟩⟩

theorem adequate (n k r : Nat) : stable (band n k r) ∧ ∀ w, band n k r w →
    0<lead w ∧ value w≠Ordinary.rev 10 (value w) := by
  refine ⟨(fun _ p _ l a e _ => image_closed p l a e),?_⟩
  rintro w ⟨t,g,i⟩
  exact ⟨leading_of i,nonpal g i⟩

#print axioms lower
#print axioms adequate
#print axioms image_closed
end DecimalThreshold

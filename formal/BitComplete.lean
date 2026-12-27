import BitCeilings

/-! Complete the finite ceiling for lengths one to three and
the odd coprime case. The prescribed high word may repeat a shorter word. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

def test (v n : Nat) (xs : List Nat) :=
  [0,1,2,3].any (fun p => crawl (repeatList xs) p n<4) && !loop v xs

theorem checkWord (h : 0<v) (b : BinaryWord v xs) :
    Finite v n xs ↔ test v n xs=true := by
  have t : Fits v n xs ↔ Located Four.first (repeatList xs) n := by
    constructor
    · rintro ⟨Y,dy,p,rfl,g⟩;rwa [readBack h p]
    intro g
    obtain ⟨dy,p,e⟩ := spell h b
    exact ⟨_,dy,p,e,g⟩
  rw [Finite,t,located (spell h b).1,circles h b,test,Bool.and_eq_true,anyState]
  simp only [decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨s,u⟩,g⟩
    have z : s<4 := alive u (Nat.zero_le _)
    exact ⟨⟨⟨s,z⟩,u⟩,by simpa using g⟩
  rintro ⟨⟨p,u⟩,e⟩
  exact ⟨⟨_,u⟩,by rw [e];decide⟩

theorem smallWords : ∀ v : Fin 4,0<v.val →
    test v 4 (List.replicate v 1)=true ∧
    ∀ p : Fin 8, p.val<2^v.val →
      test v 5 (pieces v p)=false ∧
      (test v 4 (pieces v p)=true → pieces v p=List.replicate v 1) := by decide +kernel

theorem smallPeak (h : 0<v) (u : v≤3) :
    (Finite v 4 xs ↔ xs=List.replicate v 1) ∧ ¬Finite v 5 xs := by
  have r := smallWords ⟨_,by omega⟩ h
  dsimp only at r
  have d : 2^v≤8 := Nat.pow_le_pow_right (by decide) u
  have letters (k) (a : Finite v k xs) : BinaryWord v xs := by
    obtain ⟨Y,dy,p,rfl,g⟩ := a.1
    exact sampled dy
  refine ⟨⟨fun a => ?_,?_⟩,fun b => ?_⟩
  · have e := letters _ a
    have m := (checkWord h e).mp a
    obtain ⟨p,l,f⟩ := digits e
    rw [←f] at m ⊢
    exact (r.2 ⟨_,by omega⟩ l).2 m
  · rintro rfl
    apply (checkWord h ?_).mpr r.1
    simp [BinaryWord,List.mem_replicate]
  have e := letters _ b
  have m := (checkWord h e).mp b
  obtain ⟨p,l,f⟩ := digits e
  have z : test v 5 (pieces v p)=false := (r.2 ⟨_,by omega⟩ l).1
  rw [f,m] at z;contradiction

theorem oddExcluded (h : 4≤v) (kind : v%6=1 ∨ v%6=5) : ¬Allows v xs := by
  have e := exactTally (by omega : 0<v)
  rw [tally,ite_eq_right (by omega),oddCount,ite_eq_right (by omega)] at e
  obtain ⟨w,_,l,g⟩ := e
  have b := List.eq_nil_of_length_eq_zero l
  rw [←g,b];simp

open Farey in
theorem other (h : 4≤v) (kind : v%6=1 ∨ v%6=5) :
    (∃ xs,Finite v n xs) ↔ n≤4*v := by
  have odd : v%2=1 := by omega
  have rule := binaryTwo (by omega : 3≤v) odd (m:=n)
  constructor
  · rintro ⟨xs,f⟩
    by_cases l : n≤4*v
    · exact l
    obtain ⟨Y,dy,q,rfl,g⟩ := forceLeast (by omega) (by omega) f
    obtain ⟨c,d,w⟩ := (locations dig dy).mp g
    have := rule.mp ⟨_,_,_,_,dig,dy,Four.prim,q,w⟩
    omega
  intro l
  obtain ⟨X,Y,c,d,dx,dy,p,q,r⟩ := rule.mpr (.inr l)
  by_cases t : X 0=0
  · have e := asFirst dx p t
    rw [e] at r
    exact ⟨_,⟨Y,dy,q.1,rfl,(locations dig dy).mpr ⟨_,_,r⟩⟩,oddExcluded h kind⟩
  have u := complement (by decide) dx dy r
  have e := asFirst (bar_digits (by decide) X) (barPrim dx p)
    (by unfold bar;have := dx 0;omega)
  rw [e] at u
  exact ⟨_,⟨_,bar_digits (by decide) _,(barPrim dy q).1,rfl,
    (locations dig (bar_digits (by decide) _)).mpr ⟨_,_,u⟩⟩,oddExcluded h kind⟩

def maximum (v : Nat) :=
  if v≤3 then 4 else if v%6=1 ∨ v%6=5 then 4*v else
    if v%2=1 then 3*v-6 else if v%6=2 then 3*v-4 else 3*v-2

theorem complete (h : 0<v) :
    (∃ xs,Finite v n xs) ↔ n≤maximum v := by
  unfold maximum
  split
  · next l =>
    constructor
    · rintro ⟨xs,t⟩
      by_cases z : n≤4
      · exact z
      exact ((smallPeak h l).2 (shorter (by omega) t)).elim
    intro a
    exact ⟨_,shorter a ((smallPeak h l).1.mpr rfl)⟩
  split
  · next kind => exact other (by omega) kind
  have t : v=4+6*((v-4)/6) ∨ v=6+6*((v-6)/6) ∨ v=8+6*((v-8)/6) ∨ v=9+6*((v-9)/6) := by omega
  rcases t with a|a|a|a
  · exact census 0 ((v-4)/6) v n (by change 2+6*((v-4)/6)+2=v;omega)
  · exact census 1 ((v-6)/6) v n (by change 4+6*((v-6)/6)+2=v;omega)
  · exact census 2 ((v-8)/6) v n (by change 4+6*((v-8)/6)+4=v;omega)
  exact census 3 ((v-9)/6) v n (by change 3+6*((v-9)/6)+6=v;omega)

#print axioms complete
end Ribbon.Binary.Limit

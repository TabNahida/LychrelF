import PalMachine

/-! The live paths of the multiplication check are concatenations of a
single repeatable packet, with arbitrary extra zeros at the root. -/
namespace TriplePal
open PowerCuts RadixShift
variable {x : List Nat}
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem letters {s : State} (ne : s ≠ root) (h : scan s x=true) :
    (∃ z, x=0::z ∧ scan s (0::z)=true) ∨ (∃ z, x=1::z ∧ scan s (1::z)=true) := by
  cases x with
  | nil => simp [scan,ne] at h
  | cons a l =>
    rcases (show a=0 ∨ a=1 ∨ 2 ≤ a by omega) with rfl|rfl|big
    · exact .inl ⟨l,rfl,h⟩
    · exact .inr ⟨l,rfl,h⟩
    · have e : go s a=none := by simp [go,show ¬a<2 by omega]
      rw [scan,e] at h
      contradiction

abbrev s1 : State := ⟨0,1,1,2⟩
abbrev s2 : State := ⟨1,0,2,1⟩
abbrev s3 : State := ⟨0,0,2,0⟩
abbrev s4 : State := ⟨0,1,1,3⟩
abbrev s5 : State := ⟨1,1,2,4⟩
abbrev s6 : State := ⟨1,0,1,2⟩
abbrev s7 : State := ⟨0,1,0,3⟩
abbrev s8 : State := ⟨1,0,1,1⟩
abbrev s9 : State := ⟨1,1,0,4⟩

theorem dead3 (h : scan s3 x=true) : False := by
  rcases letters (by decide) h with ⟨l,rfl,e⟩|⟨l,rfl,e⟩ <;>
    change false=true at e <;> contradiction

theorem dead9 (h : scan s9 x=true) : False := by
  rcases letters (by decide) h with ⟨l,rfl,e⟩|⟨l,rfl,e⟩ <;>
    change false=true at e <;> contradiction

theorem finish (h : scan s6 x=true) : ∃ l, x=1::0::0::l ∧ scan root l=true := by
  rcases letters (by decide) h with ⟨l,rfl,e⟩|⟨l,rfl,e⟩
  · change false=true at e; contradiction
  change scan s7 l=true at e
  rcases letters (by decide) e with ⟨k,rfl,f⟩|⟨k,rfl,f⟩
  · change scan s8 k=true at f
    rcases letters (by decide) f with ⟨u,rfl,g⟩|⟨u,rfl,g⟩
    · exact ⟨u,rfl,g⟩
    · change false=true at g; contradiction
  · exact False.elim (dead9 (x:=k) f)

theorem middle (h : scan s5 x=true) :
    ∃ a l, x=RadixShift.run 2 a ++ (0::1::0::0::l) ∧ scan root l=true := by
  induction x with
  | nil => contradiction
  | cons d l ih =>
    rcases letters (by decide) h with ⟨z,e,k⟩|⟨z,e,k⟩
    · obtain ⟨t,rfl,f⟩ := finish (x:=z) k
      exact ⟨0,t,e,f⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      obtain ⟨a,u,y,f⟩ := ih k
      exact ⟨a+1,u,by rw [y,RadixShift.run,RadixShift.run,List.replicate_succ];rfl,f⟩

theorem leading (h : scan root (1::x)=true) :
    ∃ a l, 1::x = packet a ++ (0::0::l) ∧ scan root l=true := by
  change scan s1 x=true at h
  rcases letters (by decide) h with ⟨l,rfl,e⟩|⟨l,rfl,e⟩
  case inr => change false=true at e; contradiction
  change scan s2 l=true at e
  rcases letters (by decide) e with ⟨k,rfl,f⟩|⟨k,rfl,f⟩
  · exact False.elim (dead3 (x:=k) f)
  change scan s4 k=true at f
  rcases letters (by decide) f with ⟨u,rfl,g⟩|⟨u,rfl,g⟩
  · change false=true at g; contradiction
  obtain ⟨a,t,rfl,z⟩ := middle (x:=u) g
  refine ⟨a,t,?_,z⟩
  simp [packet,RadixShift.run,List.replicate_succ]

theorem zeroMore (n : Nat) : blank (n+1) = 0::blank n := List.replicate_succ

theorem parse (x : List Nat) (h : scan root x=true) :
    (∃ n, x=blank n) ∨
      ∃ i l j, odd l ∧ x=blank i ++ word l ++ [0,0] ++ blank j := by
  match x with
  | [] => exact .inl ⟨0,rfl⟩
  | 0::t =>
    have c : scan root t=true := h
    rcases parse t c with ⟨i,rfl⟩|⟨i,l,j,k,rfl⟩
    · exact .inl ⟨i+1,zeroMore _⟩
    · exact .inr ⟨i+1,l,j,k,by rw [zeroMore]; rfl⟩
  | 1::t =>
    obtain ⟨a,z,e,g⟩ := leading h
    have small : z.length < (1::t).length := by rw [e]; simp; omega
    rcases parse z g with ⟨j,rfl⟩|⟨i,l,j,o,rfl⟩
    · exact .inr ⟨0,[a],j,rfl,by simpa [word,weave,blank] using e⟩
    · refine .inr ⟨0,a::i::l,j,by unfold odd at *; simp; omega,?_⟩
      rw [e]
      simp [word,weave,space,zeroMore,show blank 0=[] by rfl]
  | (a+2)::t =>
    have e : go root (a+2)=none := by simp [go,show ¬a+2<2 by omega]
    rw [scan,e] at h
    contradiction
termination_by x.length

theorem unpad (h : scan root (x++[0,0])=true) (lead : 0 < x.head?.getD 0)
    (pal : x.reverse=x) : ∃ l, odd l ∧ l.reverse=l ∧ x=word l := by
  rcases parse _ h with ⟨n,e⟩|⟨i,l,j,o,e⟩
  · cases x with
    | nil => simp at lead
    | cons a x => cases n <;> simp [blank,List.replicate_succ] at e <;> simp_all
  · have swap : [0,0] ++ blank j = blank j ++ [0,0] := by
      have aux (i : Nat) : [0,0] ++ blank i = blank i ++ [0,0] := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [zeroMore]
          exact congrArg (0 :: ·) ih
      exact aux j
    rw [List.append_assoc _ [0,0],swap,← List.append_assoc] at e
    have z := List.append_cancel_right e
    have tag (a : Nat) (y : List Nat) (b : List Nat)
        (e : x=blank a ++ y ++ b) : a=0 := by
      cases a with
      | zero => rfl
      | succ a => rw [e,zeroMore] at lead; simp at lead
    have p := tag _ _ _ z
    subst i
    have q : j=0 := by
      apply tag j (word l).reverse []
      rw [← pal,z]
      simp [blank]
    subst j
    have a : x=word l := by simpa [blank] using z
    rw [a,reverseWord o] at pal
    exact ⟨l,o,(injectBoth _ _).1 pal,a⟩

end TriplePal

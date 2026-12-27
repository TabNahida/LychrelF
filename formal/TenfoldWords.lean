import TenfoldSyntax

/-! Runs of nines in the packets and runs of zeros between them form
one palindromic parameter list. -/
namespace Tenfold
open Shift PowerCuts PowerCuts.Strip
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {s t : Strip} {p : Mode}

def packet (a b : List Nat) (g : Nat) := a ++ RadixShift.run 10 g ++ b

def word (a b : List Nat) : Strip → List Nat
  | tip g => packet a b g
  | add g h s => packet a b g ++ blank h ++ word a b s

theorem joined (a b : List Nat) (g h : Nat) (s : Strip) :
    word a b (s.put h g) = word a b s ++ blank h ++ packet a b g := by
  induction s <;> simp_all [put,word,List.append_assoc]

theorem reverse (a b : List Nat) (s : Strip) :
    word b.reverse a.reverse s.flip=(word a b s).reverse := by
  induction s with
  | tip g => simp [word,packet,Strip.flip,RadixShift.symmRun]
  | add g h s ih =>
    rw [Strip.flip,joined,ih,word]
    simp [packet,blank,RadixShift.symmRun]

theorem recoverRun (d m n : Nat) (x y : List Nat) (a : streak d x=0)
    (b : streak d y=0)
    (e : List.replicate m d ++ x = List.replicate n d ++ y) : m=n ∧ x=y := by
  have z := congrArg (streak d) e
  rw [countStreak,countStreak,a,b] at z
  simp at z
  subst n
  simp only [List.append_cancel_left_eq] at e
  exact ⟨rfl,e⟩

theorem decode {a b : List Nat} (h : ∀ c, streak 0 (a++c)=0)
    (l : ∀ c, streak 9 (b++c)=0) (non : 0<a.length)
    (e : word a b s=word a b t) : s=t := by
  have split {g j : Nat} {u v : List Nat}
      (eq : packet a b g++u=packet a b j++v) : g=j ∧ u=v := by
    simp only [packet,List.append_assoc,List.append_cancel_left_eq] at eq
    have z := recoverRun _ _ _ _ _ (l _) (l _) eq
    simpa using z
  have lead (x : Strip) : streak 0 (word a b x)=0 ∧ 0<(word a b x).length := by
    cases x <;> simp only [word,packet,List.append_assoc] <;> exact ⟨h _, by simp only [List.length_append]; omega⟩
  induction s generalizing t with
  | tip g =>
    cases t with
    | tip j =>
      rw [word,word] at e
      exact congrArg tip (split (by simpa using e : packet a b g++[]=packet a b j++[])).1
    | add j k t =>
      have u := split (g:=g) (j:=j) (u:=[]) (v:=blank k++word a b t)
        (by simpa [word] using e)
      have a := (lead t).2
      have z := congrArg List.length u.2
      simp only [List.length_append,List.length_nil] at z
      omega
  | add g h s ih =>
    cases t with
    | tip j =>
      have u := split (g:=g) (j:=j) (u:=blank h++word a b s) (v:=[])
        (by simpa [word] using e)
      have a := (lead s).2
      have z := congrArg List.length u.2
      simp only [List.length_append,List.length_nil] at z
      omega
    | add j k t =>
      rw [word,word,List.append_assoc,List.append_assoc] at e
      have z := split e
      obtain ⟨rfl,q⟩ := recoverRun 0 h k _ _ (lead s).1 (lead t).1 z.2
      rw [z.1,ih q]

namespace Mode

def input (p : Mode) (s : Strip) := word p.H p.L s
def seed (p : Mode) (s : Strip) := PowerBases.read 10 (p.input s)

theorem unique (e : p.input s=p.input t) : s=t := by
  apply decode (e:=e)
  · cases p <;> intro u <;> rfl
  · cases p <;> intro u <;> rfl
  · cases p <;> decide

theorem parse {s : Cut} {x y : List Nat} (w : Path p.r s x y) (i : s=A ∨ s=F) :
    ∃ d : Strip, x=p.input d ∧ y=word p.L.reverse p.H.reverse d := by
  generalize hn : x.length=n
  induction n using Nat.strongRecOn generalizing x y s with
  | ind n ih =>
    obtain ⟨t,u,v,m,rfl,rfl,a,_⟩ := consume w (entry (p:=p) i)
    obtain ⟨k,t,u,v,m,rfl,rfl,b⟩ := consume9 a m
    obtain ⟨t,u,v,m,rfl,rfl,c,_⟩ := consume b (tail m)
    have nz : 0<p.H.length := by cases p <;> decide
    simp at m
    rcases m with rfl|rfl
    · rcases consume0 c (Or.inl rfl) with ⟨rfl,rfl⟩|⟨q,l,r,rfl,rfl,t⟩
      · exact ⟨tip k,by simp [input,word,packet],by simp [word,packet]⟩
      · obtain ⟨d,rfl,rfl⟩ := ih l.length (by simp only [List.length_append] at hn; omega)
          t (Or.inl rfl) rfl
        exact ⟨add k q d,by simp [input,word,packet],by simp [word,packet]⟩
    · obtain ⟨d,rfl,rfl⟩ := ih u.length (by simp only [List.length_append] at hn; omega)
        c (Or.inr rfl) rfl
      exact ⟨add k 0 d,by simp [input,word,packet,blank],by simp [word,packet,blank]⟩

theorem necessary {x : Nat} (z : Schedule ten x p.r) :
    ∃ d : Strip, d.flip=d ∧ (Coded.digits ten x).reverse.map Fin.val=p.input d := by
  obtain ⟨d,h,l⟩ := parse (p:=p) (start z) (Or.inl rfl)
  refine ⟨d,unique (p:=p) ?_,h⟩
  have a := reverse p.L.reverse p.H.reverse d
  simp only [List.reverse_reverse,← l,← List.map_reverse] at a
  exact a.trans h

end Mode
end Tenfold

import SwitchStep

/-!
Read a code at a long phase. There is no hypothesis that the first
opposite pair of the center differs from the neutral pair.
-/
namespace SwitchRead
open Coded SwitchLayer SwitchStep
set_option maxHeartbeats 1500000
variable {b : Nat}

def weight (m : Nat) : List Bool → Nat
  | [] => 0
  | false::u => 1+weight m u
  | true::u => m+weight m u

theorem weight_add (m : Nat) (u v : List Bool) :
    weight m (u++v) = weight m u+weight m v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih => cases a <;> simp [weight,ih,Nat.add_assoc]

theorem weight_zeros (m n : Nat) : weight m (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,weight,ih,Nat.add_comm]

theorem body_len (hb : 1 < b) (r : Center b) (w : List Bool) :
    (r.body hb w).length = r.word.length+2*weight r.width w := by
  induction w with
  | nil => simp [Center.body,weight]
  | cons a w ih =>
    obtain ⟨l,v,_⟩ := side_width hb r
    cases a <;>
      simp only [Center.body,weight,Pair.wrap,List.length_append,bar_len,ih,l,v,
        Center.pad,List.length_singleton] <;> omega

theorem size (hb : 1 < b) {r : Row b} (ok : r.ok) (w : List Bool) :
    (digits hb (r.num hb w)).length =
    2*r.edge.w+r.mid.word.length+2*weight r.mid.width w := by
  rw [(numeral hb ok w).2.1]
  simp only [Row.encode,RunShell.PairBlock.wrap,toSlice,body_len]
  omega

theorem prefix_view {r : Center b} (hb : 1 < b) (long : r.long = true) (w : List Bool) :
    ∃ n x y,
      r.body hb w = List.replicate n (digit hb r.high) ++ (r.word++x) ∧
      (r.body hb w).reverse = List.replicate n (digit hb (!r.high)) ++ (r.word.reverse++y) := by
  induction w with
  | nil => exact ⟨0,[],[],by simp [Center.body]⟩
  | cons a w ih =>
    cases a with
    | false =>
      obtain ⟨n,x,y,h,k⟩ := ih
      refine ⟨n+1,x++[digit hb (!r.high)],y++[digit hb r.high],?_,?_⟩
      · simp [List.replicate_succ,Center.body,Center.pad,Pair.wrap,h]
      · simp [List.replicate_succ,Center.body,Center.pad,Pair.wrap,k]
    | true =>
      refine ⟨0,bar (r.body hb w)++r.word,(bar (r.body hb w)).reverse++r.word.reverse,?_,?_⟩
      all_goals simp [Center.body,Center.sides,long,Pair.wrap]

theorem forced {α : Type} (x u v : List α) (d : α) (n : Nat)
    (eq : x++u = d::(List.replicate n d ++ (x++v))) : ∀ z ∈ x, z=d := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.cons_append,List.cons.injEq] at eq
    obtain ⟨rfl,h⟩ := eq
    have t : List.replicate n a ++ (a::x ++ v) = a::(List.replicate n a ++ (x++v)) := by
      rw [List.cons_append,← List.singleton_append (x:=a) (l:=x++v),← List.append_assoc,
          ← List.replicate_succ',List.replicate_succ,List.cons_append]
    rw [t] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h'
    · rfl
    · exact ih h z h'

theorem different (hb : 1 < b) (c : Bool) : digit hb c ≠ digit hb (!c) := by
  intro h
  have z := congrArg Fin.val h
  cases c <;> simp [digit,bit] at z <;> omega

theorem separate (hb : 1 < b) {r : Center b}
    (long : r.long = true) (pos : 0 < r.word.length) (w v : List Bool) :
    r.body hb (true::w) ≠ r.body hb (false::v) := by
  intro eq
  obtain ⟨n,x,y,p,q⟩ := prefix_view hb long v
  have rev := congrArg List.reverse eq
  simp only [Center.body,Center.sides,long,ite_true,Center.pad,Pair.wrap,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.singleton_append] at eq rev
  rw [p] at eq
  rw [q] at rev
  simp only [List.append_assoc,List.cons_append,List.nil_append] at eq rev
  obtain ⟨a,t⟩ := List.exists_mem_of_ne_nil r.word (List.ne_nil_of_length_pos pos)
  have up := forced _ _ _ _ _ eq a t
  have lo := forced _ _ _ _ _ rev a (List.mem_reverse.mpr t)
  exact different hb r.high (up.symm.trans lo)

theorem inject_bar {x y : Word b} (e : bar x = bar y) : x = y := by
  have invol (v : Word b) : bar (bar v) = v := by
    have eq : inv ∘ inv = (id : Fin b → Fin b) := by
      funext a
      apply Fin.ext
      simp only [Function.comp_apply,inv,id_eq]
      omega
    simp [bar,List.map_map,eq]
  rw [← invol x,e,invol]

theorem read_body (hb : 1 < b) {r : Center b}
    (long : r.long = true) (pos : 0 < r.word.length) :
    Function.Injective (r.body hb) := by
  have bigger (a : Bool) (w : List Bool) : r.word.length < (r.body hb (a::w)).length := by
    rw [body_len]
    cases a <;> simp only [weight,Center.width,long,ite_true] <;> omega
  intro u
  induction u with
  | nil =>
    intro v e
    cases v with
    | nil => rfl
    | cons a v => exact False.elim ((Nat.ne_of_lt (bigger a v)) (congrArg List.length e))
  | cons a u ih =>
    intro v e
    cases v with
    | nil => exact False.elim ((Nat.ne_of_lt (bigger a u)) (congrArg List.length e.symm))
    | cons c v =>
      cases a <;> cases c
      · simp only [Center.body,Pair.wrap,List.append_cancel_left_eq,
          List.append_cancel_right_eq] at e
        exact congrArg (false::·) (ih e)
      · exact False.elim (separate hb long pos _ _ e.symm)
      · exact False.elim (separate hb long pos _ _ e)
      · simp only [Center.body,Pair.wrap,List.append_cancel_left_eq,
          List.append_cancel_right_eq] at e
        exact congrArg (true::·) (ih (inject_bar e))

theorem read (hb : 1 < b) {r : Row b} (ok : r.ok)
    (long : r.mid.long = true) (pos : 0 < r.mid.word.length) :
    Function.Injective (r.num hb) := by
  intro u v eq
  have h := congrArg (fun z => (digits hb z).length) eq
  rw [(numeral hb ok u).2.1,(numeral hb ok v).2.1] at h
  simp only [Row.encode,RunShell.PairBlock.wrap,toSlice] at h
  have len : (r.mid.body hb u).length = (r.mid.body hb v).length := by omega
  have mid : value (r.mid.body hb u) = value (r.mid.body hb v) :=
    RunShell.cancel hb (p:=r.edge) (x:=toSlice (r.mid.body hb u))
      (y:=toSlice (r.mid.body hb v)) len eq
  apply read_body hb long pos
  have e := Ordinary.same_digits hb (u:=(r.mid.body hb u).reverse) (v:=(r.mid.body hb v).reverse)
    (by simp only [List.length_reverse,len]) mid
  simpa only [List.reverse_reverse] using congrArg List.reverse e

end SwitchRead

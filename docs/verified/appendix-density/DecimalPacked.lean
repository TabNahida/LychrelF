import DecimalNumeric

/-! Numeric evaluation of a prefix cell. No size hypothesis on n is
needed. The proof uses the individual digit equations at every column. -/
namespace FourPhase.Prefix.Numeric
open Orbit

def low (f : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f j + 10*low f (j+1) k

def big (f : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 10^k*f j + big f (j+1) k

theorem low_succ (f : Nat → Nat) (j k : Nat) :
    low f j (k+1) = low f j k + 10^k*f (j+k) := by
  induction k generalizing j with
  | zero => simp [low]
  | succ k ih =>
    rw [low,ih,low.eq_2 f j,show j+1+k=j+(k+1) by omega,
        Nat.mul_add,← Nat.mul_assoc,Nat.pow_succ',Nat.add_assoc]

theorem big_succ (f : Nat → Nat) (j k : Nat) :
    big f j (k+1) = 10*big f j k + f (j+k) := by
  induction k generalizing j with
  | zero => simp [big]
  | succ k ih =>
    rw [big,ih,big.eq_2 f j,show j+1+k=j+(k+1) by omega,Nat.pow_succ',
        Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]

theorem cap (n j k : Nat) : big (y n) j k < 10^k := by
  induction k generalizing j with
  | zero => simp [big]
  | succ k ih =>
    have a : y n j < 10 := small _ _
    have e := Nat.mul_le_mul_left (10^k) (show y n j + 1 ≤ 10 from a)
    rw [Nat.mul_add,Nat.mul_one] at e
    rw [big,Nat.pow_succ]
    have := ih (j+1)
    omega

theorem pack (n j k : Nat) :
    big (q n) j k + h n (j+k) =
      10^k * h n j + big (y (next n)) (j+δ n) k := by
  induction k generalizing j with
  | zero => simp [big]
  | succ k ih =>
    have c := congrArg (fun x => 10^k*x) (high_all n j)
    rw [Nat.mul_add,Nat.mul_add (10^k) (10*h n j),← Nat.mul_assoc] at c
    rw [big,big.eq_2 (y _),Nat.add_assoc,show j+(k+1)=j+1+k by omega,ih,
        show j+1+δ n=j+δ n+1 by omega,Nat.pow_succ]
    omega

theorem take_digit (n j k : Nat) :
    big (y n) j (k+1)/10^k = y n j ∧
    big (y n) j (k+1)%10^k = big (y n) (j+1) k := by
  have v := cap n (j+1) k
  have a : 0 < 10^k := Nat.pow_pos (by decide)
  rw [big,Nat.mul_add_div a,Nat.div_eq_of_lt v,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt v]
  exact ⟨rfl,rfl⟩

theorem read_go (t : Tree) (x : Nat) (xs : List Nat) :
    read t (x::xs) = read (go t x) xs := by
  cases t with
  | fork => rfl
  | leaf p => cases xs <;> rfl

theorem match_digit (n j : Nat) (e : hit n = 1) : x n j = y n j := by
  have k : n = Ordinary.rev 10 n := by unfold hit at e; split at e <;> first | assumption | omega
  have same : dec n = (dec n).reverse := (Ordinary.palindrome (by decide) n).mp k
  unfold x y
  rw [←same]

theorem lower (n j k m b i : Nat) (t : Tree) (hp : hit (next n) = 1 → m=b) :
    b*hit (next n) + read t (seg (q (next n)) j k) ≤
      eval k t (low (q n) j k + carry (dec n) j)
        (big (y (next n)) j (k+i)) (10^(k+i)) m := by
  induction k generalizing j m t with
  | zero =>
    rw [seg,read,eval]
    have a : b*hit (next n) ≤ m := by
      by_cases a : hit (next n) = 1
      · rw [a,hp a,Nat.mul_one]; exact Nat.le_refl _
      have u : hit (next n) = 0 := by
        by_cases r : next n = Ordinary.rev 10 (next n)
        · exact False.elim (a (ite_eq_left r))
        · exact ite_eq_right r
      simp [u]
    omega
  | succ k ih =>
    have a : q n j + carry (dec n) j = 10*carry (dec n) (j+1)+x (next n) j := column n j
    have d : x (next n) j < 10 := small _ _
    have e := take_digit (next n) j (k+i)
    rw [low,seg,read_go,eval]
    rw [show (q n j+10*low (q n) (j+1) k+carry (dec n) j)%10=x (next n) j by omega,
        show (q n j+10*low (q n) (j+1) k+carry (dec n) j)/10=
          low (q n) (j+1) k+carry (dec n) (j+1) by omega,
        show k+1+i=k+i+1 by omega,Nat.pow_succ,Nat.mul_div_cancel _ (by decide),e.1,e.2]
    apply ih
    intro he
    rw [match_digit _ _ he,beq_self_eq_true]
    exact hp he

theorem high_word {n : Nat} (pos : 0 < n) (k : Nat) :
    let r := big (q n) 0 k + h n k
    r = big (y (next n)) 0 (k+δ n) ∧
      (if r < 10^k then 10^k else 10*10^k) = 10^(k+δ n) := by
  have d := size_step n
  have b := terminal n (δ:=δ n) (by unfold δ; omega)
    (show size (next n) = size n + δ n by unfold δ; omega)
    (leading (by unfold next; omega))
  have u := pack n 0 k
  rw [Nat.zero_add,Nat.zero_add,show h n 0 = δ n from b.1] at u
  dsimp only
  rw [u]
  by_cases e : δ n = 0
  · rw [e,Nat.mul_zero,Nat.zero_add,ite_eq_left (cap _ _ _)]
    exact ⟨rfl,rfl⟩
  · have a : δ n = 1 := by unfold δ at *; omega
    have l : y (next n) 0 = 1 := b.2 a
    rw [a,Nat.mul_one,ite_eq_right (by omega),big.eq_2 (y _) 0,l,Nat.mul_one,Nat.pow_succ']
    exact ⟨rfl,rfl⟩

theorem sound_cell {n : Nat} (pos : 0 < n) (root : Tree) (b k : Nat) :
    b*hit (next n) + read root (seg (q (next n)) 0 k) ≤
      chargeAt root b k (low (q n) 0 k) (big (q n) 0 k + h n k) := by
  have e := high_word pos k
  unfold chargeAt
  dsimp only
  rw [e.2,e.1]
  exact lower n 0 k b b (δ n) root (fun _ => rfl)

#print axioms FourPhase.Prefix.Numeric.pack
#print axioms FourPhase.Prefix.Numeric.lower
#print axioms FourPhase.Prefix.Numeric.high_word
#print axioms FourPhase.Prefix.Numeric.sound_cell
end FourPhase.Prefix.Numeric

import CopyStep

/-!
Two infinite arrays of opposite digit sums. One follows an ordinary
decimal orbit. The other describes the middle left between the two
copies. A table cell holds a sum, a low carry and a high carry.
-/
namespace Guard.Budget.Pattern
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def refTable : Nat := bigHex% "2978cf02965c9061926fd7cb851413c2074338426d540325a52536fa48376bd74648402865499220420a3242004dab56eddb68ea98213ea981526bd9ae885122144a0e091eae1b766ee3b2628ddb28a8949b7cf1092600413e4840810028ddaf4ecddbb870a0210d247bb5f19a051f19a9d4efd93818700080890e9a7a8e5b294949c694941be92696894ca921420008000084dbb6d10ca28a8a32946be13c426d52c426db383860e876e9d52a483069e728a0a14cc102524a0e241a59725229d9af4ebd3a76ece14040308a270849bf5f2e14504f081c0a5e33c0a5972418649bf66998914d20e86884493a4a0e12d0ede12d1500a9a628d5452f0e5c2522969a8eba214488512838247aa6084faa60549af66ba29776fd73946d94201020e92527df283084b2d3ecd9bf6eea40840910140a59a226a753bf64e061c00243491eed7c668147c66a753be88748a794d4daf4eb9d25050512c20442a78ede3c27a853b27249a04025a29b6ce0e183a1dba754a51af84f109b54b109b6ce0ea36eb9ca386c9f2428749293ce0a0812053ca808109e7040c1c126d5a6608"

def midTable : Nat := bigHex% "268510925a39b243a5dbaa7279e954eb9a144040492521533e48547be883021916ddd44281129b66dd73c0a653b66060a1d1f199242a6d9b75ead7ba5490e9364b0ea35ca452c30751b2504d5393cf4aa75cd0a2124b47364874bb65050e9a725dfc75f0d3b688308113cc92052eb9e9a6850e8f8cc921536cdbae7814ca76cc0c1516dd9c260751bf8ce0ca35ebd7352a9d5302a79a1a5a39b243a5dbaa7279e954eb9a14424d7324a3a49f76bdfcb8efd3c765146a77eca0140070d3c0a653b66060a1d1f199242a6d9b75cf4bba5a8dbc278712a38ce101946b9c1c30845281834aa75cd0a2124b47364874bb754e4f3d2a99ea364e10203a0a5243a794141a8df292cc92001cc921536cdbae7814ca76cc0c143a3e3324870818384088e52853b66a4d92d1f1dd312a994043a5dbaa7279e954eb9a14424968e6c90e976ec941516bd7aa949928d4eee1364874f3800902a76cc0c143a3e3324854db36eb9e05329db303060a8a5854b3d429dd2c20710994ed9a9a549"

def radial (s : Bool) (j : Nat) :=
  if s then if j < 25 then j else 25+(j-25)%18
  else if j < 39 then j else 39+(j-39)%20

def word (s : Bool) (i j : Nat) :=
  if s then midTable >>> (7*((i%10)*43+radial s j))
  else refTable >>> (7*((i%8)*59+radial s j))

def q (s : Bool) (i j : Nat) := word s i j % 32
def l (s : Bool) (i j : Nat) := (word s i j / 32) % 2
def h (s : Bool) (i j : Nat) := (word s i j / 64) % 2
def x (s : Bool) (i j : Nat) := (q s i j + l s i j)%10
def y (s : Bool) (i j : Nat) := (q s i j + h s i (j+1))%10

def extra (s : Bool) (i : Nat) :=
  if s && (i%10 == 0) then 1 else 0
def growth (i : Nat) := i%2
def used (s : Bool) (i : Nat) := growth i + extra s i

def start (s : Bool) (i : Nat) : Prop :=
  l s i 0 = 0 ∧
  (if s then max (h s i 0) (growth i) = used s i else h s i 0 = growth i) ∧
  q s (i+1) 0 = (if extra s i = 1 then 0 else x s i 0) +
    if used s i = 1 then h s i 0 else y s i 0

def link (s : Bool) (i j : Nat) : Prop :=
  q s i j < 19 ∧
  l s i (j+1) = (q s i j + l s i j)/10 ∧
  h s i j = (q s i j + h s i (j+1))/10 ∧
  (q s i j ≠ 9 ∨ q s i (j+1) ≠ 9 ∨ q s i (j+2) ≠ 9) ∧
  q s (i+1) (j+1) =
    (if extra s i = 1 then x s i j else x s i (j+1)) +
    if used s i = 1 then y s i j else y s i (j+1)

instance (s : Bool) (i : Nat) : Decidable (start s i) := by unfold start; infer_instance
instance (s : Bool) (i j : Nat) : Decidable (link s i j) := by unfold link; infer_instance

def certified (s : Bool) := allBelow 40 fun i =>
  decide (start s i) && allBelow 59 fun j => decide (link s i j)

theorem tables (s : Bool) : certified s = true := by cases s <;> decide +kernel

theorem radial_same (s : Bool) (j d : Nat) :
    radial s (radial s j+d) = radial s (j+d) := by
  cases s <;> simp only [radial,Bool.false_eq_true,ite_true,ite_false] <;>
    split <;> split <;> first | omega | (split <;> omega)

theorem turn (s : Bool) (i d j : Nat) : word s (i%40+d) j = word s (i+d) j := by
  unfold word
  rw [show (i%40+d)%10 = (i+d)%10 by omega,show (i%40+d)%8 = (i+d)%8 by omega]

theorem inward (s : Bool) (i j d : Nat) :
    word s i (radial s j+d) = word s i (j+d) := by
  unfold word
  rw [radial_same]

theorem periodic (s : Bool) (i : Nat) :
    growth (i%40) = growth i ∧ extra s (i%40) = extra s i := by
  unfold growth extra
  rw [show i%40%10 = i%10 by omega]
  exact ⟨by omega,rfl⟩

theorem initial (s : Bool) (i : Nat) : start s i := by
  have t := every (tables s) (i:=i%40) (by omega)
  rw [Bool.and_eq_true] at t
  have a := of_decide_eq_true t.1
  have z (j : Nat) : word s (i%40) j = word s i j := turn s i 0 j
  simp only [start,used,x,y,h,l,q,turn,z,(periodic s i).1,(periodic s i).2] at a
  exact a

theorem atCell (s : Bool) (i j : Nat) : link s i j := by
  have t := every (tables s) (i:=i%40) (by omega)
  rw [Bool.and_eq_true] at t
  have b : radial s j < 59 := by
    unfold radial
    split <;> split <;> omega
  have a := of_decide_eq_true (every t.2 b)
  have z (u : Nat) : word s (i%40) u = word s i u := turn s i 0 u
  have r (u : Nat) : word s u (radial s j) = word s u j := inward s u j 0
  simp only [Nat.add_assoc,link,used,x,y,h,l,q,turn,z,inward,r,(periodic s i).1,(periodic s i).2] at a
  exact a

theorem stepCost (i : Nat) : used true i ≤ 1 := by
  unfold used extra growth
  simp only [Bool.true_and,beq_iff_eq]
  split <;> omega

theorem firstSum (i : Nat) (p : i % 10 = 9) : q true i 0 = 9 := by
  have z : q true i 0 = q true 9 0 := by simp [q,word,p]
  rw [z]
  decide +kernel

#print axioms initial
#print axioms atCell
end Guard.Budget.Pattern

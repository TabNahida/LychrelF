import FrontierCount

namespace Frontier
open Half
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000

def Table (block : List Page) (a b c d e f g h i j : Nat) : Prop :=
  total false 1 block=a ∧ total false 2 block=b ∧ total false 3 block=c ∧
  total false 4 block=d ∧ total false 5 block=e ∧ total true 1 block=f ∧
  total true 2 block=g ∧ total true 3 block=h ∧ total true 4 block=i ∧ total true 5 block=j
instance (block : List Page) (a b c d e f g h i j : Nat) :
    Decidable (Table block a b c d e f g h i j) := by unfold Table;infer_instance

theorem totalAdd (s : Bool) (j : Nat) (l r : List Page) :
    total s j (l++r)=total s j l+total s j r := by
  induction l with
  | nil => simp [total]
  | cons b l ih => simp only [List.cons_append,total,ih,Nat.add_assoc]

theorem Table.plus {l r : List Page} {a b c d e f g h i j u v w x y z o p q t : Nat}
    (h₁ : Table l a b c d e f g h i j) (h₂ : Table r u v w x y z o p q t) :
    Table (l++r) (a+u) (b+v) (c+w) (d+x) (e+y) (f+z) (g+o) (h+p) (i+q) (j+t) := by
  unfold Table at *
  simp only [totalAdd]
  omega

theorem Table.counts {l : List Page} {a b c d e f g h i j size : Nat}
    (v : Table l a b c d e f g h i j) (u : good 1 l) (n : len l=size) :
    count false 1 size=term a b c d e ∧ count true 1 size=term f g h i j := by
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := v
  rw [← n,tally true (by decide) u,tally false (by decide) u,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]
  exact ⟨rfl,rfl⟩

end Frontier

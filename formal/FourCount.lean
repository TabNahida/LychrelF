import FourTail

/-! Count tight gaps, including both incomplete ends of a finite walk. -/
namespace FourPair
open EndpointGrowth DyadicGap
set_option maxHeartbeats 1800000
variable {b t m n g k r : Nat} {X Y Z U V W : Rim}

def credit (X : Rim) := if 2≤X.s then 1 else 0

theorem Strip.limit (a : Strip b X Z t) (band : Region b r) :
    t+credit X ≤ r+3 := by
  have total := band.exactB
  have e := a.gap
  have both : 0<X.s ∧ Z.s<2*b := by cases a; unfold Valid at *;omega
  unfold credit
  split
  · rename_i two
    have := e.gap.time (k:=1) (m:=r+4) (by rw [Nat.pow_add];omega) two
    omega
  · have := e.gap.time (k:=0) (m:=r+4) (by rw [Nat.pow_add];omega) both.1
    omega

theorem Block.cost (w : Block b X Y t) (band : Region b r) :
    t+1+credit X ≤ r+3+credit Y := by
  obtain ⟨Z,a,j⟩ := w
  have lim := a.limit band
  have jump := j.rise.1
  unfold Jump at jump
  have total := band.exactB
  have size := band.size
  have start := a.gap
  by_cases large : 2≤Y.s
  · rw [show credit Y=1 by simp [credit,large]]
    omega
  have zs : Z.s=b := by omega
  have pos : 0<X.s := by cases a;unfold Valid at *;omega
  have low := start.gap.range.1
  unfold credit
  split
  · rename_i two
    have := start.gap.time (k:=1) (m:=r+3) (by rw [Nat.pow_add];omega) two
    omega
  · have := start.gap.time (k:=0) (m:=r+3) (by rw [Nat.pow_add];omega) pos
    omega

def Best (b r : Nat) (X Y : Rim) :=
  ∃ t, Block b X Y t ∧ t+1+credit X=r+3+credit Y

theorem Best.reset (h : Best b r X Y) : Y.q<b+Y.s := by
  obtain ⟨_,w,_⟩ := h
  exact w.ends.2.2

theorem Best.small (h : Best b r X Y) (band : Region b r) : X.s<4 := by
  obtain ⟨t,⟨Z,a,j⟩,eq⟩ := h
  have jump := j.rise.1
  have total := band.exactB
  have size := band.size
  unfold Jump at jump
  apply Nat.lt_of_not_le
  intro large
  have s := Nat.le_trans (Nat.mul_le_mul_right (2^t) large) a.gap.gap.range.1
  have cx : credit X=1 := by simp [credit,show 2≤X.s by omega]
  rw [cx] at eq
  unfold credit at eq
  split at eq
  · rw [show t=r+2 by omega,Nat.pow_add] at s
    omega
  · rw [show t=r+1 by omega,Nat.pow_add] at s
    omega

theorem Best.unit (h : Best b r X Y) (next : Best b r Y Z) (band : Region b r) :
    Y.s=1 := by
  have cap := next.small band
  obtain ⟨t,⟨W,a,j⟩,eq⟩ := h
  have jump := j.rise.1
  have total := band.exactB
  have size := band.size
  have pos : 0<X.s := by cases a;unfold Valid at *;omega
  unfold Jump at jump
  by_cases big : 2≤Y.s
  · rw [show credit Y=1 by simp [credit,big]] at eq
    unfold credit at eq
    split at eq
    · rename_i two
      have s := Nat.le_trans (Nat.mul_le_mul_right (2^t) two) a.gap.gap.range.1
      rw [show t=r+2 by omega,Nat.pow_add] at s
      omega
    · have s := Nat.le_trans (Nat.mul_le_mul_right (2^t) pos) a.gap.gap.range.1
      rw [show t=r+3 by omega,Nat.pow_add] at s
      omega
  · omega

theorem firstStep {x z : Ends} (a : Run b x z (t+1)) :
    ∃ y, Flat b x y ∧ Run b y z t := by
  cases a with
  | step e next => exact ⟨_,e,next⟩

theorem Best.frame (h : Best b r X Y) (band : Region b r)
    (reset : X.q<b+X.s) (sx : X.s=1) (sy : Y.s=1) :
    Block b X Y (r+2) ∧ X.q+1=b := by
  obtain ⟨t,a,eq⟩ := h
  simp only [credit,sx,sy] at eq
  have te : t=r+2 := by simp at eq;omega
  subst t
  refine ⟨a,?_⟩
  obtain ⟨Z,w,j⟩ := a
  have jump := j.rise.1
  have total := band.exactB
  have size := band.size
  have zs : Z.s=b := by unfold Jump at jump;omega
  have gap := w.gap
  have key := (gap.topHalf reset (by rw [sx,Nat.pow_add _ r 2,Nat.pow_add _ r 1];omega)).1
  by_cases high : b≤X.q
  · obtain ⟨y,e,tail⟩ := firstStep gap
    have q := e.1
    unfold Quiet at q
    have last := tail.gap.low (by omega)
    rw [show y.s=3 by omega,Nat.pow_add] at last
    omega
  · omega

theorem Best.link (a : Best b r X Y) (c : Best b r Y Z)
    (d : Best b r Z U) (e : Best b r U V) (band : Region b r) : Link b r Y Z := by
  have y := a.unit c band
  have z := c.unit d band
  have u := d.unit e band
  have first := c.frame band a.reset y z
  have last := d.frame band c.reset z u
  exact ⟨first.1, ⟨y,first.2⟩,⟨z,last.2⟩⟩

/-- The first r+2 quiet steps force a lower bound on the third
deficit even when the next reset leaves the preferred frame. -/
theorem Block.early (w : Block b X Y (r+2)) (band : Region b r)
    (start : X.s=1 ∧ X.q+1=b) (sy : Y.s=1) :
    X.u+8≤2*b ∧ (2*b≤X.u+16 ∨ Y.q+1=b) := by
  obtain ⟨Z,g,e⟩ := w
  have hb := band.size
  have total := band.exactB
  have zs : Z.s=b := by have := e.rise.1;unfold Jump at this;omega
  cases g with
  | make A H D I J K M v _ _ s q u _ =>
    rw [start.1,Nat.one_mul,Nat.pow_add] at s
    obtain ⟨rfl,q'⟩ := q.secondCases start.2 (by omega) hb.2
    have cu := u.early band (by omega) (by unfold Valid at v;omega)
    have := (e.rise.2 sy).2 (by omega)
    omega

theorem Best.headBound (h : Best b r X Y) (band : Region b r)
    (start : X.s=1 ∧ X.q+1=b) : X.u+8≤2*b := by
  obtain ⟨t,w,eq⟩ := h
  have size := band.size
  have total := band.exactB
  have pos := w.ends.2.1.1
  rw [show credit X=0 by simp [credit,start.1]] at eq
  unfold credit at eq
  split at eq
  · have te : t=r+3 := by omega
    subst t
    obtain ⟨Z,g,_⟩ := w
    cases g with
    | make A H D I J K M _ valid _ s q u _ =>
      apply Nat.le_of_not_lt
      intro bad
      have := q.long u start.2 band bad
      rw [start.1,Nat.one_mul,Nat.pow_add] at s
      unfold Valid at valid
      omega
  · have te : t=r+2 := by omega
    subst t
    exact (w.early band start (by omega)).1

theorem Best.beforeLast (h : Best b r X Y) (next : Best b r Y Z)
    (band : Region b r) (start : X.s=1 ∧ X.q+1=b) :
    X.u+8≤2*b ∧ 2*b≤X.u+16 := by
  have sy := h.unit next band
  have w := (h.frame band (by omega) start.1 sy).1
  have e := w.early band start sy
  refine ⟨e.1,?_⟩
  rcases e.2 with done|framed
  · exact done
  · have := Link.window (X:=X) (Y:=Y) ⟨w,start,sy,framed⟩ band
      (next.headBound band ⟨sy,framed⟩)
    omega

theorem noSix {S T : Rim} (band : Region b r)
    (a : Best b r S T) (c : Best b r T U) (d : Best b r U V)
    (e : Best b r V W) (f : Best b r W X) (g : Best b r X Y) : False := by
  have l := a.link c d e band
  have m := c.link d e f band
  have n := d.link e f g band
  have cap := f.beforeLast g band n.finish
  have lo := n.lower band
  have hi := n.window band cap.1
  have tu := m.tight band lo hi
  have tt := l.tight band (m.lower band) (m.window band lo)
  obtain ⟨_,⟨_,_,rise⟩,_⟩ := a
  have left := rise.arrive band l.start tt
  have mark := l.mark band tu
  have low : b≤U.v+11 := by have := mark.1;omega
  have ready := m.ready band lo hi low
  have eight := ((mark.2 left).2 ready).2
  have depart := m.depart band lo hi eight low
  exact n.stop band cap.1 cap.2 depart.1 depart.2.1 depart.2.2

inductive Streak (b r : Nat) : Rim → Nat → Prop
  | nil (X : Rim) : Streak b r X 0
  | add {X Y : Rim} {k : Nat} : Streak b r X k → Best b r X Y → Streak b r Y (k+1)

theorem Streak.pop (a : Streak b r Y (k+1)) : ∃ X, Streak b r X k ∧ Best b r X Y := by
  cases a with
  | add u v => exact ⟨_,u,v⟩

theorem Streak.short (w : Streak b r Y k) (band : Region b r) : k≤5 := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 6≤k by omega)
  rw [show k=m+6 by omega] at w
  obtain ⟨_,w,f⟩ := w.pop
  obtain ⟨_,w,e⟩ := w.pop
  obtain ⟨_,w,d⟩ := w.pop
  obtain ⟨_,w,c⟩ := w.pop
  obtain ⟨_,w,b'⟩ := w.pop
  obtain ⟨_,_,a⟩ := w.pop
  exact noSix band a b' c d e f

inductive Batch (b : Nat) : Rim → Nat → Nat → Prop
  | nil (x : Rim) : Batch b x 0 0
  | add {x y : Rim} {t m g : Nat} :
      Batch b x t g → Block b x y m → Batch b y (t+m+1) (g+1)

def Walk4 (b : Nat) (z : Rim) (n g : Nat) : Prop :=
  ∃ x t m, Batch b x t g ∧ Strip b x z m ∧ n=t+m

theorem Walk4.empty (v : Valid b X) : Walk4 b X 0 0 :=
  ⟨_,_,_,.nil X,Strip.empty v,rfl⟩

theorem Walk4.stable (w : Walk4 b X t g) (e : Stable b X Y) : Walk4 b Y (t+1) g := by
  obtain ⟨x,m,n,a,s,eq⟩ := w
  exact ⟨x,m,n+1,a,s.snoc e,by omega⟩

theorem Walk4.more (w : Walk4 b X t g) (e : Increase b X Y) :
    Walk4 b Y (t+1) (g+1) := by
  obtain ⟨x,m,n,a,s,eq⟩ := w
  have v : Valid b Y := by cases e;assumption
  exact ⟨Y,m+n+1,0,.add a ⟨X,s,e⟩,.empty v,by omega⟩

theorem Batch.bound (w : Batch b X t g) (band : Region b r) :
    ∃ k, Streak b r X k ∧
      6*t+g≤(6*r+18)*g+6*credit X+k := by
  induction w with
  | nil => exact ⟨0,.nil _,by omega⟩
  | @add X Y t m g _ edge ih =>
    obtain ⟨k,s,ts⟩ := ih
    have cap := s.short band
    have cost := edge.cost band
    by_cases best : m+1+credit X=r+3+credit Y
    · exact ⟨k+1,.add s ⟨m,edge,best⟩,by rw [Nat.mul_succ (6*r+18) g];omega⟩
    · exact ⟨0,.nil _,by rw [Nat.mul_succ (6*r+18) g];omega⟩

theorem Walk4.finite (w : Walk4 b Z n g) (band : Region b r) :
    6*n ≤ (6*r+17)*g+(6*r+23) := by
  obtain ⟨x,t,m,a,s,eq⟩ := w
  obtain ⟨k,st,ts⟩ := a.bound band
  have cap := st.short band
  have last := s.limit band
  rw [Nat.add_mul] at ts ⊢
  omega
end FourPair

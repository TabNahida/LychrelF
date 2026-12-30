import SeamBarrier

namespace DecimalSeam.Six
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open DecimalExtension (Sheet cell warning)

/-- In each row, six sums in base 19 (the first sum most significant),
then seven base-32 gate labels (first gate least significant). -/
def rows : Bool → List (Nat × Nat)
  | false =>
    [(38254304,2248245344),
     (27110433,22891683049),
     (8793666,1075940355),
     (19871740,9274399432),
     (23393720,101711938),
     (46848812,24982116086),
     (44362692,3224374305),
     (41686019,101745697),
     (36326159,11553713640),
     (15956781,3254847554),
     (31913543,13306023273),
     (13784601,103842819),
     (29914811,3221323872),
     (10431635,2251294786),
     (20862739,22728170199),
     (44242059,69307425),
     (41376868,3224472608),
     (33166794,1107296352),
     (17006891,7689391703),
     (38883672,69274657),
     (30728323,13093097846),
     (28631635,69305377),
     (10217751,21690460633),
     (35513097,70254688),
     (21695925,1073843203),
     (45676429,9817578222),
     (34527067,2249229344),
     (19532155,2249229315),
     (41410089,22165304950),
     (38640979,16551945783),
     (38198616,4909783599),
     (29131785,3223421984),
     (8741950,3254782979),
     (19839767,2248149058),
     (39682765,1107296352),
     (30038833,15326783844),
     (5685945,17439179091),
     (23249318,19572347672),
     (46754257,70353953),
     (46459404,1076988961),
     (45807966,1108378657),
     (44570052,15542196966),
     (23457884,4838351632),
     (37073005,3223424032),
     (24562659,3254881313),
     (2018048,69307395),
     (6320505,2217839619),
     (14921827,19767892568),
     (37995317,3224469600),
     (26588885,7206026468),
     (819801,100665411),
     (4118933,25204927762),
     (17889103,3223390275)]
  | true =>
    [(38254304,2248245344),
     (27110433,22891683049),
     (8793666,1075940355),
     (19871740,9274399432),
     (23393720,101711938),
     (46848812,24982116086),
     (44362692,3224374305),
     (41686019,101745697),
     (36326159,11553713640),
     (15956781,3254847554),
     (31913543,13306023273),
     (13784601,103842819),
     (29914811,3221323872),
     (10431635,2251294786),
     (20862739,22728170199),
     (44242059,69307425),
     (41376868,3224472608),
     (33166794,1107296352),
     (17006891,7689391703),
     (38883672,69274657),
     (30728323,13093097846),
     (28631635,69305377),
     (10217751,21690460633),
     (35513097,70254688),
     (21695925,1073843203),
     (45676429,9817578222),
     (34527067,2249229344),
     (19532155,2249229315),
     (41410089,22165304950),
     (38640979,16551945783),
     (38198616,4909783599),
     (29131785,3223421984),
     (8741950,3254782979),
     (19839767,2248149058),
     (39682765,1107296352),
     (30038833,15326783844),
     (5685945,17439179091),
     (23249318,19572347672),
     (46754257,70353953),
     (46459404,1076988961),
     (45807966,1108378657),
     (44570052,15542196966),
     (23457884,4838351632),
     (37073005,1075940384),
     (24562660,3254881313),
     (2018050,69307395),
     (6320509,70355971),
     (14921836,18694150744),
     (37995317,3224469600),
     (26588885,7206026468),
     (819801,100665411),
     (4118933,25204927762),
     (17889103,3223390275)]

def atRow (b : Bool) (t : Nat) := (rows b)[t]?.getD (0,0)
def Q (b : Bool) (t j : Nat) := (atRow b t).1/19^(5-j)%19
def G (b : Bool) (t j : Nat) := gate ((atRow b t).2/32^j%32)
def D (t : Nat) := radix (code t)

def strip (f : Nat → Bool) : Sheet where
  D t := D (t%53)
  G t := G (f (t/53)) (t%53)
  Q t := Q (f (t/53)) (t%53)

def accepts (d : Nat) (g h : Gate) (x y : Nat) :=
  let l := x+g.c-10*h.c
  let u := y-l
  (d=1 ∨ d=10) ∧ g.good d ∧ h.good d ∧ Cell d g h x u l ∧ y=u+l

instance (d : Nat) (g h : Gate) (x y : Nat) : Decidable (accepts d g h x y) := by
  simp only [accepts,Gate.good,Cell]
  infer_instance

def follow (b : Bool) (t j : Nat) :=
  accepts (D t) (G b t j) (G b t (j+1)) (Q b t j) (Q b ((t+1)%53) j)

instance (b : Bool) (t j : Nat) : Decidable (follow b t j) := by
  unfold follow
  infer_instance

def cycle (b : Bool) :=
  (List.range 53).all fun t =>
    decide (G b t 0=gate (code t)) &&
    (List.range 7).any (fun j => decide (¬DecimalSignal.Aligned (D t) (G b t j))) &&
    (List.range 6).all (fun j => decide (follow b t j))

theorem checked (b : Bool) : cycle b=true := by
  cases b <;> decide +kernel

theorem row {b : Bool} (h : t<53) :
    G b t 0=gate (code t) ∧
    (∃ j, j≤6 ∧ ¬DecimalSignal.Aligned (D t) (G b t j)) ∧
    ∀ j, j<6 → follow b t j := by
  have e := List.all_eq_true.mp (checked b) t (List.mem_range.mpr h)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,
    List.all_eq_true] at e
  obtain ⟨j,k,u⟩ := e.1.2
  exact ⟨e.1.1,⟨j,by omega,u⟩,e.2⟩

theorem join (b c : Bool) : Q b 0=Q c 0 := by
  have e : (atRow b 0).1=(atRow c 0).1 := by cases b <;> cases c <;> decide +kernel
  funext j
  rw [Q,Q,e]

variable {f g : Nat → Bool}

theorem join_step (f : Nat → Bool) (t j : Nat) :
    (strip f).Q (t+1) j=Q (f (t/53)) ((t%53+1)%53) j := by
  change Q (f ((t+1)/53)) ((t+1)%53) j=_
  rw [show (t+1)%53=(t%53+1)%53 by omega]
  by_cases a : (t%53+1)%53=0
  · rw [a,join (f ((t+1)/53)) (f (t/53))]
  rw [show (t+1)/53=t/53 by omega]

theorem stack (f : Nat → Bool) (t : Nat) :
    letter (strip f) t 0 (code t) ∧
    (∀ j, j<6 → cell (strip f) t j) ∧
    ∃ j, j≤6 ∧ warning (strip f) t j := by
  have a := row (b:=f (t/53)) (show t%53<53 by omega)
  have e : code (t%53)=code t := by rw [code,code,Nat.mod_mod]
  refine ⟨⟨congrArg radix e,a.1.trans (congrArg gate e)⟩,?_,a.2.1⟩
  intro j h
  obtain ⟨m,c,w,s,b⟩ := a.2.2 j h
  unfold cell
  rw [join_step]
  exact ⟨m,c,w,_,_,s,b⟩

/-- One reading on the far boundary recovers each independently chosen bit. -/
theorem bit (f : Nat → Bool) (i : Nat) :
    (strip f).G (53*i+43) 6=gate 1 ↔ f i=true := by
  change G (f ((53*i+43)/53)) ((53*i+43)%53) 6=gate 1 ↔ f i=true
  rw [show (53*i+43)/53=i by omega,show (53*i+43)%53=43 by omega]
  cases f i <;> decide +kernel

theorem injective (h : ∀ t, (strip f).G t 6=(strip g).G t 6) : f=g := by
  funext i
  have e := bit f i
  rw [h,bit g] at e
  exact Bool.eq_iff_iff.mpr e.symm

end DecimalSeam.Six

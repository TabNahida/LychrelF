import BlockedFiber

/-! The two input parities of the 18-pair construction in base 26.
Each entrance reaches the same four-step family. -/
namespace Alternating26
open Coded PowerBases RunCertificate BlockedFiber
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem hb : 1 < 26 := by decide

def main : Row := ⟨8, 3, 4, 2, 15203053592, 25, 443827, 0, 4079821041⟩
def rest : List Row := [
  ⟨8, 3, 4, 2, 201655821159, 0, 119528, 25, 102443698108⟩,
  ⟨8, 3, 5, 3, 15203053592, 25, 11664107, 0, 4079821041⟩,
  ⟨8, 3, 5, 3, 201655821159, 0, 5998238, 25, 102443698108⟩]

theorem valid : chain 26 1 main main rest = true := by decide +kernel

namespace Even
def start : Frame := ⟨[25,2,20,11,4,15,19,13,3,18,7,25,25,25,0,25,0,25,25,25,16,19,6,6,25,25], [6,20,21,6],
  [0,13,0,0,0,0,25,0,25,0,12,0,25,0,25,0,0,0,12,19,16,5,10,20,2,24],true⟩
def center : Word 26 := asWord hb []
def inner : List Nat := [12,41]
def mass : Nat := 689089166900816281600000
def input : Row := ⟨26, 5, 4, 2, 5944714836753122999133101280002311259, 25, 119528, 0, 118386934194031296564761585896574908⟩
def path : List Row := [
  ⟨26, 5, 5, 3, 448178573465229525619940585849668242, 25, 11664107, 0, 111472803149299875106692686309299441⟩,
  ⟨26, 5, 5, 3, 5944714836753284467689772227051236259, 0, 5998238, 25, 3018871832770093117972593531379243708⟩,
  ⟨26, 5, 6, 3, 448178573465405027398984209716320892, 25, 308573902, 0, 118383925781649512979409450044281841⟩,
  ⟨26, 5, 6, 3, 5944714836756849063108870721433523009, 0, 3107753, 25, 2959941905109680189270800255064664508⟩,
  ⟨26, 5, 7, 3, 448178573465635682813535848671067267, 25, 8026161182, 0, 174869506555462567144246803449841⟩,
  ⟨26, 5, 7, 3, 5944714836764207167588490849817009684, 0, 155954213, 25, 6151398103530159821483779628478859708⟩]
theorem entrance : chain 26 20 main input path = true := by decide +kernel

theorem blocked26 : AncestorCut.blocked 26 (outerSums start) = true := by decide +kernel

theorem ok : start.ok 26 := by
  simp [Frame.ok,allowed,start]
  decide +kernel

theorem safe (k : Nat) : Lychrel hb (start.num 26 k) := by
  rw [BlockedFiber.castRow hb (p:=input) ok k (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl rfl rfl rfl]
  exact BlockedFiber.route hb (RunCertificate.legal valid) entrance k (checked hb valid _)

theorem exactCount (k : Nat) :
    census hb (56+2*k) (mass*26^k) (Middle.next 26 (start.num 26 k)) := by
  have core : RootCount.Joined (asWord hb start.z) center inner := by
    unfold RootCount.Joined
    decide +kernel
  exact whole hb ok rfl core (by decide +kernel) (q:=49)
    (ps:=(outerSums start).tail) rfl (by decide) (by decide)
    blocked26 (by decide +kernel) k (safe k)

end Even

namespace Odd
def start : Frame := ⟨[25,2,20,11,4,15,19,13,3,18,7,25,25,25,0,25,0,25,25,25,16,19,6,6,25,25], [13,3,7,3,12],
  [0,13,0,0,0,0,25,0,25,0,12,0,25,0,25,0,0,0,12,19,16,5,10,20,2,24],true⟩
def center : Word 26 := asWord hb [7]
def inner : List Nat := [25,6]
def mass : Nat := 964724833661142794240000
def input : Row := ⟨26, 5, 5, 3, 5944714836753122999133101280002311259, 25, 5998238, 0, 118386934194031296564761585896574908⟩
def path : List Row := [
  ⟨26, 5, 6, 3, 448178573465229525619940585849668242, 25, 308573902, 0, 111472803149299875106692686309299441⟩,
  ⟨26, 5, 6, 3, 5944714836753284467689772227051236259, 0, 3107753, 25, 3018871832770093117972593531379243708⟩,
  ⟨26, 5, 7, 3, 448178573465405027398984209716320892, 25, 8026161182, 0, 118383925781649512979409450044281841⟩,
  ⟨26, 5, 7, 3, 5944714836756849063108870721433523009, 0, 155954213, 25, 2959941905109680189270800255064664508⟩,
  ⟨26, 5, 8, 3, 448178573465635682813535848671067267, 25, 208818175852, 0, 174869506555462567144246803449841⟩,
  ⟨26, 5, 8, 3, 5944714836764207167588490849817009684, 0, 80801603, 25, 6151398103530159821483779628478859708⟩,
  ⟨26, 5, 9, 4, 448178573466201757841557281176813567, 25, 5429356805132, 0, 4079821041⟩,
  ⟨26, 5, 9, 4, 5944714836748923141831912172161859584, 0, 4054809563, 25, 6156119580207157310796674182016837308⟩]
theorem entrance : chain 26 21 main input path = true := by decide +kernel

theorem ok : start.ok 26 := by
  simp [Frame.ok,allowed,start]
  decide +kernel

theorem safe (k : Nat) : Lychrel hb (start.num 26 k) := by
  rw [BlockedFiber.castRow hb (p:=input) ok k (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl rfl rfl rfl]
  exact BlockedFiber.route hb (RunCertificate.legal valid) entrance k (checked hb valid _)

theorem exactCount (k : Nat) :
    census hb (57+2*k) (mass*26^k) (Middle.next 26 (start.num 26 k)) := by
  have core : RootCount.Joined (asWord hb start.z) center inner := by
    unfold RootCount.Joined
    decide +kernel
  exact whole hb ok rfl core (by decide +kernel) (q:=49)
    (ps:=(outerSums start).tail) rfl (by decide) (by decide)
    Even.blocked26 (by decide +kernel) k (safe k)

end Odd


theorem every (D : Nat) (h : 56 ≤ D) :
    ∃ y, census hb D
      ((if D%2 = 0 then 689089166900816281600000 else 964724833661142794240000)
        * 26^((D-56)/2)) y := by
  by_cases even : D%2 = 0
  · simp only [even, ↓reduceIte]
    have ok := Even.exactCount ((D-56)/2)
    rw [show 56 + 2*((D-56)/2) = D by omega] at ok
    exact ⟨_,ok⟩
  · simp only [even, ↓reduceIte]
    have ok := Odd.exactCount ((D-56)/2)
    rw [show 57 + 2*((D-56)/2) = D by omega] at ok
    exact ⟨_,ok⟩

theorem example56 :
    census hb 56 689089166900816281600000
      32781202231745460560083702393176608680112217023851733071485238186420660521473265 := by
  have y : Middle.next 26 (Even.start.num 26 0) =
      32781202231745460560083702393176608680112217023851733071485238186420660521473265 := by
    decide +kernel
  rw [← y]
  exact Even.exactCount 0

#print axioms every
#print axioms example56
end Alternating26

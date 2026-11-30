import Seven257Oracle
import Seven257Oc1f1c98368
import Seven257Oc1f1c98372

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s392 : S := (192,[3,3,13,31,73,127],21)
theorem h392 : Closed CapacityOracle.transition s392 := by
  apply certify 22 _ [s275,s274,s289,s291] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h275,h274,h289,h291⟩

def s393 : S := (253952,[3,9343,12241,13183,16381,253951],70)
theorem h393 : Closed CapacityOracle.transition s393 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s394 : S := (4194272,[3,31,9343,12241,13183,16381,524287,4194271],98)
theorem h394 : Closed CapacityOracle.transition s394 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s395 : S := (16382,[3,31,9343,12241,13183,16381],57)
theorem h395 : Closed CapacityOracle.transition s395 := by
  apply certify 16 _ [s393,s394] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h393,h394⟩

end CapacityFrontier

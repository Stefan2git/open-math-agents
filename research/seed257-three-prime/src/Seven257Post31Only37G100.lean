import Seven257Restricted
import Seven257Post31Only37G98
import Seven257Post31Only37G99
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s300 : S := (507902,[73,103,49141,97927,131071,262111,507901],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h300 : ¬Seed257Restricted.possible {37,61} s300 := by
  apply Seed257Restricted.cut {37,61} 13 0x3fc28e03a0c4a4a21a729a0ce2893c4ffc00e3e028a3028a0e80038ca138887ca60c0 _ [] (by decide +kernel)
  simp

def s301 : S := (262112,[73,103,49141,97927,131071,253951,262111],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h301 : ¬Seed257Restricted.possible {37,61} s301 := by
  apply Seed257Restricted.cut {37,61} 16 0xfe933038a18ce20e31e3482928889830f838c7e0a24c298da4e0a080a730c0 _ [s296,s299,s300] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h296,h299,h300⟩

def s302 : S := (4194272,[49141,97927,240607,253951,524287,2096893,4194271],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h302 : ¬Seed257Restricted.possible {37,61} s302 := by
  apply Seed257Restricted.cut {37,61} 12 0x389a4cfca00e38cce30e328038cca0e0e30e200e38e0a2303a0a0a230388a00e32828288c293880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37

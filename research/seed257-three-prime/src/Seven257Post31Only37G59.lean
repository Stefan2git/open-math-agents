import Seven257Restricted
import Seven257Post31Only37G58
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s177 : S := (3405824,[3,73,1663,16381,131071,507901,776221,1048573],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h177 : ¬Seed257Restricted.possible {37,61} s177 := by
  apply Seed257Restricted.cut {37,61} 16 0x389a0e682a628280f00e289c3e1f4a639ce078d9e8038a32800e783e83a0a40a668c0a8280e300028da6800 _ [s175,s174] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h175,h174⟩

def s178 : S := (776222,[3,73,1663,16381,131071,507901,524287,776221],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h178 : ¬Seed257Restricted.possible {37,61} s178 := by
  apply Seed257Restricted.cut {37,61} 17 0x2e380e3789a23838a01a40e332929f3a13ce728332da00e892a1f80f828000f838da38e04003e0f810 _ [s177,s176] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h177,h176⟩

def s179 : S := (776222,[73,1663,131071,253951,393143,524287,776221],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h179 : ¬Seed257Restricted.possible {37,61} s179 := by
  apply Seed257Restricted.cut {37,61} 11 0x388f30b829ce00f287290a669c380a6338384a220a69e0a202893828c881 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37

import Seven257Restricted
import Seven257Post31BothG86
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s261 : S := (3145722,[3,61,24571,131071,524287,1948861,2096893],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h261 : ¬Seed257Restricted.possible {37,61} s261 := by
  apply Seed257Restricted.cut {37,61} 16 0xa6933e0e2278ccc9830388e0288839ce0a6280e62838c388e00a3880e82800e3228e0a02a200 _ [s260] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h260

def s262 : S := (4194272,[3,61,24571,131071,1048447,1048573,1948861],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h262 : ¬Seed257Restricted.possible {37,61} s262 := by
  apply Seed257Restricted.cut {37,61} 17 0x29fa42939336939e620a220a1e3733888c930e30e2224a0a1a4e628693868287282800 _ [] (by decide +kernel)
  simp

def s263 : S := (1948862,[3,61,24571,131071,974431,1048447,1048573],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h263 : ¬Seed257Restricted.possible {37,61} s263 := by
  apply Seed257Restricted.cut {37,61} 11 0x38caa02a02b0b01fa680f40a222882633b380ccce2882800eb02b04 _ [] (by decide +kernel)
  simp

end Seven257Post31Both

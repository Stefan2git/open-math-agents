import Seven257Restricted
import Seven257Post31BothG85
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s258 : S := (196584,[3,37,61,823,8191,24571],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h258 : ¬Seed257Restricted.possible {37,61} s258 := by
  apply Seed257Restricted.cut {37,61} 16 0xe838c8398c8a202ca220e222880a2279329ca4a02e320888e02838a0c800a2238a22a208a82000 _ [s257] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h257

def s259 : S := (7995392,[3,61,24571,524287,2096893,4194271,7795441],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h259 : ¬Seed257Restricted.possible {37,61} s259 := by
  apply Seed257Restricted.cut {37,61} 11 0x3e838c63ce00b8a02a68a00e288029a262b1280f0a223882800 _ [] (by decide +kernel)
  simp

def s260 : S := (4194272,[3,61,24571,524287,2096893,3897721,4194271],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h260 : ¬Seed257Restricted.possible {37,61} s260 := by
  apply Seed257Restricted.cut {37,61} 17 0xf828838ce9339a4e08a63338338ca0a20ca8a20302a000aa00a203e80e298c2ac4a0e0a2200e288e000 _ [s259] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h259

end Seven257Post31Both

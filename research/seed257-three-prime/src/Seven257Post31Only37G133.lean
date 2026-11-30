import Seven257Restricted
import Seven257Post31Only37G132
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s399 : S := (126944,[73,103,3061,8191,49141,126943],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h399 : ¬Seed257Restricted.possible {37,61} s399 := by
  apply Seed257Restricted.cut {37,61} 14 0xe3387e0e30cc299cc339a28a2800e38a302a01e2838270ca2320c388c8a22228800 _ [s398] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h398

def s400 : S := (210944,[73,3061,6143,16381,126943,131071,210943],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h400 : ¬Seed257Restricted.possible {37,61} s400 := by
  apply Seed257Restricted.cut {37,61} 15 0x3f8d33e238690e33871ce3800a638e2800e638e2802b01a264c _ [] (by decide +kernel)
  simp

def s401 : S := (126944,[73,103,3061,6143,16381,126943],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h401 : ¬Seed257Restricted.possible {37,61} s401 := by
  apply Seed257Restricted.cut {37,61} 18 0xe92e6280e8028a2806f380e2381ce03e1e3e0a24ce1f30a6932800e28284a60a62608a2240e63232c0 _ [s400] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h400

end Seven257Post31Only37

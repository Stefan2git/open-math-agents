import Seven257Restricted
import Seven257Post31Only37G92
import Seven257Post31Only37G93
import Seven257Post31Only37G108
import Seven257Post31Only37G109
import Seven257Post31Only37G111
import Seven257Post31Only37G114
import Seven257Post31Only37G120
import Seven257Post31Only37G121
import Seven257Post31Only37G122
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s369 : S := (9344,[31,103,6121,6143,8191,9343],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h369 : ¬Seed257Restricted.possible {37,61} s369 := by
  apply Seed257Restricted.cut {37,61} 18 0x38a284a20ce730e2438da0ce0e20a0e320e322880a220e2222888a02803888a0cca2304290 _ [s363,s364,s367,s368] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h363,h364,h367,h368⟩

def s370 : S := (8192,[31,73,103,6121,6143,8191],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h370 : ¬Seed257Restricted.possible {37,61} s370 := by
  apply Seed257Restricted.cut {37,61} 25 0x39e7a130e7a0f8388690e280a34c329ca4a620a40e72800039000 _ [s361,s329,s328,s325,s324,s327,s335,s343,s360,s369] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h361,h329,h328,h325,h324,h327,h335,h343,h360,h369⟩

def s371 : S := (6144,[3,31,73,103,6121],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h371 : ¬Seed257Restricted.possible {37,61} s371 := by
  apply Seed257Restricted.cut {37,61} 16 0x3b8cc90a22282884e0a2789c8c8ca1c39ca000e888a202ba0800 _ [s279,s278] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h279,h278⟩

end Seven257Post31Only37

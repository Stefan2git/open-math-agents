import Seven257Restricted
import Seven257Post31Only37G131
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s396 : S := (1572512,[73,3061,8191,126943,131071,210943,524287,1572511],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h396 : ¬Seed257Restricted.possible {37,61} s396 := by
  apply Seed257Restricted.cut {37,61} 16 0xe338728798a1e9f8e439038a0e0a20e0e1e5ca6000e38ce0a2283800e298a0e0e33828802e801 _ [s395] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h395

def s397 : S := (149504,[73,103,3061,8191,49141,126943,131071],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h397 : ¬Seed257Restricted.possible {37,61} s397 := by
  apply Seed257Restricted.cut {37,61} 14 0xa828288288a032884a663820a220e37a4e224288a038df89ce138ce08d0e22803880e23838282888240 _ [s393,s394,s396] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h393,h394,h396⟩

def s398 : S := (131072,[73,103,3061,8191,49141,126943,131071],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h398 : ¬Seed257Restricted.possible {37,61} s398 := by
  apply Seed257Restricted.cut {37,61} 17 0xe269e3602998a0e62798a0e0a183cce1a4e0cd8a02998a0e20028cb8a00699e320e728288a02828800 _ [s397] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h397

end Seven257Post31Only37

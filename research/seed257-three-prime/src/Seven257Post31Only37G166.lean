import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s498 : S := (783488,[37,1663,6007,7933,16381,131071,524287,783487],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h498 : ¬Seed257Restricted.possible {37,61} s498 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e0e0e0e2388f02b0729a0e34fca00e23f02a04ce3038ca0a20a212980a698298cc0 _ [] (by decide +kernel)
  simp

def s499 : S := (444518,[37,1663,6007,6121,7933,16381,131071],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h499 : ¬Seed257Restricted.possible {37,61} s499 := by
  apply Seed257Restricted.cut {37,61} 17 0xe3688d829838a69a6200f32338730e9838c0e283838690e698298c78dc3828880e228280e230288c0 _ [s498] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h498

def s500 : S := (6008,[37,1663,3061,3967,6007],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h500 : ¬Seed257Restricted.possible {37,61} s500 := by
  apply Seed257Restricted.cut {37,61} 16 0xe63298c3e80a2280e231a4298ca1a4e601f4a4e20a69838c388a0688d288ca20e079288e182928320e0 _ [s499] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h499

end Seven257Post31Only37

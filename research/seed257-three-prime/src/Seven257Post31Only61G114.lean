import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s342 : S := (31981568,[61,607,823,6007,16381,98047,131071,524287],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h342 : ¬Seed257Restricted.possible {37,61} s342 := by
  apply Seed257Restricted.cut {37,61} 13 0x298a31ea0c3e0a2a64e038a880028e82a010e9a280a81aa02c4a40e32862cdc3a00 _ [] (by decide +kernel)
  simp

def s343 : S := (16382,[61,383,607,823,6007,16381],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h343 : ¬Seed257Restricted.possible {37,61} s343 := by
  apply Seed257Restricted.cut {37,61} 16 0xe6dc8a82982a20a0c288d0a8a04e2ca06ce284b1a34c3a234a72ca04f3878e84b0288a3029000e4a4e0 _ [s342] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h342

def s344 : S := (824,[61,383,607,751,823],39)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h344 : ¬Seed257Restricted.possible {37,61} s344 := by
  apply Seed257Restricted.cut {37,61} 20 0xe2769f980a220f387292838939c38c288202898ca08a20a220a03888a0cc38c88a06980a4a2321 _ [s343] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h343

end Seven257Post31Only61

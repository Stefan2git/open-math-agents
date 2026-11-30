import Seven257Restricted
import Seven257Post31Only61G99
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s300 : S := (2147477504,[19,823,1951,6007,6121,16381,67108351,2147477503],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h300 : ¬Seed257Restricted.possible {37,61} s300 := by
  apply Seed257Restricted.cut {37,61} 11 0x28cf6c30ac69f81e2a00edeb0400e2cb03e3828fc07b4389c8f803a81b000 _ [] (by decide +kernel)
  simp

def s301 : S := (1048574,[19,823,1951,6007,6121,16381,131071,1048573],97)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h301 : ¬Seed257Restricted.possible {37,61} s301 := by
  apply Seed257Restricted.cut {37,61} 18 0xa6a0a63384a284ef3cb03e3828a0a3f007a438dc8e2803b1b003e60e0f8ca00003e20a8838e223010 _ [s300] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h300

def s302 : S := (131072,[19,823,1951,6007,6121,16381,131071],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h302 : ¬Seed257Restricted.possible {37,61} s302 := by
  apply Seed257Restricted.cut {37,61} 17 0xf88869ce02889cf8281f0e692c0e3380288a0a22800a24298e10a78dca1c2998a1c2ca61e60a6300 _ [s298,s299,s301] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h298,h299,h301⟩

end Seven257Post31Only61

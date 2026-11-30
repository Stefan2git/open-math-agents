import Seven257Restricted
import Seven257Post31Only61G61
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s186 : S := (1048574,[61,127,151,1663,6007,6143,8191,1048573],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h186 : ¬Seed257Restricted.possible {37,61} s186 := by
  apply Seed257Restricted.cut {37,61} 14 0xe3e80bd8a628029298628a6298a630a4e62a2800ea03b00000 _ [s185] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h185

def s187 : S := (25161728,[61,127,151,1663,6007,6143,524287,1048447],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h187 : ¬Seed257Restricted.possible {37,61} s187 := by
  apply Seed257Restricted.cut {37,61} 9 0x3f0a288a00e82929a628038e82f00a3a0ac003e20a80e8a0a802a282a0000 _ [] (by decide +kernel)
  simp

def s188 : S := (16777184,[61,127,151,1663,6007,6143,524287,1048447],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h188 : ¬Seed257Restricted.possible {37,61} s188 := by
  apply Seed257Restricted.cut {37,61} 14 0xaa629e2a00e83a0003a7a0299b200e39cf42898c82a280a81fb00f83e202e0ce13a0dcca703e80f2a00000 _ [s187] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h187

end Seven257Post31Only61

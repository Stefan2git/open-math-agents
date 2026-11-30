import Seven257Restricted
import Seven257Post31Only37G48
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s147 : S := (9388032,[3,73,191,16381,52813,126943,524287],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h147 : ¬Seed257Restricted.possible {37,61} s147 := by
  apply Seed257Restricted.cut {37,61} 11 0x3a880e82869a88c03a0aa000e82828a00a682c28a0aa00b2a800288a2800 _ [] (by decide +kernel)
  simp

def s148 : S := (126944,[3,73,191,3967,16381,52813],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h148 : ¬Seed257Restricted.possible {37,61} s148 := by
  apply Seed257Restricted.cut {37,61} 13 0xe88a8a038038c3e0a4a20a22830388a20f2a00a3a010a66699c0e3cb2928280a2868c0a02a08e28c30f00 _ [s146] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h146

def s149 : S := (23802,[3,73,191,3301,3967,16381],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h149 : ¬Seed257Restricted.possible {37,61} s149 := by
  apply Seed257Restricted.cut {37,61} 15 0x3bac2a00a82a02a0a003a42e4e884e2890e2800a80388a3831ac82c0a780a6882810e788a0a21a40 _ [s148,s147] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h148,h147⟩

end Seven257Post31Only37

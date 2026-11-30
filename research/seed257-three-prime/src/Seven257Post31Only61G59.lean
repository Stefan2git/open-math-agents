import Seven257Restricted
import Seven257Post31Only61G58
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s177 : S := (1048448,[751,52813,115903,131071,499711,524287,1048447],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h177 : ¬Seed257Restricted.possible {37,61} s177 := by
  apply Seed257Restricted.cut {37,61} 15 0x298e98dca1e3384e3e038d380e780a2303cce360e8398d2983880e30a22820e322029284 _ [] (by decide +kernel)
  simp

def s178 : S := (52814,[61,751,1811,8191,52813],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h178 : ¬Seed257Restricted.possible {37,61} s178 := by
  apply Seed257Restricted.cut {37,61} 21 0xa6e039f0e3230a223203b3388a0a1c3cf32884a60e2038c288a0838c886370ce6332038c8288880 _ [s177] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h177

def s179 : S := (1812,[13,61,127,751,1811],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h179 : ¬Seed257Restricted.possible {37,61} s179 := by
  apply Seed257Restricted.cut {37,61} 16 0x38e0e08e4e2279e2628038ca20289a732888636a209292980a278cc3888a0a200a60390398ce4c88a2823800 _ [s176,s178] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h176,h178⟩

end Seven257Post31Only61

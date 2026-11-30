import Seven257Restricted
import Seven257Post31Only61G38
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s117 : S := (762,[3,13,61,47,127,151],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h117 : ¬Seed257Restricted.possible {37,61} s117 := by
  apply Seed257Restricted.cut {37,61} 19 0xec8298ca08e203c2888e380a8028e0a0a82801a6b80a20e32830a221e24e0a62a20a0288a2c00 _ [s116] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h116

def s118 : S := (6144,[61,751,3301,4831,6143],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h118 : ¬Seed257Restricted.possible {37,61} s118 := by
  apply Seed257Restricted.cut {37,61} 17 0x288a09f60e698828cc29c229288c0f388280a78e0e1e4e08288929298288ce0382880a23828328880e0 _ [] (by decide +kernel)
  simp

def s119 : S := (262112,[61,6007,24571,26407,154591,262111],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h119 : ¬Seed257Restricted.possible {37,61} s119 := by
  apply Seed257Restricted.cut {37,61} 18 0x39a620e237287e2620380e3233cccc298a0288e3069f8c23333828828a206920288838ce1e80a348a20e080 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61

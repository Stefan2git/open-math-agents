import Seven257Restricted
import Seven257Post31Only61G6
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s21 : S := (15584,[487,607,1531,3301,6007,8191],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h21 : ¬Seed257Restricted.possible {37,61} s21 := by
  apply Seed257Restricted.cut {37,61} 15 0xa7839cca039ca60a623380e62828380a22287288ca03a200298c3c299a689293860a224e20e2079c298e080 _ [s20] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h20

def s22 : S := (6008,[487,607,1531,3301,6007],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h22 : ¬Seed257Restricted.possible {37,61} s22 := by
  apply Seed257Restricted.cut {37,61} 18 0xe83839a4e1289293838cf330b83282881e328692984a24a4e376929380a63380e20939c0e2822280 _ [s21] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h21

def s23 : S := (1620632,[13,127,751,12241,15583,19423,131071,524287],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h23 : ¬Seed257Restricted.possible {37,61} s23 := by
  apply Seed257Restricted.cut {37,61} 17 0x398f8298ca38cc28c28c78da328700b8e9298380299a2a003a84029888ca28a02828803929838c0a880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61

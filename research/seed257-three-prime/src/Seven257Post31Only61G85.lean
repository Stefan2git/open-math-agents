import Seven257Restricted
import Seven257Post31Only61G42
import Seven257Post31Only61G43
import Seven257Post31Only61G58
import Seven257Post31Only61G59
import Seven257Post31Only61G79
import Seven257Post31Only61G80
import Seven257Post31Only61G84
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s255 : S := (1664,[61,127,151,563,1663],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h255 : ¬Seed257Restricted.possible {37,61} s255 := by
  apply Seed257Restricted.cut {37,61} 16 0xe622688838ce84b0e882c129be892828c3870e2800e78c3cca828691a4e0e38280028a10e84 _ [s254] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h254

def s256 : S := (564,[3,13,61,47,127,151],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h256 : ¬Seed257Restricted.possible {37,61} s256 := by
  apply Seed257Restricted.cut {37,61} 20 0x39db9f0a1a4a080a8f12820e2300a3398c8ca0ca282830a22880a2388288a200a282a000000 _ [s241,s127,s129,s174,s179,s237,s238,s240] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h241,h127,h129,h174,h179,h237,h238,h240⟩

def s257 : S := (11778,[3,13,47,127,151,487,8191],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h257 : ¬Seed257Restricted.possible {37,61} s257 := by
  apply Seed257Restricted.cut {37,61} 17 0x289b3888933a620a63288c2c22881a4ce2a082803a82aa0000aa0aa8000ea88c0a8aa0002aa000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61

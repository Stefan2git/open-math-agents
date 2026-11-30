import Seven257Restricted
import Seven257Post31Only37G27
import Seven257Post31Only37G42
import Seven257Post31Only37G44
import Seven257Post31Only37G51
import Seven257Post31Only37G85
import Seven257Post31Only37G87
import Seven257Post31Only37G89
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s270 : S := (192,[3,13,31,73,127,191],27)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h270 : ¬Seed257Restricted.possible {37,61} s270 := by
  apply Seed257Restricted.cut {37,61} 19 0x2f8e0a0ca6230a260e0cca028a1a6a00038e0a1e22388e1a48a220e880a3382a028a20a80b8028000000 _ [s134,s83,s127,s133,s155,s257,s262,s269] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h134,h83,h127,h133,h155,h257,h262,h269⟩

def s271 : S := (9344,[103,1531,6143,7933,8191,9343],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h271 : ¬Seed257Restricted.possible {37,61} s271 := by
  apply Seed257Restricted.cut {37,61} 20 0x389e4e70e69282932a0e0a70e6284a64e0a4e6330e30e092888c8939c3888da4e0280e3738298c33880 _ [] (by decide +kernel)
  simp

def s272 : S := (391712,[3,9343,13183,16381,253951,391711],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h272 : ¬Seed257Restricted.possible {37,61} s272 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a783a03e23038da5e2278a4a438c298c8ca32882800e93e4e302893a7380e324f8a48e02a100f9c2c00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37

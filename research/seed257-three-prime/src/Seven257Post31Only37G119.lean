import Seven257Restricted
import Seven257Post31Only37G114
import Seven257Post31Only37G115
import Seven257Post31Only37G116
import Seven257Post31Only37G117
import Seven257Post31Only37G118
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s357 : S := (391712,[73,6143,8191,13183,131071,253951,391711],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h357 : ¬Seed257Restricted.possible {37,61} s357 := by
  apply Seed257Restricted.cut {37,61} 18 0x3fc0e63828a60a4e0a21cce039a0e0a200e78e4f2828ca0c3a4ce380a26dc0e30ce4290e780288a2128830 _ [] (by decide +kernel)
  simp

def s358 : S := (149504,[31,73,6143,8191,12241,13183,131071],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h358 : ¬Seed257Restricted.possible {37,61} s358 := by
  apply Seed257Restricted.cut {37,61} 18 0x3a0f98e0e798e0e1288c02d8e1ca62824e028a1a40e38633800f8323e0328382883838883838cce3302800 _ [s350,s351,s356,s357] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h350,h351,h356,h357⟩

def s359 : S := (131072,[31,73,6143,8191,12241,13183],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h359 : ¬Seed257Restricted.possible {37,61} s359 := by
  apply Seed257Restricted.cut {37,61} 16 0x38e0e70a7f80a293e0c038e30b8288280a73839f338330289e0e3038ce028800288a208a20e20c0 _ [s344,s345] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h344,h345⟩

end Seven257Post31Only37

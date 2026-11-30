import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s285 : S := (6267368,[103,149503,253951,262111,1048573,1572511,4194271,6267367],141)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h285 : ¬Seed257Restricted.possible {37,61} s285 := by
  apply Seed257Restricted.cut {37,61} 13 0x38da780a7a738038ce0e1e43f93984e770a6303e0e31e338388697890ff8039e7980c288d39c00e338c4 _ [] (by decide +kernel)
  simp

def s286 : S := (783422,[103,49141,131071,149503,253951,524221,524287,783421],128)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h286 : ¬Seed257Restricted.possible {37,61} s286 := by
  apply Seed257Restricted.cut {37,61} 12 0x39f8ce702d39a43389e270e4c3a4cce638a203a0039e98298ce382800e38f03a60e63838a0e00ea002a0a100 _ [] (by decide +kernel)
  simp

def s287 : S := (507902,[103,49141,131071,149503,262111,391711,507901],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h287 : ¬Seed257Restricted.possible {37,61} s287 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e268930f98290e4fcb1e62834e4a24a303e680a828438e84cda602980 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37

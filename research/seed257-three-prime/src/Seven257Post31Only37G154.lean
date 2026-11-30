import Seven257Restricted
import Seven257Post31Only37G151
import Seven257Post31Only37G152
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s462 : S := (1568768,[3,73,383,823,3967,131071,524287,1048447],90)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h462 : ¬Seed257Restricted.possible {37,61} s462 := by
  apply Seed257Restricted.cut {37,61} 12 0xe298a4a783930e3834a2828a000e288a282800288a333a382800ba88000 _ [s453,s455,s457] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h453,h455,h457⟩

def s463 : S := (12581358,[3,73,383,823,3967,131071,1048573,2096893],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h463 : ¬Seed257Restricted.possible {37,61} s463 := by
  apply Seed257Restricted.cut {37,61} 12 0x38b839c3ca06983880a20b8a06c628382e0e63628380a238f8300288e0a2a0b000 _ [] (by decide +kernel)
  simp

def s464 : S := (2096894,[3,73,383,823,3967,131071,1048447,1048573],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h464 : ¬Seed257Restricted.possible {37,61} s464 := by
  apply Seed257Restricted.cut {37,61} 14 0x38e828638e4ca780e368c90a6829e0298da32429a8a0690a1a24f3c00e338ce8000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37

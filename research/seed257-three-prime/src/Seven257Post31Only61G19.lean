import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s57 : S := (1048574,[61,751,1663,155383,388111,1048447,1048573],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h57 : ¬Seed257Restricted.possible {37,61} s57 := by
  apply Seed257Restricted.cut {37,61} 14 0x2988de280a298a269e4e702982980e28a029ca003e333873237880b8c00 _ [] (by decide +kernel)
  simp

def s58 : S := (1048574,[61,751,1663,8191,155383,776221,1048573],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h58 : ¬Seed257Restricted.possible {37,61} s58 := by
  apply Seed257Restricted.cut {37,61} 15 0x38e20b80a6928788ce3328c0e89cc298a0a20298a0a30a301e90a24e6289328388038a0e30f381e22c4e900 _ [] (by decide +kernel)
  simp

def s59 : S := (776222,[61,751,1663,8191,155383,524287,776221],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h59 : ¬Seed257Restricted.possible {37,61} s59 := by
  apply Seed257Restricted.cut {37,61} 15 0xa783283d9e7e03e0e33380e3383812939380e3838a60f079e37ce600a2288388a20a3070a438a200390 _ [s58] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h58

end Seven257Post31Only61

import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s78 : S := (5863808,[61,751,1663,19423,776221,2096893,4194271],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h78 : ¬Seed257Restricted.possible {37,61} s78 := by
  apply Seed257Restricted.cut {37,61} 15 0x39e0a730a4a1f9298d38ca218ca200fa60e334a22838328824a279e602f80e282880288d228938a00a813e40 _ [] (by decide +kernel)
  simp

def s79 : S := (2096894,[61,751,1663,19423,131071,776221,2096893],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h79 : ¬Seed257Restricted.possible {37,61} s79 := by
  apply Seed257Restricted.cut {37,61} 15 0xa63838c2de98380e603882929e02e38c39383839ca0a0e2038a2068d283800 _ [s78] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h78

def s80 : S := (6152192,[61,8191,19423,524287,3104887,3405823,4194271,6152191],136)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h80 : ¬Seed257Restricted.possible {37,61} s80 := by
  apply Seed257Restricted.cut {37,61} 13 0x29b7680f2ca60a4cc0e387dc83f838c0e9e03ca230290f8e03330e03890 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61

import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s64 : S := (42,[11,31,37,41],15)
theorem h64 : Closed Cap17Oracle.transition s64 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s65 : S := (5024,[61,103,127,157,1033],33)
theorem h65 : Closed Cap17Oracle.transition s65 := by
  apply certify 24 _ [] (by decide +kernel)
  simp

def s66 : S := (131072,[11,47,823,8191,31231,39877,131071],75)
theorem h66 : Closed Cap17Oracle.transition s66 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s67 : S := (258422,[11,47,61,127,157,823,16381],49)
theorem h67 : Closed Cap17Oracle.transition s67 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end Cap17Nodes

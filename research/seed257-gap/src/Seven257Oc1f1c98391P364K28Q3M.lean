import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q3 : S := (824633720832,[3,1663,149503,16777183,2147483647,137437872127,266286891007,813780822013],195)
theorem hSeven257Oc1f1c98391P364K28Q3 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q3 := by
  apply certify 6 _ [] (by decide +kernel)
  simp
end CapacityFrontier

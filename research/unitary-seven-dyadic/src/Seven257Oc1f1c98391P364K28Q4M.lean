import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q4 : S := (824627232762,[1663,149503,16777183,2147483647,266286891007,813780822013,824627232761],196)
theorem hSeven257Oc1f1c98391P364K28Q4 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q4 := by
  apply certify 7 _ [] (by decide +kernel)
  simp
end CapacityFrontier

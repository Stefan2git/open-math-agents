import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q5 : S := (813780822014,[3,1663,149503,16777183,2147483647,137437872127,266286891007,406890411007],194)
theorem hSeven257Oc1f1c98391P364K28Q5 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q5 := by
  apply certify 5 _ [] (by decide +kernel)
  simp
end CapacityFrontier

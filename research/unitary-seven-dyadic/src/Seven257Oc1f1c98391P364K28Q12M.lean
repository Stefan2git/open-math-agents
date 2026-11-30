import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q12 : S := (235104829728,[127,191,1663,8126431,16777183,2147483647,137437872127,235104829727],174)
theorem hSeven257Oc1f1c98391P364K28Q12 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q12 := by
  apply certify 5 _ [] (by decide +kernel)
  simp
end CapacityFrontier

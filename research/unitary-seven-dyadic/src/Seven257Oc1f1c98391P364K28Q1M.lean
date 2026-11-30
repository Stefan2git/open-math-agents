import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q1 : S := (396309787008,[3,127,16381,149503,8126431,16777183,2147483647,137437872127,333062340607],189)
theorem hSeven257Oc1f1c98391P364K28Q1 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q1 := by
  apply certify 10 _ [] (by decide +kernel)
  simp
end CapacityFrontier

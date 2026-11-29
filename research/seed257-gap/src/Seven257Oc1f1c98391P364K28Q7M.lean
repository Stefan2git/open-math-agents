import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q7 : S := (824633720832,[3,127,16381,149503,16777183,2147483647,137437872127,266286891007,333062340607],204)
theorem hSeven257Oc1f1c98391P364K28Q7 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q7 := by
  apply certify 8 _ [] (by decide +kernel)
  simp
end CapacityFrontier

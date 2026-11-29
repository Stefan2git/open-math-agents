import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q2 : S := (701769474048,[3,127,191,1663,16381,149503,16777183,2147483647,137437872127,266286891007],184)
theorem hSeven257Oc1f1c98391P364K28Q2 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q2 := by
  apply certify 11 _ [] (by decide +kernel)
  simp
end CapacityFrontier

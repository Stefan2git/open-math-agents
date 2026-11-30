import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q10 : S := (266286891008,[3,191,16381,16777183,2147483647,137437872127,252601464823,266286891007],187)
theorem hSeven257Oc1f1c98391P364K28Q10 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q10 := by
  apply certify 8 _ [] (by decide +kernel)
  simp
end CapacityFrontier

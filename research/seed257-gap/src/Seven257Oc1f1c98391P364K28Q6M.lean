import Seven257Oracle
import Seven257Oc1f1c98391P364K28Q2M

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q6 : S := (406890411008,[3,127,191,1663,16381,149503,16777183,2147483647,137437872127,266286891007],184)
theorem hSeven257Oc1f1c98391P364K28Q6 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q6 := by
  apply certify 8 _ [sSeven257Oc1f1c98391P364K28Q2] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact hSeven257Oc1f1c98391P364K28Q2
end CapacityFrontier

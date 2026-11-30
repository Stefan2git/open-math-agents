import Seven257Oracle
import Seven257Oc1f1c98391P364K28Q7M

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q8 : S := (824482725888,[3,127,16381,149503,16777183,2147483647,137437872127,266286891007,333062340607],204)
theorem hSeven257Oc1f1c98391P364K28Q8 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q8 := by
  apply certify 6 _ [sSeven257Oc1f1c98391P364K28Q7] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact hSeven257Oc1f1c98391P364K28Q7
end CapacityFrontier

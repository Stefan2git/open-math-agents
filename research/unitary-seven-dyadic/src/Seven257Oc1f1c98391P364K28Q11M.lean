import Seven257Oracle
import Seven257Oc1f1c98391P364K28Q0M
import Seven257Oc1f1c98391P364K28Q1M
import Seven257Oc1f1c98391P364K28Q9M

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q11 : S := (252601464824,[3,127,191,1663,16381,149503,8126431,16777183,2147483647,137437872127],169)
theorem hSeven257Oc1f1c98391P364K28Q11 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q11 := by
  apply certify 8 _ [sSeven257Oc1f1c98391P364K28Q0,sSeven257Oc1f1c98391P364K28Q1,sSeven257Oc1f1c98391P364K28Q9] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hSeven257Oc1f1c98391P364K28Q0,hSeven257Oc1f1c98391P364K28Q1,hSeven257Oc1f1c98391P364K28Q9⟩
end CapacityFrontier

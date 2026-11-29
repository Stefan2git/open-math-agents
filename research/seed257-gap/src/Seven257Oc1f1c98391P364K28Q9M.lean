import Seven257Oracle
import Seven257Oc1f1c98391P364K28Q3M
import Seven257Oc1f1c98391P364K28Q4M
import Seven257Oc1f1c98391P364K28Q5M
import Seven257Oc1f1c98391P364K28Q6M
import Seven257Oc1f1c98391P364K28Q8M

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def sSeven257Oc1f1c98391P364K28Q9 : S := (266286891008,[3,127,191,1663,16381,149503,16777183,2147483647,137437872127,266286891007],184)
theorem hSeven257Oc1f1c98391P364K28Q9 : Closed CapacityOracle.transition sSeven257Oc1f1c98391P364K28Q9 := by
  apply certify 11 _ [sSeven257Oc1f1c98391P364K28Q6,sSeven257Oc1f1c98391P364K28Q5,sSeven257Oc1f1c98391P364K28Q3,sSeven257Oc1f1c98391P364K28Q4,sSeven257Oc1f1c98391P364K28Q8] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hSeven257Oc1f1c98391P364K28Q6,hSeven257Oc1f1c98391P364K28Q5,hSeven257Oc1f1c98391P364K28Q3,hSeven257Oc1f1c98391P364K28Q4,hSeven257Oc1f1c98391P364K28Q8⟩
end CapacityFrontier

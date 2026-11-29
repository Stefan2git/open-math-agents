import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s36 : S := (16382,[13,127,191,607,751,8191,15607],60)
theorem h36 : Closed CapacityOracle.transition s36 := by
  apply certify 24 _ [] (by decide +kernel)
  simp

def s37 : S := (9932,[127,607,751,1951,8191,9931],59)
theorem h37 : Closed CapacityOracle.transition s37 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s38 : S := (6008,[13,127,191,607,751,1951],44)
theorem h38 : Closed CapacityOracle.transition s38 := by
  apply certify 19 _ [s36,s37] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h36,h37⟩

def s39 : S := (1048448,[61,751,1663,8191,155383,524287,776221],91)
theorem h39 : Closed CapacityOracle.transition s39 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end CapacityFrontier

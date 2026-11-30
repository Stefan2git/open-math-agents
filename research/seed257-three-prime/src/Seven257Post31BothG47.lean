import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s141 : S := (1568768,[13,383,1951,24571,75181,131071],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h141 : ¬Seed257Restricted.possible {37,61} s141 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a1a262a29a0c0a26322898e00b284290e2828a83328839398e30a00e2838c0e286903288a0a080e30 _ [] (by decide +kernel)
  simp

def s142 : S := (75182,[13,383,1951,24571,75181],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h142 : ¬Seed257Restricted.possible {37,61} s142 := by
  apply Seed257Restricted.cut {37,61} 15 0xa392a802b0b078cce82a00b28280a240e78338ca1a22860e277088c38c286890 _ [s141] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h141

def s143 : S := (37592,[13,383,1951,24571,37591],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h143 : ¬Seed257Restricted.possible {37,61} s143 := by
  apply Seed257Restricted.cut {37,61} 15 0xf8a7230289e4e423888e3128e1c689a60e62830e20a8383382a0a20a24e60e628078a331c284e0e200 _ [s142] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h142

end Seven257Post31Both

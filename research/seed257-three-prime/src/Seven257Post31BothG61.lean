import Seven257Restricted
import Seven257Post31BothG53
import Seven257Post31BothG54
import Seven257Post31BothG59
import Seven257Post31BothG60
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s183 : S := (1121424,[3,61,383,1663,37591,131071,524221],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h183 : ¬Seed257Restricted.possible {37,61} s183 := by
  apply Seed257Restricted.cut {37,61} 14 0xa78f03298c8d98cd2a0a621a22334a2602b1ea2804b7e238f800ca8a06280389a270b0038a0a20a22328800 _ [s182] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h182

def s184 : S := (374784,[3,61,383,1663,37591,131071,262111],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h184 : ¬Seed257Restricted.possible {37,61} s184 := by
  apply Seed257Restricted.cut {37,61} 17 0xe267a80a274e0288d3a6338029a692c3299a6d28690e89383887a4e0e21e2840000a23788a21a42b000 _ [s181,s180,s179,s178,s183] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h181,h180,h179,h178,h183⟩

def s185 : S := (196584,[3,61,383,1663,8191,37591,131071],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h185 : ¬Seed257Restricted.possible {37,61} s185 := by
  apply Seed257Restricted.cut {37,61} 14 0xa263236a0e4e284a232384a69ce1292800f89e0a439cc289ca0e0688a128980a2200 _ [s162,s161,s184] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h162,h161,h184⟩

end Seven257Post31Both

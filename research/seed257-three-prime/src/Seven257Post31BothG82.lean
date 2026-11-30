import Seven257Restricted
import Seven257Post31BothG80
import Seven257Post31BothG81
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s246 : S := (79104,[61,3547,8191,79103],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h246 : ¬Seed257Restricted.possible {37,61} s246 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e3a18c38e0a6227838c3903e8829830a623284a22370a00a273888298c8c380 _ [] (by decide +kernel)
  simp

def s247 : S := (3548,[3,61,103,3547],22)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h247 : ¬Seed257Restricted.possible {37,61} s247 := by
  apply Seed257Restricted.cut {37,61} 15 0x38a0b3880e3992388833f83808e221a4e38e23288802b000a8a882288000b332822239c0 _ [s245,s246] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h245,h246⟩

def s248 : S := (888,[3,61,103,887],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h248 : ¬Seed257Restricted.possible {37,61} s248 := by
  apply Seed257Restricted.cut {37,61} 21 0x28c8a24e269382a31a4e0a8630879f8c330a4a633820a224dca00288838a30800 _ [s243,s242,s244,s247] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h243,h242,h244,h247⟩

end Seven257Post31Both

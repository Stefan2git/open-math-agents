import Seven257Restricted
import Seven257Post31Only37G129
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s405 : S := (6144,[3,73,103,3061,3967],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h405 : ¬Seed257Restricted.possible {37,61} s405 := by
  apply Seed257Restricted.cut {37,61} 16 0xe6a328c3299a228702b029fc00e798ce02888388c83870e26c28028e82828c02a0a00 _ [s389] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h389

def s406 : S := (24482,[3,73,3967,12241,13183],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h406 : ¬Seed257Restricted.possible {37,61} s406 := by
  apply Seed257Restricted.cut {37,61} 18 0x389a4f238ca0839e8a4ca0ca18828a2808a20a260a42890a7839298298c388a020c0e2382ca0a204 _ [] (by decide +kernel)
  simp

def s407 : S := (9888,[73,3967,6121,9887],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h407 : ¬Seed257Restricted.possible {37,61} s407 := by
  apply Seed257Restricted.cut {37,61} 17 0x39e2780a636299a26284a37280a220ca0892888982988c898a018 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37

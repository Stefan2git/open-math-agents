import Seven257Restricted
import Seven257Post31Only37G47
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s144 : S := (12123152,[3,73,16381,52813,524287,4194271,12123151],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h144 : ¬Seed257Restricted.possible {37,61} s144 := by
  apply Seed257Restricted.cut {37,61} 14 0x3cba03b229898390ea0803e0e288780ad03e0e998c39e00b8b2810a6a400a2828638838ca039a0a0a2800 _ [] (by decide +kernel)
  simp

def s145 : S := (9388032,[3,73,191,3967,16381,52813,524287,4194271],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h145 : ¬Seed257Restricted.possible {37,61} s145 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a48f88e3303298c0e3c0e3a02a002a0a0a8280e82828a02a0a80a82c000 _ [s143,s144] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h143,h144⟩

def s146 : S := (3145722,[3,73,191,3967,16381,52813,131071,524287],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h146 : ¬Seed257Restricted.possible {37,61} s146 := by
  apply Seed257Restricted.cut {37,61} 12 0xa37329ca30a34a4a23770a7838c038ca1e0a620a280a282800e8e04 _ [s145] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h145

end Seven257Post31Only37

import Seven257Restricted
import Seven257Post31Only61G20
import Seven257Post31Only61G21
import Seven257Post31Only61G25
import Seven257Post31Only61G30
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s93 : S := (190754,[61,127,191,751,1663,8191,19423,131071],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h93 : ¬Seed257Restricted.possible {37,61} s93 := by
  apply Seed257Restricted.cut {37,61} 14 0xe386e0cc2ca0c929f2c40b88a03283c4e698388388a0288438e283338c380ca2282000 _ [s77,s76,s91,s90,s92] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h77,h76,h91,h90,h92⟩

def s94 : S := (19424,[61,127,191,751,1663,8191,19423],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h94 : ¬Seed257Restricted.possible {37,61} s94 := by
  apply Seed257Restricted.cut {37,61} 17 0x3ceb02a0a28080f3dfd8a00ac0a824b0a00a6283838828e2f0a60e038a30a72800a99cc8de202e200000 _ [s64,s63,s62,s93] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h64,h63,h62,h93⟩

def s95 : S := (6152192,[61,127,1663,16381,1048573,1854991,6152191],97)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h95 : ¬Seed257Restricted.possible {37,61} s95 := by
  apply Seed257Restricted.cut {37,61} 13 0x299fce04a6839a0a039ce3483e828288730a792980399a2387e0298ca00a22288843d8bce06a100 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61

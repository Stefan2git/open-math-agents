import Seven257Restricted
import Seven257Post31Only61G53
import Seven257Post31Only61G56
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s171 : S := (6144,[3,151,751,1951,3301],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h171 : ¬Seed257Restricted.possible {37,61} s171 := by
  apply Seed257Restricted.cut {37,61} 17 0xa379299328829a0a20ecca02888c90b2822288288832888ce0aa0282a0c2c8a200e88800703e234a48ca00 _ [s169,s160,s168] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h169,h160,h168⟩

def s172 : S := (15608,[3,151,1951,3301,6007],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h172 : ¬Seed257Restricted.possible {37,61} s172 := by
  apply Seed257Restricted.cut {37,61} 15 0x28e1cba32803e2281c389e0cc290ca638e2a0a002a806ac0a810e28981a248 _ [] (by decide +kernel)
  simp

def s173 : S := (3302,[3,151,751,1951,3301],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h173 : ¬Seed257Restricted.possible {37,61} s173 := by
  apply Seed257Restricted.cut {37,61} 15 0xa2833868de2828e0ecca20029fb000b0a88e218a7a000a3882aa00ac0aa02a010298e893823884e22282000 _ [s171,s170,s172] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h171,h170,h172⟩

end Seven257Post31Only61

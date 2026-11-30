import Seven257Restricted
import Seven257Post31Only37G35
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s108 : S := (149504,[13,127,191,7933,16381,49141,131071,149503],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h108 : ¬Seed257Restricted.possible {37,61} s108 := by
  apply Seed257Restricted.cut {37,61} 19 0x3e4e330e4e33380f8d29833ca20dce1fe0dcf837280a429ce03d0e0a2400e373889388e0e038e028a30b0281 _ [s107,s106] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h107,h106⟩

def s109 : S := (49142,[13,73,127,191,7933,16381,24571],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h109 : ¬Seed257Restricted.possible {37,61} s109 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a20f29e39e0c780e3738383803e2200e92dc290e0ce282368280f80 _ [] (by decide +kernel)
  simp

def s110 : S := (30368,[13,73,127,191,7933,16381,24571],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h110 : ¬Seed257Restricted.possible {37,61} s110 := by
  apply Seed257Restricted.cut {37,61} 13 0x2e0a27a0c928980a83a24a4e3384328893a680e0e2698a028a00c288a09a278880e7000 _ [s109,s108] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h109,h108⟩

end Seven257Post31Only37

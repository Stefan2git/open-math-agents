import Seven257Restricted
import Seven257Post31Only61G22
import Seven257Post31Only61G23
import Seven257Post31Only61G24
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s75 : S := (1048448,[127,191,751,1663,19423,131071,499711,524287,1048447],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h75 : ¬Seed257Restricted.possible {37,61} s75 := by
  apply Seed257Restricted.cut {37,61} 16 0xa7a78e200a238ca04ca20e3873328803988e369338ca03e4e38330e4e0a0a0688930e3283332872838ca000 _ [s74] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h74

def s76 : S := (524288,[127,191,751,1663,8191,19423,131071,499711,524287],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h76 : ¬Seed257Restricted.possible {37,61} s76 := by
  apply Seed257Restricted.cut {37,61} 14 0x2e0e38a00a4f82898f293d838c0a3803e384e0a20a20f338733383d8a0e0a2038a2000e63283c00 _ [s72,s75] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h72,h75⟩

def s77 : S := (499712,[61,127,191,751,1663,8191,19423,131071],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h77 : ¬Seed257Restricted.possible {37,61} s77 := by
  apply Seed257Restricted.cut {37,61} 15 0xf8398e0788fc39cce06890a4029889a284a02e2280b0a02e09ca2830288cf03c80e20 _ [s66,s71,s70] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h66,h71,h70⟩

end Seven257Post31Only61

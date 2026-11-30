import Seven257Restricted
import Seven257Post31Only61G102
import Seven257Post31Only61G110
import Seven257Post31Only61G111
import Seven257Post31Only61G112
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s339 : S := (1952,[103,607,751,1531,1951],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h339 : ¬Seed257Restricted.possible {37,61} s339 := by
  apply Seed257Restricted.cut {37,61} 16 0x3898da2688980f838c829d3a27890e263380e233828807929980398a0e0298da5ca0a20a2280a00 _ [s333,s338] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h333,h338⟩

def s340 : S := (1532,[61,103,383,751,1213],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h340 : ¬Seed257Restricted.possible {37,61} s340 := by
  apply Seed257Restricted.cut {37,61} 21 0x28e24a8888d3e87c33280e3380a20a2321cce321a224a030e7e0a68cc39e292c00a4a602880a4 _ [] (by decide +kernel)
  simp

def s341 : S := (1214,[61,103,383,607,751],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h341 : ¬Seed257Restricted.possible {37,61} s341 := by
  apply Seed257Restricted.cut {37,61} 22 0xe88d8dca2224e60288a0e10f280e6928380e82c28c28a0a00e2380a220a20280e0 _ [s307,s330,s339] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h307,h330,h339⟩

end Seven257Post31Only61

import Seven257Restricted
import Seven257Post31Only61G101
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s306 : S := (1214,[61,47,383,823,1213],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h306 : ¬Seed257Restricted.possible {37,61} s306 := by
  apply Seed257Restricted.cut {37,61} 15 0xa798a43ca4288e838289039e608a221a72823390a81b28438c0a0a2260 _ [s305] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h305

def s307 : S := (24482,[61,751,13183,16381,19423,24481],68)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h307 : ¬Seed257Restricted.possible {37,61} s307 := by
  apply Seed257Restricted.cut {37,61} 15 0x289e38e00e29e38a0029b0289a4ce730e22800f38738dce82b7038e980fa438a6028d03c28902a28810f90 _ [] (by decide +kernel)
  simp

def s308 : S := (391712,[61,103,6007,155383,262111,391711],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h308 : ¬Seed257Restricted.possible {37,61} s308 := by
  apply Seed257Restricted.cut {37,61} 17 0x3e230e893f80a4ccc288c280e69a689a2600b4a69280e6903e8d0ea003e4e21c28988c282888c80 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61

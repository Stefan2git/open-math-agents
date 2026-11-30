import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s393 : S := (1048574,[73,103,3061,49141,126943,131071,262111,1048573],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h393 : ¬Seed257Restricted.possible {37,61} s393 := by
  apply Seed257Restricted.cut {37,61} 18 0x29a6983e330ce0e2038ca22806892930e37699c3380e9983e0a63038ce288a000a23a0a801e37798c838c880 _ [] (by decide +kernel)
  simp

def s394 : S := (524288,[3061,8191,49141,126943,131071,240607,524287],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h394 : ¬Seed257Restricted.possible {37,61} s394 := by
  apply Seed257Restricted.cut {37,61} 14 0x398cf8e30288a10f8e43e0ce038ca02980e828868979c2983a6982884e42ba226282884a370a20a02989c0 _ [] (by decide +kernel)
  simp

def s395 : S := (50145302,[73,131071,210943,1572511,16248703,16777183,50145301],131)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h395 : ¬Seed257Restricted.possible {37,61} s395 := by
  apply Seed257Restricted.cut {37,61} 12 0x3f80ae038ca00e33388790e21a8e20f83902ca6980e238384a227038dca0e0288ca0870 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37

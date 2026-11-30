import Seed257MergedPart10
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_36 : Impossible ⟨126943,0,281474976710656,{223,607,16381,126943}⟩ := by
  apply certify (h:=⟨524287,11857091,19,2/11857090,fun f=>if f=223 then 2/11857090 else if f=607 then 2/11857090 else if f=16381 then 2/11857090 else if f=126943 then 2/11857090 else 0⟩) (kids:=[⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_37 : Impossible ⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩ := by
  apply certify (h:=⟨4194271,25217836,23,2/25217835,fun f=>if f=607 then 2/19886532 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/25217835 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_38 : Impossible ⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩ := by
  apply certify (h:=⟨2031103,24189052,21,2/24189051,fun f=>if f=223 then 2/7077126 else if f=607 then 2/17326206 else if f=3967 then 2/2031102 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/24189051 else 0⟩) (kids:=[⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_39 : Impossible ⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩ := by
  apply certify (h:=⟨1769281,19654962,21,2/19654961,fun f=>if f=223 then 2/1769280 else if f=607 then 2/17326206 else if f=3967 then 2/1769280 else if f=16381 then 2/19654961 else if f=131071 then 2/4194270 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_40 : Impossible ⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩ := by
  apply certify (h:=⟨1769281,12866126,21,2/12866125,fun f=>if f=223 then 2/1769280 else if f=607 then 2/12866125 else if f=3967 then 2/1769280 else if f=16381 then 2/12866125 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_41 : Impossible ⟨16381,0,8796093022208,{223,607,3967,16381}⟩ := by
  apply certify (h:=⟨524287,5470290,19,2/5470289,fun f=>if f=223 then 2/1769280 else if f=607 then 2/5470289 else if f=3967 then 2/1769280 else if f=16381 then 2/5470289 else 0⟩) (kids:=[⟨19423,0,281474976710656,{223,3967,16381,19423}⟩,⟨126943,0,281474976710656,{223,607,16381,126943}⟩,⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_34
  · exact node_1_36
  · exact node_1_40
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_42 : Impossible ⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_43 : Impossible ⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_44 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_45 : Impossible ⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_46 : Impossible ⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_47 : Impossible ⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩ := abundant _ (by decide +kernel)
end SevenComponents

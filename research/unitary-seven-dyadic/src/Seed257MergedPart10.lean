import Seed257MergedPart9
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_24 : Impossible ⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩ := by
  apply certify (h:=⟨8662657,31365738,25,2/31365737,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/31365737 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_25 : Impossible ⟨63463,0,274877906944,{223,19423,63463}⟩ := by
  apply certify (h:=⟨8662657,15702470,25,2/15702469,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/15702469 else 0⟩) (kids:=[⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩,⟨155383,0,2199023255552,{223,63463,155383}⟩,⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_21
  · exact node_1_22
  · exact node_1_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_26 : Impossible ⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩ := by
  apply certify (h:=⟨4194271,39061783,23,2/39061782,fun f=>if f=223 then 2/39061782 else if f=131071 then 2/4194270 else if f=155383 then 2/39061782 else if f=1015423 then 2/8123382 else if f=1048573 then 2/39061782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_27 : Impossible ⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩ := by
  apply certify (h:=⟨4194271,27626716,23,2/27626715,fun f=>if f=223 then 2/27626715 else if f=131071 then 2/4194270 else if f=155383 then 2/27626715 else if f=524287 then 2/16777182 else if f=1015423 then 2/8123382 else 0⟩) (kids:=[⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_28 : Impossible ⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩ := by
  apply certify (h:=⟨1048573,21213791,21,2/21213790,fun f=>if f=223 then 2/21213790 else if f=7933 then 2/21213790 else if f=131071 then 2/4194270 else if f=155383 then 2/21213790 else if f=524287 then 2/1048572 else 0⟩) (kids:=[⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_29 : Impossible ⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩ := by
  apply certify (h:=⟨1015423,13008419,21,2/13008418,fun f=>if f=223 then 2/13008418 else if f=7933 then 2/1015422 else if f=131071 then 2/4194270 else if f=155383 then 2/13008418 else 0⟩) (kids:=[⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_30 : Impossible ⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩ := by
  apply certify (h:=⟨524287,6356525,19,2/6356524,fun f=>if f=223 then 2/6356524 else if f=7933 then 2/1015422 else if f=19423 then 2/6356524 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_31 : Impossible ⟨155383,0,274877906944,{223,7933,155383}⟩ := by
  apply certify (h:=⟨524287,5080117,19,2/5080116,fun f=>if f=223 then 2/5080116 else if f=7933 then 2/1015422 else if f=155383 then 2/5080116 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_32 : Impossible ⟨19423,0,34359738368,{223,7933,19423}⟩ := by
  apply certify (h:=⟨524287,3462811,19,2/3462810,fun f=>if f=223 then 2/3462810 else if f=7933 then 2/1015422 else if f=19423 then 2/3462810 else 0⟩) (kids:=[⟨63463,0,274877906944,{223,19423,63463}⟩,⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩,⟨155383,0,274877906944,{223,7933,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_25
  · exact node_1_30
  · exact node_1_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_33 : Impossible ⟨7933,0,1073741824,{223,607,7933}⟩ := by
  apply certify (h:=⟨63463,976339,17,2/976338,fun f=>if f=223 then 2/976338 else if f=607 then 2/976338 else if f=7933 then 2/63462 else 0⟩) (kids:=[⟨8191,0,8796093022208,{223,607,7933,8191}⟩,⟨19423,0,34359738368,{223,7933,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_20
  · exact node_1_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_34 : Impossible ⟨19423,0,281474976710656,{223,3967,16381,19423}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_35 : Impossible ⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩ := abundant _ (by decide +kernel)
end SevenComponents

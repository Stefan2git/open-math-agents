import Seed257MergedPart8
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_12 : Impossible ⟨13,0,64,{5,13}⟩ := by
  apply certify (h:=⟨1039,3901,11,2/3900,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else 0⟩) (kids:=[⟨19,0,256,{13,19}⟩,⟨31,0,2048,{5,13,31}⟩,⟨79,0,1024,{13,79}⟩,⟨103,0,512,{5,103}⟩,⟨127,0,8192,{5,13,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_0
  · exact node_1_1
  · exact node_1_8
  · exact node_1_10
  · exact node_1_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_13 : Impossible ⟨37,0,8192,{7,31,37}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_14 : Impossible ⟨61,0,8192,{7,19,61}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_15 : Impossible ⟨127,0,524288,{7,19,31,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_16 : Impossible ⟨151,0,32768,{7,31,151}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_17 : Impossible ⟨991,0,134217728,{223,607,991}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_18 : Impossible ⟨1213,0,8388608,{31,223,1213}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_19 : Impossible ⟨1783,0,33554432,{31,607,1783}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_20 : Impossible ⟨8191,0,8796093022208,{223,607,7933,8191}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_21 : Impossible ⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_22 : Impossible ⟨155383,0,2199023255552,{223,63463,155383}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_23 : Impossible ⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩ := by
  apply certify (h:=⟨8662657,50097718,25,2/50097717,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/50097717 else if f=1048573 then 2/50097717 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
end SevenComponents

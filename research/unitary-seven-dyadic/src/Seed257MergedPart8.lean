import Seed257MergedPart7
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_0 : Impossible ⟨19,0,256,{13,19}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_1 : Impossible ⟨31,0,2048,{5,13,31}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_2 : Impossible ⟨103,0,8192,{79,103}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_3 : Impossible ⟨127,0,131072,{13,79,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_4 : Impossible ⟨157,0,2048,{13,157}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_5 : Impossible ⟨1663,0,1048576,{631,1663}⟩ := by
  apply certify (h:=⟨8191,81032,13,2/81031,fun f=>if f=631 then 2/81031 else if f=1663 then 2/81031 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_6 : Impossible ⟨631,0,8192,{13,631}⟩ := by
  apply certify (h:=⟨8191,44744,13,2/44743,fun f=>if f=13 then 2/44743 else if f=631 then 2/44743 else 0⟩) (kids:=[⟨1663,0,1048576,{631,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_7 : Impossible ⟨1663,0,131072,{79,1663}⟩ := by
  apply certify (h:=⟨8191,25845,13,2/25844,fun f=>if f=79 then 2/10110 else if f=1663 then 2/25844 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_8 : Impossible ⟨79,0,1024,{13,79}⟩ := by
  apply certify (h:=⟨2053,20541,13,2/20540,fun f=>if f=13 then 2/2052 else if f=79 then 2/2052 else 0⟩) (kids:=[⟨103,0,8192,{79,103}⟩,⟨127,0,131072,{13,79,127}⟩,⟨157,0,2048,{13,157}⟩,⟨631,0,8192,{13,631}⟩,⟨1663,0,131072,{79,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_2
  · exact node_1_3
  · exact node_1_4
  · exact node_1_6
  · exact node_1_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_9 : Impossible ⟨127,0,65536,{5,103,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_10 : Impossible ⟨103,0,512,{5,103}⟩ := by
  apply certify (h:=⟨823,10301,11,2/10300,fun f=>if f=5 then 2/1278 else if f=103 then 2/822 else 0⟩) (kids:=[⟨127,0,65536,{5,103,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_11 : Impossible ⟨127,0,8192,{5,13,127}⟩ := by
  apply certify (h:=⟨1039,9173,11,2/9172,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else if f=127 then 2/2538 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
end SevenComponents

import Seed257MergedPart23
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_12 : Impossible ⟨127,0,65536,{11,47,127}⟩ := by
  apply certify (h:=⟨8191,37367,13,2/37366,fun f=>if f=11 then 2/37366 else if f=47 then 2/37366 else if f=127 then 2/37366 else 0⟩) (kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_10
  · exact node_2_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_13 : Impossible ⟨47,0,512,{11,47}⟩ := by
  apply certify (h:=⟨751,6205,11,2/6204,fun f=>if f=11 then 2/1032 else if f=47 then 2/750 else 0⟩) (kids:=[⟨127,0,65536,{11,47,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_12
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_14 : Impossible ⟨131,0,16384,{127,131}⟩ := by
  apply certify (h:=⟨523,3946,11,2/3945,fun f=>if f=127 then 2/3945 else if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_15 : Impossible ⟨191,0,262144,{11,127,191}⟩ := by
  apply certify (h:=⟨3990,3989,13,2/3988,fun f=>if f=11 then 2/3988 else if f=127 then 2/3988 else if f=191 then 2/3988 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_16 : Impossible ⟨127,1,4096,{11,127}⟩ := by
  apply certify (h:=⟨263,3089,9,2/382,fun f=>if f=11 then 2/262 else if f=127 then 2/760 else 0⟩) (kids:=[⟨131,0,16384,{127,131}⟩,⟨191,0,262144,{11,127,191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_14
  · exact node_2_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_17 : Impossible ⟨131,0,128,{131}⟩ := by
  apply certify (h:=⟨523,2184,11,2/2183,fun f=>if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_18 : Impossible ⟨11,1,32,{11}⟩ := by
  apply certify (h:=⟨191,1981,9,2/190,fun f=>if f=11 then 2/262 else 0⟩) (kids:=[⟨31,1,1024,{11,31}⟩,⟨43,1,128,{43}⟩,⟨47,0,512,{11,47}⟩,⟨127,1,4096,{11,127}⟩,⟨131,0,128,{131}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_2
  · exact node_2_8
  · exact node_2_13
  · exact node_2_16
  · exact node_2_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_19 : Impossible ⟨67,0,4096,{61,67}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_20 : Impossible ⟨487,0,16777216,{127,271,487}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_21 : Impossible ⟨541,0,4194304,{61,127,541}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_22 : Impossible ⟨1951,0,67108864,{127,271,1951}⟩ := by
  apply certify (h:=⟨8191,121447,13,2/121446,fun f=>if f=127 then 2/121446 else if f=271 then 2/34686 else if f=1951 then 2/15606 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_23 : Impossible ⟨271,0,2097152,{61,127,271}⟩ := by
  apply certify (h:=⟨8191,64316,13,2/64315,fun f=>if f=61 then 2/15492 else if f=127 then 2/15492 else if f=271 then 2/34686 else 0⟩) (kids:=[⟨487,0,16777216,{127,271,487}⟩,⟨541,0,4194304,{61,127,541}⟩,⟨1951,0,67108864,{127,271,1951}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_20
  · exact node_2_21
  · exact node_2_22
end SevenComponents

import Seed257MergedPart24
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_24 : Impossible ⟨1087,0,67108864,{127,487,1087}⟩ := by
  apply certify (h:=⟨8191,38894,13,2/38893,fun f=>if f=127 then 2/38893 else if f=487 then 2/15582 else if f=1087 then 2/38893 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_25 : Impossible ⟨487,0,1048576,{17,127,487}⟩ := by
  apply certify (h:=⟨8191,25762,13,2/25761,fun f=>if f=17 then 2/25761 else if f=127 then 2/25761 else if f=487 then 2/15582 else 0⟩) (kids:=[⟨1087,0,67108864,{127,487,1087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_26 : Impossible ⟨127,0,131072,{17,61,127}⟩ := by
  apply certify (h:=⟨1087,14704,11,2/14703,fun f=>if f=17 then 2/1086 else if f=61 then 2/1950 else if f=127 then 2/14703 else 0⟩) (kids:=[⟨271,0,2097152,{61,127,271}⟩,⟨487,0,1048576,{17,127,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_23
  · exact node_2_25
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_27 : Impossible ⟨487,0,131072,{271,487}⟩ := by
  apply certify (h:=⟨541,8750,11,2/8749,fun f=>if f=271 then 2/540 else if f=487 then 2/8749 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_28 : Impossible ⟨271,0,16384,{61,271}⟩ := by
  apply certify (h:=⟨541,6748,11,2/6747,fun f=>if f=61 then 2/1950 else if f=271 then 2/540 else 0⟩) (kids:=[⟨487,0,131072,{271,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_29 : Impossible ⟨61,0,1024,{17,61}⟩ := by
  apply certify (h:=⟨487,4787,9,2/4786,fun f=>if f=17 then 2/1086 else if f=61 then 2/486 else 0⟩) (kids:=[⟨67,0,4096,{61,67}⟩,⟨127,0,131072,{17,61,127}⟩,⟨271,0,16384,{61,271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_19
  · exact node_2_26
  · exact node_2_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_30 : Impossible ⟨127,0,262144,{31,67,127}⟩ := by
  apply certify (h:=⟨991,11294,11,2/11293,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else if f=127 then 2/7872 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_31 : Impossible ⟨67,0,2048,{31,67}⟩ := by
  apply certify (h:=⟨991,4298,11,2/4297,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else 0⟩) (kids:=[⟨127,0,262144,{31,67,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_32 : Impossible ⟨127,0,65536,{17,31,127}⟩ := by
  apply certify (h:=⟨271,3364,9,2/3363,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else if f=127 then 2/3363 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_33 : Impossible ⟨31,0,512,{17,31}⟩ := by
  apply certify (h:=⟨271,2109,9,2/2108,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else 0⟩) (kids:=[⟨61,0,1024,{17,61}⟩,⟨67,0,2048,{31,67}⟩,⟨127,0,65536,{17,31,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_29
  · exact node_2_31
  · exact node_2_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_34 : Impossible ⟨17,0,16,{17}⟩ := by
  apply certify (h:=⟨67,851,7,2/850,fun f=>if f=17 then 2/66 else 0⟩) (kids:=[⟨31,0,512,{17,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_35 : Impossible ⟨61,1,8192,{47,61}⟩ := by
  apply certify (h:=⟨127,1473,7,2/190,fun f=>if f=47 then 2/280 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
end SevenComponents

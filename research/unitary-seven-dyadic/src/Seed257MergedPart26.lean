import Seed257MergedPart25
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_36 : Impossible ⟨47,1,4096,{31,47}⟩ := by
  apply certify (h:=⟨127,1113,7,2/190,fun f=>if f=31 then 2/742 else if f=47 then 2/280 else 0⟩) (kids:=[⟨61,1,8192,{47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_37 : Impossible ⟨61,2,512,{61}⟩ := by
  apply certify (h:=⟨71,1039,7,2/140,fun f=>if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_38 : Impossible ⟨31,2,256,{31}⟩ := by
  apply certify (h:=⟨71,850,7,2/140,fun f=>if f=31 then 2/556 else 0⟩) (kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_36
  · exact node_2_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_39 : Impossible ⟨3,2,8,∅⟩ := by
  apply certify (h:=⟨47,541,7,2/46,fun f=>0⟩) (kids:=[⟨5,1,16,{5}⟩,⟨7,2,64,{7}⟩,⟨11,1,32,{11}⟩,⟨17,0,16,{17}⟩,⟨31,2,256,{31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_0
  · exact node_2_1
  · exact node_2_18
  · exact node_2_34
  · exact node_2_38
theorem charge2_impossible : Impossible ⟨3,2,8,∅⟩ := node_2_39
end SevenComponents


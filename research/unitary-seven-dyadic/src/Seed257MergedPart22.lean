import Seed257MergedPart21
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_168 : Impossible ⟨19,0,16,{19}⟩ := by
  apply certify (h:=⟨31,317,5,2/316,fun f=>if f=19 then 2/36 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_169 : Impossible ⟨5,0,4,{5}⟩ := by
  apply certify (h:=⟨31,251,5,2/250,fun f=>if f=5 then 2/78 else 0⟩) (kids:=[⟨7,0,32,{5,7}⟩,⟨19,0,16,{19}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_167
  · exact node_1_168
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_170 : Impossible ⟨103,0,262144,{43,61,103}⟩ := by
  apply certify (h:=⟨127,2357,7,2/2356,fun f=>if f=43 then 2/2356 else if f=61 then 2/486 else if f=103 then 2/822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_171 : Impossible ⟨61,0,32768,{13,43,61}⟩ := by
  apply certify (h:=⟨127,1794,7,2/1793,fun f=>if f=13 then 2/1116 else if f=43 then 2/1116 else if f=61 then 2/486 else 0⟩) (kids:=[⟨103,0,262144,{43,61,103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_170
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_172 : Impossible ⟨43,0,16384,{13,31,43}⟩ := by
  apply certify (h:=⟨103,1284,7,2/1283,fun f=>if f=13 then 2/102 else if f=31 then 2/990 else if f=43 then 2/1116 else 0⟩) (kids:=[⟨61,0,32768,{13,43,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_171
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_173 : Impossible ⟨61,0,8192,{11,13,61}⟩ := by
  apply certify (h:=⟨103,1150,7,2/1149,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_174 : Impossible ⟨31,0,4096,{11,13,31}⟩ := by
  apply certify (h:=⟨103,921,7,2/920,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=31 then 2/920 else 0⟩) (kids:=[⟨43,0,16384,{13,31,43}⟩,⟨61,0,8192,{11,13,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_172
  · exact node_1_173
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_175 : Impossible ⟨13,0,128,{11,13}⟩ := by
  apply certify (h:=⟨43,573,7,2/572,fun f=>if f=11 then 2/42 else if f=13 then 2/102 else 0⟩) (kids:=[⟨31,0,4096,{11,13,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_174
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_176 : Impossible ⟨11,0,64,{7,11}⟩ := by
  apply certify (h:=⟨31,356,5,2/355,fun f=>if f=7 then 2/222 else if f=11 then 2/42 else 0⟩) (kids:=[⟨13,0,128,{11,13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_175
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_177 : Impossible ⟨13,1,32,{13}⟩ := by
  apply certify (h:=⟨31,335,5,2/46,fun f=>if f=13 then 2/102 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_178 : Impossible ⟨7,1,16,{7}⟩ := by
  apply certify (h:=⟨23,253,5,2/22,fun f=>if f=7 then 2/40 else 0⟩) (kids:=[⟨11,0,64,{7,11}⟩,⟨13,1,32,{13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_176
  · exact node_1_177
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_179 : Impossible ⟨3,1,2,∅⟩ := by
  apply certify (h:=⟨11,151,5,2/10,fun f=>0⟩) (kids:=[⟨5,0,4,{5}⟩,⟨7,1,16,{7}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_169
  · exact node_1_178
theorem charge1_impossible : Impossible ⟨3,1,2,∅⟩ := node_1_179
end SevenComponents

/-! Explicit finite component certificates. Each closed finite test is checked by the kernel. -/

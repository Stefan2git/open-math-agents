import Seed257MergedPart18
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_132 : Impossible ⟨991,0,4194304,{19,223,991}⟩ := by
  apply certify (h:=⟨7927,64414,13,2/64413,fun f=>if f=19 then 2/37656 else if f=223 then 2/64413 else if f=991 then 2/7926 else 0⟩) (kids:=[⟨1783,0,33554432,{19,991,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_131
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_133 : Impossible ⟨1783,0,1048576,{19,31,1783}⟩ := by
  apply certify (h:=⟨3967,45632,13,2/45631,fun f=>if f=19 then 2/45631 else if f=31 then 2/3966 else if f=1783 then 2/45631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_134 : Impossible ⟨223,0,131072,{19,31,223}⟩ := by
  apply certify (h:=⟨3967,33434,13,2/33433,fun f=>if f=19 then 2/33433 else if f=31 then 2/3966 else if f=223 then 2/33433 else 0⟩) (kids:=[⟨607,0,4194304,{31,223,607}⟩,⟨991,0,4194304,{19,223,991}⟩,⟨1783,0,1048576,{19,31,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_129
  · exact node_1_132
  · exact node_1_133
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_135 : Impossible ⟨1213,0,524288,{433,1213}⟩ := by
  apply certify (h:=⟨3463,33490,13,2/33489,fun f=>if f=433 then 2/3462 else if f=1213 then 2/33489 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_136 : Impossible ⟨607,0,262144,{433,607}⟩ := by
  apply certify (h:=⟨3463,22955,13,2/22954,fun f=>if f=433 then 2/3462 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨1213,0,524288,{433,1213}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_135
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_137 : Impossible ⟨433,0,8192,{19,433}⟩ := by
  apply certify (h:=⟨3463,14104,13,2/14103,fun f=>if f=19 then 2/14103 else if f=433 then 2/3462 else 0⟩) (kids:=[⟨607,0,262144,{433,607}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_136
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_138 : Impossible ⟨991,0,4194304,{7,607,991}⟩ := by
  apply certify (h:=⟨1213,17913,11,2/17912,fun f=>if f=7 then 2/3582 else if f=607 then 2/1212 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_139 : Impossible ⟨607,0,131072,{7,31,607}⟩ := by
  apply certify (h:=⟨1213,14251,11,2/14250,fun f=>if f=7 then 2/3582 else if f=31 then 2/3966 else if f=607 then 2/1212 else 0⟩) (kids:=[⟨991,0,4194304,{7,607,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_138
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_140 : Impossible ⟨991,0,131072,{7,19,991}⟩ := by
  apply certify (h:=⟨1063,12622,11,2/12621,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_141 : Impossible ⟨31,0,4096,{7,19,31}⟩ := by
  apply certify (h:=⟨1063,10690,11,2/10689,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=31 then 2/3966 else 0⟩) (kids:=[⟨37,0,8192,{7,31,37}⟩,⟨61,0,8192,{7,19,61}⟩,⟨127,0,524288,{7,19,31,127}⟩,⟨151,0,32768,{7,31,151}⟩,⟨223,0,131072,{19,31,223}⟩,⟨433,0,8192,{19,433}⟩,⟨607,0,131072,{7,31,607}⟩,⟨991,0,131072,{7,19,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node_1_13
  · exact node_1_14
  · exact node_1_15
  · exact node_1_16
  · exact node_1_134
  · exact node_1_137
  · exact node_1_139
  · exact node_1_140
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_142 : Impossible ⟨73,0,512,{7,73}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_143 : Impossible ⟨223,0,1048576,{37,127,223}⟩ := abundant _ (by decide +kernel)
end SevenComponents

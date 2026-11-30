import Seed257MergedPart17
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_120 : Impossible ⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩ := by
  apply certify (h:=⟨524287,8893422,19,2/8893421,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/1048446 else if f=131071 then 2/4194270 else if f=155383 then 2/8893421 else 0⟩) (kids:=[⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_119
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_121 : Impossible ⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩ := by
  apply certify (h:=⟨262111,5436279,19,2/5436278,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/5436278 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_120
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_122 : Impossible ⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩ := by
  apply certify (h:=⟨262111,4507257,19,2/4507256,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=155383 then 2/4507256 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_123 : Impossible ⟨19423,0,140737488355328,{223,3967,8191,19423}⟩ := by
  apply certify (h:=⟨262111,3307875,19,2/3307874,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/3307874 else 0⟩) (kids:=[⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩,⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩,⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_107
  · exact node_1_121
  · exact node_1_122
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_124 : Impossible ⟨8191,0,4398046511104,{223,607,3967,8191}⟩ := by
  apply certify (h:=⟨126943,1057276,17,2/1057275,fun f=>if f=223 then 2/1057275 else if f=607 then 2/1057275 else if f=3967 then 2/126942 else if f=8191 then 2/262110 else 0⟩) (kids:=[⟨16381,0,8796093022208,{223,607,3967,16381}⟩,⟨19423,0,140737488355328,{223,3967,8191,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_41
  · exact node_1_123
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_125 : Impossible ⟨19423,0,17179869184,{223,3967,19423}⟩ := by
  apply certify (h:=⟨126943,478626,17,2/478625,fun f=>if f=223 then 2/478625 else if f=3967 then 2/126942 else if f=19423 then 2/155382 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_126 : Impossible ⟨3967,0,536870912,{223,607,3967}⟩ := by
  apply certify (h:=⟨126943,354024,17,2/354023,fun f=>if f=223 then 2/354023 else if f=607 then 2/354023 else if f=3967 then 2/126942 else 0⟩) (kids:=[⟨7933,0,1073741824,{223,607,7933}⟩,⟨8191,0,4398046511104,{223,607,3967,8191}⟩,⟨19423,0,17179869184,{223,3967,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_33
  · exact node_1_124
  · exact node_1_125
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_127 : Impossible ⟨16381,0,68719476736,{31,223,607,16381}⟩ := by
  apply certify (h:=⟨19423,300034,15,2/300033,fun f=>if f=31 then 2/37632 else if f=223 then 2/300033 else if f=607 then 2/19422 else if f=16381 then 2/300033 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_128 : Impossible ⟨8191,0,34359738368,{31,223,607,8191}⟩ := by
  apply certify (h:=⟨19423,244154,15,2/244153,fun f=>if f=31 then 2/37632 else if f=223 then 2/244153 else if f=607 then 2/19422 else if f=8191 then 2/244153 else 0⟩) (kids:=[⟨16381,0,68719476736,{31,223,607,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_127
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_129 : Impossible ⟨607,0,4194304,{31,223,607}⟩ := by
  apply certify (h:=⟨19423,155662,15,2/155661,fun f=>if f=31 then 2/37632 else if f=223 then 2/155661 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨991,0,134217728,{223,607,991}⟩,⟨1213,0,8388608,{31,223,1213}⟩,⟨1783,0,33554432,{31,607,1783}⟩,⟨3967,0,536870912,{223,607,3967}⟩,⟨8191,0,34359738368,{31,223,607,8191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_17
  · exact node_1_18
  · exact node_1_19
  · exact node_1_126
  · exact node_1_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_130 : Impossible ⟨7927,0,268435456,{19,1783,7927}⟩ := by
  apply certify (h:=⟨8191,174828,13,2/174827,fun f=>if f=19 then 2/174827 else if f=1783 then 2/174827 else if f=7927 then 2/174827 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_131 : Impossible ⟨1783,0,33554432,{19,991,1783}⟩ := by
  apply certify (h:=⟨8191,132959,13,2/132958,fun f=>if f=19 then 2/37656 else if f=991 then 2/37656 else if f=1783 then 2/132958 else 0⟩) (kids:=[⟨7927,0,268435456,{19,1783,7927}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_130
end SevenComponents

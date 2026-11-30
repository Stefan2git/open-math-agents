import Seed257MergedPart15
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_96 : Impossible ⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩ := by
  apply certify (h:=⟨8662657,95424496,25,2/95424495,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=524221 then 2/95424495 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩,⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_93
  · exact node_1_95
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_97 : Impossible ⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩ := by
  apply certify (h:=⟨4194271,30453807,23,2/30453806,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=524221 then 2/30453806 else 0⟩) (kids:=[⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_96
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_98 : Impossible ⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩ := by
  apply certify (h:=⟨4194271,49953506,23,2/49953505,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/49953505 else if f=1048573 then 2/49953505 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_99 : Impossible ⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩ := by
  apply certify (h:=⟨4194271,33834814,23,2/33834813,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/33834813 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_98
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_100 : Impossible ⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩ := by
  apply certify (h:=⟨4194271,18507556,23,2/18507555,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/18507555 else 0⟩) (kids:=[⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩,⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_97
  · exact node_1_99
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_101 : Impossible ⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩ := by
  apply certify (h:=⟨524287,10371026,19,2/10371025,fun f=>if f=223 then 2/8662656 else if f=8191 then 2/1048446 else if f=19423 then 2/8662656 else if f=126943 then 2/10371025 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩,⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_84
  · exact node_1_100
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_102 : Impossible ⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩ := by
  apply certify (h:=⟨16248703,69875454,25,2/69875453,fun f=>if f=223 then 2/69875453 else if f=126943 then 2/16248702 else if f=155383 then 2/69875453 else if f=524221 then 2/69875453 else if f=1048573 then 2/69875453 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_103 : Impossible ⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩ := by
  apply certify (h:=⟨16248703,40148445,25,2/40148444,fun f=>if f=223 then 2/40148444 else if f=126943 then 2/16248702 else if f=155383 then 2/40148444 else if f=524221 then 2/40148444 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_102
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_104 : Impossible ⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩ := by
  apply certify (h:=⟨16248703,19281638,25,2/19281637,fun f=>if f=223 then 2/19281637 else if f=126943 then 2/16248702 else if f=155383 then 2/19281637 else if f=524221 then 2/19281637 else 0⟩) (kids:=[⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_103
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_105 : Impossible ⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩ := by
  apply certify (h:=⟨524287,13208718,19,2/13208717,fun f=>if f=223 then 2/13208717 else if f=126943 then 2/13208717 else if f=155383 then 2/13208717 else if f=262111 then 2/13208717 else 0⟩) (kids:=[⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_104
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_106 : Impossible ⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩ := by
  apply certify (h:=⟨524287,8103937,19,2/8103936,fun f=>if f=223 then 2/8103936 else if f=8191 then 2/1048446 else if f=126943 then 2/8103936 else if f=155383 then 2/8103936 else 0⟩) (kids:=[⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_105
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_107 : Impossible ⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩ := by
  apply certify (h:=⟨262111,4905763,19,2/4905762,fun f=>if f=223 then 2/4905762 else if f=8191 then 2/262110 else if f=19423 then 2/4905762 else if f=126943 then 2/4905762 else 0⟩) (kids:=[⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩,⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_101
  · exact node_1_106
end SevenComponents

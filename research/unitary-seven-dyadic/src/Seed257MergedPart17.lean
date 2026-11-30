import Seed257MergedPart16
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_108 : Impossible ⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩ := by
  apply certify (h:=⟨14154247,122869984,25,2/122869983,fun f=>if f=155383 then 2/122869983 else if f=524221 then 2/122869983 else if f=1048573 then 2/122869983 else if f=1769281 then 2/14154246 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_109 : Impossible ⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩ := by
  apply certify (h:=⟨14154247,92697325,25,2/92697324,fun f=>if f=131071 then 2/67108350 else if f=155383 then 2/92697324 else if f=524221 then 2/92697324 else if f=1048573 then 2/92697324 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_108
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_110 : Impossible ⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩ := by
  apply certify (h:=⟨4194271,95807492,23,2/95807491,fun f=>if f=223 then 2/95807491 else if f=131071 then 2/4194270 else if f=155383 then 2/95807491 else if f=524221 then 2/95807491 else if f=1048573 then 2/95807491 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_111 : Impossible ⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩ := by
  apply certify (h:=⟨4194271,65099832,23,2/65099831,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/65099831 else if f=524221 then 2/65099831 else if f=1048573 then 2/65099831 else 0⟩) (kids:=[⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩,⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_109
  · exact node_1_110
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_112 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩ := by
  apply certify (h:=⟨4194271,46763523,23,2/46763522,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/46763522 else if f=524221 then 2/46763522 else if f=524287 then 2/16777182 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_113 : Impossible ⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩ := by
  apply certify (h:=⟨4194271,50064211,23,2/50064210,fun f=>if f=223 then 2/50064210 else if f=131071 then 2/4194270 else if f=155383 then 2/50064210 else if f=524221 then 2/50064210 else if f=524287 then 2/16777182 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_114 : Impossible ⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩ := by
  apply certify (h:=⟨4194271,40164241,23,2/40164240,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/40164240 else if f=524221 then 2/40164240 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩,⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩,⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_111
  · exact node_1_112
  · exact node_1_113
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_115 : Impossible ⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩ := by
  apply certify (h:=⟨1769281,20467939,21,2/20467938,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/20467938 else if f=524221 then 2/20467938 else 0⟩) (kids:=[⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_114
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_116 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩ := by
  apply certify (h:=⟨4194271,31266407,23,2/31266406,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/31266406 else if f=262111 then 2/31266406 else if f=1048573 then 2/31266406 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_117 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩ := by
  apply certify (h:=⟨2031103,29038635,21,2/29038634,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/2031102 else if f=131071 then 2/4194270 else if f=155383 then 2/29038634 else if f=262111 then 2/29038634 else if f=1048573 then 2/29038634 else 0⟩) (kids:=[⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_116
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_118 : Impossible ⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩ := by
  apply certify (h:=⟨1769281,22740913,21,2/22740912,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/22740912 else if f=262111 then 2/22740912 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_117
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_119 : Impossible ⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩ := by
  apply certify (h:=⟨1769281,14275062,21,2/14275061,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/14275061 else if f=262111 then 2/14275061 else 0⟩) (kids:=[⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩,⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_115
  · exact node_1_118
end SevenComponents

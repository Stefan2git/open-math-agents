import Seed257MergedPart14
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_84 : Impossible ⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩ := by
  apply certify (h:=⟨4194271,40136133,23,2/40136132,fun f=>if f=223 then 2/40136132 else if f=8191 then 2/40136132 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/40136132 else 0⟩) (kids:=[⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩,⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩,⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_42
  · exact node_1_80
  · exact node_1_83
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_85 : Impossible ⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_86 : Impossible ⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_87 : Impossible ⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩ := by
  apply certify (h:=⟨636452863,13490773965,31,2/13490773964,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/13490773964 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/13490773964 else if f=536866807 then 2/13490773964 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_88 : Impossible ⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩ := by
  apply certify (h:=⟨636452863,10781517091,31,2/10781517090,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/10781517090 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/10781517090 else if f=116916223 then 2/10781517090 else 0⟩) (kids:=[⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_87
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_89 : Impossible ⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩ := by
  apply certify (h:=⟨554410111,6263464105,31,2/6263464104,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/6263464104 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=536866807 then 2/6263464104 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_90 : Impossible ⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩ := by
  apply certify (h:=⟨554410111,5609070657,31,2/5609070656,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/5609070656 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/5609070656 else 0⟩) (kids:=[⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩,⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_88
  · exact node_1_89
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_91 : Impossible ⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩ := by
  apply certify (h:=⟨636452863,4136263872,31,2/4136263871,fun f=>if f=19423 then 2/636452862 else if f=131071 then 2/4136263871 else if f=524221 then 2/4136263871 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/4136263871 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_92 : Impossible ⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩ := by
  apply certify (h:=⟨554410111,3055343892,31,2/3055343891,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=131071 then 2/3055343891 else if f=524221 then 2/3055343891 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else 0⟩) (kids:=[⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩,⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_90
  · exact node_1_91
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_93 : Impossible ⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩ := by
  apply certify (h:=⟨67108351,1060750139,27,2/1060750138,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/554410110 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=524221 then 2/1060750138 else if f=1048573 then 2/1060750138 else 0⟩) (kids:=[⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩,⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩,⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_85
  · exact node_1_86
  · exact node_1_92
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_94 : Impossible ⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩ := by
  apply certify (h:=⟨16248703,129666029,25,2/129666028,fun f=>if f=126943 then 2/16248702 else if f=524221 then 2/129666028 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else if f=8662657 then 2/17325312 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_95 : Impossible ⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩ := by
  apply certify (h:=⟨16248703,123528659,25,2/123528658,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/123528658 else if f=126943 then 2/16248702 else if f=524221 then 2/123528658 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_94
end SevenComponents

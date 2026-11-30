import Seed257MergedPart13
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_72 : Impossible ⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩ := by
  apply certify (h:=⟨2147483647,29882974070,31,2/29882974069,fun f=>if f=223 then 2/29882974069 else if f=8191 then 2/29882974069 else if f=155383 then 2/5091590142 else if f=16777183 then 2/29882974069 else if f=33554167 then 2/29882974069 else if f=259979263 then 2/29882974069 else 0⟩) (kids:=[⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩,⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_70
  · exact node_1_71
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_73 : Impossible ⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩ := by
  apply certify (h:=⟨1108813087,15970568632,31,2/15970568631,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/15970568631 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/15970568631 else if f=1073733343 then 2/15970568631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_74 : Impossible ⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩ := by
  apply certify (h:=⟨1108813087,13902699408,31,2/13902699407,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/13902699407 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/13902699407 else if f=33554167 then 2/13902699407 else 0⟩) (kids:=[⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩,⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩,⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩,⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_64
  · exact node_1_68
  · exact node_1_72
  · exact node_1_73
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_75 : Impossible ⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩ := by
  apply certify (h:=⟨259979263,3515893557,29,2/3515893556,fun f=>if f=8191 then 2/3515893556 else if f=126943 then 2/259979262 else if f=155383 then 2/3515893556 else if f=4194271 then 2/3515893556 else if f=16777183 then 2/3515893556 else if f=116916223 then 2/3515893556 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_76 : Impossible ⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩ := by
  apply certify (h:=⟨233803903,2703038436,29,2/2703038435,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=4194271 then 2/2703038435 else if f=16777183 then 2/2703038435 else 0⟩) (kids:=[⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩,⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_74
  · exact node_1_75
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_77 : Impossible ⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩ := by
  apply certify (h:=⟨116916223,1497059646,27,2/1497059645,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=524287 then 2/1497059645 else if f=33554167 then 2/1073733342 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_78 : Impossible ⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩ := by
  apply certify (h:=⟨116916223,1035194966,27,2/1035194965,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1035194965 else if f=524287 then 2/1035194965 else if f=4194271 then 2/1035194965 else 0⟩) (kids:=[⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩,⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩,⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_63
  · exact node_1_76
  · exact node_1_77
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_79 : Impossible ⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩ := by
  apply certify (h:=⟨16777183,365661220,25,2/365661219,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=131071 then 2/67108350 else if f=155383 then 2/365661219 else if f=524287 then 2/16777182 else if f=16248703 then 2/365661219 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_80 : Impossible ⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩ := by
  apply certify (h:=⟨16777183,298489166,25,2/298489165,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=155383 then 2/298489165 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩,⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩,⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩,⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_43
  · exact node_1_44
  · exact node_1_78
  · exact node_1_79
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_81 : Impossible ⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩ := by
  apply certify (h:=⟨16248703,156995919,25,2/156995918,fun f=>if f=223 then 2/116916222 else if f=126943 then 2/16248702 else if f=155383 then 2/156995918 else if f=2096893 then 2/156995918 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_82 : Impossible ⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩ := by
  apply certify (h:=⟨16248703,110880648,25,2/110880647,fun f=>if f=223 then 2/110880647 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=155383 then 2/110880647 else if f=2096893 then 2/110880647 else 0⟩) (kids:=[⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_81
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_1_83 : Impossible ⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩ := by
  apply certify (h:=⟨4194271,69844379,23,2/69844378,fun f=>if f=223 then 2/69844378 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/69844378 else if f=1048447 then 2/69844378 else 0⟩) (kids:=[⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_82
end SevenComponents

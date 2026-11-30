import Seed257MergedPart22
/-! Replay of @intellicoins1 PR 68100 including @yhay81 and original certificate authors. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_0 : Impossible ⟨5,1,16,{5}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_1 : Impossible ⟨7,2,64,{7}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_2 : Impossible ⟨31,1,1024,{11,31}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_3 : Impossible ⟨47,0,2048,{43,47}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_4 : Impossible ⟨127,1,16384,{43,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_5 : Impossible ⟨191,0,8192,{43,191}⟩ := by
  apply certify (h:=⟨5503,23466,13,2/23465,fun f=>if f=43 then 2/5502 else if f=191 then 2/23465 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_6 : Impossible ⟨257,0,256,{257}⟩ := by
  apply certify (h:=⟨4111,12851,13,2/12850,fun f=>if f=257 then 2/4110 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_7 : Impossible ⟨383,0,16384,{43,383}⟩ := by
  apply certify (h:=⟨1531,11626,11,2/11625,fun f=>if f=43 then 2/5502 else if f=383 then 2/1530 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_8 : Impossible ⟨43,1,128,{43}⟩ := by
  apply certify (h:=⟨1031,7741,11,2/6142,fun f=>if f=43 then 2/1030 else 0⟩) (kids:=[⟨47,0,2048,{43,47}⟩,⟨127,1,16384,{43,127}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩,⟨383,0,16384,{43,383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_3
  · exact node_2_4
  · exact node_2_5
  · exact node_2_6
  · exact node_2_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_9 : Impossible ⟨6007,0,8388608,{11,127,6007}⟩ := by
  apply certify (h:=⟨8191,185249,13,2/185248,fun f=>if f=11 then 2/185248 else if f=127 then 2/185248 else if f=6007 then 2/185248 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_10 : Impossible ⟨751,0,1048576,{11,127,751}⟩ := by
  apply certify (h:=⟨8191,128617,13,2/128616,fun f=>if f=11 then 2/128616 else if f=127 then 2/128616 else if f=751 then 2/128616 else 0⟩) (kids:=[⟨6007,0,8388608,{11,127,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem node_2_11 : Impossible ⟨1033,0,131072,{127,1033}⟩ := by
  apply certify (h:=⟨8191,66147,13,2/66146,fun f=>if f=127 then 2/66146 else if f=1033 then 2/8262 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
end SevenComponents

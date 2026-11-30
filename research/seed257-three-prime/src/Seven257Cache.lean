import Seven257CacheRule
/-! Frequently reused dyadic rows have individually certified exponent exclusions. -/
namespace CapacityRowCache
private def entry1 : Entry := ⟨1,1178285777706049462100,by decide +kernel⟩
private def entry3 : Entry := ⟨3,1116811755779884,by decide +kernel⟩
private def entry8 : Entry := ⟨149503,34351349758,by decide +kernel⟩
private def entry12 : Entry := ⟨33292033,1048574,by decide +kernel⟩
private def entry13 : Entry := ⟨13,9007199246352246,by decide +kernel⟩
private def entry17 : Entry := ⟨17,68718362538,by decide +kernel⟩
private def entry18 : Entry := ⟨190753,58720254,by decide +kernel⟩
private def entry19 : Entry := ⟨19,2199021158356,by decide +kernel⟩
private def entry23 : Entry := ⟨15988771,4194302,by decide +kernel⟩
private def entry24 : Entry := ⟨448509,528481534,by decide +kernel⟩
private def entry30 : Entry := ⟨4063201,2097148,by decide +kernel⟩
private def entry31 : Entry := ⟨31,4217649485660,by decide +kernel⟩
private def entry33 : Entry := ⟨2031103,134217718,by decide +kernel⟩
private def entry37 : Entry := ⟨37,17592186044412,by decide +kernel⟩
private def entry39 : Entry := ⟨39,4398029733878,by decide +kernel⟩
private def entry46 : Entry := ⟨1048573,137430562814,by decide +kernel⟩
private def entry47 : Entry := ⟨47,70368744161262,by decide +kernel⟩
private def entry52 : Entry := ⟨194911,16777086,by decide +kernel⟩
private def entry57 : Entry := ⟨1226947,536870910,by decide +kernel⟩
private def entry61 : Entry := ⟨61,140187698322902,by decide +kernel⟩
private def entry62 : Entry := ⟨50138623,536870910,by decide +kernel⟩
private def entry64 : Entry := ⟨9343,549755781118,by decide +kernel⟩
private def entry67 : Entry := ⟨636452863,1048574,by decide +kernel⟩
private def entry73 : Entry := ⟨73,35184371562366,by decide +kernel⟩
private def entry77 : Entry := ⟨195967,33554430,by decide +kernel⟩
private def entry80 : Entry := ⟨3966337,261630,by decide +kernel⟩
private def entry81 : Entry := ⟨532672417,8388606,by decide +kernel⟩
private def entry84 : Entry := ⟨2473453,34359738366,by decide +kernel⟩
private def entry85 : Entry := ⟨317633,137437839098,by decide +kernel⟩
private def entry89 : Entry := ⟨8126431,99975124,by decide +kernel⟩
private def entry92 : Entry := ⟨613537,4261412830,by decide +kernel⟩
private def entry97 : Entry := ⟨6283,33519606,by decide +kernel⟩
private def entry102 : Entry := ⟨98047,1073741822,by decide +kernel⟩
private def entry103 : Entry := ⟨103,281474976184182,by decide +kernel⟩
private def entry111 : Entry := ⟨111,14413725490,by decide +kernel⟩
private def entry112 : Entry := ⟨6160337,16776958,by decide +kernel⟩
private def entry118 : Entry := ⟨15583,2147483518,by decide +kernel⟩
private def entry121 : Entry := ⟨618721,4055004,by decide +kernel⟩
private def entry122 : Entry := ⟨50200543,8388606,by decide +kernel⟩
private def entry127 : Entry := ⟨127,281474943156222,by decide +kernel⟩
private def entry130 : Entry := ⟨126943,1073706878,by decide +kernel⟩
private def entry134 : Entry := ⟨131071,137430040030,by decide +kernel⟩
private def entry138 : Entry := ⟨3145719,33544188,by decide +kernel⟩
private def entry140 : Entry := ⟨3145721,33554366,by decide +kernel⟩
private def entry142 : Entry := ⟨15607,4294967262,by decide +kernel⟩
private def entry143 : Entry := ⟨16248703,8388478,by decide +kernel⟩
private def entry145 : Entry := ⟨6331,17179868502,by decide +kernel⟩
private def entry146 : Entry := ⟨217971073,2097142,by decide +kernel⟩
private def entry150 : Entry := ⟨133152769,2095070,by decide +kernel⟩
private def entry151 : Entry := ⟨151,2199023255518,by decide +kernel⟩
private def entry152 : Entry := ⟨50200573,4194302,by decide +kernel⟩
private def entry163 : Entry := ⟨4194271,281441690681334,by decide +kernel⟩
private def entry169 : Entry := ⟨38272951,32606,by decide +kernel⟩
private def entry172 : Entry := ⟨25161727,134217726,by decide +kernel⟩
private def entry173 : Entry := ⟨266305411,7733244,by decide +kernel⟩
private def entry182 : Entry := ⟨1213,272729899006,by decide +kernel⟩
private def entry183 : Entry := ⟨183,15028189166,by decide +kernel⟩
private def entry184 : Entry := ⟨48641,33554430,by decide +kernel⟩
private def entry191 : Entry := ⟨191,9007199254740990,by decide +kernel⟩
private def entry192 : Entry := ⟨28029,100663134,by decide +kernel⟩
private def entry195 : Entry := ⟨2257,17179869148,by decide +kernel⟩
private def entry200 : Entry := ⟨33288097,131070,by decide +kernel⟩
private def entry201 : Entry := ⟨2263,268435454,by decide +kernel⟩
private def entry204 : Entry := ⟨1743776899,4161502,by decide +kernel⟩
private def entry206 : Entry := ⟨4634551,392670,by decide +kernel⟩
private def entry207 : Entry := ⟨22889,1073741822,by decide +kernel⟩
private def entry208 : Entry := ⟨3301,4294967286,by decide +kernel⟩
private def entry212 : Entry := ⟨195071,4290772926,by decide +kernel⟩
private def entry214 : Entry := ⟨6152191,931002326,by decide +kernel⟩
private def entry219 : Entry := ⟨219,34359738238,by decide +kernel⟩
private def entry225 : Entry := ⟨249727,67100158,by decide +kernel⟩
private def entry226 : Entry := ⟨6758431,16777214,by decide +kernel⟩
private def entry232 : Entry := ⟨52813,134182910,by decide +kernel⟩
private def entry236 : Entry := ⟨1572511,134217566,by decide +kernel⟩
private def entry237 : Entry := ⟨262111,272728326140,by decide +kernel⟩
private def entry241 : Entry := ⟨38273023,4286054398,by decide +kernel⟩
private def entry259 : Entry := ⟨10217469,2063998,by decide +kernel⟩
private def entry263 : Entry := ⟨16248823,33554430,by decide +kernel⟩
private def entry265 : Entry := ⟨76545829,66551798,by decide +kernel⟩
private def entry272 : Entry := ⟨33554167,4294967262,by decide +kernel⟩
private def entry281 : Entry := ⟨60079,134209532,by decide +kernel⟩
private def entry290 : Entry := ⟨106483,17179869174,by decide +kernel⟩
private def entry295 : Entry := ⟨1274611,7864310,by decide +kernel⟩
private def entry301 : Entry := ⟨31231,8589934590,by decide +kernel⟩
private def entry302 : Entry := ⟨7519,67108702,by decide +kernel⟩
private def entry306 : Entry := ⟨294141,25155550,by decide +kernel⟩
private def entry310 : Entry := ⟨48767,137371844542,by decide +kernel⟩
private def entry311 : Entry := ⟨311,137371844606,by decide +kernel⟩
private def entry315 : Entry := ⟨843673,4194294,by decide +kernel⟩
private def entry325 : Entry := ⟨253951,4127063900,by decide +kernel⟩
private def entry332 : Entry := ⟨1572607,268427262,by decide +kernel⟩
private def entry334 : Entry := ⟨50320351,67106270,by decide +kernel⟩
private def entry337 : Entry := ⟨247777,503316446,by decide +kernel⟩
private def entry344 : Entry := ⟨2147483647,536870910,by decide +kernel⟩
private def entry346 : Entry := ⟨76536631,523774,by decide +kernel⟩
private def entry359 : Entry := ⟨32505727,16777214,by decide +kernel⟩
private def entry363 : Entry := ⟨536866807,134086654,by decide +kernel⟩
private def entry372 : Entry := ⟨1248913,134217598,by decide +kernel⟩
private def entry381 : Entry := ⟨381,2198886806904,by decide +kernel⟩
private def entry382 : Entry := ⟨9661,137438953470,by decide +kernel⟩
private def entry383 : Entry := ⟨383,34909494111994,by decide +kernel⟩
private def entry386 : Entry := ⟨2147477503,16744446,by decide +kernel⟩
private def entry388 : Entry := ⟨1572663,11534334,by decide +kernel⟩
private def entry399 : Entry := ⟨13500313,2095102,by decide +kernel⟩
private def entry402 : Entry := ⟨393213,1072954366,by decide +kernel⟩
private def entry404 : Entry := ⟨12534271,33415166,by decide +kernel⟩
private def entry405 : Entry := ⟨101443,32061259646,by decide +kernel⟩
private def entry406 : Entry := ⟨962329,268400630,by decide +kernel⟩
private def entry407 : Entry := ⟨66584449,260046846,by decide +kernel⟩
private def entry414 : Entry := ⟨384977,16707326,by decide +kernel⟩
private def entry418 : Entry := ⟨871889281,33554422,by decide +kernel⟩
private def entry419 : Entry := ⟨499423,1073741694,by decide +kernel⟩
private def entry421 : Entry := ⟨2483,1874852842,by decide +kernel⟩
private def entry422 : Entry := ⟨366427,134217694,by decide +kernel⟩
private def entry430 : Entry := ⟨3405823,2139095038,by decide +kernel⟩
private def entry436 : Entry := ⟨962359,67108830,by decide +kernel⟩
private def entry447 : Entry := ⟨45811,4292867964,by decide +kernel⟩
private def entry454 : Entry := ⟨1564481,4290772990,by decide +kernel⟩
private def entry455 : Entry := ⟨1073733343,4161534,by decide +kernel⟩
private def entry473 : Entry := ⟨524221,17045127166,by decide +kernel⟩
private def entry475 : Entry := ⟨37591,528473980,by decide +kernel⟩
private def entry481 : Entry := ⟨481,33512918,by decide +kernel⟩
private def entry484 : Entry := ⟨9763,1073741822,by decide +kernel⟩
private def entry485 : Entry := ⟨5056509,268434924,by decide +kernel⟩
private def entry487 : Entry := ⟨487,4397509640158,by decide +kernel⟩
private def entry489 : Entry := ⟨12582813,8126078,by decide +kernel⟩
private def entry492 : Entry := ⟨1523,2130690042,by decide +kernel⟩
private def entry495 : Entry := ⟨6151441,33554422,by decide +kernel⟩
private def entry497 : Entry := ⟨28555073,12565502,by decide +kernel⟩
private def entry500 : Entry := ⟨1531,8554280796,by decide +kernel⟩
private def entry503 : Entry := ⟨9568183,524286,by decide +kernel⟩
private def entry521 : Entry := ⟨27241603,268435454,by decide +kernel⟩
private def entry522 : Entry := ⟨16646017,1073741308,by decide +kernel⟩
private def entry525 : Entry := ⟨95377,67108860,by decide +kernel⟩
private def entry530 : Entry := ⟨7747,1073733628,by decide +kernel⟩
private def entry534 : Entry := ⟨48991,65011198,by decide +kernel⟩
private def entry539 : Entry := ⟨524287,136902082524,by decide +kernel⟩
private def entry540 : Entry := ⟨13943,536604590,by decide +kernel⟩
private def entry544 : Entry := ⟨24257,1082331754478,by decide +kernel⟩
private def entry546 : Entry := ⟨3104887,8388604,by decide +kernel⟩
private def entry548 : Entry := ⟨6290679,16774652,by decide +kernel⟩
private def entry552 : Entry := ⟨30451,33554268,by decide +kernel⟩
private def entry558 : Entry := ⟨1236727,16777212,by decide +kernel⟩
private def entry560 : Entry := ⟨11901,125827068,by decide +kernel⟩
private def entry561 : Entry := ⟨67108351,134184950,by decide +kernel⟩
private def entry564 : Entry := ⟨127926013,1065353086,by decide +kernel⟩
private def entry567 : Entry := ⟨212953,1065353086,by decide +kernel⟩
private def entry569 : Entry := ⟨2466721,64486782,by decide +kernel⟩
private def entry572 : Entry := ⟨63463,4294967294,by decide +kernel⟩
private def entry573 : Entry := ⟨573,511101091766,by decide +kernel⟩
private def entry575 : Entry := ⟨4699,1073709044,by decide +kernel⟩
private def entry578 : Entry := ⟨33548287,4294967294,by decide +kernel⟩
private def entry586 : Entry := ⟨1572861,100136444,by decide +kernel⟩
private def entry592 : Entry := ⟨25100287,16777212,by decide +kernel⟩
private def entry596 : Entry := ⟨63487,8589934590,by decide +kernel⟩
private def entry598 : Entry := ⟨13631449,8355806,by decide +kernel⟩
private def entry607 : Entry := ⟨607,137403301852,by decide +kernel⟩
private def entry610 : Entry := ⟨1073602561,524284,by decide +kernel⟩
private def entry611 : Entry := ⟨611,120254626750,by decide +kernel⟩
private def entry616 : Entry := ⟨1568767,134086622,by decide +kernel⟩
private def entry619 : Entry := ⟨210943,34359738366,by decide +kernel⟩
private def entry620 : Entry := ⟨1651,137438429180,by decide +kernel⟩
private def entry632 : Entry := ⟨1663,985128058714110,by decide +kernel⟩
private def entry647 : Entry := ⟨499651,368959486,by decide +kernel⟩
private def entry649 : Entry := ⟨786271,4261279742,by decide +kernel⟩
private def entry661 : Entry := ⟨196870111,4161022,by decide +kernel⟩
private def entry669 : Entry := ⟨1994623,2094974,by decide +kernel⟩
private def entry680 : Entry := ⟨49217527,4194300,by decide +kernel⟩
private def entry684 : Entry := ⟨49141,2198980788062,by decide +kernel⟩
private def entry686 : Entry := ⟨49143,8564768758,by decide +kernel⟩
private def entry687 : Entry := ⟨133168771,8386558,by decide +kernel⟩
private def entry698 : Entry := ⟨5853,8306558,by decide +kernel⟩
private def entry702 : Entry := ⟨61531,1073217534,by decide +kernel⟩
private def entry703 : Entry := ⟨100644861,4194238,by decide +kernel⟩
private def entry707 : Entry := ⟨499711,2013265790,by decide +kernel⟩
private def entry709 : Entry := ⟨54493183,260046846,by decide +kernel⟩
private def entry710 : Entry := ⟨7927,34324086782,by decide +kernel⟩
private def entry711 : Entry := ⟨1703923,16742390,by decide +kernel⟩
private def entry716 : Entry := ⟨7933,2147483510,by decide +kernel⟩
private def entry717 : Entry := ⟨3128771,2147483646,by decide +kernel⟩
private def entry725 : Entry := ⟨780161,4194234,by decide +kernel⟩
private def entry732 : Entry := ⟨61561,100655092,by decide +kernel⟩
private def entry733 : Entry := ⟨155383,8589901822,by decide +kernel⟩
private def entry744 : Entry := ⟨49209343,2097150,by decide +kernel⟩
private def entry751 : Entry := ⟨16777183,1073741822,by decide +kernel⟩
private def entry758 : Entry := ⟨1566847,268435454,by decide +kernel⟩
private def entry761 : Entry := ⟨761,16101933054,by decide +kernel⟩
private def entry768 : Entry := ⟨24481,137438911998,by decide +kernel⟩
private def entry772 : Entry := ⟨121399,8247260,by decide +kernel⟩
private def entry791 : Entry := ⟨3145341,64749436,by decide +kernel⟩
private def entry798 : Entry := ⟨63963007,266338268,by decide +kernel⟩
private def entry805 : Entry := ⟨2867,4293640122,by decide +kernel⟩
private def entry809 : Entry := ⟨786431,8589934590,by decide +kernel⟩
private def entry811 : Entry := ⟨13183,68719476734,by decide +kernel⟩
private def entry814 : Entry := ⟨5969,268435454,by decide +kernel⟩
private def entry816 : Entry := ⟨100662501,14385140,by decide +kernel⟩
private def entry817 : Entry := ⟨4706301,4022142,by decide +kernel⟩
private def entry821 : Entry := ⟨6815731,3669374,by decide +kernel⟩
private def entry823 : Entry := ⟨823,2199023253502,by decide +kernel⟩
private def entry828 : Entry := ⟨315283,536346486,by decide +kernel⟩
private def entry829 : Entry := ⟨1689607,16777214,by decide +kernel⟩
private def entry834 : Entry := ⟨4849627,16646142,by decide +kernel⟩
private def entry849 : Entry := ⟨1685503,515396075518,by decide +kernel⟩
private def entry850 : Entry := ⟨25034561,133955582,by decide +kernel⟩
private def entry851 : Entry := ⟨3137153,506814,by decide +kernel⟩
private def entry852 : Entry := ⟨6007,136902074366,by decide +kernel⟩
private def entry858 : Entry := ⟨24571,4286578652,by decide +kernel⟩
private def entry860 : Entry := ⟨2080387,34359730142,by decide +kernel⟩
private def entry862 : Entry := ⟨12580093,524286,by decide +kernel⟩
private def entry865 : Entry := ⟨19423,34359705590,by decide +kernel⟩
private def entry870 : Entry := ⟨2096893,1073741822,by decide +kernel⟩
private def entry874 : Entry := ⟨3967,68719345116,by decide +kernel⟩
private def entry877 : Entry := ⟨211201,60129509334,by decide +kernel⟩
private def entry880 : Entry := ⟨100138817,532606974,by decide +kernel⟩
private def entry884 : Entry := ⟨1195813,4194174,by decide +kernel⟩
private def entry887 : Entry := ⟨887,2181822409658,by decide +kernel⟩
private def entry888 : Entry := ⟨804037,134209534,by decide +kernel⟩
private def entry892 : Entry := ⟨783421,33030134,by decide +kernel⟩
private def entry900 : Entry := ⟨12241,2146819924,by decide +kernel⟩
private def entry909 : Entry := ⟨776221,33553790,by decide +kernel⟩
private def entry911 : Entry := ⟨1186561,4055038,by decide +kernel⟩
private def entry916 : Entry := ⟨16381,2199023253502,by decide +kernel⟩
private def entry918 : Entry := ⟨31981507,33554398,by decide +kernel⟩
private def entry919 : Entry := ⟨1015423,268435446,by decide +kernel⟩
private def entry920 : Entry := ⟨1951,1090239985526,by decide +kernel⟩
private def entry921 : Entry := ⟨770047,4292739070,by decide +kernel⟩
private def entry932 : Entry := ⟨248623489,31449078,by decide +kernel⟩
private def entry936 : Entry := ⟨6091,527955934,by decide +kernel⟩
private def entry947 : Entry := ⟨6290047,268435452,by decide +kernel⟩
private def entry949 : Entry := ⟨6267367,1073741790,by decide +kernel⟩
private def entry951 : Entry := ⟨1048447,34359599100,by decide +kernel⟩
private def entry957 : Entry := ⟨7995331,8388574,by decide +kernel⟩
private def entry958 : Entry := ⟨783487,25769803774,by decide +kernel⟩
private def entry962 : Entry := ⟨391711,134084604,by decide +kernel⟩
private def entry966 : Entry := ⟨6121,94488754044,by decide +kernel⟩
private def entry971 : Entry := ⟨109051903,8245296988158,by decide +kernel⟩
private def entry972 : Entry := ⟨154591,68719476726,by decide +kernel⟩
private def entry974 : Entry := ⟨8191,962072674140,by decide +kernel⟩
private def entry976 : Entry := ⟨54001663,66584574,by decide +kernel⟩
private def entry978 : Entry := ⟨31981567,2097150,by decide +kernel⟩
private def entry980 : Entry := ⟨762889,25157470,by decide +kernel⟩
private def entry984 : Entry := ⟨303067,2096638,by decide +kernel⟩
private def entry988 : Entry := ⟨6143,8589913850,by decide +kernel⟩
private def entry991 : Entry := ⟨991,2147481590,by decide +kernel⟩
private def entry994 : Entry := ⟨597943,134217726,by decide +kernel⟩
private def entry998 : Entry := ⟨432539521,16775166,by decide +kernel⟩
private def entry999 : Entry := ⟨3061,60129542140,by decide +kernel⟩
private def entry1001 : Entry := ⟨4811647,2147483646,by decide +kernel⟩
private def entry1002 : Entry := ⟨15990781,8388606,by decide +kernel⟩
private def entry1009 : Entry := ⟨1040257,16646142,by decide +kernel⟩
private def entry1013 : Entry := ⟨97927,8587836926,by decide +kernel⟩
private def entry1014 : Entry := ⟨18541,394091902,by decide +kernel⟩
private def entry1016 : Entry := ⟨18986881,268435446,by decide +kernel⟩
private def entry1017 : Entry := ⟨7995391,5765084,by decide +kernel⟩
private def entry1020 : Entry := ⟨61849,2147483646,by decide +kernel⟩
private def entry1023 : Entry := ⟨9271,536838132,by decide +kernel⟩
def lookup (t : ℕ) : Option Entry :=
  let slot := Nat.mod t 1031
  (if Nat.blt slot 515 then (if Nat.blt slot 257 then (if Nat.blt slot 128 then (if Nat.blt slot 64 then (if Nat.blt slot 32 then (if Nat.blt slot 16 then (if Nat.blt slot 8 then (if Nat.blt slot 4 then (if Nat.blt slot 2 then some entry1 else
  some entry3) else
  none) else
  (if Nat.blt slot 12 then some entry8 else
  (if Nat.blt slot 14 then (if Nat.blt slot 13 then some entry12 else
  some entry13) else
  none))) else
  (if Nat.blt slot 24 then (if Nat.blt slot 20 then (if Nat.blt slot 18 then some entry17 else
  (if Nat.blt slot 19 then some entry18 else
  some entry19)) else
  some entry23) else
  (if Nat.blt slot 28 then some entry24 else
  (if Nat.blt slot 30 then none else
  (if Nat.blt slot 31 then some entry30 else
  some entry31))))) else
  (if Nat.blt slot 48 then (if Nat.blt slot 40 then (if Nat.blt slot 36 then some entry33 else
  (if Nat.blt slot 38 then some entry37 else
  some entry39)) else
  (if Nat.blt slot 44 then none else
  (if Nat.blt slot 46 then none else
  (if Nat.blt slot 47 then some entry46 else
  some entry47)))) else
  (if Nat.blt slot 56 then some entry52 else
  (if Nat.blt slot 60 then some entry57 else
  (if Nat.blt slot 62 then some entry61 else
  some entry62))))) else
  (if Nat.blt slot 96 then (if Nat.blt slot 80 then (if Nat.blt slot 72 then (if Nat.blt slot 68 then (if Nat.blt slot 66 then some entry64 else
  some entry67) else
  none) else
  (if Nat.blt slot 76 then some entry73 else
  some entry77)) else
  (if Nat.blt slot 88 then (if Nat.blt slot 84 then (if Nat.blt slot 82 then (if Nat.blt slot 81 then some entry80 else
  some entry81) else
  none) else
  (if Nat.blt slot 86 then (if Nat.blt slot 85 then some entry84 else
  some entry85) else
  none)) else
  (if Nat.blt slot 92 then some entry89 else
  some entry92))) else
  (if Nat.blt slot 112 then (if Nat.blt slot 104 then (if Nat.blt slot 100 then some entry97 else
  (if Nat.blt slot 102 then none else
  (if Nat.blt slot 103 then some entry102 else
  some entry103))) else
  some entry111) else
  (if Nat.blt slot 120 then (if Nat.blt slot 116 then some entry112 else
  some entry118) else
  (if Nat.blt slot 124 then (if Nat.blt slot 122 then some entry121 else
  some entry122) else
  some entry127))))) else
  (if Nat.blt slot 192 then (if Nat.blt slot 160 then (if Nat.blt slot 144 then (if Nat.blt slot 136 then (if Nat.blt slot 132 then some entry130 else
  some entry134) else
  (if Nat.blt slot 140 then some entry138 else
  (if Nat.blt slot 142 then some entry140 else
  (if Nat.blt slot 143 then some entry142 else
  some entry143)))) else
  (if Nat.blt slot 152 then (if Nat.blt slot 148 then (if Nat.blt slot 146 then some entry145 else
  some entry146) else
  (if Nat.blt slot 150 then none else
  (if Nat.blt slot 151 then some entry150 else
  some entry151))) else
  some entry152)) else
  (if Nat.blt slot 176 then (if Nat.blt slot 168 then some entry163 else
  (if Nat.blt slot 172 then some entry169 else
  (if Nat.blt slot 174 then (if Nat.blt slot 173 then some entry172 else
  some entry173) else
  none))) else
  (if Nat.blt slot 184 then (if Nat.blt slot 180 then none else
  (if Nat.blt slot 182 then none else
  (if Nat.blt slot 183 then some entry182 else
  some entry183))) else
  (if Nat.blt slot 188 then some entry184 else
  some entry191)))) else
  (if Nat.blt slot 224 then (if Nat.blt slot 208 then (if Nat.blt slot 200 then (if Nat.blt slot 196 then (if Nat.blt slot 194 then some entry192 else
  some entry195) else
  none) else
  (if Nat.blt slot 204 then (if Nat.blt slot 202 then (if Nat.blt slot 201 then some entry200 else
  some entry201) else
  none) else
  (if Nat.blt slot 206 then some entry204 else
  (if Nat.blt slot 207 then some entry206 else
  some entry207)))) else
  (if Nat.blt slot 216 then (if Nat.blt slot 212 then some entry208 else
  (if Nat.blt slot 214 then some entry212 else
  some entry214)) else
  some entry219)) else
  (if Nat.blt slot 240 then (if Nat.blt slot 232 then (if Nat.blt slot 228 then (if Nat.blt slot 226 then some entry225 else
  some entry226) else
  none) else
  (if Nat.blt slot 236 then some entry232 else
  (if Nat.blt slot 238 then (if Nat.blt slot 237 then some entry236 else
  some entry237) else
  none))) else
  some entry241)))) else
  (if Nat.blt slot 386 then (if Nat.blt slot 321 then (if Nat.blt slot 289 then (if Nat.blt slot 273 then (if Nat.blt slot 265 then (if Nat.blt slot 261 then some entry259 else
  some entry263) else
  (if Nat.blt slot 269 then some entry265 else
  some entry272)) else
  some entry281) else
  (if Nat.blt slot 305 then (if Nat.blt slot 297 then (if Nat.blt slot 293 then some entry290 else
  some entry295) else
  (if Nat.blt slot 301 then none else
  (if Nat.blt slot 303 then (if Nat.blt slot 302 then some entry301 else
  some entry302) else
  none))) else
  (if Nat.blt slot 313 then (if Nat.blt slot 309 then some entry306 else
  (if Nat.blt slot 311 then some entry310 else
  some entry311)) else
  some entry315))) else
  (if Nat.blt slot 353 then (if Nat.blt slot 337 then (if Nat.blt slot 329 then some entry325 else
  (if Nat.blt slot 333 then some entry332 else
  some entry334)) else
  (if Nat.blt slot 345 then (if Nat.blt slot 341 then some entry337 else
  some entry344) else
  some entry346)) else
  (if Nat.blt slot 369 then (if Nat.blt slot 361 then some entry359 else
  some entry363) else
  (if Nat.blt slot 377 then some entry372 else
  (if Nat.blt slot 381 then none else
  (if Nat.blt slot 383 then (if Nat.blt slot 382 then some entry381 else
  some entry382) else
  some entry383)))))) else
  (if Nat.blt slot 450 then (if Nat.blt slot 418 then (if Nat.blt slot 402 then (if Nat.blt slot 394 then (if Nat.blt slot 390 then (if Nat.blt slot 388 then some entry386 else
  some entry388) else
  none) else
  some entry399) else
  (if Nat.blt slot 410 then (if Nat.blt slot 406 then (if Nat.blt slot 404 then some entry402 else
  (if Nat.blt slot 405 then some entry404 else
  some entry405)) else
  (if Nat.blt slot 408 then (if Nat.blt slot 407 then some entry406 else
  some entry407) else
  none)) else
  some entry414)) else
  (if Nat.blt slot 434 then (if Nat.blt slot 426 then (if Nat.blt slot 422 then (if Nat.blt slot 420 then (if Nat.blt slot 419 then some entry418 else
  some entry419) else
  some entry421) else
  some entry422) else
  some entry430) else
  (if Nat.blt slot 442 then some entry436 else
  some entry447))) else
  (if Nat.blt slot 482 then (if Nat.blt slot 466 then (if Nat.blt slot 458 then (if Nat.blt slot 454 then none else
  (if Nat.blt slot 456 then (if Nat.blt slot 455 then some entry454 else
  some entry455) else
  none)) else
  none) else
  (if Nat.blt slot 474 then some entry473 else
  (if Nat.blt slot 478 then some entry475 else
  some entry481))) else
  (if Nat.blt slot 498 then (if Nat.blt slot 490 then (if Nat.blt slot 486 then (if Nat.blt slot 484 then none else
  (if Nat.blt slot 485 then some entry484 else
  some entry485)) else
  (if Nat.blt slot 488 then some entry487 else
  some entry489)) else
  (if Nat.blt slot 494 then some entry492 else
  (if Nat.blt slot 496 then some entry495 else
  some entry497))) else
  (if Nat.blt slot 506 then (if Nat.blt slot 502 then some entry500 else
  some entry503) else
  none)))))) else
  (if Nat.blt slot 773 then (if Nat.blt slot 644 then (if Nat.blt slot 579 then (if Nat.blt slot 547 then (if Nat.blt slot 531 then (if Nat.blt slot 523 then (if Nat.blt slot 519 then none else
  (if Nat.blt slot 521 then none else
  (if Nat.blt slot 522 then some entry521 else
  some entry522))) else
  (if Nat.blt slot 527 then some entry525 else
  some entry530)) else
  (if Nat.blt slot 539 then some entry534 else
  (if Nat.blt slot 543 then (if Nat.blt slot 541 then (if Nat.blt slot 540 then some entry539 else
  some entry540) else
  none) else
  (if Nat.blt slot 545 then some entry544 else
  some entry546)))) else
  (if Nat.blt slot 563 then (if Nat.blt slot 555 then (if Nat.blt slot 551 then some entry548 else
  some entry552) else
  (if Nat.blt slot 559 then some entry558 else
  (if Nat.blt slot 561 then some entry560 else
  some entry561))) else
  (if Nat.blt slot 571 then (if Nat.blt slot 567 then some entry564 else
  (if Nat.blt slot 569 then some entry567 else
  some entry569)) else
  (if Nat.blt slot 575 then (if Nat.blt slot 573 then some entry572 else
  some entry573) else
  (if Nat.blt slot 577 then some entry575 else
  some entry578))))) else
  (if Nat.blt slot 611 then (if Nat.blt slot 595 then (if Nat.blt slot 587 then some entry586 else
  some entry592) else
  (if Nat.blt slot 603 then (if Nat.blt slot 599 then (if Nat.blt slot 597 then some entry596 else
  some entry598) else
  none) else
  (if Nat.blt slot 607 then none else
  (if Nat.blt slot 609 then some entry607 else
  some entry610)))) else
  (if Nat.blt slot 627 then (if Nat.blt slot 619 then (if Nat.blt slot 615 then some entry611 else
  some entry616) else
  (if Nat.blt slot 623 then (if Nat.blt slot 621 then (if Nat.blt slot 620 then some entry619 else
  some entry620) else
  none) else
  none)) else
  some entry632))) else
  (if Nat.blt slot 708 then (if Nat.blt slot 676 then (if Nat.blt slot 660 then (if Nat.blt slot 652 then (if Nat.blt slot 648 then some entry647 else
  some entry649) else
  none) else
  (if Nat.blt slot 668 then some entry661 else
  some entry669)) else
  (if Nat.blt slot 692 then (if Nat.blt slot 684 then some entry680 else
  (if Nat.blt slot 688 then (if Nat.blt slot 686 then some entry684 else
  (if Nat.blt slot 687 then some entry686 else
  some entry687)) else
  none)) else
  (if Nat.blt slot 700 then some entry698 else
  (if Nat.blt slot 704 then (if Nat.blt slot 702 then none else
  (if Nat.blt slot 703 then some entry702 else
  some entry703)) else
  some entry707)))) else
  (if Nat.blt slot 740 then (if Nat.blt slot 724 then (if Nat.blt slot 716 then (if Nat.blt slot 712 then (if Nat.blt slot 710 then some entry709 else
  (if Nat.blt slot 711 then some entry710 else
  some entry711)) else
  none) else
  (if Nat.blt slot 720 then (if Nat.blt slot 718 then (if Nat.blt slot 717 then some entry716 else
  some entry717) else
  none) else
  none)) else
  (if Nat.blt slot 732 then some entry725 else
  (if Nat.blt slot 736 then (if Nat.blt slot 734 then (if Nat.blt slot 733 then some entry732 else
  some entry733) else
  none) else
  none))) else
  (if Nat.blt slot 756 then (if Nat.blt slot 748 then some entry744 else
  some entry751) else
  (if Nat.blt slot 764 then (if Nat.blt slot 760 then some entry758 else
  some entry761) else
  (if Nat.blt slot 768 then none else
  (if Nat.blt slot 770 then some entry768 else
  some entry772))))))) else
  (if Nat.blt slot 902 then (if Nat.blt slot 837 then (if Nat.blt slot 805 then (if Nat.blt slot 789 then none else
  (if Nat.blt slot 797 then some entry791 else
  some entry798)) else
  (if Nat.blt slot 821 then (if Nat.blt slot 813 then (if Nat.blt slot 809 then some entry805 else
  (if Nat.blt slot 811 then some entry809 else
  some entry811)) else
  (if Nat.blt slot 817 then (if Nat.blt slot 815 then some entry814 else
  some entry816) else
  some entry817)) else
  (if Nat.blt slot 829 then (if Nat.blt slot 825 then (if Nat.blt slot 823 then some entry821 else
  some entry823) else
  some entry828) else
  (if Nat.blt slot 833 then some entry829 else
  some entry834)))) else
  (if Nat.blt slot 869 then (if Nat.blt slot 853 then (if Nat.blt slot 845 then none else
  (if Nat.blt slot 849 then none else
  (if Nat.blt slot 851 then (if Nat.blt slot 850 then some entry849 else
  some entry850) else
  (if Nat.blt slot 852 then some entry851 else
  some entry852)))) else
  (if Nat.blt slot 861 then (if Nat.blt slot 857 then none else
  (if Nat.blt slot 859 then some entry858 else
  some entry860)) else
  (if Nat.blt slot 865 then some entry862 else
  some entry865))) else
  (if Nat.blt slot 885 then (if Nat.blt slot 877 then (if Nat.blt slot 873 then some entry870 else
  some entry874) else
  (if Nat.blt slot 881 then (if Nat.blt slot 879 then some entry877 else
  some entry880) else
  some entry884)) else
  (if Nat.blt slot 893 then (if Nat.blt slot 889 then (if Nat.blt slot 887 then none else
  (if Nat.blt slot 888 then some entry887 else
  some entry888)) else
  some entry892) else
  some entry900)))) else
  (if Nat.blt slot 966 then (if Nat.blt slot 934 then (if Nat.blt slot 918 then (if Nat.blt slot 910 then some entry909 else
  (if Nat.blt slot 914 then some entry911 else
  some entry916)) else
  (if Nat.blt slot 926 then (if Nat.blt slot 922 then (if Nat.blt slot 920 then (if Nat.blt slot 919 then some entry918 else
  some entry919) else
  (if Nat.blt slot 921 then some entry920 else
  some entry921)) else
  none) else
  some entry932)) else
  (if Nat.blt slot 950 then (if Nat.blt slot 942 then some entry936 else
  (if Nat.blt slot 946 then none else
  (if Nat.blt slot 948 then some entry947 else
  some entry949))) else
  (if Nat.blt slot 958 then (if Nat.blt slot 954 then some entry951 else
  some entry957) else
  (if Nat.blt slot 962 then some entry958 else
  some entry962)))) else
  (if Nat.blt slot 998 then (if Nat.blt slot 982 then (if Nat.blt slot 974 then (if Nat.blt slot 970 then some entry966 else
  (if Nat.blt slot 972 then some entry971 else
  some entry972)) else
  (if Nat.blt slot 978 then (if Nat.blt slot 976 then some entry974 else
  some entry976) else
  (if Nat.blt slot 980 then some entry978 else
  some entry980))) else
  (if Nat.blt slot 990 then (if Nat.blt slot 986 then some entry984 else
  some entry988) else
  (if Nat.blt slot 994 then some entry991 else
  some entry994))) else
  (if Nat.blt slot 1014 then (if Nat.blt slot 1006 then (if Nat.blt slot 1002 then (if Nat.blt slot 1000 then (if Nat.blt slot 999 then some entry998 else
  some entry999) else
  some entry1001) else
  some entry1002) else
  (if Nat.blt slot 1010 then some entry1009 else
  some entry1013)) else
  (if Nat.blt slot 1022 then (if Nat.blt slot 1018 then (if Nat.blt slot 1016 then some entry1014 else
  (if Nat.blt slot 1017 then some entry1016 else
  some entry1017)) else
  some entry1020) else
  some entry1023)))))))
def cached (t b q : ℕ) : Bool := permits (lookup t) t b q
end CapacityRowCache

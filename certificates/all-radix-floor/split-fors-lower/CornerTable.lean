import CornerCore

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SplitForsCorners

def rows16_1 : List Certificate := [
  .trivial ⟨1,2,21,21⟩,
  .trivial ⟨1,7,19,19⟩,
  .trivial ⟨1,11,15,15⟩,
  .trivial ⟨1,12,13,13⟩,
  .trivial ⟨1,13,12,12⟩,
  .trivial ⟨1,16,11,11⟩,
  .trivial ⟨1,17,9,9⟩,
  .trivial ⟨1,24,6,6⟩,
  .trivial ⟨1,30,5,5⟩,
  .trivial ⟨10,9,18,18⟩,
  .trivial ⟨10,10,15,15⟩,
  .affine ⟨13,9,16,16⟩ 0 6012347 924450 (-47837810),
  .trivial ⟨14,7,18,22⟩,
  .affine ⟨14,8,18,18⟩ 0 9441307 1766073 (-73762867),
  .affine ⟨14,10,13,22⟩ 0 4353169 642069 (-33355089),
  .affine ⟨14,10,14,14⟩ 0 11850116 2414561 (-92246018),
  .trivial ⟨14,11,13,13⟩,
  .trivial ⟨14,13,11,11⟩,
  .affine ⟨15,10,12,22⟩ 0 79184293 495526 (-1155704148),
  .affine ⟨15,11,11,11⟩ 0 186794296 655856 (-2764084297),
  .affine ⟨15,12,10,10⟩ 0 171643809 720381 (-2534762192),
  .affine ⟨15,13,9,9⟩ 0 186809657 654227 (-2764371372),
  .affine ⟨15,15,8,8⟩ 0 130260064 1192846 (-1898572655),
  .affine ⟨15,16,7,7⟩ 0 186814138 653751 (-2764455723),
  .affine ⟨15,20,6,6⟩ 0 172918364 3305297 (-2482139085)
]

theorem checked16_1 : (rows16_1.all (valid 2792 1)) = true := by
  decide +kernel

theorem covered16_1 : compatible 2792 1 SplitForsRisk.boxes16 rows16_1 := by
  decide +kernel

def rows16_2 : List Certificate := [
  .trivial ⟨2,2,21,21⟩,
  .trivial ⟨2,7,19,19⟩,
  .trivial ⟨2,11,15,15⟩,
  .trivial ⟨2,12,13,13⟩,
  .trivial ⟨2,13,12,12⟩,
  .trivial ⟨2,16,11,11⟩,
  .trivial ⟨2,17,9,9⟩,
  .trivial ⟨2,24,6,6⟩,
  .trivial ⟨2,30,5,5⟩,
  .trivial ⟨10,9,18,18⟩,
  .trivial ⟨10,10,15,15⟩,
  .trivial ⟨13,9,16,16⟩,
  .trivial ⟨14,7,18,22⟩,
  .trivial ⟨14,8,18,18⟩,
  .trivial ⟨14,10,13,22⟩,
  .trivial ⟨14,10,14,14⟩,
  .trivial ⟨14,11,13,13⟩,
  .trivial ⟨14,13,11,11⟩,
  .affine ⟨15,10,12,22⟩ 5000 268835 560441 (11113658),
  .trivial ⟨15,11,11,11⟩,
  .trivial ⟨15,12,10,10⟩,
  .trivial ⟨15,13,9,9⟩,
  .trivial ⟨15,15,8,8⟩,
  .trivial ⟨15,16,7,7⟩,
  .trivial ⟨15,20,6,6⟩,
  .affine ⟨16,8,15,22⟩ 5000 209537 226063 (4958625),
  .trivial ⟨16,8,16,16⟩,
  .affine ⟨16,9,13,22⟩ 5000 214532 212136 (4612271),
  .trivial ⟨16,9,14,14⟩,
  .trivial ⟨16,30,4,4⟩,
  .trivial ⟨16,34,3,3⟩,
  .trivial ⟨16,41,2,2⟩,
  .trivial ⟨18,10,12,12⟩,
  .affine ⟨19,7,18,18⟩ 5000 956672 575744 (5466007),
  .affine ⟨21,8,15,20⟩ 5000 1879245 666934 (-2072320),
  .trivial ⟨21,20,5,5⟩,
  .trivial ⟨21,26,4,4⟩,
  .affine ⟨22,7,17,17⟩ 5000 2157568 687035 (-4803866),
  .affine ⟨22,8,15,15⟩ 5000 3125760 500000000 (9471879319),
  .affine ⟨22,9,13,13⟩ 5000 3125760 500000000 (9471879319),
  .trivial ⟨23,5,20,20⟩,
  .affine ⟨23,6,19,19⟩ 0 1621467 293312 (-8824874),
  .affine ⟨24,11,10,10⟩ 0 6568482 500000000 (9429513575),
  .affine ⟨24,13,8,8⟩ 0 5380247 1637421 (-25116606),
  .affine ⟨25,8,14,14⟩ 0 6108964 1393105 (-38503214),
  .affine ⟨25,10,9,21⟩ 0 2446416 308855 (-18043426),
  .affine ⟨25,11,9,9⟩ 0 4215129 715820 (-29716794),
  .affine ⟨25,16,6,22⟩ 0 4932661 1815657 (-16359090),
  .affine ⟨25,18,5,5⟩ 0 3978596 749946 (-26099765),
  .affine ⟨26,10,9,9⟩ 0 3700815 447277 (-30065432),
  .affine ⟨27,7,15,15⟩ 0 7134262 1213709 (-55769748),
  .affine ⟨27,9,10,10⟩ 0 4375427 479483 (-37946159),
  .affine ⟨27,13,6,22⟩ 0 3915521 503429 (-31320839),
  .affine ⟨27,13,7,7⟩ 0 7219145 1144921 (-58455351),
  .affine ⟨30,13,6,6⟩ 0 128931733 1319624 (-1874940892)
]

theorem checked16_2 : (rows16_2.all (valid 2792 2)) = true := by
  decide +kernel

theorem covered16_2 : compatible 2792 2 SplitForsRisk.boxes16 rows16_2 := by
  decide +kernel

def rows16_3 : List Certificate := [
  .trivial ⟨3,2,21,21⟩,
  .trivial ⟨3,7,19,19⟩,
  .trivial ⟨3,11,15,15⟩,
  .trivial ⟨3,12,13,13⟩,
  .trivial ⟨3,13,12,12⟩,
  .trivial ⟨3,16,11,11⟩,
  .trivial ⟨3,17,9,9⟩,
  .trivial ⟨3,24,6,6⟩,
  .trivial ⟨3,30,5,5⟩,
  .trivial ⟨10,9,18,18⟩,
  .trivial ⟨10,10,15,15⟩,
  .trivial ⟨13,9,16,16⟩,
  .trivial ⟨14,7,18,22⟩,
  .trivial ⟨14,8,18,18⟩,
  .trivial ⟨14,10,13,22⟩,
  .trivial ⟨14,10,14,14⟩,
  .trivial ⟨14,11,13,13⟩,
  .trivial ⟨14,13,11,11⟩,
  .trivial ⟨15,10,12,22⟩,
  .trivial ⟨15,11,11,11⟩,
  .trivial ⟨15,12,10,10⟩,
  .trivial ⟨15,13,9,9⟩,
  .trivial ⟨15,15,8,8⟩,
  .trivial ⟨15,16,7,7⟩,
  .trivial ⟨15,20,6,6⟩,
  .trivial ⟨16,8,15,22⟩,
  .trivial ⟨16,8,16,16⟩,
  .trivial ⟨16,9,13,22⟩,
  .trivial ⟨16,9,14,14⟩,
  .trivial ⟨16,30,4,4⟩,
  .trivial ⟨16,34,3,3⟩,
  .trivial ⟨16,41,2,2⟩,
  .trivial ⟨18,10,12,12⟩,
  .trivial ⟨19,7,18,18⟩,
  .trivial ⟨21,8,15,20⟩,
  .trivial ⟨21,20,5,5⟩,
  .trivial ⟨21,26,4,4⟩,
  .trivial ⟨22,7,17,17⟩,
  .trivial ⟨22,8,15,15⟩,
  .trivial ⟨22,9,13,13⟩,
  .trivial ⟨23,5,20,20⟩,
  .trivial ⟨23,6,19,19⟩,
  .trivial ⟨24,11,10,10⟩,
  .trivial ⟨24,13,8,8⟩,
  .trivial ⟨25,8,14,14⟩,
  .trivial ⟨25,10,9,21⟩,
  .trivial ⟨25,11,9,9⟩,
  .trivial ⟨25,16,6,22⟩,
  .trivial ⟨25,18,5,5⟩,
  .trivial ⟨26,10,9,9⟩,
  .trivial ⟨27,7,15,15⟩,
  .trivial ⟨27,9,10,10⟩,
  .affine ⟨27,13,6,22⟩ 0 620970 195898 (-824749),
  .trivial ⟨27,13,7,7⟩,
  .affine ⟨30,13,6,6⟩ 5000 1562880 500000000 (9488550039),
  .affine ⟨32,8,10,10⟩ 5000 1819346 609227 (-2717392),
  .trivial ⟨32,18,4,4⟩,
  .affine ⟨33,6,15,15⟩ 0 2898432 1304156 (-2936109),
  .affine ⟨34,18,3,3⟩ 5000 1903686 481048 (-6445203),
  .affine ⟨35,10,6,6⟩ 5000 2130190 453944 (-9666489),
  .affine ⟨39,6,10,10⟩ 0 4361866 582909 (-34977364),
  .affine ⟨43,10,3,3⟩ 0 7801255 783826 (-76227627),
  .affine ⟨45,10,2,2⟩ 0 82749326 736169 (-1200839731)
]

theorem checked16_3 : (rows16_3.all (valid 2792 3)) = true := by
  decide +kernel

theorem covered16_3 : compatible 2792 3 SplitForsRisk.boxes16 rows16_3 := by
  decide +kernel

def rows16_4 : List Certificate := [
  .trivial ⟨4,2,21,21⟩,
  .trivial ⟨4,7,19,19⟩,
  .trivial ⟨4,11,15,15⟩,
  .trivial ⟨4,12,13,13⟩,
  .trivial ⟨4,13,12,12⟩,
  .trivial ⟨4,16,11,11⟩,
  .trivial ⟨4,17,9,9⟩,
  .trivial ⟨4,24,6,6⟩,
  .trivial ⟨4,30,5,5⟩,
  .trivial ⟨10,9,18,18⟩,
  .trivial ⟨10,10,15,15⟩,
  .trivial ⟨13,9,16,16⟩,
  .trivial ⟨14,7,18,22⟩,
  .trivial ⟨14,8,18,18⟩,
  .trivial ⟨14,10,13,22⟩,
  .trivial ⟨14,10,14,14⟩,
  .trivial ⟨14,11,13,13⟩,
  .trivial ⟨14,13,11,11⟩,
  .trivial ⟨15,10,12,22⟩,
  .trivial ⟨15,11,11,11⟩,
  .trivial ⟨15,12,10,10⟩,
  .trivial ⟨15,13,9,9⟩,
  .trivial ⟨15,15,8,8⟩,
  .trivial ⟨15,16,7,7⟩,
  .trivial ⟨15,20,6,6⟩,
  .trivial ⟨16,8,15,22⟩,
  .trivial ⟨16,8,16,16⟩,
  .trivial ⟨16,9,13,22⟩,
  .trivial ⟨16,9,14,14⟩,
  .trivial ⟨16,30,4,4⟩,
  .trivial ⟨16,34,3,3⟩,
  .trivial ⟨16,41,2,2⟩,
  .trivial ⟨18,10,12,12⟩,
  .trivial ⟨19,7,18,18⟩,
  .trivial ⟨21,8,15,20⟩,
  .trivial ⟨21,20,5,5⟩,
  .trivial ⟨21,26,4,4⟩,
  .trivial ⟨22,7,17,17⟩,
  .trivial ⟨22,8,15,15⟩,
  .trivial ⟨22,9,13,13⟩,
  .trivial ⟨23,5,20,20⟩,
  .trivial ⟨23,6,19,19⟩,
  .trivial ⟨24,11,10,10⟩,
  .trivial ⟨24,13,8,8⟩,
  .trivial ⟨25,8,14,14⟩,
  .trivial ⟨25,10,9,21⟩,
  .trivial ⟨25,11,9,9⟩,
  .trivial ⟨25,16,6,22⟩,
  .trivial ⟨25,18,5,5⟩,
  .trivial ⟨26,10,9,9⟩,
  .trivial ⟨27,7,15,15⟩,
  .trivial ⟨27,9,10,10⟩,
  .trivial ⟨27,13,6,22⟩,
  .trivial ⟨27,13,7,7⟩,
  .trivial ⟨30,13,6,6⟩,
  .trivial ⟨32,8,10,10⟩,
  .trivial ⟨32,18,4,4⟩,
  .trivial ⟨33,6,15,15⟩,
  .trivial ⟨34,18,3,3⟩,
  .trivial ⟨35,10,6,6⟩,
  .affine ⟨39,6,10,10⟩ 5000 1111745 1405278 (19761671),
  .affine ⟨43,10,3,3⟩ 5000 1246895 347491 (-2286734),
  .affine ⟨45,10,2,2⟩ 5000 1364876 300259 (-4756066),
  .affine ⟨47,5,10,10⟩ 0 4518853 1631635 (-14889812),
  .affine ⟨51,5,2,2⟩ 0 2971422 373267 (-22733198),
  .affine ⟨52,2,1,1⟩ 0 3038295 314547 (-25221644)
]

theorem checked16_4 : (rows16_4.all (valid 2792 4)) = true := by
  decide +kernel

theorem covered16_4 : compatible 2792 4 SplitForsRisk.boxes16 rows16_4 := by
  decide +kernel

def rows16_5 : List Certificate := [
  .trivial ⟨5,2,21,21⟩,
  .trivial ⟨5,7,19,19⟩,
  .trivial ⟨5,11,15,15⟩,
  .trivial ⟨5,12,13,13⟩,
  .trivial ⟨5,13,12,12⟩,
  .trivial ⟨5,16,11,11⟩,
  .trivial ⟨5,17,9,9⟩,
  .trivial ⟨5,24,6,6⟩,
  .trivial ⟨5,30,5,5⟩,
  .trivial ⟨10,9,18,18⟩,
  .trivial ⟨10,10,15,15⟩,
  .trivial ⟨13,9,16,16⟩,
  .trivial ⟨14,7,18,22⟩,
  .trivial ⟨14,8,18,18⟩,
  .trivial ⟨14,10,13,22⟩,
  .trivial ⟨14,10,14,14⟩,
  .trivial ⟨14,11,13,13⟩,
  .trivial ⟨14,13,11,11⟩,
  .trivial ⟨15,10,12,22⟩,
  .trivial ⟨15,11,11,11⟩,
  .trivial ⟨15,12,10,10⟩,
  .trivial ⟨15,13,9,9⟩,
  .trivial ⟨15,15,8,8⟩,
  .trivial ⟨15,16,7,7⟩,
  .trivial ⟨15,20,6,6⟩,
  .trivial ⟨16,8,15,22⟩,
  .trivial ⟨16,8,16,16⟩,
  .trivial ⟨16,9,13,22⟩,
  .trivial ⟨16,9,14,14⟩,
  .trivial ⟨16,30,4,4⟩,
  .trivial ⟨16,34,3,3⟩,
  .trivial ⟨18,10,12,12⟩,
  .trivial ⟨19,7,18,18⟩,
  .trivial ⟨21,8,15,20⟩,
  .trivial ⟨21,20,5,5⟩,
  .trivial ⟨21,26,4,4⟩,
  .trivial ⟨22,7,17,17⟩,
  .trivial ⟨22,8,15,15⟩,
  .trivial ⟨22,9,13,13⟩,
  .trivial ⟨23,5,20,20⟩,
  .trivial ⟨23,6,19,19⟩,
  .trivial ⟨24,11,10,10⟩,
  .trivial ⟨24,13,8,8⟩,
  .trivial ⟨25,8,14,14⟩,
  .trivial ⟨25,10,9,21⟩,
  .trivial ⟨25,11,9,9⟩,
  .trivial ⟨25,16,6,22⟩,
  .trivial ⟨25,18,5,5⟩,
  .trivial ⟨26,10,9,9⟩,
  .trivial ⟨27,7,15,15⟩,
  .trivial ⟨27,9,10,10⟩,
  .trivial ⟨27,13,6,22⟩,
  .trivial ⟨27,13,7,7⟩,
  .trivial ⟨30,13,6,6⟩,
  .trivial ⟨32,8,10,10⟩,
  .trivial ⟨32,18,4,4⟩,
  .trivial ⟨33,6,15,15⟩,
  .trivial ⟨34,18,3,3⟩,
  .trivial ⟨35,10,6,6⟩,
  .trivial ⟨39,6,10,10⟩,
  .trivial ⟨43,10,3,3⟩,
  .affine ⟨45,10,2,2⟩ 5000 645731 473297 (6300784),
  .trivial ⟨47,5,10,10⟩,
  .affine ⟨51,5,2,2⟩ 5000 1079336 372223 (21689),
  .affine ⟨52,2,1,1⟩ 5000 988425 307784 (-486859)
]

theorem checked16_5 : (rows16_5.all (valid 2792 5)) = true := by
  decide +kernel

theorem covered16_5 : compatible 2792 5 SplitForsRisk.boxes16 rows16_5 := by
  decide +kernel

def rows16_6 : List Certificate := [
  .trivial ⟨6,2,21,21⟩,
  .trivial ⟨6,7,19,19⟩,
  .trivial ⟨6,11,15,15⟩,
  .trivial ⟨6,12,13,13⟩,
  .trivial ⟨6,13,12,12⟩,
  .trivial ⟨6,16,11,11⟩,
  .trivial ⟨6,17,9,9⟩,
  .trivial ⟨6,24,6,6⟩,
  .trivial ⟨10,9,18,18⟩,
  .trivial ⟨10,10,15,15⟩,
  .trivial ⟨13,9,16,16⟩,
  .trivial ⟨14,7,18,22⟩,
  .trivial ⟨14,8,18,18⟩,
  .trivial ⟨14,10,13,22⟩,
  .trivial ⟨14,10,14,14⟩,
  .trivial ⟨14,11,13,13⟩,
  .trivial ⟨14,13,11,11⟩,
  .trivial ⟨15,10,12,22⟩,
  .trivial ⟨15,11,11,11⟩,
  .trivial ⟨15,12,10,10⟩,
  .trivial ⟨15,13,9,9⟩,
  .trivial ⟨15,15,8,8⟩,
  .trivial ⟨15,16,7,7⟩,
  .trivial ⟨15,20,6,6⟩,
  .trivial ⟨16,8,15,22⟩,
  .trivial ⟨16,8,16,16⟩,
  .trivial ⟨16,9,13,22⟩,
  .trivial ⟨16,9,14,14⟩,
  .trivial ⟨18,10,12,12⟩,
  .trivial ⟨19,7,18,18⟩,
  .trivial ⟨21,8,15,20⟩,
  .trivial ⟨21,20,5,5⟩,
  .trivial ⟨21,26,4,4⟩,
  .trivial ⟨22,7,17,17⟩,
  .trivial ⟨22,8,15,15⟩,
  .trivial ⟨22,9,13,13⟩,
  .trivial ⟨23,5,20,20⟩,
  .trivial ⟨23,6,19,19⟩,
  .trivial ⟨24,11,10,10⟩,
  .trivial ⟨24,13,8,8⟩,
  .trivial ⟨25,8,14,14⟩,
  .trivial ⟨25,10,9,21⟩,
  .trivial ⟨25,11,9,9⟩,
  .trivial ⟨25,16,6,22⟩,
  .trivial ⟨25,18,5,5⟩,
  .trivial ⟨26,10,9,9⟩,
  .trivial ⟨27,7,15,15⟩,
  .trivial ⟨27,9,10,10⟩,
  .trivial ⟨27,13,6,22⟩,
  .trivial ⟨27,13,7,7⟩,
  .trivial ⟨30,13,6,6⟩,
  .trivial ⟨32,8,10,10⟩,
  .trivial ⟨32,18,4,4⟩,
  .trivial ⟨33,6,15,15⟩,
  .trivial ⟨34,18,3,3⟩,
  .trivial ⟨35,10,6,6⟩,
  .trivial ⟨39,6,10,10⟩,
  .trivial ⟨43,10,3,3⟩,
  .trivial ⟨45,10,2,2⟩,
  .trivial ⟨47,5,10,10⟩,
  .trivial ⟨51,5,2,2⟩,
  .affine ⟨52,2,1,1⟩ 5000 349945 568476 (10617443)
]

theorem checked16_6 : (rows16_6.all (valid 2792 6)) = true := by
  decide +kernel

theorem covered16_6 : compatible 2792 6 SplitForsRisk.boxes16 rows16_6 := by
  decide +kernel

def rows16_7 : List Certificate := [
  .trivial ⟨7,2,21,21⟩,
  .trivial ⟨7,7,19,19⟩,
  .trivial ⟨7,11,15,15⟩,
  .trivial ⟨7,12,13,13⟩,
  .trivial ⟨7,13,12,12⟩,
  .trivial ⟨7,16,11,11⟩,
  .trivial ⟨10,9,18,18⟩,
  .trivial ⟨10,10,15,15⟩,
  .trivial ⟨13,9,16,16⟩,
  .trivial ⟨14,7,18,22⟩,
  .trivial ⟨14,8,18,18⟩,
  .trivial ⟨14,10,13,22⟩,
  .trivial ⟨14,10,14,14⟩,
  .trivial ⟨14,11,13,13⟩,
  .trivial ⟨14,13,11,11⟩,
  .trivial ⟨15,10,12,22⟩,
  .trivial ⟨15,11,11,11⟩,
  .trivial ⟨15,12,10,10⟩,
  .trivial ⟨15,13,9,9⟩,
  .trivial ⟨15,15,8,8⟩,
  .trivial ⟨15,16,7,7⟩,
  .trivial ⟨16,8,15,22⟩,
  .trivial ⟨16,8,16,16⟩,
  .trivial ⟨16,9,13,22⟩,
  .trivial ⟨16,9,14,14⟩,
  .trivial ⟨18,10,12,12⟩,
  .trivial ⟨19,7,18,18⟩,
  .trivial ⟨21,8,15,20⟩,
  .trivial ⟨22,7,17,17⟩,
  .trivial ⟨22,8,15,15⟩,
  .trivial ⟨22,9,13,13⟩,
  .trivial ⟨23,5,20,20⟩,
  .trivial ⟨23,6,19,19⟩,
  .trivial ⟨24,11,10,10⟩,
  .trivial ⟨24,13,8,8⟩,
  .trivial ⟨25,8,14,14⟩,
  .trivial ⟨25,10,9,21⟩,
  .trivial ⟨25,11,9,9⟩,
  .trivial ⟨25,16,6,22⟩,
  .trivial ⟨26,10,9,9⟩,
  .trivial ⟨27,7,15,15⟩,
  .trivial ⟨27,9,10,10⟩,
  .trivial ⟨27,13,6,22⟩,
  .trivial ⟨27,13,7,7⟩,
  .trivial ⟨30,13,6,6⟩,
  .trivial ⟨32,8,10,10⟩,
  .trivial ⟨33,6,15,15⟩,
  .trivial ⟨35,10,6,6⟩,
  .trivial ⟨39,6,10,10⟩,
  .trivial ⟨43,10,3,3⟩,
  .trivial ⟨45,10,2,2⟩,
  .trivial ⟨47,5,10,10⟩,
  .trivial ⟨51,5,2,2⟩,
  .trivial ⟨52,2,1,1⟩
]

theorem checked16_7 : (rows16_7.all (valid 2792 7)) = true := by
  decide +kernel

theorem covered16_7 : compatible 2792 7 SplitForsRisk.boxes16 rows16_7 := by
  decide +kernel

def rows16_8 : List Certificate := [
  .trivial ⟨8,2,21,21⟩,
  .trivial ⟨23,5,20,20⟩,
  .trivial ⟨23,6,19,19⟩,
  .trivial ⟨33,6,15,15⟩,
  .trivial ⟨39,6,10,10⟩,
  .trivial ⟨47,5,10,10⟩,
  .trivial ⟨51,5,2,2⟩,
  .trivial ⟨52,2,1,1⟩
]

theorem checked16_8 : (rows16_8.all (valid 2792 8)) = true := by
  decide +kernel

theorem covered16_8 : compatible 2792 8 SplitForsRisk.boxes16 rows16_8 := by
  decide +kernel

def rows16 (d : ℕ) : List Certificate := match d with
  | 1 => rows16_1
  | 2 => rows16_2
  | 3 => rows16_3
  | 4 => rows16_4
  | 5 => rows16_5
  | 6 => rows16_6
  | 7 => rows16_7
  | 8 => rows16_8
  | _ => []

theorem checked16 (d : ℕ) (hd : 1 ≤ d) (hm : d ≤ 8) :
    ((rows16 d).all (valid 2792 d)) = true := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked16_1
  · exact checked16_2
  · exact checked16_3
  · exact checked16_4
  · exact checked16_5
  · exact checked16_6
  · exact checked16_7
  · exact checked16_8

theorem covered16 (d : ℕ) (hd : 1 ≤ d) (hm : d ≤ 8) :
    compatible 2792 d SplitForsRisk.boxes16 (rows16 d) = true := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered16_1
  · exact covered16_2
  · exact covered16_3
  · exact covered16_4
  · exact covered16_5
  · exact covered16_6
  · exact covered16_7
  · exact covered16_8

def rows20_1 : List Certificate := [
  .trivial ⟨1,2,21,21⟩,
  .trivial ⟨1,6,20,20⟩,
  .trivial ⟨1,10,18,18⟩,
  .trivial ⟨1,13,13,13⟩,
  .trivial ⟨1,20,8,8⟩,
  .trivial ⟨1,80,2,2⟩,
  .trivial ⟨13,12,13,13⟩,
  .affine ⟨14,10,15,15⟩ 0 7933619 1277073 (-64775074),
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .affine ⟨15,8,18,18⟩ 0 98735230 756041 (-1439992387),
  .affine ⟨15,9,15,22⟩ 0 76176474 459182 (-1111895247),
  .affine ⟨15,9,17,17⟩ 0 188041720 3231465 (-2711101640),
  .affine ⟨15,12,11,22⟩ 0 86368946 717330 (-1255736879),
  .affine ⟨15,12,12,12⟩ 0 188183682 2510456 (-2731256295),
  .affine ⟨15,13,10,10⟩ 0 186803171 654915 (-2764249314),
  .affine ⟨15,15,9,9⟩ 0 123756807 1568319 (-1790353542),
  .affine ⟨15,16,8,8⟩ 0 148774113 985496 (-2183233072),
  .affine ⟨15,21,6,6⟩ 0 123761019 1567617 (-1790436378),
  .affine ⟨15,30,4,4⟩ 0 172918659 3305100 (-2482148238),
  .trivial ⟨15,40,3,3⟩,
  .affine ⟨15,48,2,2⟩ 0 138860258 1664948 (-2014199695)
]

theorem checked20_1 : (rows20_1.all (valid 2984 1)) = true := by
  decide +kernel

theorem covered20_1 : compatible 2984 1 SplitForsRisk.boxes20 rows20_1 := by
  decide +kernel

def rows20_2 : List Certificate := [
  .trivial ⟨2,2,21,21⟩,
  .trivial ⟨2,6,20,20⟩,
  .trivial ⟨2,10,18,18⟩,
  .trivial ⟨2,13,13,13⟩,
  .trivial ⟨2,20,8,8⟩,
  .trivial ⟨13,12,13,13⟩,
  .trivial ⟨14,10,15,15⟩,
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .trivial ⟨15,8,18,18⟩,
  .affine ⟨15,9,15,22⟩ 5000 313445 536012 (10292627),
  .trivial ⟨15,9,17,17⟩,
  .trivial ⟨15,12,11,22⟩,
  .trivial ⟨15,12,12,12⟩,
  .trivial ⟨15,13,10,10⟩,
  .trivial ⟨15,15,9,9⟩,
  .trivial ⟨15,16,8,8⟩,
  .trivial ⟨15,21,6,6⟩,
  .trivial ⟨15,30,4,4⟩,
  .trivial ⟨15,40,3,3⟩,
  .trivial ⟨15,48,2,2⟩,
  .trivial ⟨18,10,14,14⟩,
  .affine ⟨18,11,11,22⟩ 5000 364046 205327 (3202378),
  .trivial ⟨18,11,12,12⟩,
  .trivial ⟨19,9,15,15⟩,
  .affine ⟨20,8,17,19⟩ 5000 1562880 500000000 (9488550039),
  .affine ⟨21,6,19,19⟩ 0 532595 55561 (-3080067),
  .trivial ⟨21,8,17,17⟩,
  .trivial ⟨21,10,13,13⟩,
  .affine ⟨22,8,15,22⟩ 0 1324342 217944 (-7323067),
  .affine ⟨22,8,16,20⟩ 5000 1937246 592899 (-4357180),
  .affine ⟨22,9,14,21⟩ 0 2045138 445001 (-10179850),
  .affine ⟨22,11,11,21⟩ 0 2013737 435022 (-10043998),
  .trivial ⟨22,12,11,11⟩,
  .affine ⟨23,7,18,18⟩ 0 2053611 369973 (-11878028),
  .affine ⟨23,8,16,16⟩ 0 2966187 652288 (-16099333),
  .affine ⟨23,9,14,14⟩ 5000 3332109 1056777 (-10319696),
  .affine ⟨23,13,9,9⟩ 5000 3248270 1049363 (-9530394),
  .affine ⟨23,16,7,7⟩ 5000 3246030 1049363 (-9505754),
  .affine ⟨23,18,6,6⟩ 5000 2977853 878538 (-9924928),
  .affine ⟨24,10,10,22⟩ 0 1298047 152525 (-8669297),
  .affine ⟨24,10,11,21⟩ 0 2195806 317916 (-14809581),
  .affine ⟨24,10,12,12⟩ 0 3871042 804053 (-23624096),
  .affine ⟨24,11,10,21⟩ 0 2291095 376164 (-14496849),
  .affine ⟨24,12,10,10⟩ 0 5289455 2717227 (-3510788),
  .affine ⟨25,8,15,15⟩ 0 4092974 745012 (-27580849),
  .affine ⟨25,9,10,22⟩ 0 1438320 138359 (-10727009),
  .affine ⟨25,9,13,13⟩ 0 4214295 717978 (-29652002),
  .affine ⟨25,10,11,11⟩ 0 3383378 479259 (-25059665),
  .affine ⟨25,11,10,10⟩ 0 3736909 600232 (-26507397),
  .affine ⟨25,13,8,8⟩ 0 3368478 474293 (-25000049),
  .affine ⟨25,15,7,7⟩ 0 4215174 715702 (-29720329),
  .trivial ⟨25,28,4,4⟩,
  .affine ⟨26,7,17,17⟩ 0 4774393 747126 (-36204576),
  .affine ⟨26,18,5,5⟩ 0 3702610 447177 (-30091567),
  .affine ⟨26,22,4,4⟩ 0 3835316 567760 (-28541237),
  .affine ⟨29,8,13,13⟩ 0 11152558 1136487 (-114078035),
  .affine ⟨29,12,8,8⟩ 0 12466864 1512440 (-122569009)
]

theorem checked20_2 : (rows20_2.all (valid 2984 2)) = true := by
  decide +kernel

theorem covered20_2 : compatible 2984 2 SplitForsRisk.boxes20 rows20_2 := by
  decide +kernel

def rows20_3 : List Certificate := [
  .trivial ⟨3,2,21,21⟩,
  .trivial ⟨3,6,20,20⟩,
  .trivial ⟨3,10,18,18⟩,
  .trivial ⟨3,13,13,13⟩,
  .trivial ⟨3,20,8,8⟩,
  .trivial ⟨13,12,13,13⟩,
  .trivial ⟨14,10,15,15⟩,
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .trivial ⟨15,8,18,18⟩,
  .trivial ⟨15,9,15,22⟩,
  .trivial ⟨15,9,17,17⟩,
  .trivial ⟨15,12,11,22⟩,
  .trivial ⟨15,12,12,12⟩,
  .trivial ⟨15,13,10,10⟩,
  .trivial ⟨15,15,9,9⟩,
  .trivial ⟨15,16,8,8⟩,
  .trivial ⟨15,21,6,6⟩,
  .trivial ⟨15,30,4,4⟩,
  .trivial ⟨15,40,3,3⟩,
  .trivial ⟨15,48,2,2⟩,
  .trivial ⟨18,10,14,14⟩,
  .trivial ⟨18,11,11,22⟩,
  .trivial ⟨18,11,12,12⟩,
  .trivial ⟨19,9,15,15⟩,
  .trivial ⟨20,8,17,19⟩,
  .affine ⟨21,6,19,19⟩ 5000 294639 537048 (10462759),
  .trivial ⟨21,8,17,17⟩,
  .trivial ⟨21,10,13,13⟩,
  .trivial ⟨22,8,15,22⟩,
  .trivial ⟨22,8,16,20⟩,
  .trivial ⟨22,9,14,21⟩,
  .trivial ⟨22,11,11,21⟩,
  .trivial ⟨22,12,11,11⟩,
  .trivial ⟨23,7,18,18⟩,
  .trivial ⟨23,8,16,16⟩,
  .trivial ⟨23,9,14,14⟩,
  .trivial ⟨23,13,9,9⟩,
  .trivial ⟨23,16,7,7⟩,
  .trivial ⟨23,18,6,6⟩,
  .affine ⟨24,10,10,22⟩ 5000 432947 930248 (16827095),
  .trivial ⟨24,10,11,21⟩,
  .trivial ⟨24,10,12,12⟩,
  .trivial ⟨24,11,10,21⟩,
  .trivial ⟨24,12,10,10⟩,
  .trivial ⟨25,8,15,15⟩,
  .affine ⟨25,9,10,22⟩ 5000 210450 172294 (3752297),
  .trivial ⟨25,9,13,13⟩,
  .trivial ⟨25,10,11,11⟩,
  .trivial ⟨25,11,10,10⟩,
  .trivial ⟨25,13,8,8⟩,
  .trivial ⟨25,15,7,7⟩,
  .trivial ⟨25,28,4,4⟩,
  .trivial ⟨26,7,17,17⟩,
  .trivial ⟨26,18,5,5⟩,
  .trivial ⟨26,22,4,4⟩,
  .trivial ⟨29,8,13,13⟩,
  .trivial ⟨29,12,8,8⟩,
  .affine ⟨31,7,13,21⟩ 5000 1046185 342519 (-300289),
  .trivial ⟨32,9,11,11⟩,
  .affine ⟨33,7,13,13⟩ 5000 1816369 519323 (-4642666),
  .affine ⟨33,15,5,5⟩ 5000 1923967 538304 (-5408662),
  .affine ⟨33,22,3,3⟩ 5000 1923967 538304 (-5408662),
  .affine ⟨36,12,7,7⟩ 0 5414034 2845268 (-2572957),
  .affine ⟨36,14,5,5⟩ 0 3212220 544232 (-21499129),
  .affine ⟨37,6,13,22⟩ 0 2677036 432701 (-17714716),
  .affine ⟨37,6,16,16⟩ 0 5671481 2065065 (-20486178),
  .affine ⟨37,9,7,22⟩ 0 2192220 303749 (-15120724),
  .affine ⟨37,11,7,7⟩ 0 4342629 848379 (-28352294),
  .affine ⟨38,9,7,7⟩ 0 3125470 427604 (-23223349),
  .affine ⟨43,6,7,22⟩ 0 6672385 462139 (-70203567),
  .affine ⟨43,7,7,7⟩ 0 7801427 783841 (-76229615),
  .affine ⟨43,22,2,2⟩ 0 13881996 1752601 (-137071481)
]

theorem checked20_3 : (rows20_3.all (valid 2984 3)) = true := by
  decide +kernel

theorem covered20_3 : compatible 2984 3 SplitForsRisk.boxes20 rows20_3 := by
  decide +kernel

def rows20_4 : List Certificate := [
  .trivial ⟨4,2,21,21⟩,
  .trivial ⟨4,6,20,20⟩,
  .trivial ⟨4,10,18,18⟩,
  .trivial ⟨4,13,13,13⟩,
  .trivial ⟨4,20,8,8⟩,
  .trivial ⟨13,12,13,13⟩,
  .trivial ⟨14,10,15,15⟩,
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .trivial ⟨15,8,18,18⟩,
  .trivial ⟨15,9,15,22⟩,
  .trivial ⟨15,9,17,17⟩,
  .trivial ⟨15,12,11,22⟩,
  .trivial ⟨15,12,12,12⟩,
  .trivial ⟨15,13,10,10⟩,
  .trivial ⟨15,15,9,9⟩,
  .trivial ⟨15,16,8,8⟩,
  .trivial ⟨15,21,6,6⟩,
  .trivial ⟨15,30,4,4⟩,
  .trivial ⟨15,40,3,3⟩,
  .trivial ⟨15,48,2,2⟩,
  .trivial ⟨18,10,14,14⟩,
  .trivial ⟨18,11,11,22⟩,
  .trivial ⟨18,11,12,12⟩,
  .trivial ⟨19,9,15,15⟩,
  .trivial ⟨20,8,17,19⟩,
  .trivial ⟨21,6,19,19⟩,
  .trivial ⟨21,8,17,17⟩,
  .trivial ⟨21,10,13,13⟩,
  .trivial ⟨22,8,15,22⟩,
  .trivial ⟨22,8,16,20⟩,
  .trivial ⟨22,9,14,21⟩,
  .trivial ⟨22,11,11,21⟩,
  .trivial ⟨22,12,11,11⟩,
  .trivial ⟨23,7,18,18⟩,
  .trivial ⟨23,8,16,16⟩,
  .trivial ⟨23,9,14,14⟩,
  .trivial ⟨23,13,9,9⟩,
  .trivial ⟨23,16,7,7⟩,
  .trivial ⟨23,18,6,6⟩,
  .trivial ⟨24,10,10,22⟩,
  .trivial ⟨24,10,11,21⟩,
  .trivial ⟨24,10,12,12⟩,
  .trivial ⟨24,11,10,21⟩,
  .trivial ⟨24,12,10,10⟩,
  .trivial ⟨25,8,15,15⟩,
  .trivial ⟨25,9,10,22⟩,
  .trivial ⟨25,9,13,13⟩,
  .trivial ⟨25,10,11,11⟩,
  .trivial ⟨25,11,10,10⟩,
  .trivial ⟨25,13,8,8⟩,
  .trivial ⟨25,15,7,7⟩,
  .trivial ⟨25,28,4,4⟩,
  .trivial ⟨26,7,17,17⟩,
  .trivial ⟨26,18,5,5⟩,
  .trivial ⟨26,22,4,4⟩,
  .trivial ⟨29,8,13,13⟩,
  .trivial ⟨29,12,8,8⟩,
  .trivial ⟨31,7,13,21⟩,
  .trivial ⟨32,9,11,11⟩,
  .trivial ⟨33,7,13,13⟩,
  .trivial ⟨33,15,5,5⟩,
  .trivial ⟨33,22,3,3⟩,
  .trivial ⟨36,12,7,7⟩,
  .trivial ⟨36,14,5,5⟩,
  .affine ⟨37,6,13,22⟩ 0 1121653 500000000 (9490867309),
  .trivial ⟨37,6,16,16⟩,
  .affine ⟨37,9,7,22⟩ 0 592862 163302 (-1198295),
  .trivial ⟨37,11,7,7⟩,
  .affine ⟨38,9,7,7⟩ 5000 834505 460733 (4346166),
  .affine ⟨43,6,7,22⟩ 0 1043193 162070 (-5627278),
  .affine ⟨43,7,7,7⟩ 5000 1245869 347896 (-2265728),
  .affine ⟨43,22,2,2⟩ 0 2250568 1277997 (3693374),
  .affine ⟨47,2,20,20⟩ 0 1326124 156871 (-8869494),
  .affine ⟨47,14,2,2⟩ 0 2222245 368742 (-13856199),
  .affine ⟨49,14,1,1⟩ 0 2376105 260254 (-18492227),
  .affine ⟨51,2,7,22⟩ 0 2084979 214611 (-16249937),
  .affine ⟨51,2,16,16⟩ 0 2633884 313412 (-20179117),
  .affine ⟨53,2,7,7⟩ 0 3329535 324134 (-28700980),
  .affine ⟨54,2,1,1⟩ 0 3395858 327067 (-29469323)
]

theorem checked20_4 : (rows20_4.all (valid 2984 4)) = true := by
  decide +kernel

theorem covered20_4 : compatible 2984 4 SplitForsRisk.boxes20 rows20_4 := by
  decide +kernel

def rows20_5 : List Certificate := [
  .trivial ⟨5,2,21,21⟩,
  .trivial ⟨5,6,20,20⟩,
  .trivial ⟨5,10,18,18⟩,
  .trivial ⟨5,13,13,13⟩,
  .trivial ⟨5,20,8,8⟩,
  .trivial ⟨13,12,13,13⟩,
  .trivial ⟨14,10,15,15⟩,
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .trivial ⟨15,8,18,18⟩,
  .trivial ⟨15,9,15,22⟩,
  .trivial ⟨15,9,17,17⟩,
  .trivial ⟨15,12,11,22⟩,
  .trivial ⟨15,12,12,12⟩,
  .trivial ⟨15,13,10,10⟩,
  .trivial ⟨15,15,9,9⟩,
  .trivial ⟨15,16,8,8⟩,
  .trivial ⟨15,21,6,6⟩,
  .trivial ⟨15,30,4,4⟩,
  .trivial ⟨15,40,3,3⟩,
  .trivial ⟨18,10,14,14⟩,
  .trivial ⟨18,11,11,22⟩,
  .trivial ⟨18,11,12,12⟩,
  .trivial ⟨19,9,15,15⟩,
  .trivial ⟨20,8,17,19⟩,
  .trivial ⟨21,6,19,19⟩,
  .trivial ⟨21,8,17,17⟩,
  .trivial ⟨21,10,13,13⟩,
  .trivial ⟨22,8,15,22⟩,
  .trivial ⟨22,8,16,20⟩,
  .trivial ⟨22,9,14,21⟩,
  .trivial ⟨22,11,11,21⟩,
  .trivial ⟨22,12,11,11⟩,
  .trivial ⟨23,7,18,18⟩,
  .trivial ⟨23,8,16,16⟩,
  .trivial ⟨23,9,14,14⟩,
  .trivial ⟨23,13,9,9⟩,
  .trivial ⟨23,16,7,7⟩,
  .trivial ⟨23,18,6,6⟩,
  .trivial ⟨24,10,10,22⟩,
  .trivial ⟨24,10,11,21⟩,
  .trivial ⟨24,10,12,12⟩,
  .trivial ⟨24,11,10,21⟩,
  .trivial ⟨24,12,10,10⟩,
  .trivial ⟨25,8,15,15⟩,
  .trivial ⟨25,9,10,22⟩,
  .trivial ⟨25,9,13,13⟩,
  .trivial ⟨25,10,11,11⟩,
  .trivial ⟨25,11,10,10⟩,
  .trivial ⟨25,13,8,8⟩,
  .trivial ⟨25,15,7,7⟩,
  .trivial ⟨25,28,4,4⟩,
  .trivial ⟨26,7,17,17⟩,
  .trivial ⟨26,18,5,5⟩,
  .trivial ⟨26,22,4,4⟩,
  .trivial ⟨29,8,13,13⟩,
  .trivial ⟨29,12,8,8⟩,
  .trivial ⟨31,7,13,21⟩,
  .trivial ⟨32,9,11,11⟩,
  .trivial ⟨33,7,13,13⟩,
  .trivial ⟨33,15,5,5⟩,
  .trivial ⟨33,22,3,3⟩,
  .trivial ⟨36,12,7,7⟩,
  .trivial ⟨36,14,5,5⟩,
  .trivial ⟨37,6,13,22⟩,
  .trivial ⟨37,6,16,16⟩,
  .trivial ⟨37,9,7,22⟩,
  .trivial ⟨37,11,7,7⟩,
  .trivial ⟨38,9,7,7⟩,
  .affine ⟨43,6,7,22⟩ 0 499876 151354 (-602323),
  .trivial ⟨43,7,7,7⟩,
  .trivial ⟨43,22,2,2⟩,
  .affine ⟨47,2,20,20⟩ 5000 432416 210487 (2705728),
  .affine ⟨47,14,2,2⟩ 5000 835382 869557 (12140064),
  .affine ⟨49,14,1,1⟩ 5000 810292 340342 (2010747),
  .affine ⟨51,2,7,22⟩ 0 644769 98685 (-3082518),
  .affine ⟨51,2,16,16⟩ 5000 902909 299819 (189290),
  .affine ⟨53,2,7,7⟩ 5000 1032085 282842 (-1530790),
  .affine ⟨54,2,1,1⟩ 5000 1003416 251202 (-2006431)
]

theorem checked20_5 : (rows20_5.all (valid 2984 5)) = true := by
  decide +kernel

theorem covered20_5 : compatible 2984 5 SplitForsRisk.boxes20 rows20_5 := by
  decide +kernel

def rows20_6 : List Certificate := [
  .trivial ⟨6,2,21,21⟩,
  .trivial ⟨6,6,20,20⟩,
  .trivial ⟨6,10,18,18⟩,
  .trivial ⟨6,13,13,13⟩,
  .trivial ⟨6,20,8,8⟩,
  .trivial ⟨13,12,13,13⟩,
  .trivial ⟨14,10,15,15⟩,
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .trivial ⟨15,8,18,18⟩,
  .trivial ⟨15,9,15,22⟩,
  .trivial ⟨15,9,17,17⟩,
  .trivial ⟨15,12,11,22⟩,
  .trivial ⟨15,12,12,12⟩,
  .trivial ⟨15,13,10,10⟩,
  .trivial ⟨15,15,9,9⟩,
  .trivial ⟨15,16,8,8⟩,
  .trivial ⟨15,21,6,6⟩,
  .trivial ⟨15,30,4,4⟩,
  .trivial ⟨18,10,14,14⟩,
  .trivial ⟨18,11,11,22⟩,
  .trivial ⟨18,11,12,12⟩,
  .trivial ⟨19,9,15,15⟩,
  .trivial ⟨20,8,17,19⟩,
  .trivial ⟨21,6,19,19⟩,
  .trivial ⟨21,8,17,17⟩,
  .trivial ⟨21,10,13,13⟩,
  .trivial ⟨22,8,15,22⟩,
  .trivial ⟨22,8,16,20⟩,
  .trivial ⟨22,9,14,21⟩,
  .trivial ⟨22,11,11,21⟩,
  .trivial ⟨22,12,11,11⟩,
  .trivial ⟨23,7,18,18⟩,
  .trivial ⟨23,8,16,16⟩,
  .trivial ⟨23,9,14,14⟩,
  .trivial ⟨23,13,9,9⟩,
  .trivial ⟨23,16,7,7⟩,
  .trivial ⟨23,18,6,6⟩,
  .trivial ⟨24,10,10,22⟩,
  .trivial ⟨24,10,11,21⟩,
  .trivial ⟨24,10,12,12⟩,
  .trivial ⟨24,11,10,21⟩,
  .trivial ⟨24,12,10,10⟩,
  .trivial ⟨25,8,15,15⟩,
  .trivial ⟨25,9,10,22⟩,
  .trivial ⟨25,9,13,13⟩,
  .trivial ⟨25,10,11,11⟩,
  .trivial ⟨25,11,10,10⟩,
  .trivial ⟨25,13,8,8⟩,
  .trivial ⟨25,15,7,7⟩,
  .trivial ⟨25,28,4,4⟩,
  .trivial ⟨26,7,17,17⟩,
  .trivial ⟨26,18,5,5⟩,
  .trivial ⟨26,22,4,4⟩,
  .trivial ⟨29,8,13,13⟩,
  .trivial ⟨29,12,8,8⟩,
  .trivial ⟨31,7,13,21⟩,
  .trivial ⟨32,9,11,11⟩,
  .trivial ⟨33,7,13,13⟩,
  .trivial ⟨33,15,5,5⟩,
  .trivial ⟨33,22,3,3⟩,
  .trivial ⟨36,12,7,7⟩,
  .trivial ⟨36,14,5,5⟩,
  .trivial ⟨37,6,13,22⟩,
  .trivial ⟨37,6,16,16⟩,
  .trivial ⟨37,9,7,22⟩,
  .trivial ⟨37,11,7,7⟩,
  .trivial ⟨38,9,7,7⟩,
  .trivial ⟨43,6,7,22⟩,
  .trivial ⟨43,7,7,7⟩,
  .trivial ⟨43,22,2,2⟩,
  .affine ⟨47,2,20,20⟩ 5000 351253 5430171 (102979184),
  .trivial ⟨47,14,2,2⟩,
  .trivial ⟨49,14,1,1⟩,
  .affine ⟨51,2,7,22⟩ 0 396398 89815 (-948581),
  .affine ⟨51,2,16,16⟩ 5000 272285 1778998 (34238641),
  .affine ⟨53,2,7,7⟩ 5000 492502 342582 (5034615),
  .affine ⟨54,2,1,1⟩ 5000 503529 312030 (4293780)
]

theorem checked20_6 : (rows20_6.all (valid 2984 6)) = true := by
  decide +kernel

theorem covered20_6 : compatible 2984 6 SplitForsRisk.boxes20 rows20_6 := by
  decide +kernel

def rows20_7 : List Certificate := [
  .trivial ⟨7,2,21,21⟩,
  .trivial ⟨7,6,20,20⟩,
  .trivial ⟨7,10,18,18⟩,
  .trivial ⟨7,13,13,13⟩,
  .trivial ⟨7,20,8,8⟩,
  .trivial ⟨13,12,13,13⟩,
  .trivial ⟨14,10,15,15⟩,
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .trivial ⟨15,8,18,18⟩,
  .trivial ⟨15,9,15,22⟩,
  .trivial ⟨15,9,17,17⟩,
  .trivial ⟨15,12,11,22⟩,
  .trivial ⟨15,12,12,12⟩,
  .trivial ⟨15,13,10,10⟩,
  .trivial ⟨15,15,9,9⟩,
  .trivial ⟨15,16,8,8⟩,
  .trivial ⟨15,21,6,6⟩,
  .trivial ⟨18,10,14,14⟩,
  .trivial ⟨18,11,11,22⟩,
  .trivial ⟨18,11,12,12⟩,
  .trivial ⟨19,9,15,15⟩,
  .trivial ⟨20,8,17,19⟩,
  .trivial ⟨21,6,19,19⟩,
  .trivial ⟨21,8,17,17⟩,
  .trivial ⟨21,10,13,13⟩,
  .trivial ⟨22,8,15,22⟩,
  .trivial ⟨22,8,16,20⟩,
  .trivial ⟨22,9,14,21⟩,
  .trivial ⟨22,11,11,21⟩,
  .trivial ⟨22,12,11,11⟩,
  .trivial ⟨23,7,18,18⟩,
  .trivial ⟨23,8,16,16⟩,
  .trivial ⟨23,9,14,14⟩,
  .trivial ⟨23,13,9,9⟩,
  .trivial ⟨23,16,7,7⟩,
  .trivial ⟨23,18,6,6⟩,
  .trivial ⟨24,10,10,22⟩,
  .trivial ⟨24,10,11,21⟩,
  .trivial ⟨24,10,12,12⟩,
  .trivial ⟨24,11,10,21⟩,
  .trivial ⟨24,12,10,10⟩,
  .trivial ⟨25,8,15,15⟩,
  .trivial ⟨25,9,10,22⟩,
  .trivial ⟨25,9,13,13⟩,
  .trivial ⟨25,10,11,11⟩,
  .trivial ⟨25,11,10,10⟩,
  .trivial ⟨25,13,8,8⟩,
  .trivial ⟨25,15,7,7⟩,
  .trivial ⟨26,7,17,17⟩,
  .trivial ⟨26,18,5,5⟩,
  .trivial ⟨26,22,4,4⟩,
  .trivial ⟨29,8,13,13⟩,
  .trivial ⟨29,12,8,8⟩,
  .trivial ⟨31,7,13,21⟩,
  .trivial ⟨32,9,11,11⟩,
  .trivial ⟨33,7,13,13⟩,
  .trivial ⟨33,15,5,5⟩,
  .trivial ⟨33,22,3,3⟩,
  .trivial ⟨36,12,7,7⟩,
  .trivial ⟨36,14,5,5⟩,
  .trivial ⟨37,6,13,22⟩,
  .trivial ⟨37,6,16,16⟩,
  .trivial ⟨37,9,7,22⟩,
  .trivial ⟨37,11,7,7⟩,
  .trivial ⟨38,9,7,7⟩,
  .trivial ⟨43,6,7,22⟩,
  .trivial ⟨43,7,7,7⟩,
  .trivial ⟨43,22,2,2⟩,
  .trivial ⟨47,2,20,20⟩,
  .trivial ⟨47,14,2,2⟩,
  .trivial ⟨49,14,1,1⟩,
  .trivial ⟨51,2,7,22⟩,
  .trivial ⟨51,2,16,16⟩,
  .trivial ⟨53,2,7,7⟩,
  .trivial ⟨54,2,1,1⟩
]

theorem checked20_7 : (rows20_7.all (valid 2984 7)) = true := by
  decide +kernel

theorem covered20_7 : compatible 2984 7 SplitForsRisk.boxes20 rows20_7 := by
  decide +kernel

def rows20_8 : List Certificate := [
  .trivial ⟨8,2,21,21⟩,
  .trivial ⟨8,6,20,20⟩,
  .trivial ⟨8,10,18,18⟩,
  .trivial ⟨13,12,13,13⟩,
  .trivial ⟨14,10,15,15⟩,
  .trivial ⟨15,6,19,22⟩,
  .trivial ⟨15,7,18,22⟩,
  .trivial ⟨15,8,18,18⟩,
  .trivial ⟨15,9,15,22⟩,
  .trivial ⟨15,9,17,17⟩,
  .trivial ⟨15,12,11,22⟩,
  .trivial ⟨15,12,12,12⟩,
  .trivial ⟨18,10,14,14⟩,
  .trivial ⟨18,11,11,22⟩,
  .trivial ⟨18,11,12,12⟩,
  .trivial ⟨19,9,15,15⟩,
  .trivial ⟨20,8,17,19⟩,
  .trivial ⟨21,6,19,19⟩,
  .trivial ⟨21,8,17,17⟩,
  .trivial ⟨21,10,13,13⟩,
  .trivial ⟨22,8,15,22⟩,
  .trivial ⟨22,8,16,20⟩,
  .trivial ⟨22,9,14,21⟩,
  .trivial ⟨22,11,11,21⟩,
  .trivial ⟨22,12,11,11⟩,
  .trivial ⟨23,7,18,18⟩,
  .trivial ⟨23,8,16,16⟩,
  .trivial ⟨23,9,14,14⟩,
  .trivial ⟨24,10,10,22⟩,
  .trivial ⟨24,10,11,21⟩,
  .trivial ⟨24,10,12,12⟩,
  .trivial ⟨24,11,10,21⟩,
  .trivial ⟨24,12,10,10⟩,
  .trivial ⟨25,8,15,15⟩,
  .trivial ⟨25,9,10,22⟩,
  .trivial ⟨25,9,13,13⟩,
  .trivial ⟨25,10,11,11⟩,
  .trivial ⟨25,11,10,10⟩,
  .trivial ⟨26,7,17,17⟩,
  .trivial ⟨29,8,13,13⟩,
  .trivial ⟨29,12,8,8⟩,
  .trivial ⟨31,7,13,21⟩,
  .trivial ⟨32,9,11,11⟩,
  .trivial ⟨33,7,13,13⟩,
  .trivial ⟨36,12,7,7⟩,
  .trivial ⟨37,6,13,22⟩,
  .trivial ⟨37,6,16,16⟩,
  .trivial ⟨37,9,7,22⟩,
  .trivial ⟨37,11,7,7⟩,
  .trivial ⟨38,9,7,7⟩,
  .trivial ⟨43,6,7,22⟩,
  .trivial ⟨43,7,7,7⟩,
  .trivial ⟨47,2,20,20⟩,
  .trivial ⟨51,2,7,22⟩,
  .trivial ⟨51,2,16,16⟩,
  .trivial ⟨53,2,7,7⟩,
  .trivial ⟨54,2,1,1⟩
]

theorem checked20_8 : (rows20_8.all (valid 2984 8)) = true := by
  decide +kernel

theorem covered20_8 : compatible 2984 8 SplitForsRisk.boxes20 rows20_8 := by
  decide +kernel

def rows20_9 : List Certificate := [
  .trivial ⟨9,2,21,21⟩,
  .trivial ⟨47,2,20,20⟩,
  .trivial ⟨51,2,7,22⟩,
  .trivial ⟨51,2,16,16⟩,
  .trivial ⟨53,2,7,7⟩,
  .trivial ⟨54,2,1,1⟩
]

theorem checked20_9 : (rows20_9.all (valid 2984 9)) = true := by
  decide +kernel

theorem covered20_9 : compatible 2984 9 SplitForsRisk.boxes20 rows20_9 := by
  decide +kernel

def rows20 (d : ℕ) : List Certificate := match d with
  | 1 => rows20_1
  | 2 => rows20_2
  | 3 => rows20_3
  | 4 => rows20_4
  | 5 => rows20_5
  | 6 => rows20_6
  | 7 => rows20_7
  | 8 => rows20_8
  | 9 => rows20_9
  | _ => []

theorem checked20 (d : ℕ) (hd : 1 ≤ d) (hm : d ≤ 9) :
    ((rows20 d).all (valid 2984 d)) = true := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked20_1
  · exact checked20_2
  · exact checked20_3
  · exact checked20_4
  · exact checked20_5
  · exact checked20_6
  · exact checked20_7
  · exact checked20_8
  · exact checked20_9

theorem covered20 (d : ℕ) (hd : 1 ≤ d) (hm : d ≤ 9) :
    compatible 2984 d SplitForsRisk.boxes20 (rows20 d) = true := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covered20_1
  · exact covered20_2
  · exact covered20_3
  · exact covered20_4
  · exact covered20_5
  · exact covered20_6
  · exact covered20_7
  · exact covered20_8
  · exact covered20_9

end SplitForsCorners

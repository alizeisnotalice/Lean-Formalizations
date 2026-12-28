module
public import R533.ActualSecondIntervalData28
public import R533.ActualSecondMatrixAlgebra

@[expose] public section
namespace R533.Actual
open Complex Matrix Finset
open scoped BigOperators
noncomputable section

def numericSecondRoots:Fin 4→ℂ:=![secondPair ivRoot0Re ivRoot0Im,secondPair ivRoot1Re ivRoot1Im,secondPair ivRoot2Re ivRoot2Im,secondPair ivRoot3Re ivRoot3Im]
def numericSecondV:Fin 4→Fin 4→ℂ:=![![secondPair ivV00Re ivV00Im,secondPair ivV01Re ivV01Im,secondPair ivV02Re ivV02Im,secondPair ivV03Re ivV03Im],![secondPair ivV10Re ivV10Im,secondPair ivV11Re ivV11Im,secondPair ivV12Re ivV12Im,secondPair ivV13Re ivV13Im],![secondPair ivV20Re ivV20Im,secondPair ivV21Re ivV21Im,secondPair ivV22Re ivV22Im,secondPair ivV23Re ivV23Im],![secondPair ivV30Re ivV30Im,secondPair ivV31Re ivV31Im,secondPair ivV32Re ivV32Im,secondPair ivV33Re ivV33Im]]
def numericSecondInv:Fin 4→Fin 4→ℂ:=![![secondPair ivInv00Re ivInv00Im,secondPair ivInv01Re ivInv01Im,secondPair ivInv02Re ivInv02Im,secondPair ivInv03Re ivInv03Im],![secondPair ivInv10Re ivInv10Im,secondPair ivInv11Re ivInv11Im,secondPair ivInv12Re ivInv12Im,secondPair ivInv13Re ivInv13Im],![secondPair ivInv20Re ivInv20Im,secondPair ivInv21Re ivInv21Im,secondPair ivInv22Re ivInv22Im,secondPair ivInv23Re ivInv23Im],![secondPair ivInv30Re ivInv30Im,secondPair ivInv31Re ivInv31Im,secondPair ivInv32Re ivInv32Im,secondPair ivInv33Re ivInv33Im]]
def numericSecondDet:ℂ:=secondPair ivDetRe ivDetIm
def numericSecondWeight:Fin 4→ℂ:=![secondPair ivWeight0Re ivWeight0Im,secondPair ivWeight1Re ivWeight1Im,secondPair ivWeight2Re ivWeight2Im,secondPair ivWeight3Re ivWeight3Im]
def numericSecondR:Fin 4→Fin 4→ℂ:=![![secondPair ivR00Re ivR00Im,secondPair ivR01Re ivR01Im,secondPair ivR02Re ivR02Im,secondPair ivR03Re ivR03Im],![secondPair ivR10Re ivR10Im,secondPair ivR11Re ivR11Im,secondPair ivR12Re ivR12Im,secondPair ivR13Re ivR13Im],![secondPair ivR20Re ivR20Im,secondPair ivR21Re ivR21Im,secondPair ivR22Re ivR22Im,secondPair ivR23Re ivR23Im],![secondPair ivR30Re ivR30Im,secondPair ivR31Re ivR31Im,secondPair ivR32Re ivR32Im,secondPair ivR33Re ivR33Im]]
def numericSecondSign:Fin 4→ℂ:=![1,1,-1,-1]

theorem numericSecondV_entry_00:numericSecondV 0 0=(numericSecondRoots 0)^0:=by
  change (secondPair ivV00Re ivV00Im)=(secondPair ivRoot0Re ivRoot0Im)^0
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV00Im,ivV00Re,ivRoot0Re,ivRoot0Im] <;> first | rfl | ring

theorem numericSecondV_entry_01:numericSecondV 0 1=(numericSecondRoots 1)^0:=by
  change (secondPair ivV01Re ivV01Im)=(secondPair ivRoot1Re ivRoot1Im)^0
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV01Im,ivV01Re,ivRoot1Re,ivRoot1Im] <;> first | rfl | ring

theorem numericSecondV_entry_02:numericSecondV 0 2=(numericSecondRoots 2)^0:=by
  change (secondPair ivV02Re ivV02Im)=(secondPair ivRoot2Re ivRoot2Im)^0
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV02Im,ivV02Re,ivRoot2Re,ivRoot2Im] <;> first | rfl | ring

theorem numericSecondV_entry_03:numericSecondV 0 3=(numericSecondRoots 3)^0:=by
  change (secondPair ivV03Re ivV03Im)=(secondPair ivRoot3Re ivRoot3Im)^0
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV03Im,ivV03Re,ivRoot3Re,ivRoot3Im] <;> first | rfl | ring

theorem numericSecondV_entry_10:numericSecondV 1 0=(numericSecondRoots 0)^1:=by
  change (secondPair ivV10Re ivV10Im)=(secondPair ivRoot0Re ivRoot0Im)^1
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV10Im,ivV10Re,ivRoot0Re,ivRoot0Im] <;> first | rfl | ring

theorem numericSecondV_entry_11:numericSecondV 1 1=(numericSecondRoots 1)^1:=by
  change (secondPair ivV11Re ivV11Im)=(secondPair ivRoot1Re ivRoot1Im)^1
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV11Im,ivV11Re,ivRoot1Re,ivRoot1Im] <;> first | rfl | ring

theorem numericSecondV_entry_12:numericSecondV 1 2=(numericSecondRoots 2)^1:=by
  change (secondPair ivV12Re ivV12Im)=(secondPair ivRoot2Re ivRoot2Im)^1
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV12Im,ivV12Re,ivRoot2Re,ivRoot2Im] <;> first | rfl | ring

theorem numericSecondV_entry_13:numericSecondV 1 3=(numericSecondRoots 3)^1:=by
  change (secondPair ivV13Re ivV13Im)=(secondPair ivRoot3Re ivRoot3Im)^1
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,ivV13Im,ivV13Re,ivRoot3Re,ivRoot3Im] <;> first | rfl | ring

theorem numericSecondV_entry_20:numericSecondV 2 0=(numericSecondRoots 0)^2:=by
  change (secondPair ivV20Re ivV20Im)=(secondPair ivRoot0Re ivRoot0Im)^2
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv107,iv108,iv109,iv110,iv111,iv112,iv113,ivV20Im,ivV20Re,ivRoot0Re,ivRoot0Im] <;> first | rfl | ring

theorem numericSecondV_entry_21:numericSecondV 2 1=(numericSecondRoots 1)^2:=by
  change (secondPair ivV21Re ivV21Im)=(secondPair ivRoot1Re ivRoot1Im)^2
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv114,iv115,iv116,iv117,iv118,iv119,iv120,ivV21Im,ivV21Re,ivRoot1Re,ivRoot1Im] <;> first | rfl | ring

theorem numericSecondV_entry_22:numericSecondV 2 2=(numericSecondRoots 2)^2:=by
  change (secondPair ivV22Re ivV22Im)=(secondPair ivRoot2Re ivRoot2Im)^2
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv121,iv122,iv123,iv124,iv125,iv126,iv127,ivV22Im,ivV22Re,ivRoot2Re,ivRoot2Im] <;> first | rfl | ring

theorem numericSecondV_entry_23:numericSecondV 2 3=(numericSecondRoots 3)^2:=by
  change (secondPair ivV23Re ivV23Im)=(secondPair ivRoot3Re ivRoot3Im)^2
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv128,iv129,iv130,iv131,iv132,iv133,iv134,ivV23Im,ivV23Re,ivRoot3Re,ivRoot3Im] <;> first | rfl | ring

theorem numericSecondV_entry_30:numericSecondV 3 0=(numericSecondRoots 0)^4:=by
  change (secondPair ivV30Re ivV30Im)=(secondPair ivRoot0Re ivRoot0Im)^4
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv135,iv136,iv137,iv138,iv139,iv140,iv141,iv142,iv143,iv144,iv145,iv146,iv147,iv148,iv149,iv150,iv151,iv152,iv153,iv154,iv155,ivV30Im,ivV30Re,ivRoot0Re,ivRoot0Im] <;> first | rfl | ring

theorem numericSecondV_entry_31:numericSecondV 3 1=(numericSecondRoots 1)^4:=by
  change (secondPair ivV31Re ivV31Im)=(secondPair ivRoot1Re ivRoot1Im)^4
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv156,iv157,iv158,iv159,iv160,iv161,iv162,iv163,iv164,iv165,iv166,iv167,iv168,iv169,iv170,iv171,iv172,iv173,iv174,iv175,iv176,ivV31Im,ivV31Re,ivRoot1Re,ivRoot1Im] <;> first | rfl | ring

theorem numericSecondV_entry_32:numericSecondV 3 2=(numericSecondRoots 2)^4:=by
  change (secondPair ivV32Re ivV32Im)=(secondPair ivRoot2Re ivRoot2Im)^4
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv177,iv178,iv179,iv180,iv181,iv182,iv183,iv184,iv185,iv186,iv187,iv188,iv189,iv190,iv191,iv192,iv193,iv194,iv195,iv196,iv197,ivV32Im,ivV32Re,ivRoot2Re,ivRoot2Im] <;> first | rfl | ring

theorem numericSecondV_entry_33:numericSecondV 3 3=(numericSecondRoots 3)^4:=by
  change (secondPair ivV33Re ivV33Im)=(secondPair ivRoot3Re ivRoot3Im)^4
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv198,iv199,iv200,iv201,iv202,iv203,iv204,iv205,iv206,iv207,iv208,iv209,iv210,iv211,iv212,iv213,iv214,iv215,iv216,iv217,iv218,ivV33Im,ivV33Re,ivRoot3Re,ivRoot3Im] <;> first | rfl | ring

theorem numericSecondV_actual(i j:Fin 4):numericSecondV i j=(numericSecondRoots j)^(freq0124 i):=by
  fin_cases i <;> fin_cases j
  all_goals first | exact numericSecondV_entry_00 | exact numericSecondV_entry_01 | exact numericSecondV_entry_02 | exact numericSecondV_entry_03 | exact numericSecondV_entry_10 | exact numericSecondV_entry_11 | exact numericSecondV_entry_12 | exact numericSecondV_entry_13 | exact numericSecondV_entry_20 | exact numericSecondV_entry_21 | exact numericSecondV_entry_22 | exact numericSecondV_entry_23 | exact numericSecondV_entry_30 | exact numericSecondV_entry_31 | exact numericSecondV_entry_32 | exact numericSecondV_entry_33

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem numericSecondDet_actual:numericSecondDet=secondDet4 numericSecondV:=by
  change (secondPair ivDetRe ivDetIm)=((secondPair ivV00Re ivV00Im)*(secondPair ivV11Re ivV11Im)*(secondPair ivV22Re ivV22Im)*(secondPair ivV33Re ivV33Im))-((secondPair ivV00Re ivV00Im)*(secondPair ivV11Re ivV11Im)*(secondPair ivV23Re ivV23Im)*(secondPair ivV32Re ivV32Im))-((secondPair ivV00Re ivV00Im)*(secondPair ivV12Re ivV12Im)*(secondPair ivV21Re ivV21Im)*(secondPair ivV33Re ivV33Im))+((secondPair ivV00Re ivV00Im)*(secondPair ivV12Re ivV12Im)*(secondPair ivV23Re ivV23Im)*(secondPair ivV31Re ivV31Im))+((secondPair ivV00Re ivV00Im)*(secondPair ivV13Re ivV13Im)*(secondPair ivV21Re ivV21Im)*(secondPair ivV32Re ivV32Im))-((secondPair ivV00Re ivV00Im)*(secondPair ivV13Re ivV13Im)*(secondPair ivV22Re ivV22Im)*(secondPair ivV31Re ivV31Im))-((secondPair ivV01Re ivV01Im)*(secondPair ivV10Re ivV10Im)*(secondPair ivV22Re ivV22Im)*(secondPair ivV33Re ivV33Im))+((secondPair ivV01Re ivV01Im)*(secondPair ivV10Re ivV10Im)*(secondPair ivV23Re ivV23Im)*(secondPair ivV32Re ivV32Im))+((secondPair ivV01Re ivV01Im)*(secondPair ivV12Re ivV12Im)*(secondPair ivV20Re ivV20Im)*(secondPair ivV33Re ivV33Im))-((secondPair ivV01Re ivV01Im)*(secondPair ivV12Re ivV12Im)*(secondPair ivV23Re ivV23Im)*(secondPair ivV30Re ivV30Im))-((secondPair ivV01Re ivV01Im)*(secondPair ivV13Re ivV13Im)*(secondPair ivV20Re ivV20Im)*(secondPair ivV32Re ivV32Im))+((secondPair ivV01Re ivV01Im)*(secondPair ivV13Re ivV13Im)*(secondPair ivV22Re ivV22Im)*(secondPair ivV30Re ivV30Im))+((secondPair ivV02Re ivV02Im)*(secondPair ivV10Re ivV10Im)*(secondPair ivV21Re ivV21Im)*(secondPair ivV33Re ivV33Im))-((secondPair ivV02Re ivV02Im)*(secondPair ivV10Re ivV10Im)*(secondPair ivV23Re ivV23Im)*(secondPair ivV31Re ivV31Im))-((secondPair ivV02Re ivV02Im)*(secondPair ivV11Re ivV11Im)*(secondPair ivV20Re ivV20Im)*(secondPair ivV33Re ivV33Im))+((secondPair ivV02Re ivV02Im)*(secondPair ivV11Re ivV11Im)*(secondPair ivV23Re ivV23Im)*(secondPair ivV30Re ivV30Im))+((secondPair ivV02Re ivV02Im)*(secondPair ivV13Re ivV13Im)*(secondPair ivV20Re ivV20Im)*(secondPair ivV31Re ivV31Im))-((secondPair ivV02Re ivV02Im)*(secondPair ivV13Re ivV13Im)*(secondPair ivV21Re ivV21Im)*(secondPair ivV30Re ivV30Im))-((secondPair ivV03Re ivV03Im)*(secondPair ivV10Re ivV10Im)*(secondPair ivV21Re ivV21Im)*(secondPair ivV32Re ivV32Im))+((secondPair ivV03Re ivV03Im)*(secondPair ivV10Re ivV10Im)*(secondPair ivV22Re ivV22Im)*(secondPair ivV31Re ivV31Im))+((secondPair ivV03Re ivV03Im)*(secondPair ivV11Re ivV11Im)*(secondPair ivV20Re ivV20Im)*(secondPair ivV32Re ivV32Im))-((secondPair ivV03Re ivV03Im)*(secondPair ivV11Re ivV11Im)*(secondPair ivV22Re ivV22Im)*(secondPair ivV30Re ivV30Im))-((secondPair ivV03Re ivV03Im)*(secondPair ivV12Re ivV12Im)*(secondPair ivV20Re ivV20Im)*(secondPair ivV31Re ivV31Im))+((secondPair ivV03Re ivV03Im)*(secondPair ivV12Re ivV12Im)*(secondPair ivV21Re ivV21Im)*(secondPair ivV30Re ivV30Im))
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,Matrix.cons_val_zero,Matrix.cons_val_succ,iv251,iv252,iv253,iv254,iv255,iv256,iv257,iv258,iv259,iv260,iv261,iv262,iv263,iv264,iv265,iv266,iv267,iv268,iv269,iv270,iv271,iv272,iv273,iv274,iv275,iv276,iv277,iv278,iv279,iv280,iv281,iv282,iv283,iv284,iv285,iv286,iv287,iv288,iv289,iv290,iv291,iv292,iv293,iv294,iv295,iv296,iv297,iv298,iv299,iv300,iv301,iv302,iv303,iv304,iv305,iv306,iv307,iv308,iv309,iv310,iv311,iv312,iv313,iv314,iv315,iv316,iv317,iv318,iv319,iv320,iv321,iv322,iv323,iv324,iv325,iv326,iv327,iv328,iv329,iv330,iv331,iv332,iv333,iv334,iv335,iv336,iv337,iv338,iv339,iv340,iv341,iv342,iv343,iv344,iv345,iv346,iv347,iv348,iv349,iv350,iv351,iv352,iv353,iv354,iv355,iv356,iv357,iv358,iv359,iv360,iv361,iv362,iv363,iv364,iv365,iv366,iv367,iv368,iv369,iv370,iv371,iv372,iv373,iv374,iv375,iv376,iv377,iv378,iv379,iv380,iv381,iv382,iv383,iv384,iv385,iv386,iv387,iv388,iv389,iv390,iv391,iv392,iv393,iv394,iv395,iv396,iv397,iv398,iv399,iv400,iv401,iv402,iv403,iv404,iv405,iv406,iv407,iv408,iv409,iv410,iv411,iv412,iv413,iv414,iv415,iv416,iv417,iv418,iv419,iv420,iv421,iv422,iv423,iv424,iv425,iv426,iv427,iv428,iv429,iv430,iv431,iv432,iv433,iv434,iv435,iv436,iv437,iv438,iv439,iv440,iv441,iv442,iv443,iv444,iv445,iv446,iv447,iv448,iv449,iv450,iv451,iv452,iv453,iv454,iv455,iv456,iv457,iv458,iv459,iv460,iv461,iv462,iv463,iv464,iv465,iv466,iv467,iv468,iv469,iv470,iv471,iv472,iv473,iv474,iv475,iv476,iv477,iv478,iv479,iv480,iv481,iv482,iv483,iv484,iv485,iv486,iv487,iv488,iv489,iv490,iv491,iv492,iv493,iv494,iv495,iv496,iv497,iv498,iv499,iv500,iv501,iv502,iv503,iv504,iv505,iv506,iv507,iv508,iv509,iv510,iv511,iv512,iv513,iv514,iv515,iv516,iv517,iv518,iv519,iv520,iv521,iv522,iv523,iv524,iv525,iv526,iv527,iv528,iv529,iv530,iv531,iv532,iv533,iv534,iv535,iv536,iv537,iv538,iv539,iv540,iv541,iv542,iv543,iv544,iv545,iv546,iv547,iv548,iv549,iv550,iv551,iv552,iv553,iv554,iv555,iv556,iv557,iv558,iv559,iv560,iv561,iv562,iv563,iv564,iv565,iv566,iv567,iv568,iv569,iv570,iv571,iv572,iv573,iv574,iv575,iv576,iv577,iv578,iv579,iv580,iv581,iv582,iv583,iv584,iv585,iv586,iv587,iv588,iv589,iv590,iv591,iv592,iv593,iv594,iv595,iv596,iv597,iv598,iv599,iv600,iv601,iv602,iv603,iv604,iv605,iv606,iv607,iv608,iv609,iv610,iv611,iv612,iv613,iv614,iv615,iv616,iv617,iv618,iv619,iv620,iv621,iv622,iv623,iv624,iv625,iv626,iv627,iv628,iv629,iv630,iv631,iv632,iv633,iv634,iv635,iv636,iv637,iv638,iv639,iv640,iv641,iv642,iv643,iv644,iv645,iv646,iv647,iv648,iv649,iv650,iv651,iv652,iv653,iv654,iv655,iv656,ivDetIm,ivDetRe,ivV00Re,ivV00Im,ivV01Re,ivV01Im,ivV02Re,ivV02Im,ivV03Re,ivV03Im,ivV10Re,ivV10Im,ivV11Re,ivV11Im,ivV12Re,ivV12Im,ivV13Re,ivV13Im,ivV20Re,ivV20Im,ivV21Re,ivV21Im,ivV22Re,ivV22Im,ivV23Re,ivV23Im,ivV30Re,ivV30Im,ivV31Re,ivV31Im,ivV32Re,ivV32Im,ivV33Re,ivV33Im] <;> first | rfl | ring

theorem numericSecondDet_ne_zero:numericSecondDet≠0:=by
  intro h
  have H:=congrArg Complex.re h
  change (secondPair ivDetRe ivDetIm).re=0 at H
  rw[secondPair_re] at H
  have hB:=ivDetRe_bound.2
  linarith

end
end R533.Actual

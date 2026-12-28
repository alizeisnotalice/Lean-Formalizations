module
public import R533.ActualSecondIntervalData19

@[expose] public section
namespace R533.Actual
noncomputable def iv2000:ℝ:=(-1:ℝ)*iv84
theorem iv2000_bound:realBounds iv2000 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv2000
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2001:ℝ:=iv1999*iv124
theorem iv2001_bound:realBounds iv2001 (40248964827256387/100000000000000000:ℝ) (25155603017035611/62500000000000000:ℝ):=by
  unfold iv2001
  exact realBounds_mul iv1999_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2002:ℝ:=iv2000*iv127
theorem iv2002_bound:realBounds iv2002 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv2002
  exact realBounds_mul iv2000_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2003:ℝ:=-iv2002
theorem iv2003_bound:realBounds iv2003 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv2003
  exact realBounds_neg iv2002_bound (by norm_num) (by norm_num)

noncomputable def iv2004:ℝ:=iv2001+iv2003
theorem iv2004_bound:realBounds iv2004 (85718900393578383/100000000000000000:ℝ) (857189003935795749/1000000000000000000:ℝ):=by
  unfold iv2004
  exact realBounds_add iv2001_bound iv2003_bound (by norm_num) (by norm_num)

noncomputable def iv2005:ℝ:=iv1999*iv127
theorem iv2005_bound:realBounds iv2005 (378409524028482721/500000000000000000:ℝ) (37840952402848637/50000000000000000:ℝ):=by
  unfold iv2005
  exact realBounds_mul iv1999_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2006:ℝ:=iv2000*iv124
theorem iv2006_bound:realBounds iv2006 (-241817095117403741/1000000000000000000:ℝ) (-241817095117399327/1000000000000000000:ℝ):=by
  unfold iv2006
  exact realBounds_mul iv2000_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2007:ℝ:=iv2005+iv2006
theorem iv2007_bound:realBounds iv2007 (515001952939561701/1000000000000000000:ℝ) (515001952939573413/1000000000000000000:ℝ):=by
  unfold iv2007
  exact realBounds_add iv2005_bound iv2006_bound (by norm_num) (by norm_num)

noncomputable def iv2008:ℝ:=iv1997+iv2004
theorem iv2008_bound:realBounds iv2008 (-536047341802281871/1000000000000000000:ℝ) (-268023670901125499/500000000000000000:ℝ):=by
  unfold iv2008
  exact realBounds_add iv1997_bound iv2004_bound (by norm_num) (by norm_num)

noncomputable def iv2009:ℝ:=iv1998+iv2007
theorem iv2009_bound:realBounds iv2009 (465462372502091239/250000000000000000:ℝ) (186184949000839537/100000000000000000:ℝ):=by
  unfold iv2009
  exact realBounds_add iv1998_bound iv2007_bound (by norm_num) (by norm_num)

noncomputable def iv2010:ℝ:=iv74*iv110
theorem iv2010_bound:realBounds iv2010 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv2010
  exact realBounds_mul iv74_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2011:ℝ:=iv93*iv113
theorem iv2011_bound:realBounds iv2011 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv2011
  exact realBounds_mul iv93_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2012:ℝ:=-iv2011
theorem iv2012_bound:realBounds iv2012 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv2012
  exact realBounds_neg iv2011_bound (by norm_num) (by norm_num)

noncomputable def iv2013:ℝ:=iv2010+iv2012
theorem iv2013_bound:realBounds iv2013 (-857189003935795749/1000000000000000000:ℝ) (-85718900393578383/100000000000000000:ℝ):=by
  unfold iv2013
  exact realBounds_add iv2010_bound iv2012_bound (by norm_num) (by norm_num)

noncomputable def iv2014:ℝ:=iv74*iv113
theorem iv2014_bound:realBounds iv2014 (378409524028482721/500000000000000000:ℝ) (37840952402848637/50000000000000000:ℝ):=by
  unfold iv2014
  exact realBounds_mul iv74_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2015:ℝ:=iv93*iv110
theorem iv2015_bound:realBounds iv2015 (-241817095117403741/1000000000000000000:ℝ) (-241817095117399327/1000000000000000000:ℝ):=by
  unfold iv2015
  exact realBounds_mul iv93_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2016:ℝ:=iv2014+iv2015
theorem iv2016_bound:realBounds iv2016 (515001952939561701/1000000000000000000:ℝ) (515001952939573413/1000000000000000000:ℝ):=by
  unfold iv2016
  exact realBounds_add iv2014_bound iv2015_bound (by norm_num) (by norm_num)

noncomputable def iv2017:ℝ:=iv2008+iv2013
theorem iv2017_bound:realBounds iv2017 (-69661817286903881/50000000000000000:ℝ) (-348309086434508707/250000000000000000:ℝ):=by
  unfold iv2017
  exact realBounds_add iv2008_bound iv2013_bound (by norm_num) (by norm_num)

noncomputable def iv2018:ℝ:=iv2009+iv2016
theorem iv2018_bound:realBounds iv2018 (2376851442947926657/1000000000000000000:ℝ) (2376851442947968783/1000000000000000000:ℝ):=by
  unfold iv2018
  exact realBounds_add iv2009_bound iv2016_bound (by norm_num) (by norm_num)

noncomputable def iv2019:ℝ:=iv74*iv117
theorem iv2019_bound:realBounds iv2019 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv2019
  exact realBounds_mul iv74_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2020:ℝ:=iv84*iv120
theorem iv2020_bound:realBounds iv2020 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv2020
  exact realBounds_mul iv84_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2021:ℝ:=-iv2020
theorem iv2021_bound:realBounds iv2021 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv2021
  exact realBounds_neg iv2020_bound (by norm_num) (by norm_num)

noncomputable def iv2022:ℝ:=iv2019+iv2021
theorem iv2022_bound:realBounds iv2022 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv2022
  exact realBounds_add iv2019_bound iv2021_bound (by norm_num) (by norm_num)

noncomputable def iv2023:ℝ:=iv74*iv120
theorem iv2023_bound:realBounds iv2023 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv2023
  exact realBounds_mul iv74_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2024:ℝ:=iv84*iv117
theorem iv2024_bound:realBounds iv2024 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv2024
  exact realBounds_mul iv84_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2025:ℝ:=iv2023+iv2024
theorem iv2025_bound:realBounds iv2025 (-499780047576872151/500000000000000000:ℝ) (-249890023788434033/250000000000000000:ℝ):=by
  unfold iv2025
  exact realBounds_add iv2023_bound iv2024_bound (by norm_num) (by norm_num)

noncomputable def iv2026:ℝ:=iv2017+iv2022
theorem iv2026_bound:realBounds iv2026 (-1422894669632830239/1000000000000000000:ℝ) (-355723667408194753/250000000000000000:ℝ):=by
  unfold iv2026
  exact realBounds_add iv2017_bound iv2022_bound (by norm_num) (by norm_num)

noncomputable def iv2027:ℝ:=iv2018+iv2025
theorem iv2027_bound:realBounds iv2027 (275458269558836471/200000000000000000:ℝ) (1377291347794232651/1000000000000000000:ℝ):=by
  unfold iv2027
  exact realBounds_add iv2018_bound iv2025_bound (by norm_num) (by norm_num)

noncomputable def iv2028:ℝ:=(-1:ℝ)*iv78
theorem iv2028_bound:realBounds iv2028 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv2028
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2029:ℝ:=(-1:ℝ)*iv88
theorem iv2029_bound:realBounds iv2029 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv2029
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2030:ℝ:=iv2028*iv110
theorem iv2030_bound:realBounds iv2030 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv2030
  exact realBounds_mul iv2028_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2031:ℝ:=iv2029*iv113
theorem iv2031_bound:realBounds iv2031 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv2031
  exact realBounds_mul iv2029_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2032:ℝ:=-iv2031
theorem iv2032_bound:realBounds iv2032 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv2032
  exact realBounds_neg iv2031_bound (by norm_num) (by norm_num)

noncomputable def iv2033:ℝ:=iv2030+iv2032
theorem iv2033_bound:realBounds iv2033 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv2033
  exact realBounds_add iv2030_bound iv2032_bound (by norm_num) (by norm_num)

noncomputable def iv2034:ℝ:=iv2028*iv113
theorem iv2034_bound:realBounds iv2034 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv2034
  exact realBounds_mul iv2028_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2035:ℝ:=iv2029*iv110
theorem iv2035_bound:realBounds iv2035 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv2035
  exact realBounds_mul iv2029_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2036:ℝ:=iv2034+iv2035
theorem iv2036_bound:realBounds iv2036 (40936622460232457/1000000000000000000:ℝ) (40936622460242989/1000000000000000000:ℝ):=by
  unfold iv2036
  exact realBounds_add iv2034_bound iv2035_bound (by norm_num) (by norm_num)

noncomputable def iv2037:ℝ:=iv2026+iv2033
theorem iv2037_bound:realBounds iv2037 (-2422056414768000269/1000000000000000000:ℝ) (-2422056414767938523/1000000000000000000:ℝ):=by
  unfold iv2037
  exact realBounds_add iv2026_bound iv2033_bound (by norm_num) (by norm_num)

noncomputable def iv2038:ℝ:=iv2027+iv2036
theorem iv2038_bound:realBounds iv2038 (354556992563603703/250000000000000000:ℝ) (35455699256361891/25000000000000000:ℝ):=by
  unfold iv2038
  exact realBounds_add iv2027_bound iv2036_bound (by norm_num) (by norm_num)

noncomputable def iv2039:ℝ:=-iv656
theorem iv2039_bound:realBounds iv2039 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv2039
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv2040:ℝ:=iv2037*iv655
theorem iv2040_bound:realBounds iv2040 (4500193371413555659/200000000000000000:ℝ) (4500193371414037981/200000000000000000:ℝ):=by
  unfold iv2040
  exact realBounds_mul iv2037_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2041:ℝ:=iv2038*iv2039
theorem iv2041_bound:realBounds iv2041 (-134759/250000000000000000:ℝ) (134759/250000000000000000:ℝ):=by
  unfold iv2041
  exact realBounds_mul iv2038_bound iv2039_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2042:ℝ:=-iv2041
theorem iv2042_bound:realBounds iv2042 (-134759/250000000000000000:ℝ) (134759/250000000000000000:ℝ):=by
  unfold iv2042
  exact realBounds_neg iv2041_bound (by norm_num) (by norm_num)

noncomputable def iv2043:ℝ:=iv2040+iv2042
theorem iv2043_bound:realBounds iv2043 (22500966857067239259/1000000000000000000:ℝ) (22500966857070728941/1000000000000000000:ℝ):=by
  unfold iv2043
  exact realBounds_add iv2040_bound iv2042_bound (by norm_num) (by norm_num)

noncomputable def iv2044:ℝ:=iv2037*iv2039
theorem iv2044_bound:realBounds iv2044 (-115071/125000000000000000:ℝ) (115071/125000000000000000:ℝ):=by
  unfold iv2044
  exact realBounds_mul iv2037_bound iv2039_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2045:ℝ:=iv2038*iv655
theorem iv2045_bound:realBounds iv2045 (-13175374594865729781/1000000000000000000:ℝ) (-13175374594864088459/1000000000000000000:ℝ):=by
  unfold iv2045
  exact realBounds_mul iv2038_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2046:ℝ:=iv2044+iv2045
theorem iv2046_bound:realBounds iv2046 (-13175374594866650349/1000000000000000000:ℝ) (-13175374594863167891/1000000000000000000:ℝ):=by
  unfold iv2046
  exact realBounds_add iv2044_bound iv2045_bound (by norm_num) (by norm_num)

noncomputable def iv2047:ℝ:=iv655*iv655
theorem iv2047_bound:realBounds iv2047 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv2047
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2048:ℝ:=iv656*iv656
theorem iv2048_bound:realBounds iv2048 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv2048
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2049:ℝ:=iv2047+iv2048
theorem iv2049_bound:realBounds iv2049 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv2049
  exact realBounds_add iv2047_bound iv2048_bound (by norm_num) (by norm_num)

noncomputable def iv2050:ℝ:=1/iv2049
theorem iv2050_bound:realBounds iv2050 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv2050
  exact realBounds_inv iv2049_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2051:ℝ:=iv2043*iv2050
theorem iv2051_bound:realBounds iv2051 (32589473341201891/125000000000000000:ℝ) (13035789336484909/50000000000000000:ℝ):=by
  unfold iv2051
  exact realBounds_mul iv2043_bound iv2050_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2052:ℝ:=iv655*iv655
theorem iv2052_bound:realBounds iv2052 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv2052
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2053:ℝ:=iv656*iv656
theorem iv2053_bound:realBounds iv2053 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv2053
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2054:ℝ:=iv2052+iv2053
theorem iv2054_bound:realBounds iv2054 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv2054
  exact realBounds_add iv2052_bound iv2053_bound (by norm_num) (by norm_num)

noncomputable def iv2055:ℝ:=1/iv2054
theorem iv2055_bound:realBounds iv2055 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv2055
  exact realBounds_inv iv2054_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2056:ℝ:=iv2046*iv2055
theorem iv2056_bound:realBounds iv2056 (-38165339458287657/250000000000000000:ℝ) (-76330678916542661/500000000000000000:ℝ):=by
  unfold iv2056
  exact realBounds_mul iv2046_bound iv2055_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivDetRe:ℝ:=iv655
theorem ivDetRe_bound:realBounds ivDetRe (-1161253239183193913/125000000000000000:ℝ) (-185800518269295849/20000000000000000:ℝ):=iv655_bound

noncomputable def ivDetIm:ℝ:=iv656
theorem ivDetIm_bound:realBounds ivDetIm (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=iv656_bound

noncomputable def ivInv00Re:ℝ:=iv769
theorem ivInv00Re_bound:realBounds ivInv00Re (53852528367530549/1000000000000000000:ℝ) (17232809077627/320000000000000:ℝ):=iv769_bound

noncomputable def ivInv00Im:ℝ:=iv774
theorem ivInv00Im_bound:realBounds ivInv00Im (53330481269984911/200000000000000000:ℝ) (53330481270002647/200000000000000000:ℝ):=iv774_bound

noncomputable def ivInv01Re:ℝ:=iv847
theorem ivInv01Re_bound:realBounds ivInv01Re (-317900002559962417/1000000000000000000:ℝ) (-317900002559854699/1000000000000000000:ℝ):=iv847_bound

noncomputable def ivInv01Im:ℝ:=iv852
theorem ivInv01Im_bound:realBounds ivInv01Im (169064798969650959/1000000000000000000:ℝ) (42266199742433617/250000000000000000:ℝ):=iv852_bound

noncomputable def ivInv02Re:ℝ:=iv923
theorem ivInv02Re_bound:realBounds ivInv02Re (59404412662868421/1000000000000000000:ℝ) (14851103165729369/250000000000000000:ℝ):=iv923_bound

noncomputable def ivInv02Im:ℝ:=iv928
theorem ivInv02Im_bound:realBounds ivInv02Im (128705818590088701/500000000000000000:ℝ) (257411637180258899/1000000000000000000:ℝ):=iv928_bound

noncomputable def ivInv03Re:ℝ:=iv1001
theorem ivInv03Re_bound:realBounds ivInv03Re (-52143157345941831/200000000000000000:ℝ) (-260715786729604153/1000000000000000000:ℝ):=iv1001_bound

noncomputable def ivInv03Im:ℝ:=iv1006
theorem ivInv03Im_bound:realBounds ivInv03Im (216972677735962151/500000000000000000:ℝ) (433945355472057563/1000000000000000000:ℝ):=iv1006_bound

noncomputable def ivInv10Re:ℝ:=iv1121
theorem ivInv10Re_bound:realBounds ivInv10Re (89229494326474973/200000000000000000:ℝ) (111536867908127563/250000000000000000:ℝ):=iv1121_bound

noncomputable def ivInv10Im:ℝ:=iv1126
theorem ivInv10Im_bound:realBounds ivInv10Im (48610292258224667/1000000000000000000:ℝ) (486102922582951/10000000000000000:ℝ):=iv1126_bound

noncomputable def ivInv11Re:ℝ:=iv1197
theorem ivInv11Re_bound:realBounds ivInv11Re (158950001279926417/500000000000000000:ℝ) (158950001279982141/500000000000000000:ℝ):=iv1197_bound

noncomputable def ivInv11Im:ℝ:=iv1202
theorem ivInv11Im_bound:realBounds ivInv11Im (-35676571703436941/200000000000000000:ℝ) (-17838285851709591/100000000000000000:ℝ):=iv1202_bound

noncomputable def ivInv12Re:ℝ:=iv1275
theorem ivInv12Re_bound:realBounds ivInv12Re (-59404412662918407/1000000000000000000:ℝ) (-5940441266286749/100000000000000000:ℝ):=iv1275_bound

noncomputable def ivInv12Im:ℝ:=iv1280
theorem ivInv12Im_bound:realBounds ivInv12Im (-123707059191708797/500000000000000000:ℝ) (-3865845599739627/15625000000000000:ℝ):=iv1280_bound

noncomputable def ivInv13Re:ℝ:=iv1351
theorem ivInv13Re_bound:realBounds ivInv13Re (32589473341201891/125000000000000000:ℝ) (13035789336484909/50000000000000000:ℝ):=iv1351_bound

noncomputable def ivInv13Im:ℝ:=iv1356
theorem ivInv13Im_bound:realBounds ivInv13Im (76330678916542661/500000000000000000:ℝ) (38165339458287657/250000000000000000:ℝ):=iv1356_bound

noncomputable def ivInv20Re:ℝ:=iv1469
theorem ivInv20Re_bound:realBounds ivInv20Re (53852528367530549/1000000000000000000:ℝ) (17232809077627/320000000000000:ℝ):=iv1469_bound

noncomputable def ivInv20Im:ℝ:=iv1474
theorem ivInv20Im_bound:realBounds ivInv20Im (-53330481270002647/200000000000000000:ℝ) (-53330481269984911/200000000000000000:ℝ):=iv1474_bound

noncomputable def ivInv21Re:ℝ:=iv1547
theorem ivInv21Re_bound:realBounds ivInv21Re (-317900002559962417/1000000000000000000:ℝ) (-317900002559854699/1000000000000000000:ℝ):=iv1547_bound

noncomputable def ivInv21Im:ℝ:=iv1552
theorem ivInv21Im_bound:realBounds ivInv21Im (-42266199742433617/250000000000000000:ℝ) (-169064798969650959/1000000000000000000:ℝ):=iv1552_bound

noncomputable def ivInv22Re:ℝ:=iv1623
theorem ivInv22Re_bound:realBounds ivInv22Re (59404412662868421/1000000000000000000:ℝ) (14851103165729369/250000000000000000:ℝ):=iv1623_bound

noncomputable def ivInv22Im:ℝ:=iv1628
theorem ivInv22Im_bound:realBounds ivInv22Im (-257411637180258899/1000000000000000000:ℝ) (-128705818590088701/500000000000000000:ℝ):=iv1628_bound

noncomputable def ivInv23Re:ℝ:=iv1701
theorem ivInv23Re_bound:realBounds ivInv23Re (-52143157345941831/200000000000000000:ℝ) (-260715786729604153/1000000000000000000:ℝ):=iv1701_bound

noncomputable def ivInv23Im:ℝ:=iv1706
theorem ivInv23Im_bound:realBounds ivInv23Im (-433945355472057563/1000000000000000000:ℝ) (-216972677735962151/500000000000000000:ℝ):=iv1706_bound

noncomputable def ivInv30Re:ℝ:=iv1821
theorem ivInv30Re_bound:realBounds ivInv30Re (89229494326474973/200000000000000000:ℝ) (111536867908127563/250000000000000000:ℝ):=iv1821_bound

noncomputable def ivInv30Im:ℝ:=iv1826
theorem ivInv30Im_bound:realBounds ivInv30Im (-486102922582951/10000000000000000:ℝ) (-48610292258224667/1000000000000000000:ℝ):=iv1826_bound

noncomputable def ivInv31Re:ℝ:=iv1897
theorem ivInv31Re_bound:realBounds ivInv31Re (158950001279926417/500000000000000000:ℝ) (158950001279982141/500000000000000000:ℝ):=iv1897_bound

noncomputable def ivInv31Im:ℝ:=iv1902
theorem ivInv31Im_bound:realBounds ivInv31Im (17838285851709591/100000000000000000:ℝ) (35676571703436941/200000000000000000:ℝ):=iv1902_bound

noncomputable def ivInv32Re:ℝ:=iv1975
theorem ivInv32Re_bound:realBounds ivInv32Re (-59404412662918407/1000000000000000000:ℝ) (-5940441266286749/100000000000000000:ℝ):=iv1975_bound

noncomputable def ivInv32Im:ℝ:=iv1980
theorem ivInv32Im_bound:realBounds ivInv32Im (3865845599739627/15625000000000000:ℝ) (123707059191708797/500000000000000000:ℝ):=iv1980_bound

noncomputable def ivInv33Re:ℝ:=iv2051
theorem ivInv33Re_bound:realBounds ivInv33Re (32589473341201891/125000000000000000:ℝ) (13035789336484909/50000000000000000:ℝ):=iv2051_bound

noncomputable def ivInv33Im:ℝ:=iv2056
theorem ivInv33Im_bound:realBounds ivInv33Im (-38165339458287657/250000000000000000:ℝ) (-76330678916542661/500000000000000000:ℝ):=iv2056_bound

noncomputable def iv2091:ℝ:=1/(1000:ℝ)
theorem iv2091_bound:realBounds iv2091 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2091
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2092:ℝ:=(233:ℝ)*iv2091
theorem iv2092_bound:realBounds iv2092 (233/1000:ℝ) (233/1000:ℝ):=by
  unfold iv2092
  exact realBounds_mul (realBounds_exact (233:ℝ)) iv2091_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2093:ℝ:=1/(1000:ℝ)
theorem iv2093_bound:realBounds iv2093 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2093
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2094:ℝ:=(214:ℝ)*iv2093
theorem iv2094_bound:realBounds iv2094 (107/500:ℝ) (107/500:ℝ):=by
  unfold iv2094
  exact realBounds_mul (realBounds_exact (214:ℝ)) iv2093_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2095:ℝ:=1/(1000:ℝ)
theorem iv2095_bound:realBounds iv2095 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2095
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2096:ℝ:=(-323:ℝ)*iv2095
theorem iv2096_bound:realBounds iv2096 (-323/1000:ℝ) (-323/1000:ℝ):=by
  unfold iv2096
  exact realBounds_mul (realBounds_exact (-323:ℝ)) iv2095_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2097:ℝ:=1/(1000:ℝ)
theorem iv2097_bound:realBounds iv2097 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2097
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2098:ℝ:=(-7:ℝ)*iv2097
theorem iv2098_bound:realBounds iv2098 (-7/1000:ℝ) (-7/1000:ℝ):=by
  unfold iv2098
  exact realBounds_mul (realBounds_exact (-7:ℝ)) iv2097_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2099:ℝ:=1/(1000:ℝ)
theorem iv2099_bound:realBounds iv2099 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2099
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

end R533.Actual

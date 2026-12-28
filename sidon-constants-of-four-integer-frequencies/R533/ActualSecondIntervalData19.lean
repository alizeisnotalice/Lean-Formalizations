module
public import R533.ActualSecondIntervalData18

@[expose] public section
namespace R533.Actual
noncomputable def iv1900:ℝ:=iv1898+iv1899
theorem iv1900_bound:realBounds iv1900 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1900
  exact realBounds_add iv1898_bound iv1899_bound (by norm_num) (by norm_num)

noncomputable def iv1901:ℝ:=1/iv1900
theorem iv1901_bound:realBounds iv1901 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1901
  exact realBounds_inv iv1900_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1902:ℝ:=iv1892*iv1901
theorem iv1902_bound:realBounds iv1902 (17838285851709591/100000000000000000:ℝ) (35676571703436941/200000000000000000:ℝ):=by
  unfold iv1902
  exact realBounds_mul iv1892_bound iv1901_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1903:ℝ:=iv78*iv194
theorem iv1903_bound:realBounds iv1903 (-70621781355373959/250000000000000000:ℝ) (-56497425084297031/200000000000000000:ℝ):=by
  unfold iv1903
  exact realBounds_mul iv78_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1904:ℝ:=iv88*iv197
theorem iv1904_bound:realBounds iv1904 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv1904
  exact realBounds_mul iv88_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1905:ℝ:=-iv1904
theorem iv1905_bound:realBounds iv1905 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv1905
  exact realBounds_neg iv1904_bound (by norm_num) (by norm_num)

noncomputable def iv1906:ℝ:=iv1903+iv1905
theorem iv1906_bound:realBounds iv1906 (-199596671242270889/200000000000000000:ℝ) (-498991678105663669/500000000000000000:ℝ):=by
  unfold iv1906
  exact realBounds_add iv1903_bound iv1905_bound (by norm_num) (by norm_num)

noncomputable def iv1907:ℝ:=iv78*iv197
theorem iv1907_bound:realBounds iv1907 (209478350902696379/500000000000000000:ℝ) (418956701805403319/1000000000000000000:ℝ):=by
  unfold iv1907
  exact realBounds_mul iv78_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1908:ℝ:=iv88*iv194
theorem iv1908_bound:realBounds iv1908 (-1507602639893607/3125000000000000:ℝ) (-120608211191484271/250000000000000000:ℝ):=by
  unfold iv1908
  exact realBounds_mul iv88_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1909:ℝ:=iv1907+iv1908
theorem iv1909_bound:realBounds iv1909 (-31738071480280741/500000000000000000:ℝ) (-12695228592106753/200000000000000000:ℝ):=by
  unfold iv1909
  exact realBounds_add iv1907_bound iv1908_bound (by norm_num) (by norm_num)

noncomputable def iv1910:ℝ:=(-1:ℝ)*iv74
theorem iv1910_bound:realBounds iv1910 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1910
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1911:ℝ:=(-1:ℝ)*iv93
theorem iv1911_bound:realBounds iv1911 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv1911
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1912:ℝ:=iv1910*iv173
theorem iv1912_bound:realBounds iv1912 (-446653796181082167/1000000000000000000:ℝ) (-223326898090535761/500000000000000000:ℝ):=by
  unfold iv1912
  exact realBounds_mul iv1910_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1913:ℝ:=iv1911*iv176
theorem iv1913_bound:realBounds iv1913 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv1913
  exact realBounds_mul iv1911_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1914:ℝ:=-iv1913
theorem iv1914_bound:realBounds iv1914 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv1914
  exact realBounds_neg iv1913_bound (by norm_num) (by norm_num)

noncomputable def iv1915:ℝ:=iv1912+iv1914
theorem iv1915_bound:realBounds iv1915 (-7091831897462771/1000000000000000000:ℝ) (-7091831897444189/1000000000000000000:ℝ):=by
  unfold iv1915
  exact realBounds_add iv1912_bound iv1914_bound (by norm_num) (by norm_num)

noncomputable def iv1916:ℝ:=iv1910*iv176
theorem iv1916_bound:realBounds iv1916 (-365811896616783179/500000000000000000:ℝ) (-731623793233555767/1000000000000000000:ℝ):=by
  unfold iv1916
  exact realBounds_mul iv1910_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1917:ℝ:=iv1911*iv173
theorem iv1917_bound:realBounds iv1917 (-268351059410416991/1000000000000000000:ℝ) (-134175529705204817/500000000000000000:ℝ):=by
  unfold iv1917
  exact realBounds_mul iv1911_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1918:ℝ:=iv1916+iv1917
theorem iv1918_bound:realBounds iv1918 (-999974852643983349/1000000000000000000:ℝ) (-999974852643965401/1000000000000000000:ℝ):=by
  unfold iv1918
  exact realBounds_add iv1916_bound iv1917_bound (by norm_num) (by norm_num)

noncomputable def iv1919:ℝ:=iv1906+iv1915
theorem iv1919_bound:realBounds iv1919 (-15704299814200269/15625000000000000:ℝ) (-1005075188108771527/1000000000000000000:ℝ):=by
  unfold iv1919
  exact realBounds_add iv1906_bound iv1915_bound (by norm_num) (by norm_num)

noncomputable def iv1920:ℝ:=iv1909+iv1918
theorem iv1920_bound:realBounds iv1920 (-1063450995604544831/1000000000000000000:ℝ) (-531725497802249583/500000000000000000:ℝ):=by
  unfold iv1920
  exact realBounds_add iv1909_bound iv1918_bound (by norm_num) (by norm_num)

noncomputable def iv1921:ℝ:=(-1:ℝ)*iv74
theorem iv1921_bound:realBounds iv1921 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1921
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1922:ℝ:=(-1:ℝ)*iv84
theorem iv1922_bound:realBounds iv1922 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1922
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1923:ℝ:=iv1921*iv194
theorem iv1923_bound:realBounds iv1923 (-239607106862782539/500000000000000000:ℝ) (-479214213725547633/1000000000000000000:ℝ):=by
  unfold iv1923
  exact realBounds_mul iv1921_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1924:ℝ:=iv1922*iv197
theorem iv1924_bound:realBounds iv1924 (-427004506334906059/1000000000000000000:ℝ) (-213502253167447183/500000000000000000:ℝ):=by
  unfold iv1924
  exact realBounds_mul iv1922_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1925:ℝ:=-iv1924
theorem iv1925_bound:realBounds iv1925 (213502253167447183/500000000000000000:ℝ) (427004506334906059/1000000000000000000:ℝ):=by
  unfold iv1925
  exact realBounds_neg iv1924_bound (by norm_num) (by norm_num)

noncomputable def iv1926:ℝ:=iv1923+iv1925
theorem iv1926_bound:realBounds iv1926 (-6526213423833839/125000000000000000:ℝ) (-26104853695320787/500000000000000000:ℝ):=by
  unfold iv1926
  exact realBounds_add iv1923_bound iv1925_bound (by norm_num) (by norm_num)

noncomputable def iv1927:ℝ:=iv1921*iv197
theorem iv1927_bound:realBounds iv1927 (710722678568663809/1000000000000000000:ℝ) (28428907142747229/40000000000000000:ℝ):=by
  unfold iv1927
  exact realBounds_mul iv1921_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1928:ℝ:=iv1922*iv194
theorem iv1928_bound:realBounds iv1928 (287913464605692601/1000000000000000000:ℝ) (143956732302852057/500000000000000000:ℝ):=by
  unfold iv1928
  exact realBounds_mul iv1922_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1929:ℝ:=iv1927+iv1928
theorem iv1929_bound:realBounds iv1929 (99863614317435641/100000000000000000:ℝ) (998636143174384839/1000000000000000000:ℝ):=by
  unfold iv1929
  exact realBounds_add iv1927_bound iv1928_bound (by norm_num) (by norm_num)

noncomputable def iv1930:ℝ:=iv1919+iv1926
theorem iv1930_bound:realBounds iv1930 (-132160611937435991/125000000000000000:ℝ) (-1057284895499413101/1000000000000000000:ℝ):=by
  unfold iv1930
  exact realBounds_add iv1919_bound iv1926_bound (by norm_num) (by norm_num)

noncomputable def iv1931:ℝ:=iv1920+iv1929
theorem iv1931_bound:realBounds iv1931 (-64814852430188421/1000000000000000000:ℝ) (-64814852430114327/1000000000000000000:ℝ):=by
  unfold iv1931
  exact realBounds_add iv1920_bound iv1929_bound (by norm_num) (by norm_num)

noncomputable def iv1932:ℝ:=iv74*iv152
theorem iv1932_bound:realBounds iv1932 (479214213725547633/1000000000000000000:ℝ) (239607106862782539/500000000000000000:ℝ):=by
  unfold iv1932
  exact realBounds_mul iv74_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1933:ℝ:=iv93*iv155
theorem iv1933_bound:realBounds iv1933 (213502253167447183/500000000000000000:ℝ) (427004506334906059/1000000000000000000:ℝ):=by
  unfold iv1933
  exact realBounds_mul iv93_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1934:ℝ:=-iv1933
theorem iv1934_bound:realBounds iv1934 (-427004506334906059/1000000000000000000:ℝ) (-213502253167447183/500000000000000000:ℝ):=by
  unfold iv1934
  exact realBounds_neg iv1933_bound (by norm_num) (by norm_num)

noncomputable def iv1935:ℝ:=iv1932+iv1934
theorem iv1935_bound:realBounds iv1935 (26104853695320787/500000000000000000:ℝ) (6526213423833839/125000000000000000:ℝ):=by
  unfold iv1935
  exact realBounds_add iv1932_bound iv1934_bound (by norm_num) (by norm_num)

noncomputable def iv1936:ℝ:=iv74*iv155
theorem iv1936_bound:realBounds iv1936 (710722678568663809/1000000000000000000:ℝ) (28428907142747229/40000000000000000:ℝ):=by
  unfold iv1936
  exact realBounds_mul iv74_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1937:ℝ:=iv93*iv152
theorem iv1937_bound:realBounds iv1937 (287913464605692601/1000000000000000000:ℝ) (143956732302852057/500000000000000000:ℝ):=by
  unfold iv1937
  exact realBounds_mul iv93_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1938:ℝ:=iv1936+iv1937
theorem iv1938_bound:realBounds iv1938 (99863614317435641/100000000000000000:ℝ) (998636143174384839/1000000000000000000:ℝ):=by
  unfold iv1938
  exact realBounds_add iv1936_bound iv1937_bound (by norm_num) (by norm_num)

noncomputable def iv1939:ℝ:=iv1930+iv1935
theorem iv1939_bound:realBounds iv1939 (-502537594054423177/500000000000000000:ℝ) (-1005075188108742389/1000000000000000000:ℝ):=by
  unfold iv1939
  exact realBounds_add iv1930_bound iv1935_bound (by norm_num) (by norm_num)

noncomputable def iv1940:ℝ:=iv1931+iv1938
theorem iv1940_bound:realBounds iv1940 (933821290744167989/1000000000000000000:ℝ) (58363830671516907/62500000000000000:ℝ):=by
  unfold iv1940
  exact realBounds_add iv1931_bound iv1938_bound (by norm_num) (by norm_num)

noncomputable def iv1941:ℝ:=iv74*iv173
theorem iv1941_bound:realBounds iv1941 (223326898090535761/500000000000000000:ℝ) (446653796181082167/1000000000000000000:ℝ):=by
  unfold iv1941
  exact realBounds_mul iv74_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1942:ℝ:=iv84*iv176
theorem iv1942_bound:realBounds iv1942 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv1942
  exact realBounds_mul iv84_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1943:ℝ:=-iv1942
theorem iv1943_bound:realBounds iv1943 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv1943
  exact realBounds_neg iv1942_bound (by norm_num) (by norm_num)

noncomputable def iv1944:ℝ:=iv1941+iv1943
theorem iv1944_bound:realBounds iv1944 (443107880232345459/500000000000000000:ℝ) (1772431520929419/2000000000000000:ℝ):=by
  unfold iv1944
  exact realBounds_add iv1941_bound iv1943_bound (by norm_num) (by norm_num)

noncomputable def iv1945:ℝ:=iv74*iv176
theorem iv1945_bound:realBounds iv1945 (731623793233555767/1000000000000000000:ℝ) (365811896616783179/500000000000000000:ℝ):=by
  unfold iv1945
  exact realBounds_mul iv74_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1946:ℝ:=iv84*iv173
theorem iv1946_bound:realBounds iv1946 (-268351059410416991/1000000000000000000:ℝ) (-134175529705204817/500000000000000000:ℝ):=by
  unfold iv1946
  exact realBounds_mul iv84_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1947:ℝ:=iv1945+iv1946
theorem iv1947_bound:realBounds iv1947 (57909091727892347/125000000000000000:ℝ) (115818183455789181/250000000000000000:ℝ):=by
  unfold iv1947
  exact realBounds_add iv1945_bound iv1946_bound (by norm_num) (by norm_num)

noncomputable def iv1948:ℝ:=iv1939+iv1944
theorem iv1948_bound:realBounds iv1948 (-29714856911038859/250000000000000000:ℝ) (-118859427644032889/1000000000000000000:ℝ):=by
  unfold iv1948
  exact realBounds_add iv1939_bound iv1944_bound (by norm_num) (by norm_num)

noncomputable def iv1949:ℝ:=iv1940+iv1947
theorem iv1949_bound:realBounds iv1949 (279418804913461353/200000000000000000:ℝ) (349273506141856809/250000000000000000:ℝ):=by
  unfold iv1949
  exact realBounds_add iv1940_bound iv1947_bound (by norm_num) (by norm_num)

noncomputable def iv1950:ℝ:=(-1:ℝ)*iv78
theorem iv1950_bound:realBounds iv1950 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1950
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1951:ℝ:=(-1:ℝ)*iv88
theorem iv1951_bound:realBounds iv1951 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv1951
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1952:ℝ:=iv1950*iv152
theorem iv1952_bound:realBounds iv1952 (56497425084297031/200000000000000000:ℝ) (70621781355373959/250000000000000000:ℝ):=by
  unfold iv1952
  exact realBounds_mul iv1950_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1953:ℝ:=iv1951*iv155
theorem iv1953_bound:realBounds iv1953 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv1953
  exact realBounds_mul iv1951_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1954:ℝ:=-iv1953
theorem iv1954_bound:realBounds iv1954 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv1954
  exact realBounds_neg iv1953_bound (by norm_num) (by norm_num)

noncomputable def iv1955:ℝ:=iv1952+iv1954
theorem iv1955_bound:realBounds iv1955 (-216504552684186727/500000000000000000:ℝ) (-433009105368346347/1000000000000000000:ℝ):=by
  unfold iv1955
  exact realBounds_add iv1952_bound iv1954_bound (by norm_num) (by norm_num)

noncomputable def iv1956:ℝ:=iv1950*iv155
theorem iv1956_bound:realBounds iv1956 (209478350902696379/500000000000000000:ℝ) (418956701805403319/1000000000000000000:ℝ):=by
  unfold iv1956
  exact realBounds_mul iv1950_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1957:ℝ:=iv1951*iv152
theorem iv1957_bound:realBounds iv1957 (120608211191484271/250000000000000000:ℝ) (1507602639893607/3125000000000000:ℝ):=by
  unfold iv1957
  exact realBounds_mul iv1951_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1958:ℝ:=iv1956+iv1957
theorem iv1958_bound:realBounds iv1958 (450694773285664921/500000000000000000:ℝ) (901389546571357559/1000000000000000000:ℝ):=by
  unfold iv1958
  exact realBounds_add iv1956_bound iv1957_bound (by norm_num) (by norm_num)

noncomputable def iv1959:ℝ:=iv1948+iv1955
theorem iv1959_bound:realBounds iv1959 (-55186853301252889/100000000000000000:ℝ) (-137967133253094809/250000000000000000:ℝ):=by
  unfold iv1959
  exact realBounds_add iv1948_bound iv1955_bound (by norm_num) (by norm_num)

noncomputable def iv1960:ℝ:=iv1949+iv1958
theorem iv1960_bound:realBounds iv1960 (2298483571138636607/1000000000000000000:ℝ) (459696714227756959/200000000000000000:ℝ):=by
  unfold iv1960
  exact realBounds_add iv1949_bound iv1958_bound (by norm_num) (by norm_num)

noncomputable def iv1961:ℝ:=iv1959*(-1:ℝ)
theorem iv1961_bound:realBounds iv1961 (137967133253094809/250000000000000000:ℝ) (55186853301252889/100000000000000000:ℝ):=by
  unfold iv1961
  exact realBounds_mul iv1959_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1962:ℝ:=iv1960*(-1:ℝ)
theorem iv1962_bound:realBounds iv1962 (-459696714227756959/200000000000000000:ℝ) (-2298483571138636607/1000000000000000000:ℝ):=by
  unfold iv1962
  exact realBounds_mul iv1960_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1963:ℝ:=-iv656
theorem iv1963_bound:realBounds iv1963 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1963
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1964:ℝ:=iv1961*iv655
theorem iv1964_bound:realBounds iv1964 (-5126872972512612457/1000000000000000000:ℝ) (-5126872972510803379/1000000000000000000:ℝ):=by
  unfold iv1964
  exact realBounds_mul iv1961_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1965:ℝ:=iv1962*iv1963
theorem iv1965_bound:realBounds iv1965 (-873601/1000000000000000000:ℝ) (873601/1000000000000000000:ℝ):=by
  unfold iv1965
  exact realBounds_mul iv1962_bound iv1963_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1966:ℝ:=-iv1965
theorem iv1966_bound:realBounds iv1966 (-873601/1000000000000000000:ℝ) (873601/1000000000000000000:ℝ):=by
  unfold iv1966
  exact realBounds_neg iv1965_bound (by norm_num) (by norm_num)

noncomputable def iv1967:ℝ:=iv1964+iv1966
theorem iv1967_bound:realBounds iv1967 (-2563436486256743029/500000000000000000:ℝ) (-2563436486254964889/500000000000000000:ℝ):=by
  unfold iv1967
  exact realBounds_add iv1964_bound iv1966_bound (by norm_num) (by norm_num)

noncomputable def iv1968:ℝ:=iv1961*iv1963
theorem iv1968_bound:realBounds iv1968 (-209753/1000000000000000000:ℝ) (209753/1000000000000000000:ℝ):=by
  unfold iv1968
  exact realBounds_mul iv1961_bound iv1963_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1969:ℝ:=iv1962*iv655
theorem iv1969_bound:realBounds iv1969 (5338242984387757701/250000000000000000:ℝ) (21352971937554151689/1000000000000000000:ℝ):=by
  unfold iv1969
  exact realBounds_mul iv1962_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1970:ℝ:=iv1968+iv1969
theorem iv1970_bound:realBounds iv1970 (21352971937550821051/1000000000000000000:ℝ) (10676485968777180721/500000000000000000:ℝ):=by
  unfold iv1970
  exact realBounds_add iv1968_bound iv1969_bound (by norm_num) (by norm_num)

noncomputable def iv1971:ℝ:=iv655*iv655
theorem iv1971_bound:realBounds iv1971 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1971
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1972:ℝ:=iv656*iv656
theorem iv1972_bound:realBounds iv1972 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1972
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1973:ℝ:=iv1971+iv1972
theorem iv1973_bound:realBounds iv1973 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1973
  exact realBounds_add iv1971_bound iv1972_bound (by norm_num) (by norm_num)

noncomputable def iv1974:ℝ:=1/iv1973
theorem iv1974_bound:realBounds iv1974 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1974
  exact realBounds_inv iv1973_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1975:ℝ:=iv1967*iv1974
theorem iv1975_bound:realBounds iv1975 (-59404412662918407/1000000000000000000:ℝ) (-5940441266286749/100000000000000000:ℝ):=by
  unfold iv1975
  exact realBounds_mul iv1967_bound iv1974_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1976:ℝ:=iv655*iv655
theorem iv1976_bound:realBounds iv1976 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1976
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1977:ℝ:=iv656*iv656
theorem iv1977_bound:realBounds iv1977 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1977
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1978:ℝ:=iv1976+iv1977
theorem iv1978_bound:realBounds iv1978 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1978
  exact realBounds_add iv1976_bound iv1977_bound (by norm_num) (by norm_num)

noncomputable def iv1979:ℝ:=1/iv1978
theorem iv1979_bound:realBounds iv1979 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1979
  exact realBounds_inv iv1978_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1980:ℝ:=iv1970*iv1979
theorem iv1980_bound:realBounds iv1980 (3865845599739627/15625000000000000:ℝ) (123707059191708797/500000000000000000:ℝ):=by
  unfold iv1980
  exact realBounds_mul iv1970_bound iv1979_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1981:ℝ:=iv78*iv124
theorem iv1981_bound:realBounds iv1981 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv1981
  exact realBounds_mul iv78_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1982:ℝ:=iv88*iv127
theorem iv1982_bound:realBounds iv1982 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1982
  exact realBounds_mul iv88_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1983:ℝ:=-iv1982
theorem iv1983_bound:realBounds iv1983 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1983
  exact realBounds_neg iv1982_bound (by norm_num) (by norm_num)

noncomputable def iv1984:ℝ:=iv1981+iv1983
theorem iv1984_bound:realBounds iv1984 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv1984
  exact realBounds_add iv1981_bound iv1983_bound (by norm_num) (by norm_num)

noncomputable def iv1985:ℝ:=iv78*iv127
theorem iv1985_bound:realBounds iv1985 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv1985
  exact realBounds_mul iv78_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1986:ℝ:=iv88*iv124
theorem iv1986_bound:realBounds iv1986 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv1986
  exact realBounds_mul iv88_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1987:ℝ:=iv1985+iv1986
theorem iv1987_bound:realBounds iv1987 (212830635898280611/250000000000000000:ℝ) (53207658974570811/62500000000000000:ℝ):=by
  unfold iv1987
  exact realBounds_add iv1985_bound iv1986_bound (by norm_num) (by norm_num)

noncomputable def iv1988:ℝ:=(-1:ℝ)*iv74
theorem iv1988_bound:realBounds iv1988 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1988
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1989:ℝ:=(-1:ℝ)*iv93
theorem iv1989_bound:realBounds iv1989 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv1989
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1990:ℝ:=iv1988*iv117
theorem iv1990_bound:realBounds iv1990 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv1990
  exact realBounds_mul iv1988_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1991:ℝ:=iv1989*iv120
theorem iv1991_bound:realBounds iv1991 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1991
  exact realBounds_mul iv1989_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1992:ℝ:=-iv1991
theorem iv1992_bound:realBounds iv1992 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1992
  exact realBounds_neg iv1991_bound (by norm_num) (by norm_num)

noncomputable def iv1993:ℝ:=iv1990+iv1992
theorem iv1993_bound:realBounds iv1993 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv1993
  exact realBounds_add iv1990_bound iv1992_bound (by norm_num) (by norm_num)

noncomputable def iv1994:ℝ:=iv1988*iv120
theorem iv1994_bound:realBounds iv1994 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv1994
  exact realBounds_mul iv1988_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1995:ℝ:=iv1989*iv117
theorem iv1995_bound:realBounds iv1995 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv1995
  exact realBounds_mul iv1989_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1996:ℝ:=iv1994+iv1995
theorem iv1996_bound:realBounds iv1996 (495524993475680811/1000000000000000000:ℝ) (495524993475688981/1000000000000000000:ℝ):=by
  unfold iv1996
  exact realBounds_add iv1994_bound iv1995_bound (by norm_num) (by norm_num)

noncomputable def iv1997:ℝ:=iv1984+iv1993
theorem iv1997_bound:realBounds iv1997 (-1393236345738065701/1000000000000000000:ℝ) (-1393236345738046747/1000000000000000000:ℝ):=by
  unfold iv1997
  exact realBounds_add iv1984_bound iv1993_bound (by norm_num) (by norm_num)

noncomputable def iv1998:ℝ:=iv1987+iv1996
theorem iv1998_bound:realBounds iv1998 (269369507413760651/200000000000000000:ℝ) (1346847537068821957/1000000000000000000:ℝ):=by
  unfold iv1998
  exact realBounds_add iv1987_bound iv1996_bound (by norm_num) (by norm_num)

noncomputable def iv1999:ℝ:=(-1:ℝ)*iv74
theorem iv1999_bound:realBounds iv1999 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1999
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual

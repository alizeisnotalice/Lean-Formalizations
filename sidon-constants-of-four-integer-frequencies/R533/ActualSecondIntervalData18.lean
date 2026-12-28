module
public import R533.ActualSecondIntervalData17

@[expose] public section
namespace R533.Actual
noncomputable def iv1800:ℝ:=-iv1799
theorem iv1800_bound:realBounds iv1800 (51356942436807233/125000000000000000:ℝ) (102713884873618397/250000000000000000:ℝ):=by
  unfold iv1800
  exact realBounds_neg iv1799_bound (by norm_num) (by norm_num)

noncomputable def iv1801:ℝ:=iv1798+iv1800
theorem iv1801_bound:realBounds iv1801 (896445573280222929/1000000000000000000:ℝ) (28013924165008127/31250000000000000:ℝ):=by
  unfold iv1801
  exact realBounds_add iv1798_bound iv1800_bound (by norm_num) (by norm_num)

noncomputable def iv1802:ℝ:=iv1794*iv155
theorem iv1802_bound:realBounds iv1802 (720178658340300483/1000000000000000000:ℝ) (720178658340323163/1000000000000000000:ℝ):=by
  unfold iv1802
  exact realBounds_mul iv1794_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1803:ℝ:=iv1797*iv152
theorem iv1803_bound:realBounds iv1803 (-69256202260967653/250000000000000000:ℝ) (-277024809043856519/1000000000000000000:ℝ):=by
  unfold iv1803
  exact realBounds_mul iv1797_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1804:ℝ:=iv1802+iv1803
theorem iv1804_bound:realBounds iv1804 (443153849296429871/1000000000000000000:ℝ) (110788462324116661/250000000000000000:ℝ):=by
  unfold iv1804
  exact realBounds_add iv1802_bound iv1803_bound (by norm_num) (by norm_num)

noncomputable def iv1805:ℝ:=iv1787+iv1801
theorem iv1805_bound:realBounds iv1805 (4144721572692256501/1000000000000000000:ℝ) (828944314538492247/200000000000000000:ℝ):=by
  unfold iv1805
  exact realBounds_add iv1787_bound iv1801_bound (by norm_num) (by norm_num)

noncomputable def iv1806:ℝ:=iv1788+iv1804
theorem iv1806_bound:realBounds iv1806 (-451590874740451959/1000000000000000000:ℝ) (-225795437370123749/500000000000000000:ℝ):=by
  unfold iv1806
  exact realBounds_add iv1788_bound iv1804_bound (by norm_num) (by norm_num)

noncomputable def iv1807:ℝ:=iv1805*(-1:ℝ)
theorem iv1807_bound:realBounds iv1807 (-828944314538492247/200000000000000000:ℝ) (-4144721572692256501/1000000000000000000:ℝ):=by
  unfold iv1807
  exact realBounds_mul iv1805_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1808:ℝ:=iv1806*(-1:ℝ)
theorem iv1808_bound:realBounds iv1808 (225795437370123749/500000000000000000:ℝ) (451590874740451959/1000000000000000000:ℝ):=by
  unfold iv1808
  exact realBounds_mul iv1806_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1809:ℝ:=-iv656
theorem iv1809_bound:realBounds iv1809 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1809
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1810:ℝ:=iv1807*iv655
theorem iv1810_bound:realBounds iv1810 (38504570814407611363/1000000000000000000:ℝ) (19252285407206329293/500000000000000000:ℝ):=by
  unfold iv1810
  exact realBounds_mul iv1807_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1811:ℝ:=iv1808*iv1809
theorem iv1811_bound:realBounds iv1811 (-4291/25000000000000000:ℝ) (4291/25000000000000000:ℝ):=by
  unfold iv1811
  exact realBounds_mul iv1808_bound iv1809_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1812:ℝ:=-iv1811
theorem iv1812_bound:realBounds iv1812 (-4291/25000000000000000:ℝ) (4291/25000000000000000:ℝ):=by
  unfold iv1812
  exact realBounds_neg iv1811_bound (by norm_num) (by norm_num)

noncomputable def iv1813:ℝ:=iv1810+iv1812
theorem iv1813_bound:realBounds iv1813 (38504570814407439723/1000000000000000000:ℝ) (19252285407206415113/500000000000000000:ℝ):=by
  unfold iv1813
  exact realBounds_add iv1810_bound iv1812_bound (by norm_num) (by norm_num)

noncomputable def iv1814:ℝ:=iv1807*iv1809
theorem iv1814_bound:realBounds iv1814 (-787657/500000000000000000:ℝ) (787657/500000000000000000:ℝ):=by
  unfold iv1814
  exact realBounds_mul iv1807_bound iv1809_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1815:ℝ:=iv1808*iv655
theorem iv1815_bound:realBounds iv1815 (-419529092862337457/100000000000000000:ℝ) (-4195290928621132429/1000000000000000000:ℝ):=by
  unfold iv1815
  exact realBounds_mul iv1808_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1816:ℝ:=iv1814+iv1815
theorem iv1816_bound:realBounds iv1816 (-1048822732156237471/250000000000000000:ℝ) (-839058185723911423/200000000000000000:ℝ):=by
  unfold iv1816
  exact realBounds_add iv1814_bound iv1815_bound (by norm_num) (by norm_num)

noncomputable def iv1817:ℝ:=iv655*iv655
theorem iv1817_bound:realBounds iv1817 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1817
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1818:ℝ:=iv656*iv656
theorem iv1818_bound:realBounds iv1818 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1818
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1819:ℝ:=iv1817+iv1818
theorem iv1819_bound:realBounds iv1819 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1819
  exact realBounds_add iv1817_bound iv1818_bound (by norm_num) (by norm_num)

noncomputable def iv1820:ℝ:=1/iv1819
theorem iv1820_bound:realBounds iv1820 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1820
  exact realBounds_inv iv1819_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1821:ℝ:=iv1813*iv1820
theorem iv1821_bound:realBounds iv1821 (89229494326474973/200000000000000000:ℝ) (111536867908127563/250000000000000000:ℝ):=by
  unfold iv1821
  exact realBounds_mul iv1813_bound iv1820_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1822:ℝ:=iv655*iv655
theorem iv1822_bound:realBounds iv1822 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1822
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1823:ℝ:=iv656*iv656
theorem iv1823_bound:realBounds iv1823 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1823
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1824:ℝ:=iv1822+iv1823
theorem iv1824_bound:realBounds iv1824 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1824
  exact realBounds_add iv1822_bound iv1823_bound (by norm_num) (by norm_num)

noncomputable def iv1825:ℝ:=1/iv1824
theorem iv1825_bound:realBounds iv1825 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1825
  exact realBounds_inv iv1824_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1826:ℝ:=iv1816*iv1825
theorem iv1826_bound:realBounds iv1826 (-486102922582951/10000000000000000:ℝ) (-48610292258224667/1000000000000000000:ℝ):=by
  unfold iv1826
  exact realBounds_mul iv1816_bound iv1825_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1827:ℝ:=iv117*iv194
theorem iv1827_bound:realBounds iv1827 (34196764963958681/125000000000000000:ℝ) (273574119711680813/1000000000000000000:ℝ):=by
  unfold iv1827
  exact realBounds_mul iv117_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1828:ℝ:=iv120*iv197
theorem iv1828_bound:realBounds iv1828 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv1828
  exact realBounds_mul iv120_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1829:ℝ:=-iv1828
theorem iv1829_bound:realBounds iv1829 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv1829
  exact realBounds_neg iv1828_bound (by norm_num) (by norm_num)

noncomputable def iv1830:ℝ:=iv1827+iv1829
theorem iv1830_bound:realBounds iv1830 (-224750073229880441/500000000000000000:ℝ) (-224750073229865219/500000000000000000:ℝ):=by
  unfold iv1830
  exact realBounds_add iv1827_bound iv1829_bound (by norm_num) (by norm_num)

noncomputable def iv1831:ℝ:=iv117*iv197
theorem iv1831_bound:realBounds iv1831 (-81147564316572351/200000000000000000:ℝ) (-101434455395712503/250000000000000000:ℝ):=by
  unfold iv1831
  exact realBounds_mul iv117_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1832:ℝ:=iv120*iv194
theorem iv1832_bound:realBounds iv1832 (-243771217928743199/500000000000000000:ℝ) (-48754243585746739/100000000000000000:ℝ):=by
  unfold iv1832
  exact realBounds_mul iv120_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1833:ℝ:=iv1831+iv1832
theorem iv1833_bound:realBounds iv1833 (-893280257440348153/1000000000000000000:ℝ) (-446640128720158701/500000000000000000:ℝ):=by
  unfold iv1833
  exact realBounds_add iv1831_bound iv1832_bound (by norm_num) (by norm_num)

noncomputable def iv1834:ℝ:=(-1:ℝ)*iv124
theorem iv1834_bound:realBounds iv1834 (-469545976936865857/1000000000000000000:ℝ) (-469545976936859917/1000000000000000000:ℝ):=by
  unfold iv1834
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1835:ℝ:=(-1:ℝ)*iv127
theorem iv1835_bound:realBounds iv1835 (-88290802213051217/100000000000000000:ℝ) (-5518175138315659/6250000000000000:ℝ):=by
  unfold iv1835
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1836:ℝ:=iv1834*iv173
theorem iv1836_bound:realBounds iv1836 (244665402982827539/1000000000000000000:ℝ) (61166350745708993/250000000000000000:ℝ):=by
  unfold iv1836
  exact realBounds_mul iv1834_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1837:ℝ:=iv1835*iv176
theorem iv1837_bound:realBounds iv1837 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv1837
  exact realBounds_mul iv1835_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1838:ℝ:=-iv1837
theorem iv1838_bound:realBounds iv1838 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv1838
  exact realBounds_neg iv1837_bound (by norm_num) (by norm_num)

noncomputable def iv1839:ℝ:=iv1836+iv1838
theorem iv1839_bound:realBounds iv1839 (-63613745210232083/125000000000000000:ℝ) (-508909961681833101/1000000000000000000:ℝ):=by
  unfold iv1839
  exact realBounds_add iv1836_bound iv1838_bound (by norm_num) (by norm_num)

noncomputable def iv1840:ℝ:=iv1834*iv176
theorem iv1840_bound:realBounds iv1840 (400764600533576923/1000000000000000000:ℝ) (80152920106717397/200000000000000000:ℝ):=by
  unfold iv1840
  exact realBounds_mul iv1834_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1841:ℝ:=iv1835*iv173
theorem iv1841_bound:realBounds iv1841 (460055154642245501/1000000000000000000:ℝ) (115013788660564761/250000000000000000:ℝ):=by
  unfold iv1841
  exact realBounds_mul iv1835_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1842:ℝ:=iv1840+iv1841
theorem iv1842_bound:realBounds iv1842 (107602469396977803/125000000000000000:ℝ) (860819755175846029/1000000000000000000:ℝ):=by
  unfold iv1842
  exact realBounds_add iv1840_bound iv1841_bound (by norm_num) (by norm_num)

noncomputable def iv1843:ℝ:=iv1830+iv1839
theorem iv1843_bound:realBounds iv1843 (-479205054070808773/500000000000000000:ℝ) (-958410108141563539/1000000000000000000:ℝ):=by
  unfold iv1843
  exact realBounds_add iv1830_bound iv1839_bound (by norm_num) (by norm_num)

noncomputable def iv1844:ℝ:=iv1833+iv1842
theorem iv1844_bound:realBounds iv1844 (-32460502264525729/1000000000000000000:ℝ) (-32460502264471373/1000000000000000000:ℝ):=by
  unfold iv1844
  exact realBounds_add iv1833_bound iv1842_bound (by norm_num) (by norm_num)

noncomputable def iv1845:ℝ:=(-1:ℝ)*iv110
theorem iv1845_bound:realBounds iv1845 (-469545976936865857/1000000000000000000:ℝ) (-469545976936859917/1000000000000000000:ℝ):=by
  unfold iv1845
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1846:ℝ:=(-1:ℝ)*iv113
theorem iv1846_bound:realBounds iv1846 (5518175138315659/6250000000000000:ℝ) (88290802213051217/100000000000000000:ℝ):=by
  unfold iv1846
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1847:ℝ:=iv1845*iv194
theorem iv1847_bound:realBounds iv1847 (4101580593527257/15625000000000000:ℝ) (52500231597151359/200000000000000000:ℝ):=by
  unfold iv1847
  exact realBounds_mul iv1845_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1848:ℝ:=iv1846*iv197
theorem iv1848_bound:realBounds iv1848 (366023567461301373/500000000000000000:ℝ) (732047134922624271/1000000000000000000:ℝ):=by
  unfold iv1848
  exact realBounds_mul iv1846_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1849:ℝ:=-iv1848
theorem iv1849_bound:realBounds iv1849 (-732047134922624271/1000000000000000000:ℝ) (-366023567461301373/500000000000000000:ℝ):=by
  unfold iv1849
  exact realBounds_neg iv1848_bound (by norm_num) (by norm_num)

noncomputable def iv1850:ℝ:=iv1847+iv1849
theorem iv1850_bound:realBounds iv1850 (-469545976936879823/1000000000000000000:ℝ) (-469545976936845951/1000000000000000000:ℝ):=by
  unfold iv1850
  exact realBounds_add iv1847_bound iv1849_bound (by norm_num) (by norm_num)

noncomputable def iv1851:ℝ:=iv1845*iv197
theorem iv1851_bound:realBounds iv1851 (-389315510240393821/1000000000000000000:ℝ) (-77863102048076083/200000000000000000:ℝ):=by
  unfold iv1851
  exact realBounds_mul iv1845_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1852:ℝ:=iv1846*iv194
theorem iv1852_bound:realBounds iv1852 (-246796255945066027/500000000000000000:ℝ) (-12339812797252783/25000000000000000:ℝ):=by
  unfold iv1852
  exact realBounds_mul iv1846_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1853:ℝ:=iv1851+iv1852
theorem iv1853_bound:realBounds iv1853 (-7063264177044207/8000000000000000:ℝ) (-176581604426098347/200000000000000000:ℝ):=by
  unfold iv1853
  exact realBounds_add iv1851_bound iv1852_bound (by norm_num) (by norm_num)

noncomputable def iv1854:ℝ:=iv1843+iv1850
theorem iv1854_bound:realBounds iv1854 (-1427956085078497369/1000000000000000000:ℝ) (-142795608507840949/100000000000000000:ℝ):=by
  unfold iv1854
  exact realBounds_add iv1843_bound iv1850_bound (by norm_num) (by norm_num)

noncomputable def iv1855:ℝ:=iv1844+iv1853
theorem iv1855_bound:realBounds iv1855 (-228842131098762901/250000000000000000:ℝ) (-228842131098740777/250000000000000000:ℝ):=by
  unfold iv1855
  exact realBounds_add iv1844_bound iv1853_bound (by norm_num) (by norm_num)

noncomputable def iv1856:ℝ:=iv124*iv152
theorem iv1856_bound:realBounds iv1856 (-52500231597151359/200000000000000000:ℝ) (-4101580593527257/15625000000000000:ℝ):=by
  unfold iv1856
  exact realBounds_mul iv124_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1857:ℝ:=iv127*iv155
theorem iv1857_bound:realBounds iv1857 (-732047134922624271/1000000000000000000:ℝ) (-366023567461301373/500000000000000000:ℝ):=by
  unfold iv1857
  exact realBounds_mul iv127_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1858:ℝ:=-iv1857
theorem iv1858_bound:realBounds iv1858 (366023567461301373/500000000000000000:ℝ) (732047134922624271/1000000000000000000:ℝ):=by
  unfold iv1858
  exact realBounds_neg iv1857_bound (by norm_num) (by norm_num)

noncomputable def iv1859:ℝ:=iv1856+iv1858
theorem iv1859_bound:realBounds iv1859 (469545976936845951/1000000000000000000:ℝ) (469545976936879823/1000000000000000000:ℝ):=by
  unfold iv1859
  exact realBounds_add iv1856_bound iv1858_bound (by norm_num) (by norm_num)

noncomputable def iv1860:ℝ:=iv124*iv155
theorem iv1860_bound:realBounds iv1860 (-389315510240393821/1000000000000000000:ℝ) (-77863102048076083/200000000000000000:ℝ):=by
  unfold iv1860
  exact realBounds_mul iv124_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1861:ℝ:=iv127*iv152
theorem iv1861_bound:realBounds iv1861 (-246796255945066027/500000000000000000:ℝ) (-12339812797252783/25000000000000000:ℝ):=by
  unfold iv1861
  exact realBounds_mul iv127_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1862:ℝ:=iv1860+iv1861
theorem iv1862_bound:realBounds iv1862 (-7063264177044207/8000000000000000:ℝ) (-176581604426098347/200000000000000000:ℝ):=by
  unfold iv1862
  exact realBounds_add iv1860_bound iv1861_bound (by norm_num) (by norm_num)

noncomputable def iv1863:ℝ:=iv1854+iv1859
theorem iv1863_bound:realBounds iv1863 (-479205054070825709/500000000000000000:ℝ) (-958410108141529667/1000000000000000000:ℝ):=by
  unfold iv1863
  exact realBounds_add iv1854_bound iv1859_bound (by norm_num) (by norm_num)

noncomputable def iv1864:ℝ:=iv1855+iv1862
theorem iv1864_bound:realBounds iv1864 (-1798276546525577479/1000000000000000000:ℝ) (-1798276546525454843/1000000000000000000:ℝ):=by
  unfold iv1864
  exact realBounds_add iv1855_bound iv1862_bound (by norm_num) (by norm_num)

noncomputable def iv1865:ℝ:=iv110*iv173
theorem iv1865_bound:realBounds iv1865 (-61166350745708993/250000000000000000:ℝ) (-244665402982827539/1000000000000000000:ℝ):=by
  unfold iv1865
  exact realBounds_mul iv110_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1866:ℝ:=iv113*iv176
theorem iv1866_bound:realBounds iv1866 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv1866
  exact realBounds_mul iv113_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1867:ℝ:=-iv1866
theorem iv1867_bound:realBounds iv1867 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv1867
  exact realBounds_neg iv1866_bound (by norm_num) (by norm_num)

noncomputable def iv1868:ℝ:=iv1865+iv1867
theorem iv1868_bound:realBounds iv1868 (-39929630705900807/40000000000000000:ℝ) (-249560191911874153/250000000000000000:ℝ):=by
  unfold iv1868
  exact realBounds_add iv1865_bound iv1867_bound (by norm_num) (by norm_num)

noncomputable def iv1869:ℝ:=iv110*iv176
theorem iv1869_bound:realBounds iv1869 (-80152920106717397/200000000000000000:ℝ) (-400764600533576923/1000000000000000000:ℝ):=by
  unfold iv1869
  exact realBounds_mul iv110_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1870:ℝ:=iv113*iv173
theorem iv1870_bound:realBounds iv1870 (460055154642245501/1000000000000000000:ℝ) (115013788660564761/250000000000000000:ℝ):=by
  unfold iv1870
  exact realBounds_mul iv113_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1871:ℝ:=iv1869+iv1870
theorem iv1871_bound:realBounds iv1871 (14822638527164629/250000000000000000:ℝ) (59290554108682121/1000000000000000000:ℝ):=by
  unfold iv1871
  exact realBounds_add iv1869_bound iv1870_bound (by norm_num) (by norm_num)

noncomputable def iv1872:ℝ:=iv1863+iv1868
theorem iv1872_bound:realBounds iv1872 (-1956650875789171593/1000000000000000000:ℝ) (-1956650875789026279/1000000000000000000:ℝ):=by
  unfold iv1872
  exact realBounds_add iv1863_bound iv1868_bound (by norm_num) (by norm_num)

noncomputable def iv1873:ℝ:=iv1864+iv1871
theorem iv1873_bound:realBounds iv1873 (-1738985992416918963/1000000000000000000:ℝ) (-869492996208386361/500000000000000000:ℝ):=by
  unfold iv1873
  exact realBounds_add iv1864_bound iv1871_bound (by norm_num) (by norm_num)

noncomputable def iv1874:ℝ:=(-1:ℝ)*iv117
theorem iv1874_bound:realBounds iv1874 (489352611966890021/1000000000000000000:ℝ) (122338152991723381/250000000000000000:ℝ):=by
  unfold iv1874
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1875:ℝ:=(-1:ℝ)*iv120
theorem iv1875_bound:realBounds iv1875 (-218021504266377379/250000000000000000:ℝ) (-1744172034131011/2000000000000000:ℝ):=by
  unfold iv1875
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1876:ℝ:=iv1874*iv152
theorem iv1876_bound:realBounds iv1876 (-273574119711680813/1000000000000000000:ℝ) (-34196764963958681/125000000000000000:ℝ):=by
  unfold iv1876
  exact realBounds_mul iv1874_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1877:ℝ:=iv1875*iv155
theorem iv1877_bound:realBounds iv1877 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv1877
  exact realBounds_mul iv1875_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1878:ℝ:=-iv1877
theorem iv1878_bound:realBounds iv1878 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv1878
  exact realBounds_neg iv1877_bound (by norm_num) (by norm_num)

noncomputable def iv1879:ℝ:=iv1876+iv1878
theorem iv1879_bound:realBounds iv1879 (-996648385883111143/1000000000000000000:ℝ) (-996648385883080699/1000000000000000000:ℝ):=by
  unfold iv1879
  exact realBounds_add iv1876_bound iv1878_bound (by norm_num) (by norm_num)

noncomputable def iv1880:ℝ:=iv1874*iv155
theorem iv1880_bound:realBounds iv1880 (-81147564316572351/200000000000000000:ℝ) (-101434455395712503/250000000000000000:ℝ):=by
  unfold iv1880
  exact realBounds_mul iv1874_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1881:ℝ:=iv1875*iv152
theorem iv1881_bound:realBounds iv1881 (48754243585746739/100000000000000000:ℝ) (243771217928743199/500000000000000000:ℝ):=by
  unfold iv1881
  exact realBounds_mul iv1875_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1882:ℝ:=iv1880+iv1881
theorem iv1882_bound:realBounds iv1882 (16360922854921127/200000000000000000:ℝ) (40902307137318193/500000000000000000:ℝ):=by
  unfold iv1882
  exact realBounds_add iv1880_bound iv1881_bound (by norm_num) (by norm_num)

noncomputable def iv1883:ℝ:=iv1872+iv1879
theorem iv1883_bound:realBounds iv1883 (-184581203854517671/62500000000000000:ℝ) (-1476649630836053489/500000000000000000:ℝ):=by
  unfold iv1883
  exact realBounds_add iv1872_bound iv1879_bound (by norm_num) (by norm_num)

noncomputable def iv1884:ℝ:=iv1873+iv1882
theorem iv1884_bound:realBounds iv1884 (-103573836133894583/62500000000000000:ℝ) (-103573836133883521/62500000000000000:ℝ):=by
  unfold iv1884
  exact realBounds_add iv1873_bound iv1882_bound (by norm_num) (by norm_num)

noncomputable def iv1885:ℝ:=-iv656
theorem iv1885_bound:realBounds iv1885 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1885
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1886:ℝ:=iv1883*iv655
theorem iv1886_bound:realBounds iv1886 (13718113335575156367/500000000000000000:ℝ) (13718113335577093327/500000000000000000:ℝ):=by
  unfold iv1886
  exact realBounds_mul iv1883_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1887:ℝ:=iv1884*iv1885
theorem iv1887_bound:realBounds iv1887 (-629857/1000000000000000000:ℝ) (629857/1000000000000000000:ℝ):=by
  unfold iv1887
  exact realBounds_mul iv1884_bound iv1885_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1888:ℝ:=-iv1887
theorem iv1888_bound:realBounds iv1888 (-629857/1000000000000000000:ℝ) (629857/1000000000000000000:ℝ):=by
  unfold iv1888
  exact realBounds_neg iv1887_bound (by norm_num) (by norm_num)

noncomputable def iv1889:ℝ:=iv1886+iv1888
theorem iv1889_bound:realBounds iv1889 (27436226671149682877/1000000000000000000:ℝ) (27436226671154816511/1000000000000000000:ℝ):=by
  unfold iv1889
  exact realBounds_add iv1886_bound iv1888_bound (by norm_num) (by norm_num)

noncomputable def iv1890:ℝ:=iv1883*iv1885
theorem iv1890_bound:realBounds iv1890 (-561241/500000000000000000:ℝ) (561241/500000000000000000:ℝ):=by
  unfold iv1890
  exact realBounds_mul iv1883_bound iv1885_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1891:ℝ:=iv1884*iv655
theorem iv1891_bound:realBounds iv1891 (15395257946251743751/1000000000000000000:ℝ) (15395257946254645571/1000000000000000000:ℝ):=by
  unfold iv1891
  exact realBounds_mul iv1884_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1892:ℝ:=iv1890+iv1891
theorem iv1892_bound:realBounds iv1892 (15395257946250621269/1000000000000000000:ℝ) (15395257946255768053/1000000000000000000:ℝ):=by
  unfold iv1892
  exact realBounds_add iv1890_bound iv1891_bound (by norm_num) (by norm_num)

noncomputable def iv1893:ℝ:=iv655*iv655
theorem iv1893_bound:realBounds iv1893 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1893
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1894:ℝ:=iv656*iv656
theorem iv1894_bound:realBounds iv1894 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1894
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1895:ℝ:=iv1893+iv1894
theorem iv1895_bound:realBounds iv1895 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1895
  exact realBounds_add iv1893_bound iv1894_bound (by norm_num) (by norm_num)

noncomputable def iv1896:ℝ:=1/iv1895
theorem iv1896_bound:realBounds iv1896 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1896
  exact realBounds_inv iv1895_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1897:ℝ:=iv1889*iv1896
theorem iv1897_bound:realBounds iv1897 (158950001279926417/500000000000000000:ℝ) (158950001279982141/500000000000000000:ℝ):=by
  unfold iv1897
  exact realBounds_mul iv1889_bound iv1896_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1898:ℝ:=iv655*iv655
theorem iv1898_bound:realBounds iv1898 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1898
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1899:ℝ:=iv656*iv656
theorem iv1899_bound:realBounds iv1899 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1899
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual

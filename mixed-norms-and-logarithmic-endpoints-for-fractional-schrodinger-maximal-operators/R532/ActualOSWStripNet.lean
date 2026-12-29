module
public import R532.ActualRWTheorem41Extremes

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswCoord (v:Bool)(z:ℂ):ℝ×ℝ:= if v then (z.im,z.re) else (z.re,z.im)
def oswBox:Set ℂ:={z| |z.re|≤1∧|z.im|≤1}

def oswStrip (v:Bool)(a b r:ℝ):Set ℂ:={z| |(oswCoord v z).2-a*(oswCoord v z).1-b|≤ r}

theorem oswStrip_measurable (v:Bool)(a b r:ℝ):MeasurableSet (oswStrip v a b r):= by
  cases v <;> unfold oswStrip oswCoord <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    apply measurableSet_le _ measurable_const
    fun_prop

theorem oswBox_measurable:MeasurableSet oswBox:= by
  unfold oswBox
  exact (measurableSet_le (Complex.continuous_re.measurable.abs) measurable_const).inter
    (measurableSet_le (Complex.continuous_im.measurable.abs) measurable_const)

theorem oswCoord_box {v:Bool}{z:ℂ}(hz:z∈oswBox):
    |(oswCoord v z).1|≤1∧|(oswCoord v z).2|≤1:= by
  cases v
  · exact hz
  · exact ⟨hz.2,hz.1⟩

def oswStripLabels (n:ℕ):Finset (ℤ×ℤ):=
  Finset.Icc (-((2^n:ℕ):ℤ)) ((2^n:ℕ):ℤ) ×ˢ
    Finset.Icc (-4*((2^n:ℕ):ℤ)) (4*((2^n:ℕ):ℤ))

def oswGridStrip (n:ℕ)(v:Bool)(q:ℤ×ℤ):Set ℂ:=
  oswStrip v (rwScale 2 n*q.1) (rwScale 2 n*q.2) (3*rwScale 2 n)

theorem oswGridStrip_measurable (n:ℕ)(v:Bool)(q:ℤ×ℤ):MeasurableSet (oswGridStrip n v q):=
  oswStrip_measurable _ _ _ _

theorem oswFloor_grid_bound (n:ℕ){a:ℝ}{K:ℕ}(ha:|a|≤ K):
    -(K:ℤ)*((2^n:ℕ):ℤ)≤⌊a/rwScale 2 n⌋∧⌊a/rwScale 2 n⌋≤(K:ℤ)*((2^n:ℕ):ℤ):= by
  let δ:= rwScale 2 n
  have hδ:0<δ:= rwScale_pos (by norm_num) n
  have hN:δ*(2:ℝ)^n=1:=by exact_mod_cast rwScale_total_width (show 1≤(2:ℕ) by norm_num) n
  obtain ⟨haL,haR⟩:= abs_le.mp ha
  constructor
  · apply Int.le_floor.mpr
    push_cast
    apply (le_div_iff₀ hδ).2
    calc
      _= -(K:ℝ):= by rw [mul_assoc, mul_comm ((2:ℝ)^n) δ,hN,mul_one]
      _≤ _:= haL
  · have H:a/δ≤(K:ℝ)*((2^n:ℕ):ℝ):= by
      apply (div_le_iff₀ hδ).2
      push_cast
      rw [mul_assoc,mul_comm ((2:ℝ)^n) δ,hN,mul_one]
      exact haR
    have H':((⌊a/δ⌋:ℤ):ℝ)≤(K:ℝ)*((2^n:ℕ):ℝ):=(Int.floor_le _).trans H
    exact_mod_cast H'

/-- Explicit finite actual tube net in one steep/non-steep chart:
the original strip's intersection with the physical unit box is
contained in a genuine grid strip of width three times its scale.
No abstract covering or tube incidence premise. -/
theorem oswStrip_grid_cover (n:ℕ)(v:Bool){a b:ℝ}(ha:|a|≤1)(hb:|b|≤4):
    ∃q∈oswStripLabels n,oswStrip v a b (rwScale 2 n)∩oswBox⊆oswGridStrip n v q:= by
  let δ:= rwScale 2 n
  have hδ:0<δ:= rwScale_pos (by norm_num) n
  let q:ℤ×ℤ:=(⌊a/δ⌋,⌊b/δ⌋)
  have hqa:= oswFloor_grid_bound n (K:=1) (by simpa using ha)
  have hqb:= oswFloor_grid_bound n (K:=4) (by simpa using hb)
  refine ⟨q,Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by simpa using hqa),Finset.mem_Icc.mpr (by simpa using hqb)⟩,?_⟩
  intro z hz
  have hzB:= oswCoord_box hz.2 (v:= v)
  have hZ:|(oswCoord v z).2-a*(oswCoord v z).1-b|≤δ:= hz.1
  have hFloor(a:ℝ):0≤ a-δ*(⌊a/δ⌋:ℤ)∧ a-δ*(⌊a/δ⌋:ℤ)<δ:= by
    have H:((⌊a/δ⌋:ℤ):ℝ)≤ a/δ:= Int.floor_le _
    have H':a/δ<(⌊a/δ⌋:ℤ)+1:= Int.lt_floor_add_one _
    exact ⟨by have h:((⌊a/δ⌋:ℤ):ℝ)*δ≤ a:=(le_div_iff₀ hδ).1 H;linarith,
      by have h:a<(((⌊a/δ⌋:ℤ):ℝ)+1)*δ:=(div_lt_iff₀ hδ).1 H';nlinarith⟩
  have hA:|a-δ*q.1|≤δ:= by rw [abs_of_nonneg (hFloor a).1];exact (hFloor a).2.le
  have hB:|b-δ*q.2|≤δ:= by rw [abs_of_nonneg (hFloor b).1];exact (hFloor b).2.le
  change |(oswCoord v z).2-(δ*q.1)*(oswCoord v z).1-δ*q.2|≤3*δ
  rw [show (oswCoord v z).2-(δ*q.1)*(oswCoord v z).1-δ*q.2=
    ((oswCoord v z).2-a*(oswCoord v z).1-b)+((a-δ*q.1)*(oswCoord v z).1+(b-δ*q.2)) by ring]
  have hProd:|a-δ*(q.1:ℝ)| * |(oswCoord v z).1|≤δ:=by
    simpa only [mul_one] using mul_le_mul hA hzB.1 (abs_nonneg _) hδ.le
  have hRest:|(a-δ*q.1)*(oswCoord v z).1+(b-δ*q.2)|≤2*δ:=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [hProd,hB]
  exact (abs_add_le _ _).trans (by linarith only [hZ,hRest])

end
end R532

module
public import R532.ActualCFJLZLocalPhaseClass

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology FourierTransform

def spatialTileCenter (k:ℝ)(Q:GridIndex):ℝ:=((Q.1:ℝ)+1/2)*k^2

theorem spatialTileCenter_key {k:ℝ}(hk:0<k)(Q:GridIndex):
    axisKey 0 (k^2) (spatialTileCenter k Q)=Q.1:=by
  apply (axisKey_eq_iff (sq_pos_of_pos hk) _ _ _).mpr
  unfold spatialTileCenter
  constructor <;> nlinarith only [sq_pos_of_pos hk]

theorem spatialTile_overlap_count {k mScale:ℝ}(hk:0<k)(hmScale:0 ≤ mScale)(m:ℕ)
    (hm:mScale ≤ m)(Qs:Finset GridIndex)(hRows:∀Q ∈ Qs,-1 ≤ Q.2∧Q.2 ≤ 1)(y:ℝ):
    ((Qs.filter (fun Q=>y ∈ actualSpatialWindow (spatialTileCenter k Q) (mScale*k^2))).card:ℝ) ≤ 
      3*(2*(m:ℝ)+1):=by
  let a:=axisKey 0 (k^2) (2*Real.pi*y)
  let L:Finset GridIndex:=Finset.Icc (a-(m:ℤ)) (a+(m:ℤ)) ×ˢ Finset.Icc (-1:ℤ) 1
  have hSub:Qs.filter (fun Q=>y ∈ actualSpatialWindow (spatialTileCenter k Q) (mScale*k^2))⊆L:=by
    intro Q hQ
    have H:=Finset.mem_filter.mp hQ
    have hx:|spatialTileCenter k Q-2*Real.pi*y| ≤ mScale*k^2:=by
      have hW:=H.2
      unfold actualSpatialWindow at hW
      have hπ:0<2*Real.pi:=by positivity
      have h1:spatialTileCenter k Q-mScale*k^2 ≤ y*(2*Real.pi):=(div_le_iff₀ hπ).mp hW.1
      have h2:y*(2*Real.pi) ≤ spatialTileCenter k Q+mScale*k^2:=(le_div_iff₀ hπ).mp hW.2
      exact abs_le.mpr ⟨by linarith only [h2,show y*(2*Real.pi)=2*Real.pi*y by ring],
        by linarith only [h1,show y*(2*Real.pi)=2*Real.pi*y by ring]⟩
    have hx':|spatialTileCenter k Q-2*Real.pi*y| ≤ (m:ℝ)*k^2:=hx.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg k))
    have HH:=axisKey_dist_int (sq_pos_of_pos hk) _ _ m hx'
    rw [spatialTileCenter_key hk Q] at HH
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr HH,Finset.mem_Icc.mpr (hRows Q H.1)⟩
  have H:=Finset.card_le_card hSub
  have hLen:L.card=(2*m+1)*3:=by
    unfold L
    rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
    have HH:(a+(m:ℤ)+1-(a-(m:ℤ))).toNat=2*m+1:=by omega
    rw [HH]
    norm_num
  rw [hLen] at H
  exact_mod_cast (show (Qs.filter (fun Q=>y ∈ actualSpatialWindow (spatialTileCenter k Q) (mScale*k^2))).card ≤ 3*(2*m+1) by omega)

theorem spatial_rows_from_actual_tile {k:ℝ}(hk:0<k)(Q:GridIndex)(z:Plane)
    (hz:z ∈ gridSquare (0,0) (k^2) Q)(ht:|z.2| ≤ k^2):
    -1 ≤ Q.2∧Q.2 ≤ 1:=by
  have hT:=congrArg Prod.snd ((gridKey_eq_iff _ (sq_pos_of_pos hk) _ _).mpr hz)
  change axisKey 0 (k^2) z.2=Q.2 at hT
  have HH:=integer_shear_label_range (sq_pos_of_pos hk) z.2 Q.2
  have h0:axisKey 0 (k^2) (0:ℝ)=0:=by simp [axisKey]
  have H:=axisKey_dist_int (sq_pos_of_pos hk) z.2 0 1 (by simpa using ht)
  rwa [hT,h0] at H

/-- The actual physical localization energy sum with true finite
pointwise overlap and the same frequency L² source. -/
theorem actualSpatialLocal_energy_sum {K k e:ℝ}(hK:1 ≤ K)(hk:1 ≤ k)(he:0 ≤ e)
    (Qs:Finset GridIndex)(hRows:∀Q ∈ Qs,-1 ≤ Q.2∧Q.2 ≤ 1)(h:FrequencyL2):
    ∑Q ∈ Qs,‖(actualLocalizedFrequency_memLp h (spatialTileCenter k Q) (2*K^e*k^2)).toLp
       (actualLocalizedFrequency h (spatialTileCenter k Q) (2*K^e*k^2))‖^2 ≤ 
       21*K^e*‖h‖^2:=by
  let f:=fun y=>‖(𝓕⁻ h:FrequencyL2) y‖^2
  let R:=2*K^e*k^2
  let W:=fun Q=>actualSpatialWindow (spatialTileCenter k Q) R
  let m:ℕ:=Nat.ceil (2*K^e)
  have hKe:1 ≤ K^e:=Real.one_le_rpow hK he
  have hm:2*K^e ≤ m:=Nat.le_ceil _
  have hm':(m:ℝ)<2*K^e+1:=Nat.ceil_lt_add_one (by positivity)
  have hCount:∀y,((Qs.filter (fun Q=>y ∈ W Q)).card:ℝ) ≤ 21*K^e:=by
    intro y
    have H:=spatialTile_overlap_count (k:=k) (mScale:=2*K^e) (by linarith) (by positivity) m hm Qs hRows y
    exact H.trans (by linarith only [hm',hKe])
  have hInt:Integrable f:=(Lp.memLp (𝓕⁻ h:FrequencyL2)).integrable_norm_pow (by decide:2≠0)
  have hN:‖(𝓕⁻ h:FrequencyL2)‖=‖h‖:=by
    have H:=Lp.norm_fourier_eq (𝓕⁻ h:FrequencyL2)
    rwa [fourier_fourierInv_eq,eq_comm] at H
  calc
    _ ≤ ∑Q ∈ Qs,‖actualSpatialRetain h (spatialTileCenter k Q) R‖^2:=Finset.sum_le_sum (fun Q _=>
      pow_le_pow_left₀ (norm_nonneg _) (actualLocalizedFrequency_L2_le h _ _) _)
    _=∑Q ∈ Qs,∫y in W Q,f y:=by
      apply Finset.sum_congr rfl
      intro Q hQ
      exact actualSpatialRetain_energy h _ _
    _=∫y,∑Q ∈ Qs,(W Q).indicator f y:=by
      rw [integral_finsetSum _ (fun Q _=>hInt.indicator (actualSpatialWindow_measurable _ _))]
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [integral_indicator (actualSpatialWindow_measurable _ _)]
    _ ≤ ∫y,21*K^e*f y:=by
      apply integral_mono_of_nonneg (ae_of_all _ (fun y=>Finset.sum_nonneg (fun _ _=>indicator_nonneg (fun _ _=>sq_nonneg _) _))) (hInt.const_mul _)
      exact ae_of_all _ (fun y=>by
        have he:(∑Q ∈ Qs,(W Q).indicator f y)=((Qs.filter (fun Q=>y ∈ W Q)).card:ℝ)*f y :=by
          simp only [Set.indicator,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        change (∑Q∈Qs,(W Q).indicator f y)≤21*K^e*f y
        rw [he]
        exact mul_le_mul_of_nonneg_right (hCount y) (sq_nonneg _))
    _=21*K^e*‖h‖^2:=by rw [integral_const_mul,←frequencyL2_norm_sq,hN]

end R532.CFJLZSelection

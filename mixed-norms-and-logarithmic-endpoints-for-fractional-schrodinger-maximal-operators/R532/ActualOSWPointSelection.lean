module
public import R532.ActualOSWReduction
public import R532.ActualCFJLZClosedSquare

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswRescale (z:ℂ):ℝ × ℝ:=((z.re+1)/2,(z.im+1)/2)
def oswUnrescale (p:ℝ × ℝ):ℂ:=⟨2*p.1-1,2*p.2-1⟩

theorem oswRescale_continuous:Continuous oswRescale:=by unfold oswRescale;fun_prop
theorem oswUnrescale_continuous:Continuous oswUnrescale:=by
  have he:oswUnrescale=fun p:ℝ × ℝ=>((2*p.1-1:ℝ):ℂ)+Complex.I*((2*p.2-1:ℝ):ℂ):=by
    funext p;apply Complex.ext <;> simp [oswUnrescale,Complex.mul_re,Complex.mul_im]
  rw [he]
  fun_prop

theorem oswUnrescale_rescale (z:ℂ):oswUnrescale (oswRescale z)=z:=by
  apply Complex.ext <;> simp [oswRescale,oswUnrescale] <;> ring

theorem oswRescale_unrescale (p:ℝ × ℝ):oswRescale (oswUnrescale p)=p:=by
  ext <;> simp [oswRescale,oswUnrescale] <;> ring

theorem oswRescale_injective:Function.Injective oswRescale:=fun z w h=>by
  have H:=congrArg oswUnrescale h;simpa only [oswUnrescale_rescale] using H

theorem oswUnrescale_injective:Function.Injective oswUnrescale:=fun z w h=>by
  have H:=congrArg oswRescale h;simpa only [oswRescale_unrescale] using H

theorem oswRescale_preimage_ball (p:ℝ × ℝ){r:ℝ}(hr:0<r):
    oswRescale ⁻¹' cfjlzEuclideanBall p r=ball (oswUnrescale p) (2*r):=by
  ext z
  rw [Metric.mem_ball,dist_eq_norm]
  change ((z.re+1)/2-p.1)^2+((z.im+1)/2-p.2)^2<r^2 ↔ ‖z-oswUnrescale p‖<2*r
  have he:‖z-oswUnrescale p‖^2=4*(((z.re+1)/2-p.1)^2+((z.im+1)/2-p.2)^2):=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [oswUnrescale,Complex.sub_re,Complex.sub_im];ring
  constructor
  · intro h
    by_contra! hn
    have H:=pow_le_pow_left₀ (show 0 ≤ 2*r by positivity) hn 2
    nlinarith only [he,H,h]
  · intro h
    have H:=pow_lt_pow_left₀ h (norm_nonneg _) (show (2:ℕ)≠0 by norm_num)
    nlinarith only [he,H]

/-- True physical Euclidean Frostman selection for the entire
closed box [-1,1]^2, by exact affine pushforward and the previously
verified CFJLZ grid rounding theorem. Every chosen point is in
the original Borel set; no density of every small grid cell is
assumed. Separation and all Euclidean ball counts are literal. -/
theorem oswFrostman_select_points (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A:Set ℂ}(hA:MeasurableSet A)(hBox:A ⊆ oswBox)
    {δ C t:ℝ}(hδ:0<δ)(hδ1:δ ≤ 1)(hC:0<C)(ht:0<t)(ht2:t<2)
    (hFrost:∀y:ℂ,∀r>0,μ.real (ball y r) ≤ C*r^t):
    ∃P:Finset ℂ,(↑P:Set ℂ) ⊆ A∧μ.real A/(90*C*δ^t) ≤ (P.card:ℝ)∧
      (∀x∈P,∀y∈P,x≠y → δ ≤ dist x y)∧
      ∀z:ℂ,∀r:ℝ,δ ≤ r → r ≤ 2 → 
      ((P.filter fun x=>x∈ball z r).card:ℝ) ≤ 35*(r/δ)^t:=by
  let ν:=Measure.map oswRescale μ
  let Z:=oswUnrescale ⁻¹' A
  have hZ:MeasurableSet Z:=hA.preimage oswUnrescale_continuous.measurable
  have hBoxZ:Z ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1:=by
    intro p hp
    have H:=hBox hp
    change |2*p.1-1| ≤ 1∧|2*p.2-1| ≤ 1 at H
    obtain ⟨h1,h2⟩:=abs_le.mp H.1
    obtain ⟨h3,h4⟩:=abs_le.mp H.2
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hν:ν.real Z=μ.real A:=by
    unfold ν Measure.real
    rw [Measure.map_apply oswRescale_continuous.measurable hZ]
    have he:oswRescale ⁻¹' Z=A:=by
      ext x
      change oswUnrescale (oswRescale x)∈A↔x∈A
      rw [oswUnrescale_rescale]
    rw [he]
  have hF:∀p:ℝ × ℝ,∀r:ℝ,δ/2 ≤ r → r ≤ 1 → ν (cfjlzEuclideanBall p r) ≤ ENNReal.ofReal ((C*2^t)*r^t):=by
    intro p r hr hr1
    have hr0:0<r:= (show 0<δ/2 by positivity).trans_le hr
    unfold ν
    rw [Measure.map_apply oswRescale_continuous.measurable (cfjlzEuclideanBall_measurable _ _),oswRescale_preimage_ball p hr0]
    have H:=ENNReal.ofReal_le_ofReal (hFrost (oswUnrescale p) (2*r) (by positivity))
    rw [Measure.real,ENNReal.ofReal_toReal (measure_lt_top _ _).ne,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le] at H
    exact H.trans_eq (by congr 1;ring)
  obtain ⟨T,hT,hMass,hSep,hBall⟩:=cfjlzMeasure_closed_separated_points (μ:=ν) hZ hBoxZ
    (show 0<δ/2 by positivity) (show δ/2 ≤ 1 by linarith)
    (show 0<C*2^t by positivity) ht ht2 hF
  let P:=T.image oswUnrescale
  have hPC:P.card=T.card:=Finset.card_image_of_injective _ oswUnrescale_injective
  refine ⟨P,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    exact hT hp
  · rw [hPC,←hν]
    have he:90*(C*2^t)*(δ/2)^t=90*C*δ^t:=by
      rw [Real.div_rpow hδ.le (by norm_num :(0:ℝ) ≤ 2)]
      have hh:0<(2:ℝ)^t:=by positivity
      field_simp [hh.ne'] <;> ring
    rwa [he] at hMass
  · intro x hx y hy hne
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    have H:=hSep p hp q hq (fun he=>hne (congrArg oswUnrescale he))
    rw [dist_eq_norm]
    have he:‖oswUnrescale p-oswUnrescale q‖^2=4*((p.1-q.1)^2+(p.2-q.2)^2):=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [oswUnrescale,Complex.sub_re,Complex.sub_im];ring
    by_contra! hn
    have HH:=pow_lt_pow_left₀ hn (norm_nonneg _) (show (2:ℕ)≠0 by norm_num)
    nlinarith only [H,he,HH]
  · intro z r hr hr2
    have hr0:0<r:=hδ.trans_le hr
    have H:=hBall (oswRescale z) (r/2) (by linarith) (by linarith)
    have hSub:P.filter (fun x=>x∈ball z r) ⊆ 
        (T.filter (fun p=>p∈cfjlzEuclideanBall (oswRescale z) (r/2))).image oswUnrescale:=by
      intro x hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      have he:oswUnrescale p∈oswRescale ⁻¹' cfjlzEuclideanBall (oswRescale z) (r/2):=by
        rw [oswRescale_preimage_ball _ (show 0<r/2 by positivity),oswUnrescale_rescale,show 2*(r/2)=r by ring]
        exact (Finset.mem_filter.mp hx).2
      change oswRescale (oswUnrescale p)∈cfjlzEuclideanBall _ _ at he
      rw [oswRescale_unrescale] at he
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩,rfl⟩
    have hCard:((P.filter fun x=>x∈ball z r).card:ℝ) ≤ ((T.filter fun p=>p∈cfjlzEuclideanBall (oswRescale z) (r/2)).card:ℝ):=by
      exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
    exact hCard.trans (H.trans_eq (by rw [show (r/2)/(δ/2)=r/δ by field_simp]))

end
end R532

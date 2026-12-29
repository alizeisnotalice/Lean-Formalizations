module
public import R532.CFJLZ36.HighSquare

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

def weightedHighEnergy (α s σ q:ℝ)(h:ℕ)(I:Finset ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ):ℝ≥0∞:=
  ∫⁻x,ENNReal.ofReal (∑j∈I,‖annulusAdj α s σ (freqN j) T g x‖^2*highB α h j g x^(q-2))

theorem weightedHighEnergy_layers {α s σ q:ℝ}(hα:0<α)(hq:2<q)(h:ℕ)(I:Finset ℕ)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g):
    (∫⁻l in Ioi (0:ℝ),ENNReal.ofReal (l^(q-3))*levelEnergy α s σ h I T g l)=
      ENNReal.ofReal (1/(q-2))*weightedHighEnergy α s σ q h I T g:=by
  let w:=fun j x=>ENNReal.ofReal (‖annulusAdj α s σ (freqN j) T g x‖^2)
  let b:=fun j=>highB α h j g
  let F:=fun j l=>∫⁻x in {x|l<b j x},w j x
  let P:=fun l:ℝ=>ENNReal.ofReal (l^(q-3))
  let L:=fun j x=>w j x*ENNReal.ofReal (b j x^(q-2))
  have hw (j:ℕ):Measurable (w j):=((annulusAdj_measurable hα s σ (freqN_ge_one j) hT hg).norm.pow_const (2:ℕ)).ennreal_ofReal
  have hb (j:ℕ):Measurable (b j):=highB_measurable _ _ _ hg
  have hF (j:ℕ):Measurable (F j):=by
    apply Antitone.measurable
    intro a c hac
    exact lintegral_mono_set (fun x (hx:c<b j x)=>hac.trans_lt hx)
  have hP:Measurable P:=(measurable_id.pow_const _).ennreal_ofReal
  have hL (j:ℕ):Measurable (L j):=(hw j).mul ((hb j).pow_const _).ennreal_ofReal
  have he (j:ℕ):(∫⁻l in Ioi (0:ℝ),P l*F j l)=
      ENNReal.ofReal (1/(q-2))*(∫⁻x,L j x):=by
    have H:=layerWeighted (hb j) (highB_nonneg _ _ _ _) (hw j) (show 0<q-2 by linarith)
    rw [show q-2-1=q-3 by ring] at H
    exact H
  have hE:(∫⁻x,∑j∈I,L j x)=weightedHighEnergy α s σ q h I T g:=by
    unfold weightedHighEnergy
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (highB_nonneg _ _ _ _ _) _))]
    apply Finset.sum_congr rfl
    intro j hj;dsimp[L,w,b];rw [ENNReal.ofReal_mul (sq_nonneg _)]
  calc
    _=∫⁻l in Ioi (0:ℝ),∑j∈I,P l*F j l:=by
      apply lintegral_congr;intro l;exact Finset.mul_sum _ _ _
    _=∑j∈I,∫⁻l in Ioi (0:ℝ),P l*F j l:=lintegral_finsetSum I (fun j _=>hP.mul (hF j))
    _=∑j∈I,ENNReal.ofReal (1/(q-2))*(∫⁻x,L j x):=Finset.sum_congr rfl (fun j _=>he j)
    _=ENNReal.ofReal (1/(q-2))*(∫⁻x,∑j∈I,L j x):=by rw [←Finset.mul_sum,lintegral_finsetSum I (fun j _=>hL j)]
    _=_:=by rw [hE]

end
end R532.CFJLZ36

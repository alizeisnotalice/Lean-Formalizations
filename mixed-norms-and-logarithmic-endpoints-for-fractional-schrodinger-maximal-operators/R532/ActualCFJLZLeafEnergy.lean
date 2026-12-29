module
public import R532.ActualCFJLZPlaneFubini

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

def lineDecay (N:ℕ)(x:ℝ):ℝ:=1/(1+|x|)^N

theorem lineDecay_nonneg (N:ℕ)(x:ℝ):0 ≤ lineDecay N x:=by unfold lineDecay; positivity

theorem lineDecay_integrable {N:ℕ}(hN:1 < N):
    Integrable (lineDecay N) volume:=by
  have hI:Integrable (fun x:ℝ=>(1+‖x‖)^(-(N:ℝ))) volume:=by
    apply integrable_one_add_norm
    simpa using (show (1:ℝ)<N by exact_mod_cast hN)
  have he:lineDecay N=(fun x:ℝ=>(1+‖x‖)^(-(N:ℝ))):=by
    funext x
    rw [lineDecay,Real.rpow_neg (by positivity),Real.rpow_natCast,one_div,Real.norm_eq_abs]
  rwa [he]

def lineDecayMass (N:ℕ):ℝ:=∫x,lineDecay N x

theorem lineDecayMass_nonneg (N:ℕ):0 ≤ lineDecayMass N:=integral_nonneg (lineDecay_nonneg N)

def leafTimeDecay (K:ℝ)(z:Plane):ℝ:=lineDecay 1 (z 1/K^2)

theorem leafTimeDecay_nonneg (K:ℝ)(z:Plane):0 ≤ leafTimeDecay K z:=lineDecay_nonneg _ _

theorem tube_time_integrable {W K:ℝ}(hW:0 < W)(hK:0 < K){N:ℕ}(hN:1 < N)(v b:ℝ):
    Integrable (fun z:Plane=>(leafTimeDecay K z)^6*tubeWeight W v b N z) volume:=by
  let D:=upperShear v W (K^2) hW.ne' (pow_ne_zero _ hK.ne')
  let G:=fun z:Plane=>lineDecay N (z 0)*lineDecay 6 (z 1)
  have hG:Integrable G volume:=plane_integrable_separable (lineDecay_integrable hN) (lineDecay_integrable (by norm_num))
  have hGD:Integrable (fun z:Plane=>G (D z)) volume:=by
    change Integrable (G ∘ D.toHomeomorph) volume
    apply D.toHomeomorph.measurableEmbedding.integrable_map_iff.mp
    change Integrable G (Measure.map D volume)
    rw [planeFactor_map]
    exact hG.smul_measure (by simp)
  have hGD':Integrable (fun z:Plane=>G (D (z-planePair b 0))) volume:=
    (measurePreserving_sub_right (volume:Measure Plane) (planePair b 0)).integrable_comp_of_integrable hGD
  convert hGD' using 1
  funext z
  simp only [G,D,leafTimeDecay,tubeWeight,lineDecay,PiLp.sub_apply,upperShear_apply_zero,upperShear_apply_one,planePair_zero,planePair_one,sub_zero,abs_div,abs_of_pos hW,abs_of_pos (sq_pos_of_pos hK),pow_one,div_pow,one_pow]
  rw [show z 0-b+v*z 1=z 0+v*z 1-b by ring]
  ring

theorem tube_time_integral {W K:ℝ}(hW:0 < W)(hK:0 < K){N:ℕ}(hN:1 < N)(v b:ℝ):
    (∫z:Plane,(leafTimeDecay K z)^6*tubeWeight W v b N z)=
      W*K^2*(lineDecayMass N*lineDecayMass 6):=by
  let D:=upperShear v W (K^2) hW.ne' (pow_ne_zero _ hK.ne')
  let G:=fun z:Plane=>lineDecay N (z 0)*lineDecay 6 (z 1)
  have he:(fun z:Plane=>(leafTimeDecay K z)^6*tubeWeight W v b N z)=fun z:Plane=>G (D (z-planePair b 0)):=by
    funext z
    simp only [G,D,leafTimeDecay,tubeWeight,lineDecay,PiLp.sub_apply,upperShear_apply_zero,upperShear_apply_one,planePair_zero,planePair_one,sub_zero,abs_div,abs_of_pos hW,abs_of_pos (sq_pos_of_pos hK),pow_one,div_pow,one_pow]
    rw [show z 0-b+v*z 1=z 0+v*z 1-b by ring]
    ring
  rw [he]
  have ht:=plane_integral_add (-planePair b 0) (fun z=>G (D z))
  simp only [←sub_eq_add_neg] at ht
  rw [ht,plane_integral_comp D G,show (planeFactor D:ℝ)=W*K^2 from upperShear_planeFactor v W (K^2) hW (pow_pos hK _)]
  rw [plane_integral_separable (lineDecay_integrable hN) (lineDecay_integrable (by norm_num))]
  rfl

/-- Actual terminal energy cancellation when |F|² is bounded by the
true weight times the tube amplitude scale. -/
theorem weightedSix_leaf_pointwise {F:Packet}{P:Plane→ℝ}{C W H K:ℝ}
    (hC:0 ≤ C)(hW:0 < W)(hH:0 < H)(hP:∀x,0 < P x)(hm:Measurable P)
    (hF:∀x,‖F x‖^2 ≤ C*(W/H^2)*(leafTimeDecay K x)^2*P x):
    weightedSix F P ≤ ENNReal.ofReal ((C*(W/H^2))^3)*
      ∫⁻x,ENNReal.ofReal ((leafTimeDecay K x)^6*P x):=by
  unfold weightedSix
  have hme:Measurable (fun x:Plane=>ENNReal.ofReal ((leafTimeDecay K x)^6*P x)):=by
    apply ENNReal.measurable_ofReal.comp
    have ht:Continuous (leafTimeDecay K):=by
      unfold leafTimeDecay lineDecay
      exact continuous_const.div (by fun_prop) (fun z=>by positivity)
    exact (ht.measurable.pow_const _).mul hm
  rw [←lintegral_const_mul _ hme]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (‖F x‖^6)*ENNReal.ofReal (1/(P x)^2) ≤ ENNReal.ofReal ((C*(W/H^2))^3)*ENNReal.ofReal ((leafTimeDecay K x)^6*P x)
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh:=pow_le_pow_left₀ (sq_nonneg (‖F x‖)) (hF x) 3
  have hh':‖F x‖^6 ≤ (C*(W/H^2))^3*(leafTimeDecay K x)^6*(P x)^3:=by
    convert hh using 1 <;> ring
  rw [mul_one_div]
  apply (div_le_iff₀ (sq_pos_of_pos (hP x))).2
  nlinarith only [hh']

theorem weightedSix_leaf_mass {ι:Type*}(S:Finset ι)(p v b:ι→ℝ)(F:Packet)
    {W H K C:ℝ}{N:ℕ}(hW:0 < W)(hH:0 < H)(hK:0 < K)(hC:0 ≤ C)(hN:1 < N)
    (hp:∀i∈S,0 ≤ p i)(hWdef:W=K^2/H)
    (hPos:∀x,0 < ∑i∈S,p i*tubeWeight W (v i) (b i) N x)
    (hF:∀x,‖F x‖^2 ≤ C*(W/H^2)*(leafTimeDecay K x)^2*(∑i∈S,p i*tubeWeight W (v i) (b i) N x)):
    weightedSix F (fun x=>∑i∈S,p i*tubeWeight W (v i) (b i) N x) ≤
      ENNReal.ofReal (C^3*(K/H)^10*(lineDecayMass N*lineDecayMass 6)*(∑i∈S,p i)):=by
  let P:=fun x=>∑i∈S,p i*tubeWeight W (v i) (b i) N x
  have hm:Measurable P:=Finset.measurable_fun_sum _ (fun i hi=>measurable_const.mul (tubeWeight_continuous hW (v i) (b i) N).measurable)
  have hh:=weightedSix_leaf_pointwise hC hW hH hPos hm hF
  have hi(i:ι)(hi:i∈S):Integrable (fun z=>p i*((leafTimeDecay K z)^6*tubeWeight W (v i) (b i) N z)) volume:=
    (tube_time_integrable hW hK hN (v i) (b i)).const_mul _
  have he:(fun x:Plane=>(leafTimeDecay K x)^6*P x)=fun x=>∑i∈S,p i*((leafTimeDecay K x)^6*tubeWeight W (v i) (b i) N x):=by
    funext x
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi; ring
  have hin:Integrable (fun x=>(leafTimeDecay K x)^6*P x) volume:=by rw [he]; exact integrable_finsetSum _ hi
  have hmass:(∫x,(leafTimeDecay K x)^6*P x)=W*K^2*(lineDecayMass N*lineDecayMass 6)*(∑i∈S,p i):=by
    rw [he,integral_finsetSum _ hi]
    simp only [integral_const_mul,tube_time_integral hW hK hN,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi; ring
  rw [←ofReal_integral_eq_lintegral_ofReal hin (ae_of_all _ fun x=>mul_nonneg (pow_nonneg (leafTimeDecay_nonneg K x) _) (hPos x).le),
    hmass,←ENNReal.ofReal_mul (by positivity)] at hh
  apply hh.trans_eq
  congr 1
  rw [hWdef]
  ring

end
end R532.Decoupling

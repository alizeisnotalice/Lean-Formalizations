module
public import R529.ProductAverage

@[expose] public section
namespace R529
open MeasureTheory Set Finset Matrix Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def coordSpeed {n:ℕ}(f:Coord n→E)(x v:Coord n):ℝ:=‖fderiv ℝ f x v‖

lemma coordSpeed_continuous {n:ℕ}{f:Coord n→E}(hf:ContDiff ℝ 1 f)(v:Coord n):
    Continuous (fun x=>coordSpeed f x v):=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm

lemma tile_axisSpeed {n:ℕ}{f:Coord n→E}(hf:ContDiff ℝ 1 f)(z:Coord n)(v:Fin n→Coord n){l:ℝ}(hl:0≤l)
    (i:Fin n)(t:Coord n):
    axisSpeed (f∘tileMap z v l) i t=l*coordSpeed f (tileMap z v l t) (v i):=by
  unfold axisSpeed coordSpeed
  rw [((hf.differentiable one_ne_zero _).hasFDerivAt.comp t (tileMap_hasFDerivAt z v l t)).fderiv,
    ContinuousLinearMap.comp_apply,tileDerivative_single,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]

theorem tile_entropy_bound {n:ℕ}(hn:0<n){f:Coord n→E}(hf:ContDiff ℝ 1 f)
    (hUnit:∀x,‖f x‖=1)(a z:Coord n){s l B:ℝ}(hl:0<l)(hB:0<B)
    (v:Fin n→Coord n)(hv:∀i j,|v i j|≤1)(hdet:(columns v).det≠0)
    (hz:z∈cubeRect (fun i=>a i+n*l) (s-2*(n*l)))
    (hCov:∀u:E,‖u‖=1→(∫x in cubeRect a s,(inner ℝ u (f x))^2)≤2/B):
    B*(l^n*|(columns v).det|)/2≤((2:ℝ)^19)^n*
        ∏i:Fin n,(1+l*tileAverage v l (fun x=>coordSpeed f x (v i)) z):=by
  let J:=l^n*|(columns v).det|
  have hJ:0<J:=mul_pos (pow_pos hl _) (abs_pos.mpr hdet)
  let ψ:=f∘tileMap z v l
  have hψ:ContDiff ℝ 1 ψ:=hf.comp (tileMap_contDiff _ _ _)
  have hCov':∀u:E,‖u‖=1→(∫t in unitCube n,(inner ℝ u (ψ t))^2)≤(B*J/2)⁻¹:=by
    intro u hu
    have hsubset:tileMap z v l '' unitCube n⊆cubeRect a s:=by
      intro x hx
      obtain ⟨t,ht,rfl⟩:=hx
      exact tileMap_inside a z v hl.le hv hz t (unitCube_subset_closed n ht)
    have H:=setIntegral_mono_set (cubeRect_integrable (f:=fun x=>(inner ℝ u (f x))^2)
      (((innerSL ℝ u).continuous.comp hf.continuous).pow 2) a s) (Eventually.of_forall fun _=>sq_nonneg _)
      (Eventually.of_forall (fun x hx=>hsubset hx))
    rw [tileMap_jacobian z v hl hdet] at H
    change J*(∫t in unitCube n,(inner ℝ u (ψ t))^2)≤_ at H
    have HH:=H.trans (hCov u hu)
    calc
      _≤(2/B)/J:=(le_div_iff₀ hJ).mpr (by simpa [mul_comm] using HH)
      _=_:=by field_simp [hB.ne',hJ.ne']
  have H:=actual_tensor_entropy hn ψ hψ (fun x _=>hUnit _) (B*J/2) (by positivity) hCov'
  simp_rw [show ∀i t,axisSpeed ψ i t=l*coordSpeed f (tileMap z v l t) (v i) from fun i t=>tile_axisSpeed hf z v hl.le i t,
    integral_const_mul] at H
  exact H

def normalizedCubeMeasure {n:ℕ}(a:Coord n)(s:ℝ):Measure (Coord n):=
  ENNReal.ofReal (s^n)⁻¹ • volume.restrict (cubeRect a s)

lemma normalizedCube_probability {n:ℕ}(a:Coord n){s:ℝ}(hs:0<s):
    IsProbabilityMeasure (normalizedCubeMeasure a s):=by
  constructor
  rw [normalizedCubeMeasure,Measure.smul_apply,Measure.restrict_apply_univ,cubeRect_volume a hs.le,smul_eq_mul,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hs.le _)),inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),ENNReal.ofReal_one]

lemma normalizedCube_integral {n:ℕ}(a:Coord n){s:ℝ}(hs:0<s)(g:Coord n→ℝ):
    (∫x,g x ∂normalizedCubeMeasure a s)=(s^n)⁻¹*(∫x in cubeRect a s,g x):=by
  rw [normalizedCubeMeasure,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs.le _)),smul_eq_mul]

/-- Literal local determinant estimate for any actual smooth unit map with
true covariance bound on Q. A continuous average of all translated small
parallelepipeds replaces the equivalent lattice tiling argument. -/
theorem actual_local_determinant_of_covariance {n:ℕ}(hn:0<n){f:Coord n→E}(hf:ContDiff ℝ 1 f)
    (hUnit:∀x,‖f x‖=1)(a:Coord n){s B:ℝ}(hs:0<s)(hB:0<B)
    (v:Fin n→Coord n)(hv:∀i j,|v i j|≤1)
    (hCov:∀u:E,‖u‖=1→(∫x in cubeRect a s,(inner ℝ u (f x))^2)≤2/B):
    B*|(columns v).det|≤((2:ℝ)^22)^n*∏i:Fin n,((n:ℝ)^2/s+(s^n)⁻¹*∫x in cubeRect a s,coordSpeed f x (v i)):=by
  by_cases hdet:(columns v).det=0
  · rw [hdet,abs_zero,mul_zero]
    apply mul_nonneg (by positivity)
    exact prod_nonneg (fun i _=>add_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg fun _=>norm_nonneg _)))
  let l:=s/(4*(n:ℝ)^2)
  have hn':(0:ℝ)<n:=by exact_mod_cast hn
  have hl:0<l:=by dsimp [l];positivity
  let a':Coord n:=fun i=>a i+n*l
  let s':ℝ:=s-2*(n*l)
  have hs':0<s':=by
    have hN:(1:ℝ)≤n:=by exact_mod_cast hn
    have hsmall:(n:ℝ)*l≤s/4:=by
      dsimp [l]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity:0<(4*(n:ℝ)^2))).mpr
      nlinarith [mul_nonneg hs.le (show 0≤(n:ℝ)*((n:ℝ)-1) by exact mul_nonneg hn'.le (sub_nonneg.mpr hN))]
    dsimp [s']
    linarith
  have hVol:s^n/2≤s'^n:=innerCube_volume_lower hn hs
  let μ:=normalizedCubeMeasure a' s'
  letI:IsProbabilityMeasure μ:=normalizedCube_probability a' hs'
  let p:Fin n→Coord n→ℝ:=fun i z=>l*tileAverage v l (fun x=>coordSpeed f x (v i)) z
  have hp:∀i,Integrable (p i) μ:=by
    intro i
    unfold μ normalizedCubeMeasure
    apply (integrable_smul_measure (by positivity:ENNReal.ofReal (s'^n)⁻¹≠0) ENNReal.ofReal_ne_top).mpr
    exact (tileAverage_integrable v l (coordSpeed_continuous hf (v i)) a' s').const_mul l
  have hpn:∀i z,0≤p i z:=fun i z=>mul_nonneg hl.le (tileAverage_nonneg _ _ (fun _=>norm_nonneg _) _)
  have hpt:∀ᵐz ∂μ,B*(l^n*|(columns v).det|)/2≤((2:ℝ)^19)^n*∏i:Fin n,(1+p i z):=by
    have ha:∀ᵐz ∂μ,z∈cubeRect a' s':=
      (ae_restrict_mem (cubeRect_measurable a' s')).filter_mono (Measure.ae_smul_measure_le _)
    filter_upwards [ha] with z hz
    exact tile_entropy_bound hn hf hUnit a z hl hB v hv hdet hz hCov
  have hAvg:=product_average_bound μ p hp hpn (by positivity) (by positivity) hpt
  let L:Fin n→ℝ:=fun i=>(s^n)⁻¹*∫x in cubeRect a s,coordSpeed f x (v i)
  have hL:∀i,0≤L i:=fun i=>mul_nonneg (by positivity) (integral_nonneg fun _=>norm_nonneg _)
  have hPi(i:Fin n):∫z,p i z ∂μ≤2*l*L i:=by
    rw [normalizedCube_integral a' hs']
    change (s'^n)⁻¹*(∫z in cubeRect a' s',l*tileAverage v l (fun x=>coordSpeed f x (v i)) z)≤_
    rw [integral_const_mul]
    have H:=tileAverage_integral_bound v hl.le hv (coordSpeed_continuous hf (v i)) (fun _=>norm_nonneg _) a s
    calc
      _≤(s'^n)⁻¹*(l*∫x in cubeRect a s,coordSpeed f x (v i)):=by gcongr
      _≤_:=by
        have hVinv:(s'^n)⁻¹≤2*(s^n)⁻¹:=by
          have H:=one_div_le_one_div_of_le (show 0<s^n/2 by positivity) hVol
          calc
            _=1/s'^n:=by rw [one_div]
            _≤1/(s^n/2):=H
            _=_:=by field_simp [pow_ne_zero n hs.ne']

        calc
          _≤(2*(s^n)⁻¹)*(l*∫x in cubeRect a s,coordSpeed f x (v i)):=mul_le_mul_of_nonneg_right hVinv (mul_nonneg hl.le (integral_nonneg fun _=>norm_nonneg _))
          _=_:=by unfold L;ring
  have hProd:(∏i:Fin n,(1+∫z,p i z ∂μ))≤
      (4*l)^n *∏i:Fin n,((n:ℝ)^2/s+L i):=by
    have he:(∏_i:Fin n,4*l)=(4*l)^n:=by simp
    rw [←he,←prod_mul_distrib]
    apply prod_le_prod₀
    · intro i hi;have H:0≤∫z,p i z ∂μ:=integral_nonneg (hpn i);linarith
    · intro i hi
      have hL':0≤L i:=hL i
      have hl1:4*l*((n:ℝ)^2/s)=1:=by dsimp [l];field_simp [hs.ne',hn'.ne']
      calc
        _≤1+2*l*L i:=add_le_add_right (hPi i) _
        _≤4*l*((n:ℝ)^2/s+L i):=by rw [mul_add,hl1];nlinarith
  have H:=hAvg.trans (mul_le_mul_of_nonneg_left hProd (by positivity))
  have H':B*|(columns v).det|≤2*((2:ℝ)^21)^n*∏i:Fin n,((n:ℝ)^2/s+L i):=by
    have he:((2:ℝ)^19)^n*(4*l)^n=((2:ℝ)^21)^n*l^n:=by
      rw [←mul_pow,show (2:ℝ)^19*(4*l)=(2:ℝ)^21*l by ring,mul_pow]
    have hH:B*(l^n*|(columns v).det|)/2≤((2:ℝ)^21)^n*l^n*∏i:Fin n,((n:ℝ)^2/s+L i):=by
      calc
        _≤((2:ℝ)^19)^n*((4*l)^n*∏i:Fin n,((n:ℝ)^2/s+L i)):=H
        _=_:=by rw [←mul_assoc,he]
    apply (mul_le_mul_iff_right₀ (pow_pos hl n)).mp
    nlinarith only [hH]
  have h2:2≤(2:ℝ)^n:=by simpa using pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hn
  calc
    _≤2*((2:ℝ)^21)^n*∏i:Fin n,((n:ℝ)^2/s+L i):=H'
    _≤(2:ℝ)^n*((2:ℝ)^21)^n*∏i:Fin n,((n:ℝ)^2/s+L i):=by
      gcongr
      exact prod_nonneg (fun i _=>add_nonneg (by positivity) (hL i))
    _=_:=by rw [←mul_pow];norm_num [L]

end
end R529

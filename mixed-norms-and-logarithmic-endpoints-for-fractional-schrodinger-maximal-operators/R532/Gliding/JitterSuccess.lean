module
public import R532.Gliding.SecondMoment

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideOneError (β G:ℝ)(m:ℕ):ℝ:=
  glideTestCoeffTotal/(m:ℝ)^4+glideTestCoeffTotal*glideOscError β G m

def glidePairError (β G:ℝ)(m:ℕ):ℝ:=
  (1+glideTestCoeffTotal)*(glideTestCoeffTotal/(m:ℝ)^4)+glideTestCoeffTotal^2*glideOscError β G m

theorem glideOneError_nonneg {β G:ℝ}(hβ:0<β)(hG:0<G)(m:ℕ):0≤glideOneError β G m:=by
  unfold glideOneError
  exact add_nonneg (div_nonneg glideTestCoeffTotal_nonneg (by positivity)) (mul_nonneg glideTestCoeffTotal_nonneg (glideOscError_nonneg hβ hG m))

theorem glidePairError_nonneg {β G:ℝ}(hβ:0<β)(hG:0<G)(m:ℕ):0≤glidePairError β G m:=by
  unfold glidePairError
  exact add_nonneg (mul_nonneg (by linarith [glideTestCoeffTotal_nonneg]) (div_nonneg glideTestCoeffTotal_nonneg (by positivity))) (mul_nonneg (sq_nonneg _) (glideOscError_nonneg hβ hG m))

theorem glideProduct_upper {ι:Type*}[Fintype ι](f:ι→ℝ){u e:ℝ}(hu:0<u)(he:0≤e)
    (hf:∀i,0≤f i)(hU:∀i,f i≤u+e):
    ∏i,f i ≤ u^Fintype.card ι*Real.exp ((Fintype.card ι:ℝ)*e/u):=by
  have hR:1+e/u≤Real.exp (e/u):=by simpa [add_comm] using Real.add_one_le_exp (e/u)
  have hU':∀i,f i≤u*Real.exp (e/u):=fun i=>calc
    _≤u+e:=hU i
    _=u*(1+e/u):=by field_simp
    _≤_:=mul_le_mul_of_nonneg_left hR hu.le
  calc
    _ ≤ ∏_i:ι,(u*Real.exp (e/u)):=Finset.prod_le_prod₀ (fun i _=>hf i) (fun i _=>hU' i)
    _ = _:=by rw [Finset.prod_const,Fintype.card,mul_pow,← Real.exp_nat_mul];congr 2;ring

theorem glideProduct_lower {ι:Type*}[Fintype ι](f:ι→ℝ){u e:ℝ}(hu:0<u)(he:0≤e)(heU:e≤u)
    (hL:∀i,u-e≤f i):
    u^Fintype.card ι*(1-(Fintype.card ι:ℝ)*e/u)≤∏i,f i :=by
  have hU':∀i,u*(1-e/u)≤f i:=fun i=>calc
    _=u-e:=by field_simp
    _≤_:=hL i
  have hE:0≤e/u:=div_nonneg he hu.le
  have hE':e/u≤1:=(div_le_one hu).mpr heU
  calc
    _ = u^Fintype.card ι*(1+(Fintype.card ι:ℝ)*(-(e/u))):=by ring
    _ ≤ u^Fintype.card ι*(1+(-(e/u)))^Fintype.card ι:=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) _) (by positivity)
    _ = ∏_i:ι,(u*(1-e/u)):=by rw [Finset.prod_const,Fintype.card,mul_pow];congr 2
    _ ≤ _:=Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _:ι=>u*(1-e/u)) (g:=f) (fun _ _=>mul_nonneg hu.le (by linarith)) (fun i _=>hU' i)

theorem glideJitter_success_bound {ι J:Type*}[Fintype ι][Fintype J]
    {β G y:ℝ}(hβ:0<β)(hG:0<G)(hy:y∈Set.Icc (1/4:ℝ) (3/4))
    {m:ℕ}(hm:0<m)(l:ι→ℤ)(hl:∀i,|l i|≤m)
    (U:J→ℝ)(hJ:0<Fintype.card J)
    (hGap₁:∀j,∀k∈glideTimeFreqs m,k≠0→G≤ |(k:ℝ)*U j|)
    (hGap₂:∀j k,j≠k→∀v∈glideTimeFreqs m,∀w∈glideTimeFreqs m,(v,w)≠(0,0)→G≤ |(v:ℝ)*U j+(w:ℝ)*U k|)
    (hs:glideOneError β G m≤glideRecurrenceMean)
    (hSmall:(Fintype.card ι:ℝ)*glideOneError β G m/glideRecurrenceMean<1):
    let L:=Fintype.card ι
    let q:=glideRecurrenceMean
    let x:ℝ:=(L:ℝ)*glideOneError β G m/q
    let z:ℝ:=(L:ℝ)*glidePairError β G m/q^2
    ((glideJitterProductLaw ι) {a|∀j,glideJitterRandomTest β y l (U j) a=0}).toReal ≤
      Real.exp x/((Fintype.card J:ℝ)*q^L*(1-x)^2)+Real.exp z/(1-x)^2-1:=by
  dsimp only
  let L:=Fintype.card ι
  let q:=glideRecurrenceMean
  let e:=glideOneError β G m
  let e₂:=glidePairError β G m
  let x:ℝ:=(L:ℝ)*e/q
  let z:ℝ:=(L:ℝ)*e₂/q^2
  let a:=q^L*(1-x)
  let A:=q^L*Real.exp x
  let b:ℝ:=(q^2)^L*Real.exp z
  have hq:0<q:=glideRecurrenceMean_pos
  have he:0≤e:=glideOneError_nonneg hβ hG _
  have he₂:0≤e₂:=glidePairError_nonneg hβ hG _
  have hx:0<1-x:=sub_pos.mpr hSmall
  have ha:0<a:=mul_pos (pow_pos hq _) hx
  have hA:0≤A:=by positivity
  have hb:0≤b:=by positivity
  let f:=fun j=>glideJitterRandomTest β y l (U j)
  let M:=fun j i=>∫t,glideJitterRealTest β y (l i) (U j) t∂glideJitterLaw
  let M₂:=fun j k i=>∫t,glideJitterRealTest β y (l i) (U j) t*glideJitterRealTest β y (l i) (U k) t∂glideJitterLaw
  have hM(j:J)(i:ι):q-e≤M j i ∧ M j i≤q+e:=by
    have H:=abs_le.mp (glideJitterRealTest_mean hβ hG hy hm (l i) (hl i) (hGap₁ j))
    change -e≤M j i-q ∧ M j i-q≤e at H
    constructor <;> linarith [H.1,H.2]
  have hM₂(j k:J)(hjk:j≠k)(i:ι):M₂ j k i≤q^2+e₂:=by
    have H:=(abs_le.mp (glideJitterRealTest_pair_mean hβ hG hy hm (l i) (hl i) (hGap₂ j k hjk))).2
    change M₂ j k i-q^2≤e₂ at H
    linarith
  have hMean(j:J):a≤∫t,f j t∂glideJitterProductLaw ι:=by
    rw [show f j=glideJitterRandomTest β y l (U j) from rfl,glideJitterRandomTest_mean]
    exact glideProduct_lower (M j) hq he hs (fun i=>(hM j i).1)
  have hMeanU(j:J):(∫t,f j t∂glideJitterProductLaw ι)≤A:=by
    rw [show f j=glideJitterRandomTest β y l (U j) from rfl,glideJitterRandomTest_mean]
    exact glideProduct_upper (M j) hq he (fun i=>integral_nonneg (fun t=>(glideJitterRealTest_bounds β y (l i) (U j) t).1)) (fun i=>(hM j i).2)
  have hPair(j k:J)(hjk:j≠k):(∫t,f j t*f k t∂glideJitterProductLaw ι)≤b:=by
    unfold f
    rw [glideJitterRandomTest_pair_mean]
    exact glideProduct_upper (M₂ j k) (sq_pos_of_pos hq) he₂
      (fun i=>integral_nonneg (fun t=>mul_nonneg (glideJitterRealTest_bounds β y (l i) (U j) t).1 (glideJitterRealTest_bounds β y (l i) (U k) t).1))
      (hM₂ j k hjk)
  have H:=glide_second_moment (glideJitterProductLaw ι) f
    (fun j=>glideJitterRandomTest_measurable β y l (U j)) (fun j=>glideJitterRandomTest_bounds β y l (U j))
    ha hA hb hJ hMean hMeanU hPair
  refine H.trans_eq ?_
  change A/((Fintype.card J:ℝ)*a^2)+b/a^2-1=
    Real.exp x/((Fintype.card J:ℝ)*q^L*(1-x)^2)+Real.exp z/(1-x)^2-1
  have hQ:(q^2)^L=(q^L)^2:=by rw [← pow_mul,← pow_mul];congr 1;omega
  unfold A a b
  rw [hQ]
  field_simp

end
end R532

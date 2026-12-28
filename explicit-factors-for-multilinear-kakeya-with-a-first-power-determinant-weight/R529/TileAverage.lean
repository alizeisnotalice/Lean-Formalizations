module
public import R529.AffineTile
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 5000000

def tileAverage {n:ℕ}(v:Fin n→Coord n)(l:ℝ)(g:Coord n→ℝ)(z:Coord n):ℝ:=
  ∫t in unitCube n,g (tileMap z v l t)

lemma tileAverage_nonneg {n:ℕ}(v:Fin n→Coord n)(l:ℝ){g:Coord n→ℝ}(hg:∀x,0≤g x)(z:Coord n):
    0≤tileAverage v l g z:=integral_nonneg fun _=>hg _

lemma tileAverage_joint_continuous {n:ℕ}(v:Fin n→Coord n)(l:ℝ){g:Coord n→ℝ}(hg:Continuous g):
    Continuous (fun p:Coord n×Coord n=>g (tileMap p.1 v l p.2)):=
  hg.comp (continuous_fst.add ((tileDerivative v l).continuous.comp continuous_snd))

lemma tileAverage_joint_integrable {n:ℕ}(v:Fin n→Coord n)(l:ℝ){g:Coord n→ℝ}(hg:Continuous g)
    (a:Coord n)(s:ℝ):
    Integrable (fun p:Coord n×Coord n=>g (tileMap p.1 v l p.2))
      (((volume:Measure (Coord n)).restrict (cubeRect a s)).prod
        ((volume:Measure (Coord n)).restrict (unitCube n))) := by
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]
  have hK:IsCompact (closedCubeRect a s ×ˢ closedUnitCube n):=isCompact_Icc.prod (closedUnitCube_compact n)
  exact ((tileAverage_joint_continuous v l hg).continuousOn.integrableOn_compact hK).mono_set
    (Set.prod_mono (cubeRect_subset_closed a s) (unitCube_subset_closed n))

lemma tileAverage_integrable {n:ℕ}(v:Fin n→Coord n)(l:ℝ){g:Coord n→ℝ}(hg:Continuous g)
    (a:Coord n)(s:ℝ):IntegrableOn (tileAverage v l g) (cubeRect a s) volume:=
  (tileAverage_joint_integrable v l hg a s).integral_prod_left

lemma translate_integral_image {n:ℕ}(c:Coord n){S:Set (Coord n)}(hS:MeasurableSet S)(g:Coord n→ℝ):
    (∫x in (fun z=>z+c) '' S,g x)=∫z in S,g (z+c):=by
  have H(z:Coord n):HasFDerivAt (fun y:Coord n=>y+c) (ContinuousLinearMap.id ℝ (Coord n)) z:=
    (hasFDerivAt_id z).add_const c
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS (fun z _=>(H z).hasFDerivWithinAt)
    (add_left_injective c).injOn]
  have hdet:(ContinuousLinearMap.id ℝ (Coord n)).det=1:=by change LinearMap.det (LinearMap.id:Coord n→ₗ[ℝ] Coord n)=1; simp
  simp [hdet]

lemma tileAverage_integral_bound {n:ℕ}(v:Fin n→Coord n){l:ℝ}(hl:0≤l)
    (hv:∀i j,|v i j|≤1){g:Coord n→ℝ}(hg:Continuous g)(hgn:∀x,0≤g x)
    (a:Coord n)(s:ℝ):
    (∫z in cubeRect (fun i=>a i+n*l) (s-2*(n*l)),tileAverage v l g z)≤
      ∫x in cubeRect a s,g x:=by
  let S:=cubeRect (fun i=>a i+n*l) (s-2*(n*l))
  let Q:=cubeRect a s
  have hI:=tileAverage_joint_integrable v l hg (fun i=>a i+n*l) (s-2*(n*l))
  change (∫z in S,∫t in unitCube n,g (tileMap z v l t))≤∫x in Q,g x
  rw [←integral_prod _ hI,integral_prod_symm _ hI]
  have hT:(∫_t in unitCube n,∫x in Q,g x)=∫x in Q,g x:=by
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,unitCube_volume,ENNReal.toReal_one,one_smul]
  rw [←hT]
  letI:=unitCube_finite n
  apply integral_mono_ae hI.integral_prod_right (integrable_const _)
  filter_upwards [ae_restrict_mem (unitCube_measurable n)] with t ht
  let c:=tileDerivative v l t
  have he: (fun z=>tileMap z v l t)=(fun z=>z+c):=rfl
  change (∫z in S,g (z+c))≤_
  rw [←translate_integral_image c (cubeRect_measurable _ _)]
  apply setIntegral_mono_set (cubeRect_integrable hg a s) (Eventually.of_forall hgn)
  apply Eventually.of_forall
  intro x hx
  obtain ⟨z,hz,rfl⟩:=hx
  exact tileMap_inside a z v hl hv hz t (unitCube_subset_closed n ht)

lemma innerCube_volume_lower {n:ℕ}(hn:0<n){s:ℝ}(hs:0<s):
    s^n/2 ≤ (s-2*(n*(s/(4*(n:ℝ)^2))))^n:=by
  have hnr:(0:ℝ)<n:=by exact_mod_cast hn
  have he:s-2*(n*(s/(4*(n:ℝ)^2)))=s*(1-(2*(n:ℝ))⁻¹):=by field_simp [hnr.ne'];ring
  rw [he,mul_pow]
  have hl:(1:ℝ)/2≤(1-(2*(n:ℝ))⁻¹)^n:=by
    have hN:(1:ℝ)≤n:=by exact_mod_cast hn
    have h1:(2*(n:ℝ))⁻¹≤1:= (inv_le_one₀ (by positivity)).mpr (by linarith)
    have h:=one_add_mul_le_pow (a:=-(2*(n:ℝ))⁻¹) (by linarith) n
    have he:1+(n:ℝ)*(-(2*(n:ℝ))⁻¹)=1/2:=by field_simp [hnr.ne'];ring
    rw [he,←sub_eq_add_neg] at h
    exact h
  calc
    _=s^n*(1/2):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hl (pow_nonneg hs.le _)

end
end R529

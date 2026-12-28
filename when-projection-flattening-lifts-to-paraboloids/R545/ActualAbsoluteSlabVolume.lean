module
public import R545.ActualGraphCoordinates
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def absoluteSlab {d:ℕ}(e c:EVec d)(b r h:ℝ):Set (EVec d):=
  closedBall c r∩{x| |⟪e,x⟫-b|≤h}

theorem absoluteSlab_measurable {d:ℕ}(e c:EVec d)(b r h:ℝ):MeasurableSet (absoluteSlab e c b r h):=
  measurableSet_closedBall.inter (measurableSet_le (by fun_prop) measurable_const)

theorem actual_evec_coordinate_le_norm {d:ℕ}(x:EVec d)(i:Fin d):|x i|≤‖x‖:=by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw[sq_abs,EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)

theorem actual_unit_evec_large_coord {d:ℕ}(hd:0 < d)(e:EVec d)(he:‖e‖=1):
    ∃i:Fin d,1/(d:ℝ)≤|e i|:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hd1:1≤(d:ℝ):=by exact_mod_cast hd
  by_contra! H
  have hSum:∑i:Fin d,(e i)^2<∑_:Fin d,(1/(d:ℝ))^2:=by
    letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    rw[←sq_abs (e i)]
    exact pow_lt_pow_left₀ (H i) (abs_nonneg _) (by norm_num)
  rw[←EuclideanSpace.real_norm_sq_eq,he] at hSum
  simp only[Finset.sum_const,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hD:(d:ℝ)*(1/(d:ℝ))^2 ≤ 1:=by
    field_simp[hdR.ne']
    nlinarith
  have hEq:(d:ℝ)*(1/(d:ℝ))^2=(d:ℝ)*((d:ℝ)^2)⁻¹:=by rw[one_div,inv_pow]
  rw[hEq] at hD
  norm_num at hSum
  linarith

/-- Actual Lebesgue volume of a unit-normal slab in a ball of radius r.
Separate one literal coordinate by product Lebesgue; no dimension or
transverse width factor is assumed. -/
theorem actual_absoluteSlab_volume_succ {n:ℕ}(e c:EVec (n+1))(he:‖e‖=1)
    (b r h:ℝ)(hr:0 ≤ r)(hh:0 ≤ h):
    volume (absoluteSlab e c b r h)≤ENNReal.ofReal ((2*r)^n*(2*(n+1:ℝ)*h)):=by
  obtain ⟨i,hi⟩:=actual_unit_evec_large_coord (show 0 < n+1 by omega) e he
  have hi0:0 < |e i| :=(show 0 < 1/((n+1:ℕ):ℝ) by positivity).trans_le hi
  have hei:e i≠0:=abs_pos.mp hi0
  let T:=fun p:ℝ×CVec n =>(WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i).symm p):EVec (n+1))
  have hT:MeasurePreserving T (volume.prod volume) volume:=
    (PiLp.volume_preserving_toLp (Fin (n+1))).comp
      ((volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i).symm _)
  have hTcoord(p:ℝ×CVec n):T p i=p.1:=by
    simp[T,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hTother(p:ℝ×CVec n)(j:Fin n):T p (i.succAbove j)=p.2 j:=by
    simp[T,MeasurableEquiv.piFinSuccAbove_symm_apply]
  let S:=T ⁻¹' absoluteSlab e c b r h
  have hS:MeasurableSet S:=hT.measurable (absoluteSlab_measurable e c b r h)
  let Q:Set (CVec n):=Set.univ.pi (fun j=>Icc (c (i.succAbove j)-r) (c (i.succAbove j)+r))
  have hQ:MeasurableSet Q:=MeasurableSet.univ_pi fun _=>measurableSet_Icc
  have hQvol:volume Q=(ENNReal.ofReal (2*r))^n:=by
    unfold Q
    rw[volume_pi_pi]
    simp_rw[Real.volume_Icc,show ∀j:Fin n,c (i.succAbove j)+r-(c (i.succAbove j)-r)=2*r from fun _=>by ring]
    simp
  have hRow(y:CVec n):volume {t:ℝ|(t,y)∈S}≤
      Q.indicator (fun _=>ENNReal.ofReal (2*(n+1:ℝ)*h)) y:=by
    by_cases hy:y∈Q
    · rw[indicator_of_mem hy]
      let a:=∑j:Fin n,e (i.succAbove j)*y j
      have hSub:{t:ℝ|(t,y)∈S}⊆closedBall ((b-a)/(e i)) (h/|e i|):=by
        intro t ht
        have hslab:|⟪e,T (t,y)⟫-b|≤h:=ht.2
        have hInner:⟪e,T (t,y)⟫=e i*t+a:=by
          rw[EuclideanSpace.inner_eq_star_dotProduct]
          simp only[dotProduct,star_trivial]
          rw[i.sum_univ_succAbove]
          simp_rw[hTcoord,hTother,a]
          rw[mul_comm t]
          congr 1
          exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
        rw[hInner] at hslab
        have heq:e i*(t-(b-a)/(e i))=e i*t+a-b:=by field_simp[hei] <;> ring
        rw[←heq,abs_mul] at hslab
        rw[mem_closedBall,Real.dist_eq]
        exact (le_div_iff₀ hi0).2 (by simpa [mul_comm] using hslab)
      refine (measure_mono hSub).trans ?_
      rw[Real.volume_closedBall]
      apply ENNReal.ofReal_le_ofReal
      have hWidth: h/|e i| ≤(n+1:ℝ)*h:=by
        apply (div_le_iff₀ hi0).2
        have H:(1:ℝ)≤(n+1:ℝ)* |e i|:=by
          have H':(1:ℝ)≤|e i| * ((n+1:ℕ):ℝ):=(div_le_iff₀ (by positivity)).1 hi
          push_cast at H'
          linarith [show |e i| * ((n:ℝ)+1)=((n:ℝ)+1)* |e i| by ring]
        have HH:=mul_le_mul_of_nonneg_right H hh
        nlinarith
      linarith [hWidth]
    · rw[indicator_of_notMem hy]
      have hEmpty:{t:ℝ|(t,y)∈S}=∅:=by
        apply Set.eq_empty_iff_forall_notMem.2
        intro t ht
        apply hy
        intro j _
        have hnorm:‖T (t,y)-c‖≤r:=by simpa[mem_closedBall,dist_eq_norm] using (ht.1: T (t,y)∈closedBall c r)
        have hcoord: |(T (t,y)-c) (i.succAbove j)|≤r:=
          (actual_evec_coordinate_le_norm _ _).trans hnorm
        change |T (t,y) (i.succAbove j)-c (i.succAbove j)|≤r at hcoord
        rw[hTother] at hcoord
        exact ⟨by linarith [(abs_le.mp hcoord).1],by linarith [(abs_le.mp hcoord).2]⟩
      rw[hEmpty,measure_empty]
  rw[←hT.measure_preimage (absoluteSlab_measurable e c b r h).nullMeasurableSet,
    Measure.prod_apply_symm hS]
  refine (lintegral_mono hRow).trans_eq ?_
  rw[lintegral_indicator hQ,setLIntegral_const,hQvol,←ENNReal.ofReal_pow (by positivity),
    ←ENNReal.ofReal_mul (by positivity),mul_comm]

theorem actual_absoluteSlab_volume {d:ℕ}(hd:0 < d)(e c:EVec d)(he:‖e‖=1)
    (b r h:ℝ)(hr:0 ≤ r)(hh:0 ≤ h):
    volume (absoluteSlab e c b r h)≤ENNReal.ofReal ((2*r)^(d-1)*(2*(d:ℝ)*h)):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  simpa using actual_absoluteSlab_volume_succ e c he b r h hr hh

end
end R545.Actual

module
public import R529.LocalLineFubini

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def geometricWeight (k:ℕ):ℝ≥0∞:=ENNReal.ofReal ((1/2:ℝ)^k)

lemma geometricWeight_eq (k:ℕ):geometricWeight k=(2⁻¹:ℝ≥0∞)^k:=by
  rw [geometricWeight,ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ))]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ))]
  norm_num

lemma geometricWeight_sum:(∑'k,geometricWeight k)=2:=by simp_rw [geometricWeight_eq];exact ENNReal.tsum_geometric_two

lemma diagonal_product_tsum {α:Type*}(n:ℕ)(z:α→Fin (n+1)→ℝ≥0∞):
    (∑'a,∏i,z a i)≤∏i,∑'a,z a i:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show (∑'a,∏i:Fin (n+2),z a i)=(∑'a,z a 0*∏i:Fin (n+1),z a i.succ) by apply tsum_congr; intro a; exact Fin.prod_univ_succ _]
    rw [Fin.prod_univ_succ (f:=fun i:Fin (n+2)=>∑'a,z a i)]
    calc
      _≤∑'a,(∑'b,z b 0)*∏i:Fin (n+1),z a i.succ:=
        ENNReal.tsum_le_tsum (fun a=>mul_le_mul' (ENNReal.le_tsum a) le_rfl)
      _=(∑'b,z b 0) * (∑'a,∏i:Fin (n+1),z a i.succ):=ENNReal.tsum_mul_left
      _≤_:=mul_le_mul' le_rfl (ih (fun a i=>z a i.succ))

variable {n:ℕ}

def factorSum (G:ℕ→Coord n×Space n→ℝ≥0∞)(p:Coord n×Space n):ℝ≥0∞:=
  ∑'k,geometricWeight k*G k p

lemma factorSum_measurable (G:ℕ→Coord n×Space n→ℝ≥0∞)(hG:∀k,Measurable (G k)):
    Measurable (factorSum G):=Measurable.tsum (fun k=>measurable_const.mul (hG k))

lemma factorSum_line (G:ℕ→Coord n×Space n→ℝ≥0∞)(hG:∀k,Measurable (G k))
    (hline:∀k,lineBound (G k) 1):lineBound (factorSum G) 2:=by
  intro x v hv
  have hpath:Measurable (fun t:ℝ=>(x+t•WithLp.ofLp v,v)):=by fun_prop
  unfold factorSum
  have hm(k:ℕ):Measurable (fun t:ℝ=>geometricWeight k*G k (x+t•WithLp.ofLp v,v)):=
    measurable_const.mul ((hG k).comp hpath)
  rw [lintegral_tsum (fun k=>(hm k).aemeasurable)]
  calc
    _=(∑'k,geometricWeight k*∫⁻t:ℝ,G k (x+t•WithLp.ofLp v,v)):=by
      apply tsum_congr
      intro k
      rw [lintegral_const_mul (f:=fun t:ℝ=>G k (x+t•WithLp.ofLp v,v)) _ ((hG k).comp hpath)]
    _≤∑'k,geometricWeight k*1:=ENNReal.tsum_le_tsum (fun k=>mul_le_mul' le_rfl (hline k x v hv))
    _=_:=by simp [geometricWeight_sum]

def coordinateTotal (G:ℕ→Coord n×Space n→ℝ≥0∞)(x:Coord n):ℝ≥0∞:=
  ∑i:Fin n,factorSum G (x,coordinateUnit i)

lemma coordinateTotal_measurable (G:ℕ→Coord n×Space n→ℝ≥0∞)(hG:∀k,Measurable (G k)):
    Measurable (coordinateTotal G):=
  Finset.measurable_fun_sum _ (fun i _=>(factorSum_measurable G hG).comp (measurable_id.prodMk measurable_const))

lemma coordinateTotal_ae_finite (G:ℕ→Coord n×Space n→ℝ≥0∞)(hG:∀k,Measurable (G k))
    (hline:∀k,lineBound (G k) 1):
    ∀ᵐx ∂(volume:Measure (Coord n)),coordinateTotal G x<∞:=by
  have H(k:ℕ):(∫⁻x in expandingCube n k,coordinateTotal G x)<∞:=by
    unfold coordinateTotal
    have hm(i:Fin n):Measurable (fun x:Coord n=>factorSum G (x,coordinateUnit i)):=(factorSum_measurable G hG).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_finsetSum (f:=fun i:Fin n=>fun x:Coord n=>factorSum G (x,coordinateUnit i)) Finset.univ (fun i _=>hm i)]
    apply ENNReal.sum_lt_top.mpr
    intro i hi
    exact (coordinate_local_integral (factorSum G) (factorSum_measurable G hG) (factorSum_line G hG hline) i k).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)
  have h(k:ℕ):∀ᵐx ∂(volume:Measure (Coord n)).restrict (expandingCube n k),coordinateTotal G x<∞:=
    ae_lt_top (coordinateTotal_measurable G hG) (H k).ne
  have he:∀ᵐx ∂(volume:Measure (Coord n)).restrict (⋃k,expandingCube n k),coordinateTotal G x<∞:=
    (ae_restrict_iUnion_iff _ _).mpr h
  rw [expandingCube_cover n,Measure.restrict_univ] at he
  exact he

lemma factorSum_coordinate_dom (G:ℕ→Coord n×Space n→ℝ≥0∞)
    (hdom:∀k x v,‖v‖=1→G k (x,v)≤∑i:Fin n,G k (x,coordinateUnit i))
    (x:Coord n)(v:Space n)(hv:‖v‖=1):
    factorSum G (x,v)≤coordinateTotal G x:=by
  unfold factorSum coordinateTotal
  calc
    _≤∑'k,geometricWeight k*∑i:Fin n,G k (x,coordinateUnit i):=
      ENNReal.tsum_le_tsum (fun k=>mul_le_mul' le_rfl (hdom k x v hv))
    _=_:=by
      simp_rw [Finset.mul_sum]
      exact Summable.tsum_finsetSum (fun _ _=>ENNReal.summable)

def gluedFactor (G:ℕ→Coord n×Space n→ℝ≥0∞)(p:Coord n×Space n):ℝ≥0∞:=
  {p:Coord n×Space n|coordinateTotal G p.1<∞∧‖p.2‖=1}.indicator
    (fun p=>(2⁻¹:ℝ≥0∞)*factorSum G p) p

lemma gluedFactor_measurable (G:ℕ→Coord n×Space n→ℝ≥0∞)(hG:∀k,Measurable (G k)):Measurable (gluedFactor G):=by
  unfold gluedFactor
  exact (measurable_const.mul (factorSum_measurable G hG)).indicator
    ((measurableSet_lt (coordinateTotal_measurable G hG |>.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun measurable_snd.norm measurable_const))

lemma gluedFactor_finite (G:ℕ→Coord n×Space n→ℝ≥0∞)
    (hdom:∀k x v,‖v‖=1→G k (x,v)≤∑i:Fin n,G k (x,coordinateUnit i))(p:Coord n×Space n):
    gluedFactor G p<∞:=by
  unfold gluedFactor
  by_cases h:coordinateTotal G p.1<∞∧‖p.2‖=1
  · rw [indicator_of_mem (show p∈{p:Coord n×Space n|coordinateTotal G p.1<∞∧‖p.2‖=1} from h)]
    exact ENNReal.mul_lt_top (by finiteness) ((factorSum_coordinate_dom G hdom _ _ h.2).trans_lt h.1)
  · rw [indicator_of_notMem (show p∉{p:Coord n×Space n|coordinateTotal G p.1<∞∧‖p.2‖=1} from h)]
    exact ENNReal.zero_lt_top

lemma gluedFactor_line (G:ℕ→Coord n×Space n→ℝ≥0∞)(hG:∀k,Measurable (G k))
    (hline:∀k,lineBound (G k) 1):lineBound (gluedFactor G) 1:=by
  intro x v hv
  have hpath:Measurable (fun t:ℝ=>(x+t•WithLp.ofLp v,v)):=by fun_prop
  calc
    (∫⁻t:ℝ,gluedFactor G (x+t•WithLp.ofLp v,v))≤∫⁻t:ℝ,(2⁻¹:ℝ≥0∞)*factorSum G (x+t•WithLp.ofLp v,v):=by
      apply lintegral_mono
      intro t
      unfold gluedFactor
      exact indicator_le_self' (fun _ _=>bot_le) _
    _=(2⁻¹:ℝ≥0∞)*(∫⁻t:ℝ,factorSum G (x+t•WithLp.ofLp v,v)):=by
      rw [lintegral_const_mul (f:=fun t:ℝ=>factorSum G (x+t•WithLp.ofLp v,v)) _ ((factorSum_measurable G hG).comp hpath)]
    _≤(2⁻¹:ℝ≥0∞)*2:=mul_le_mul' le_rfl (factorSum_line G hG hline x v hv)
    _=1:=ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

def determinantWeight (v:Fin n→Space n):ℝ≥0∞:=ENNReal.ofReal |(columns (fun i=>WithLp.ofLp (v i))).det|

theorem actual_factorization_nonneg (hn:0<n)(r:Residual n)(hr:∫x,r.value x=1):
    ∃g:Coord n×Space n→ℝ≥0∞,Measurable g ∧ (∀p,g p<∞) ∧ lineBound g 1 ∧
      (∀ᵐx ∂(volume:Measure (Coord n)),∀v:Fin n→Space n,(∀i,‖v i‖=1)→
        ENNReal.ofReal (r.value x)*determinantWeight v≤
          (ENNReal.ofReal (2*StepDensity.stepAbsoluteConstant*n))^n*∏i,g (x,v i)):=by
  choose G hG hfinite hline hpoint hdom using fun k:ℕ=>(densitySteps hn r k).actual_step_directional_factor hn
  refine ⟨gluedFactor G,gluedFactor_measurable G hG,gluedFactor_finite G hdom,gluedFactor_line G hG hline,?_⟩
  filter_upwards [actual_density_cover hn r hr,coordinateTotal_ae_finite G hG hline] with x hx hgood
  intro v hv
  let K:=ENNReal.ofReal (StepDensity.stepAbsoluteConstant*n)
  let δ:=determinantWeight v
  let S:=factorSum G
  have hδ (k:ℕ):ENNReal.ofReal ((densitySteps hn r k).value x)*δ≤K^n*∏i,G k (x,v i):=hpoint k x v hv
  have hdiag:(∑'k:ℕ,∏i:Fin n,geometricWeight k*G k (x,v i))≤∏i:Fin n,S (x,v i):=by
    cases n with
    | zero=>omega
    | succ m=>exact diagonal_product_tsum m (fun k i=>geometricWeight k*G k (x,v i))
  have hsum:ENNReal.ofReal (r.value x)*δ≤K^n*∏i:Fin n,S (x,v i):=by
    calc
      _≤(∑'k:ℕ,(geometricWeight k)^n*ENNReal.ofReal ((densitySteps hn r k).value x))*δ:=by
        exact mul_le_mul' hx le_rfl
      _=(∑'k:ℕ,(geometricWeight k)^n*(ENNReal.ofReal ((densitySteps hn r k).value x)*δ)):=by rw [←ENNReal.tsum_mul_right];simp_rw [mul_assoc]
      _≤(∑'k:ℕ,(geometricWeight k)^n*(K^n*∏i,G k (x,v i))):=
        ENNReal.tsum_le_tsum (fun k=>mul_le_mul' le_rfl (hδ k))
      _=K^n*(∑'k:ℕ,∏i:Fin n,geometricWeight k*G k (x,v i)):=by
        rw [←ENNReal.tsum_mul_left]
        apply tsum_congr
        intro k
        rw [prod_mul_distrib,prod_const,Finset.card_univ,Fintype.card_fin]
        rw [mul_left_comm]
      _≤_:=by gcongr
  have hgl(i:Fin n):S (x,v i)=2*gluedFactor G (x,v i):=by
    unfold gluedFactor
    rw [indicator_of_mem (show (x,v i)∈{p:Coord n×Space n|coordinateTotal G p.1<∞∧‖p.2‖=1} from ⟨hgood,hv i⟩),
      ←mul_assoc,ENNReal.mul_inv_cancel (by norm_num:(2:ℝ≥0∞)≠0) (by finiteness:(2:ℝ≥0∞)≠∞),one_mul]
  simp_rw [hgl] at hsum
  rw [Finset.prod_mul_distrib,prod_const,Finset.card_univ,Fintype.card_fin,←mul_assoc,←mul_pow] at hsum
  have hc:K*2=ENNReal.ofReal (2*StepDensity.stepAbsoluteConstant*n):=by
    dsimp [K]
    rw [mul_comm,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    ring
  rw [hc] at hsum
  exact hsum

end
end R529

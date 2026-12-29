module
public import R532.ActualCFJLZBroadLevel
public import R532.CFJLZTel.PhysicalFinal

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def selectionLoss (m:ℕ)(K:ℝ):ℝ:=((m:ℝ)+1)*Real.log (2*K)/Real.log 2

theorem selectionLoss_pos {m:ℕ}{K:ℝ}(hK:2≤K):0<selectionLoss m K:=by
  unfold selectionLoss
  positivity [Real.log_pos (by linarith:1<2*K),Real.log_pos (by norm_num:1<(2:ℝ))]

theorem cfjlz_select_induction (m L:ℕ)(hm:0<m)(hL:2≤L)(ζ:ℝ)(hζ:0<ζ)(hζ1:ζ<1)
    (K:ℝ)(hK:2≤K)(μ:Measure Plane)[IsFiniteMeasure μ](E₀:Set Plane)(o:Plane)
    (hE₀:MeasurableSet E₀)(hSub:E₀⊆halfOpenSquare o (K^2))(hM:0<μ.real E₀):
    ∃(j:ℕ)(T:BetaFrequencyTree)(E:Set Plane),j≤m∧T.branching=L∧MeasurableSet E∧E⊆E₀∧
      μ.real E₀/selectionLoss m K≤μ.real E∧0<μ.real E∧
      K^((ζ/10)^m)/(L:ℝ)≤T.H∧T.H≤K∧
      (∀x l,K≤l→l≤K^2→μ.real (E∩closedSquare x l)≤
        4*(L:ℝ)^(ζ+(j:ℝ)*(3/(2*(m:ℝ))))*μ.real E₀*T.H^ζ*(l/K^2)^((j:ℝ)*(3/(2*(m:ℝ)))))∧
      (j<m→((occupiedGridKeys E o (K^2/T.H) T.Hnat).card:ℝ)≤T.H^((j:ℝ)*(3/(2*(m:ℝ)))+3/(2*(m:ℝ))))∧
      (j=m→K≤(L:ℝ)*T.H):=by
  obtain ⟨N,hN,hN'⟩:=exists_selection_depth K hK L hL
  let p:SelectionParameters:=⟨K,hK,L,hL,N,hN,hN',m,hm,ζ,hζ,hζ1⟩
  obtain ⟨j,n,E,hj,hn,hE,hSE,hMass,hPos,hHlo,hHhi,hGrow,hKeys,hCnt,hTop⟩:=actual_CFJLZ_lemma24 p μ E₀ o hE₀ hSub hM
  let T:BetaFrequencyTree:=⟨L,hL,n⟩
  refine ⟨j,T,E,hj,rfl,hE,hSE,?_,hPos,?_,hHhi,hGrow,?_,?_⟩
  · simpa [selectionLoss,p,mul_div_assoc] using hMass
  · simpa [p,T,SelectionParameters.b,SelectionParameters.scale,BetaFrequencyTree.H] using hHlo
  · intro hj'
    exact hCnt (p.dim_lt_top hj')
  · intro hj'
    have hn':n=N:=hTop (by rw [show j=p.m from hj',p.dim_top])
    change K≤(L:ℝ)*(L:ℝ)^n
    rw [hn',←pow_succ']
    exact hN'.le

theorem eventual_selection_loss_power (m:ℕ)(b L ε:ℝ)(hb:0<b)(hL:0<L)(hε:0<ε):
    ∀ᶠK:ℝ in atTop,∀H:ℝ,0<H→K^b/L≤H→selectionLoss m K≤H^ε:=by
  have H:=eventual_log_power_lt_rpow (2*((m:ℝ)+1)/Real.log 2*L^ε) 1 (b*ε) (by positivity)
  filter_upwards [H,eventually_ge_atTop (Real.exp 1)] with K hK hK1 H hH hHK
  have hK0:0<K:=(Real.exp_pos _).trans_le hK1
  have hLK:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK1
  have hLog:Real.log (2*K)≤2*Real.log K:=by
    rw [Real.log_mul (show (2:ℝ)≠0 by norm_num) hK0.ne']
    have H:=Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
    norm_num at H
    linarith
  have hA:selectionLoss m K≤2*((m:ℝ)+1)/Real.log 2*Real.log K:=by
    unfold selectionLoss
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    field_simp [Real.log_pos (by norm_num:1<(2:ℝ)) |>.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hLog (show 0≤(m:ℝ)+1 by positivity)]
  have hHp:K^(b*ε)/L^ε≤H^ε:=by
    have H:=Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hK0.le _) hL.le) hHK hε.le
    rwa [Real.div_rpow (Real.rpow_nonneg hK0.le _) hL.le,←Real.rpow_mul hK0.le] at H
  apply hA.trans
  apply le_trans _ hHp
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL ε)).mpr
  calc
    _=2*((m:ℝ)+1)/Real.log 2*L^ε*Real.log K:=by ring
    _≤K^(b*ε):=by simpa only [Real.rpow_one] using hK.le

theorem selection_mass_shrink {X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (E B₁ B₂:Set X)(hE:MeasurableSet E)(hB₁:MeasurableSet B₁)(hB₂:MeasurableSet B₂)
    (M P q:ℝ)(hM:0<M)(hP:0<P)(hq:0<q)(hMass:M/P≤μ.real E)
    (h1:μ.real B₁≤M/q)(h2:μ.real B₂≤M/q)(hPq:4*P≤q):
    M/(2*P)≤μ.real ((E\B₁)\B₂):=by
  have hM1:μ.real E-μ.real B₁≤μ.real (E\B₁):=by
    have H:=measureReal_union_le (μ:=μ) (E\B₁) B₁
    have H':μ.real E≤μ.real ((E\B₁)∪B₁):=measureReal_mono (by intro z hz;by_cases hz':z∈B₁ <;> simp [hz,hz'])
    linarith
  have hM2:μ.real (E\B₁)-μ.real B₂≤μ.real ((E\B₁)\B₂):=by
    have H:=measureReal_union_le (μ:=μ) ((E\B₁)\B₂) B₂
    have H':μ.real (E\B₁)≤μ.real (((E\B₁)\B₂)∪B₂):=measureReal_mono (by intro z hz;by_cases hz':z∈B₂ <;> simp [hz,hz'])
    linarith
  have H:M/q≤M/(4*P):=div_le_div_of_nonneg_left hM.le (by positivity) hPq
  have H':2*(M/q)≤M/(2*P):=by nlinarith only [H,show 2*(M/(4*P))=M/(2*P) by ring]
  have hHalf:M/P-M/(2*P)=M/(2*P):=by ring
  linarith only [hM1,hM2,hMass,h1,h2,H',hHalf]

end R532.CFJLZSelection

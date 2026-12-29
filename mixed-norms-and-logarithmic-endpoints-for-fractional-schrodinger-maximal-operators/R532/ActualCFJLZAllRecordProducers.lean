module
public import R532.ActualCFJLZBroadFixedParameters
public import R532.ActualCFJLZProp26Parameters

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def BroadFixedParameters.dim {D₀:ℝ}(P:BroadFixedParameters D₀)(j:ℕ):ℝ:=(j:ℝ)*(3/(2*(P.m:ℝ)))

theorem BroadFixedParameters.dim_pos {D₀:ℝ}(P:BroadFixedParameters D₀){j:ℕ}(hj:0<j):0<P.dim j:=by
  have hj':0<(j:ℝ):=by exact_mod_cast hj
  have hm:0<(P.m:ℝ):=by exact_mod_cast P.hm
  unfold BroadFixedParameters.dim;positivity

theorem BroadFixedParameters.dim_max {D₀:ℝ}(P:BroadFixedParameters D₀):P.dim P.m=3/2:=by
  unfold BroadFixedParameters.dim
  field_simp [show (P.m:ℝ)≠0 by exact_mod_cast P.hm.ne']

theorem BroadFixedParameters.dim_le {D₀:ℝ}(P:BroadFixedParameters D₀){j:ℕ}(hj:j≤P.m):P.dim j≤3/2:=by
  rw [←P.dim_max]
  unfold BroadFixedParameters.dim
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)

theorem BroadFixedParameters.dim_lt {D₀:ℝ}(P:BroadFixedParameters D₀){j:ℕ}(hj:j<P.m):P.dim j<3/2:=by
  rw [←P.dim_max]
  unfold BroadFixedParameters.dim
  have hm:0<(P.m:ℝ):=by exact_mod_cast P.hm
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hj) (by positivity)

theorem all_record_producers {D₀:ℝ}(hD₀:0<D₀)(hD₀':D₀<1/10)(P:BroadFixedParameters D₀)
    (L:ℕ)(hL:2≤L)(N:ℕ)(hN:20≤P.ω*N)
    (a D γ₁ b₁ Cb c V γ u bMax:ℝ)
    (ha:1<a)(ha':a<5/4)(hD:D₀≤D)(hγ₁:0<γ₁)(hγ₁s:γ₁<P.e/1000)
    (hb₁:0<b₁)(hCb:0≤Cb)(hc:0<c)(hV:0≤V)(hγ:0<γ)(hγs:γ≤1)
    (hu:0<u)(hus:u<P.v/10)(hbM:0<bMax)
    (Cphase Ctest:ℕ→ℝ)(hCphase:∀j,0≤Cphase j)(hCtest:∀j,0≤Ctest j)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)(hCV:Cphase 1≤V)
    (hBroad:ActualBroadBound a D γ₁ b₁ Cb Cphase Ctest c)
    (hInc:CFJLZAllIncidence V):
    ∃b p:ℝ,0<b∧b≤bMax∧b<1∧0<p∧
      ∀i:Fin P.m,∃Cparent:ℕ→ℝ,(∀j,0<Cparent j)∧
        RecordProducer L (P.dim (i.val+1)) P.b₀ P.ζ (4*(L:ℝ)^2) P.τ P.δ P.ω V N
          a D P.c₀ γ b u P.v p Cphase Cparent c:=by
  have hHier:=cfjlz_prop26_parameter_hierarchy P.b₀ P.τ γ γ₁ P.v u P.b₀_pos P.b₀_small P.hτ P.τ_small hγ hγ₁
    (by simpa only [P.he] using hγ₁s) P.hv (by simpa only [P.he] using P.v_small) hu hus
  dsimp only at hHier
  rw [←P.he,←P.hc₀] at hHier
  obtain ⟨ha₀,hc₀,he,he1,hγ₁a,hGap₁,hGap₂,hev,hv,hGap,
    η,η',θ,p,bmax,hη,hηsmall,hη',hηle,hηeq,hηa,hθ,hθs,hη'e,hηγ,hηu,hp,hps,hbmax,hbmax1,hbsmall⟩:=hHier
  have hη'4:η'∈Ioo (0:ℝ) (1/4):=⟨hη',by linarith [hηsmall.trans_le (min_le_left (γ/4) (u/20))]⟩
  have hη254:P.η25∈Ioo (0:ℝ) (1/4):=⟨P.hη25,P.η25_small⟩
  let b:=min (bmax/2) (min bMax (1/2))
  have hb:0<b:=lt_min (by positivity) (lt_min hbM (by norm_num))
  have hbM':b≤bMax:=(min_le_right _ _).trans (min_le_left _ _)
  have hb1:b<1:=lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hbsm:b≤bmax:=(min_le_left _ _).trans (by linarith)
  obtain ⟨δ1,c1,hδ1,hc1,hI1⟩:=hInc 1 (by norm_num) η' hη'4
  obtain ⟨mCover,hmCover⟩:=exists_nat_gt (1+V)
  refine ⟨b,p,hb,hbM',hb1,hp,?_⟩
  intro i
  let d:=P.dim (i.val+1)
  have hd:0<d:=P.dim_pos (by omega)
  have hd3:d≤3/2:=P.dim_le (by have:=i.isLt;omega)
  have hd2:d<2:=hd3.trans_lt (by norm_num)
  have hη25d:P.η25≤d/3:=by
    have H:1≤((i.val+1:ℕ):ℝ):=by exact_mod_cast (show 1 ≤ i.val+1 by omega)
    have hs:0≤3/(2*(P.m:ℝ)):=by positivity
    unfold d BroadFixedParameters.dim
    nlinarith only [P.η25_dim,mul_le_mul_of_nonneg_right H hs]
  have hDisc:0<9-2*(d/3)+P.δ-P.τ:=by linarith [P.τ_small,P.hδ]
  obtain ⟨δ25,c25,hδ25,hc25,hI25⟩:=hInc d ⟨hd,hd2⟩ P.η25 hη254
  obtain ⟨δd,cd,hδd,hcd,hId⟩:=hInc d ⟨hd,hd2⟩ η' hη'4
  let δm:=min (min δ1 δd) (min 1 (c/10))
  let cm:=min c1 cd
  have hδm:0<δm:=lt_min (lt_min hδ1 hδd) (lt_min (by norm_num) (by positivity))
  have hcm:0<cm:=lt_min hc1 hcd
  have hδm1:δm≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have hδmc:δm≤c/10:=(min_le_right _ _).trans (min_le_right _ _)
  have hSep:10*δm≤88*c/12:=by linarith
  have hI₁:CFJLZIncidenceUniform 1 η' V δm cm:=incidence_uniform_shrink hI1 ((min_le_left _ _).trans (min_le_left _ _)) (min_le_left _ _)
  have hI₂:CFJLZIncidenceUniform d η' V δm cm:=incidence_uniform_shrink hId ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
  let F:=max 1 (1/δm)
  have hF:1≤F:=le_max_left _ _
  have hFδ:1≤F*δm:=(div_le_iff₀ hδm).mp (le_max_right _ _)
  have hL0:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  have hCgrow:0<4*(L:ℝ)^2:=by positivity
  obtain ⟨Cp,hCp,hProd⟩:=cfjlz_prepare_records L hL d P.η25 P.τ P.δ P.ζ P.ω P.b₀ (4*(L:ℝ)^2) c V c25 δ25
    hd hd3 hη25d P.τ_η hDisc P.hGain P.hζ P.b₀_pos hCgrow hc hV P.ω_pos.le hc25 hδ25 hI25 N hN
    a D γ₁ b₁ P.e Cb ha ha' (by linarith) hγ₁ hγ₁a hb₁ he he1 hCb hGap₁ hGap₂
    Cphase Ctest hCphase hCtest hC₀ hC₁ hCV hBroad
    θ η η' δm cm P.v P.c₀ F mCover hη hη' hηle hηa hδm hδm1 hSep hθ
    (by unfold cfjlzA0 at hθs;exact hθs.trans (by nlinarith only [mul_pos (mul_pos P.b₀_pos P.hτ) (pow_pos hη' 3)]))
    hη'e hcm hF hFδ hmCover.le hI₁ hI₂ P.hτ hev (by linarith) (by linarith) γ b u p hηγ (hbsmall b hb hbsm) hηu hp hps
  exact ⟨Cp,hCp,hProd⟩

end R532.CFJLZSelection

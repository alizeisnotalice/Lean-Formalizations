module
public import R532.ActualCFJLZProp26Physical

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def cfjlzA0 (b₀ τ:ℝ):ℝ:=b₀*τ/4
def cfjlzC0 (b₀ τ:ℝ):ℝ:=b₀*τ/100000
def cfjlzE (b₀ τ:ℝ):ℝ:=cfjlzC0 b₀ τ/100

/-- The numerical parameter hierarchy in the published Prop2.6.
All actual strict margins survive the bounded physical L² scaling. -/
theorem cfjlz_prop26_parameter_hierarchy (b₀ τ γ γ₁ v u₀:ℝ)
    (hb₀:0<b₀)(hb₁:b₀ ≤ 1)(hτ:0<τ)(hτ1:τ ≤ 1)(hγ:0<γ)
    (hγ₁:0<γ₁)(hγ₁small:γ₁<cfjlzE b₀ τ/1000)
    (hv:0<v)(hvsmall:v<cfjlzE b₀ τ/100)
    (hu₀:0<u₀)(hu₀small:u₀<v/10):
    let a₀:=cfjlzA0 b₀ τ
    let c₀:=cfjlzC0 b₀ τ
    let e:=cfjlzE b₀ τ
    0<a₀ ∧ 0<c₀ ∧ 0<e ∧ e ≤ 1 ∧ 4*γ₁<1/2 ∧ 
      20<100*(1/2-4*γ₁) ∧ 100*(4*γ₁)<e ∧ 5*e+2*v ≤ 6*e ∧ v<13 ∧ 6*e+4*c₀<29*b₀*τ/120 ∧ 
      ∃η η' θ p bmax:ℝ,
        0<η ∧ η<min (γ/4) (u₀/20) ∧ 0<η' ∧ η' ≤ η ∧ η'=η*a₀/10 ∧ η' ≤ a₀*η ∧ 
        0<θ ∧ θ<a₀*η'^3/100 ∧ 2*η'<2*e ∧ η<γ ∧ η<u₀/4 ∧ 
        0<p ∧ p<θ*γ/η ∧ 0<bmax ∧ bmax ≤ 1 ∧ (∀b,0<b → b ≤ bmax → b<θ/η):=by
  dsimp
  let a₀:=cfjlzA0 b₀ τ
  let c₀:=cfjlzC0 b₀ τ
  let e:=cfjlzE b₀ τ
  have ha:0<a₀:=by unfold a₀ cfjlzA0;positivity
  have hc:0<c₀:=by unfold c₀ cfjlzC0;positivity
  have he:0<e:=by unfold e cfjlzE cfjlzC0;positivity
  have hMul:b₀*τ ≤ 1:=by nlinarith only [mul_le_mul hb₁ hτ1 hτ.le (by norm_num:0 ≤ (1:ℝ))]
  have ha1:a₀ ≤ 1/4:=by unfold a₀ cfjlzA0;linarith
  have hc1:c₀ ≤ 1/100000:=by unfold c₀ cfjlzC0;linarith
  have heq:e=c₀/100:=rfl
  have he1:e ≤ 1:=by linarith
  have hγs:γ₁<e/1000:=hγ₁small
  have hvs:v<e/100:=hvsmall
  refine ⟨ha,hc,he,he1,by linarith,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · unfold cfjlzE cfjlzC0
    nlinarith only [mul_pos hb₀ hτ]
  let η:=min (γ/8) (min (u₀/40) (e/4))
  have hη:0<η:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηγ:η ≤ γ/8:=min_le_left _ _
  have hηu:η ≤ u₀/40:=(min_le_right _ _).trans (min_le_left _ _)
  have hηe:η ≤ e/4:=(min_le_right _ _).trans (min_le_right _ _)
  let η':=η*a₀/10
  have hη':0<η':=by unfold η';positivity
  have hη'η:η' ≤ η:=by
    unfold η'
    nlinarith only [mul_le_mul_of_nonneg_left ha1 hη.le,hη]
  let θ:=a₀*η'^3/1000
  have hθ:0<θ:=by unfold θ;positivity
  let p:=θ*γ/(2*η)
  have hp:0<p:=by unfold p;positivity
  let bmax:=min (1/2) (θ/(3*η))
  have hbmax:0<bmax:=lt_min (by norm_num) (by positivity)
  refine ⟨η,η',θ,p,bmax,hη,lt_min (by linarith) (by linarith),hη',hη'η,rfl,?_,hθ,?_,by linarith,by linarith,by linarith,
     hp,?_,hbmax,(min_le_left _ _).trans (by norm_num),?_⟩
  · unfold η'
    linarith [mul_pos ha hη]
  · unfold θ
    linarith [mul_pos ha (pow_pos hη' 3)]
  · unfold p
    have H:0<θ*γ/η:=by positivity
    rw [show θ*γ/(2*η)= (θ*γ/η)/2 by ring]
    linarith
  · intro b hb hbl
    have H:b ≤ θ/(3*η):=hbl.trans (min_le_right _ _)
    have H':0<θ/η:=by positivity
    rw [show θ/(3*η)=(θ/η)/3 by ring] at H
    linarith

end R532.CFJLZSelection

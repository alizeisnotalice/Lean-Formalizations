module
public import Gap.Core.Replacement.Time
public import Gap.Moving.SmoothWeakChain
public import Gap.Moving.SmoothGraph

/-! # Green test for a rationally truncated mass -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

variable {g : Amb n → ℝ}

def weight (t P : ℝ) := 1/(1+scale (3/4) t P)^2
def fluxTest (t B : ℝ) (φ g : Amb n → ℝ) (z : Amb n) :=
  flux (scale (3/4) t (g z)) B (φ z)

theorem weight_smooth (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z) (ht : 0 < t) :
    ContDiff ℝ ∞ (fun z => weight t (g z)) :=
  contDiff_const.div ((contDiff_const.add (contDiff_const.mul hg)).pow 2)
    (fun z => (sq_pos_of_pos (add_pos zero_lt_one (pos_scale (3/4) ht (hp z)))).ne')

theorem fraction_smooth (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z) (ht : 0 < t) :
    ContDiff ℝ ∞ (fun z => fraction (scale (3/4) t (g z))) :=
  (contDiff_const.mul hg).div (contDiff_const.add (contDiff_const.mul hg))
    (fun z => (add_pos zero_lt_one (pos_scale (3/4) ht (hp z))).ne')

theorem weight_grad (hg : ContDiff ℝ ∞ g) (ht : 0 < t) (hx : 0 < g x) :
    gradS (fun z => weight t (g z)) x =
      (-2*t^(3/4:ℝ)/(1+scale (3/4) t (g x))^3) • gradS g x := by
  apply grad_comp (φ := weight t) hg
  have hr := pos_scale (3/4) ht hx
  have hd := ((((hasDerivAt_id' (g x)).const_mul (t ^ (3/4:ℝ))).const_add 1).pow 2)
  convert (hasDerivAt_const (g x) (1:ℝ)).div hd
    (show (1+scale (3/4) t (g x))^2 ≠ 0 from (by positivity)) using 1
  · rfl
  · simp only [Nat.cast_ofNat,scale,Nat.reduceSub,pow_one,Pi.pow_apply] at *
    field_simp
    ring

theorem fraction_grad (hg : ContDiff ℝ ∞ g) (ht : 0 < t) (hx : 0 < g x) :
    gradS (fun z => fraction (scale (3/4) t (g z))) x =
      (response (scale (3/4) t (g x))/g x) • gradS g x := by
  apply grad_comp (φ := fun a => fraction (scale (3/4) t a)) hg
  have hs : HasDerivAt (scale (3/4) t) (t^(3/4:ℝ)) (g x) := by
    simpa using! (hasDerivAt_id' (g x)).const_mul (t ^ (3/4:ℝ))
  convert fraction_dt (pos_scale (3/4) ht hx) hs using 1
  unfold response scale
  field_simp

theorem fluxTest_eq (t B : ℝ) (φ g : Amb n → ℝ) :
    fluxTest t B φ g = φ*(fun z => weight t (g z)) +
      (3*B) • (fun z => fraction (scale (3/4) t (g z))) := by
  funext z
  simp [fluxTest,flux,weight]
  ring

theorem flux_smooth (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (B : ℝ) : ContDiff ℝ ∞ (fluxTest t B φ g) := by
  rw [fluxTest_eq]
  exact (hφ.mul (weight_smooth hg hp ht)).add ((fraction_smooth hg hp ht).const_smul (3*B))

theorem flux_pair (hg : ContDiff ℝ ∞ g) (hp : ∀ z, 0 < g z) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (B : ℝ) (x : Amb n) :
    let r := scale (3/4) t (g x)
    ⟪gradS g x,gradS (fluxTest t B φ g) x⟫_ℝ =
      weight t (g x)*⟪gradS g x,gradS φ x⟫_ℝ -
        2*φ x*t^(3/4:ℝ)/(1+r)^3*‖gradS g x‖^2 +
        3*B*response r*(‖gradS g x‖^2 / g x) := by
  have hw := weight_smooth hg hp ht
  have hb := fraction_smooth hg hp ht
  have he : gradS (φ*(fun z => weight t (g z))) x =
      weight t (g x) • gradS φ x + φ x • gradS (fun z => weight t (g z)) x := by
    unfold gradS
    rw [Moving.ambient_gradient_mul (hφ.differentiable (by simp)) (hw.differentiable (by simp)),
      map_add,map_smul,map_smul]
  dsimp only
  have hc : ContDiff ℝ ∞ ((3*B) • (fun z => fraction (scale (3/4) t (g z)))) := hb.const_smul (3*B)
  rw [fluxTest_eq,Moving.gradS_add (f := φ*(fun z => weight t (g z))) (hφ.mul hw) hc,Pi.add_apply,
    Moving.gradS_smul _ hb,Pi.smul_apply,he,weight_grad hg ht (hp x),fraction_grad hg ht (hp x)]
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

end YauGap.Replacement

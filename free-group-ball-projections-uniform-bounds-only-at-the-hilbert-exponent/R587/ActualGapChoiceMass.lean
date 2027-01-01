module
public import R587.ActualGapChoiceConvolution
public import R587.ActualPaperFiniteCornerLaw
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped ENNReal CStarAlgebra ComplexOrder
open Set
variable {n k:ℕ}

def paperGapMassScale (k:ℕ)(b:Bool):ℝ:=
  if b then (1-1/(k:ℝ))/(k:ℝ) else 1/(k:ℝ)

theorem paperGapMassScale_pos (D:SmallRadialProjection k)(b:Bool):0<paperGapMassScale k b:=by
  cases b
  · exact div_pos zero_lt_one D.k_pos
  · exact div_pos (gapCenteredNormalizer_pos D) D.k_pos

theorem paperGap_single_weight (D:SmallRadialProjection k)(b:Bool)(g:FreeRankTwo):
    ‖(if b then D.centered else D.Q) deltaIdentity g‖^2=
      paperGapMassScale k b*gapLawReal D b g:=by
  cases b
  · change ‖D.Q deltaIdentity g‖^2=(1/(k:ℝ))*((k:ℝ)*‖D.Q deltaIdentity g‖^2)
    field_simp [D.k_pos.ne']
  · change ‖D.centered deltaIdentity g‖^2=((1-1/(k:ℝ))/(k:ℝ))*
      ((k:ℝ)/(1-1/(k:ℝ))*‖D.centered deltaIdentity g‖^2)
    have H:(2:ℝ)≤k:=by exact_mod_cast D.k_ge
    field_simp [D.k_pos.ne',(gapCenteredNormalizer_pos D).ne',show (k:ℝ)-1≠0 by linarith]

def GapChoice.weight (D:SmallRadialProjection k){w:List (Fin n×Bool)}{b:Bool}:GapChoice n w b→ℝ
  | .last g _=>gapLawReal D b g
  | .next g _ T=>gapLawReal D b g*T.weight D

def gapChoiceMassScale (k:ℕ):(w:List (Fin n×Bool))→Bool→ℝ
  | [],b=>paperGapMassScale k b
  | a::w,b=>paperGapMassScale k b*gapChoiceMassScale k w (nextGapFlag a w)

theorem gapChoiceMassScale_pos (D:SmallRadialProjection k)(w:List (Fin n×Bool))(b:Bool):
    0<gapChoiceMassScale k w b:=by
  induction w generalizing b with
  | nil=>exact paperGapMassScale_pos D b
  | cons a w ih=>exact mul_pos (paperGapMassScale_pos D b) (ih _)

theorem gapChoiceFactor_sq_mass (D:SmallRadialProjection k){w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    ‖groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w b)‖^2=
      gapChoiceMassScale k w b*C.weight D:=by
  rw [gapChoiceFactor_coeff]
  induction C with
  | last g h=>exact paperGap_single_weight D _ _
  | @next a w b g hg C ih=>
    rw [GapChoice.coefficient,norm_mul,mul_pow,paperGap_single_weight,ih,GapChoice.weight,gapChoiceMassScale]
    ring

/-- Each selected gap has the exact squared Fourier probability of Q or
its centered version, with the deterministic normalizer separated out.
This is an equality of actual coefficients of the bounded VN operator. -/
theorem gapChoiceFactor_normalized_weight (D:SmallRadialProjection k){w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    ‖groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w b)‖^2/gapChoiceMassScale k w b=C.weight D:=by
  rw [gapChoiceFactor_sq_mass,mul_comm,mul_div_cancel_right₀ _ (gapChoiceMassScale_pos D w b).ne']

end PaperGenerator
end R587

module
public import R532.Gliding.EndpointPhaseSum

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideRealCenters (B h:ℝ):Finset ℤ:=(glideCenters B h).filter (fun n=>|h*(n:ℝ)|≤B)
def glideInsideCenters (B h l r:ℝ):Finset ℤ:=(glideRealCenters B h).filter (fun n=>l≤h*(n:ℝ) ∧ h*((n:ℝ)+1)≤r)
def glideCellTransport (h:ℝ)(n:ℤ)(E:Set ℝ):Set ℝ:=(fun x:ℝ=>x/h-(n:ℝ))⁻¹' E
def glideHalfCell (h:ℝ)(n:ℤ):Set ℝ:=glideCellTransport h n (Set.Icc (1/4:ℝ) (3/4))
def glideGoodHalfCells (B h:ℝ)(E:ℤ→Set ℝ):Set ℝ:=
  ⋃ n∈glideRealCenters B h,glideCellTransport h n ((Set.Icc (1/4:ℝ) (3/4))\E n)

theorem glideRealCenters_mem {B h:ℝ}(hB:1≤B)(hh:0<h){n:ℤ}:
    n∈glideRealCenters B h↔|h*(n:ℝ)|≤B:=by
  unfold glideRealCenters
  rw [Finset.mem_filter,glideCenters_mem hB hh]
  constructor
  · exact And.right
  · intro h;exact ⟨by linarith,h⟩

theorem glideRealCenters_card {B h:ℝ}(hB:1≤B)(hh:0<h)(hh₁:h≤1):
    h*(glideRealCenters B h).card≤4*(B+1):=by
  have H:((glideRealCenters B h).card:ℝ)≤(glideCenters B h).card:=by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  linarith [mul_le_mul_of_nonneg_left H hh.le,glideCenters_card hB hh]

theorem glideCellTransport_volume {h:ℝ}(hh:0<h)(n:ℤ)(E:Set ℝ):
    volume (glideCellTransport h n E)=ENNReal.ofReal h*volume E:=by
  unfold glideCellTransport
  rw [show (fun x:ℝ=>x/h-(n:ℝ))=(fun x:ℝ=>x+(-(n:ℝ)))∘(fun x:ℝ=>h⁻¹*x) by funext x;unfold Function.comp;ring,
    Set.preimage_comp,Real.volume_preimage_mul_left (inv_ne_zero hh.ne'),inv_inv,abs_of_pos hh,measure_preimage_add_right]

theorem glideCellTransport_measurable (h:ℝ)(n:ℤ){E:Set ℝ}(hE:MeasurableSet E):
    MeasurableSet (glideCellTransport h n E):=hE.preimage (by fun_prop)

theorem glideHalfCell_eq {h:ℝ}(hh:0<h)(n:ℤ):
    glideHalfCell h n=Set.Icc (h*((n:ℝ)+1/4)) (h*((n:ℝ)+3/4)):=by
  ext x
  change x/h-(n:ℝ)∈Set.Icc (1/4:ℝ) (3/4)↔x∈Set.Icc _ _
  rw [Set.mem_Icc,Set.mem_Icc]
  constructor
  · intro H
    have HL:(n:ℝ)+1/4≤x/h:=by linarith [H.1]
    have HR:x/h≤(n:ℝ)+3/4:=by linarith [H.2]
    exact ⟨by linarith [(le_div_iff₀ hh).mp HL],by linarith [(div_le_iff₀ hh).mp HR]⟩
  · intro H
    exact ⟨by have H':(n:ℝ)+1/4≤x/h:=(le_div_iff₀ hh).mpr (by linarith [H.1]);linarith,
      by have H':x/h≤(n:ℝ)+3/4:=(div_le_iff₀ hh).mpr (by linarith [H.2]);linarith⟩

theorem glideHalfCell_volume {h:ℝ}(hh:0<h)(n:ℤ):volume (glideHalfCell h n)=ENNReal.ofReal (h/2):=by
  rw [glideHalfCell_eq hh,Real.volume_Icc]
  congr 1;ring

theorem glideHalfCell_disjoint {h:ℝ}(hh:0<h){i j:ℤ}(hij:i≠j):Disjoint (glideHalfCell h i) (glideHalfCell h j):=by
  rw [glideHalfCell_eq hh,glideHalfCell_eq hh,Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · have H:(i:ℝ)+1≤(j:ℝ):=by exact_mod_cast (show i+1 ≤ j by omega)
    have H':h*((i:ℝ)+3/4)<h*((j:ℝ)+1/4):=mul_lt_mul_of_pos_left (by linarith) hh
    exact (not_lt_of_ge (hj.1.trans hi.2)) H'
  · have H:(j:ℝ)+1≤(i:ℝ):=by exact_mod_cast (show j+1 ≤ i by omega)
    have H':h*((j:ℝ)+3/4)<h*((i:ℝ)+1/4):=mul_lt_mul_of_pos_left (by linarith) hh
    exact (not_lt_of_ge (hi.1.trans hj.2)) H'

theorem glideInside_half_subset {B h l r:ℝ}(hh:0<h){n:ℤ}(hn:n∈glideInsideCenters B h l r):
    glideHalfCell h n⊆Set.Icc l r:=by
  have H: l≤h*(n:ℝ) ∧ h*((n:ℝ)+1)≤r:=(Finset.mem_filter.mp hn).2
  rw [glideHalfCell_eq hh]
  exact Set.Icc_subset_Icc (by linarith [H.1,hh]) (by linarith [H.2,hh])

theorem glideInside_cover {B h l r:ℝ}(hB:1≤B)(hh:0<h)(hl:-B≤l)(hr:r≤B):
    Set.Icc (l+h) (r-h)⊆⋃n∈glideInsideCenters B h l r,Set.Icc (h*(n:ℝ)) (h*((n:ℝ)+1)):=by
  intro x hx
  let n:ℤ:=⌊x/h⌋
  have hL: (n:ℝ)≤x/h:=Int.floor_le _
  have hR:x/h<(n:ℝ)+1:=Int.lt_floor_add_one _
  have hL':h*(n:ℝ)≤x:=by linarith [(le_div_iff₀ hh).mp hL]
  have hR':x<h*((n:ℝ)+1):=by linarith [(div_lt_iff₀ hh).mp hR]
  have hCell:l≤h*(n:ℝ) ∧ h*((n:ℝ)+1)≤r:=by
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hn:n∈glideRealCenters B h:=(glideRealCenters_mem hB hh).mpr (abs_le.mpr ⟨by linarith [hCell.1],by linarith [hCell.2]⟩)
  exact Set.mem_iUnion₂.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,hCell⟩,⟨hL',hR'.le⟩⟩

theorem glideInside_count {B h l r:ℝ}(hB:1≤B)(hh:0<h)(hl:-B≤l)(hr:r≤B):
    r-l-2*h≤h*(glideInsideCenters B h l r).card:=by
  have H:=measure_mono (μ:=volume) (glideInside_cover hB hh hl hr)
  have H':volume (⋃n∈glideInsideCenters B h l r,Set.Icc (h*(n:ℝ)) (h*((n:ℝ)+1)))≤
    ∑n∈glideInsideCenters B h l r,volume (Set.Icc (h*(n:ℝ)) (h*((n:ℝ)+1))):=measure_biUnion_finset_le _ _
  have H'' := H.trans H'
  simp only [Real.volume_Icc,show ∀n:ℤ,h*((n:ℝ)+1)-h*(n:ℝ)=h by intro n;ring,Finset.sum_const,nsmul_eq_mul] at H''
  rw [show r-h-(l+h)=r-l-2*h by ring,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at H''
  have Hreal: r-l-2*h≤(glideInsideCenters B h l r).card*h:=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H''
  linarith

end
end R532

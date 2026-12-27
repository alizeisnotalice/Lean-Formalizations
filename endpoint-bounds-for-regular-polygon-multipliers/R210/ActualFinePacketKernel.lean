module

public import R210.ActualTranslateSchwartz
public import R210.StrongCurvature
public import R210.ActualAnnularReceiver
public import R210.ActualPairExpansion

/-! ## R210.ActualRefinedPairs -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2400000
lemma ArcCells.pair_separation_square {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0≤δ) (hC:0≤C) {z x y x' y':Plane} {i j k l:Fin M}
    (hx:x∈E.cell i) (hy:y∈E.cell j) (hx':x'∈E.cell k) (hy':y'∈E.cell l)
    (h:x+y=z) (h':x'+y'=z):
    |(|x 0-y 0|)^2/4-(|x' 0-y' 0|)^2/4|≤4*C*δ^2:=by
  let s:=z 0/2
  let v:=|x 0-y 0|/2
  let v':=|x' 0-y' 0|/2
  have h0:x 0+y 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h
  have h1:x 1+y 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h
  have h0':x' 0+y' 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h'
  have h1':x' 1+y' 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h'
  have Hside:(x 0=s+v∧y 0=s-v)∨(x 0=s-v∧y 0=s+v):=by
    by_cases h:y 0≤x 0
    · left;unfold s v;rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v;rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have Hside':(x' 0=s+v'∧y' 0=s-v')∨(x' 0=s-v'∧y' 0=s+v'):=by
    by_cases h:y' 0≤x' 0
    · left;unfold s v';rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v';rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have hh (a b:Plane) (ha:|a 1-R210.upperArc (a 0)|≤C*δ^2)
      (hb:|b 1-R210.upperArc (b 0)|≤C*δ^2) (h:b 1+a 1=z 1):
      |R210.upperArc (a 0)+R210.upperArc (b 0)-z 1|≤(2*C)*δ^2:=by
    rw [←h,show R210.upperArc (a 0)+R210.upperArc (b 0)-(b 1+a 1)=
      -(a 1-R210.upperArc (a 0))-(b 1-R210.upperArc (b 0)) by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg];linarith)
  have hA:=hh x y (E.hCell _ _ hx).2 (E.hCell _ _ hy).2 (by linarith)
  have hA':=hh x' y' (E.hCell _ _ hx').2 (E.hCell _ _ hy').2 (by linarith)
  have hv:0≤v:=by unfold v;positivity
  have hv':0≤v':=by unfold v';positivity
  have hvbound:|v^2-v'^2|≤4*C*δ^2:=by
    have H:=R210.arc_curvature_overlap_sq (s:=s) (v:=v) (v':=v') (ζ₂:=z 1) (C:=2*C) (δ:=δ) hv hv' (by positivity) hδ
    have A:(s+v)^2<1∧(s-v)^2<1∧ |R210.upperArc (s+v)+R210.upperArc (s-v)-z 1|≤2*C*δ^2:=by
      rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx,by rw [←hb];exact E.x_sq hy,by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy,by rw [←ha];exact E.x_sq hx,by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA⟩
    have A':(s+v')^2<1∧(s-v')^2<1∧ |R210.upperArc (s+v')+R210.upperArc (s-v')-z 1|≤2*C*δ^2:=by
      rcases Hside' with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact E.x_sq hx',by rw [←hb];exact E.x_sq hy',by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact E.x_sq hy',by rw [←ha];exact E.x_sq hx',by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA'⟩
    convert H A.1 A.2.1 A'.1 A'.2.1 A.2.2 A'.2.2 using 2 <;> ring
  convert hvbound using 2 <;> unfold v v' <;> ring

lemma ArcCells.pair_positions_sep {M:ℕ} {δ b B C:ℝ} (E:ArcCells M δ b B C)
    (hδ:0≤δ) (hC:0≤C) {z x y x' y':Plane} {i j k l:Fin M}
    (hx:x∈E.cell i) (hy:y∈E.cell j) (hx':x'∈E.cell k) (hy':y'∈E.cell l)
    (h:x+y=z) (h':x'+y'=z) {S:ℝ} (hS:0<S) (hSep:S≤|x 0-y 0|):
    (|x 0-x' 0|≤(8*C*δ^2/S) ∧ |y 0-y' 0|≤(8*C*δ^2/S)) ∨
      (|x 0-y' 0|≤(8*C*δ^2/S) ∧ |y 0-x' 0|≤(8*C*δ^2/S)):=by
  let s:=z 0/2
  let v:=|x 0-y 0|/2
  let v':=|x' 0-y' 0|/2
  have h0:x 0+y 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h
  have h1:x 1+y 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h
  have h0':x' 0+y' 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h'
  have h1':x' 1+y' 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h'
  have Hside:(x 0=s+v∧y 0=s-v)∨(x 0=s-v∧y 0=s+v):=by
    by_cases h:y 0≤x 0
    · left;unfold s v;rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v;rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have Hside':(x' 0=s+v'∧y' 0=s-v')∨(x' 0=s-v'∧y' 0=s+v'):=by
    by_cases h:y' 0≤x' 0
    · left;unfold s v';rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v';rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have hh (a b:Plane) (ha:|a 1-R210.upperArc (a 0)|≤C*δ^2)
      (hb:|b 1-R210.upperArc (b 0)|≤C*δ^2) (h:b 1+a 1=z 1):
      |R210.upperArc (a 0)+R210.upperArc (b 0)-z 1|≤(2*C)*δ^2:=by
    rw [←h,show R210.upperArc (a 0)+R210.upperArc (b 0)-(b 1+a 1)=
      -(a 1-R210.upperArc (a 0))-(b 1-R210.upperArc (b 0)) by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg];linarith)
  have hA:=hh x y (E.hCell _ _ hx).2 (E.hCell _ _ hy).2 (by linarith)
  have hA':=hh x' y' (E.hCell _ _ hx').2 (E.hCell _ _ hy').2 (by linarith)
  have hv:0≤v:=by unfold v;positivity
  have hv':0≤v':=by unfold v';positivity
  have hvbound:|v-v'|≤8*C*δ^2/S:=by
    have H:=E.pair_separation_square hδ hC hx hy hx' hy' h h'
    have he:|v^2-v'^2|≤4*C*δ^2:=by
      convert H using 2 <;> unfold v v' <;> ring
    rw [show v^2-v'^2=(v-v')*(v+v') by ring,abs_mul,abs_of_nonneg (add_nonneg hv hv')] at he
    have hS':S/2≤v+v':=by unfold v;linarith
    have H':|v-v'| * (S/2)≤4*C*δ^2:=(mul_le_mul_of_nonneg_left hS' (abs_nonneg _)).trans he
    apply (le_div_iff₀ hS).mpr
    nlinarith
  have hPlus:|s+v-(s+v')|≤(8*C*δ^2/S):=by
    rw [show s+v-(s+v')=v-v' by ring];exact hvbound
  have hMinus:|s-v-(s-v')|≤(8*C*δ^2/S):=by
    rw [show s-v-(s-v')= -(v-v') by ring,abs_neg];exact hvbound
  rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases Hside' with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩

end
end R210.Actual

end

/-! ## R210.ActualRawArcPairs -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2400000
lemma raw_pair_separation_square {δ C:ℝ} (hδ:0≤δ) (hC:0≤C) {z x y x' y':Plane}
    (hx:(x 0)^2<1) (hy:(y 0)^2<1) (hx':(x' 0)^2<1) (hy':(y' 0)^2<1)
    (hxa:|x 1-R210.upperArc (x 0)|≤C*δ^2) (hya:|y 1-R210.upperArc (y 0)|≤C*δ^2)
    (hxa':|x' 1-R210.upperArc (x' 0)|≤C*δ^2) (hya':|y' 1-R210.upperArc (y' 0)|≤C*δ^2)
    (h:x+y=z) (h':x'+y'=z):
    |(|x 0-y 0|)^2/4-(|x' 0-y' 0|)^2/4|≤4*C*δ^2:=by
  let s:=z 0/2
  let v:=|x 0-y 0|/2
  let v':=|x' 0-y' 0|/2
  have h0:x 0+y 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h
  have h1:x 1+y 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h
  have h0':x' 0+y' 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h'
  have h1':x' 1+y' 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h'
  have Hside:(x 0=s+v∧y 0=s-v)∨(x 0=s-v∧y 0=s+v):=by
    by_cases h:y 0≤x 0
    · left;unfold s v;rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v;rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have Hside':(x' 0=s+v'∧y' 0=s-v')∨(x' 0=s-v'∧y' 0=s+v'):=by
    by_cases h:y' 0≤x' 0
    · left;unfold s v';rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v';rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have hh (a b:Plane) (ha:|a 1-R210.upperArc (a 0)|≤C*δ^2)
      (hb:|b 1-R210.upperArc (b 0)|≤C*δ^2) (h:b 1+a 1=z 1):
      |R210.upperArc (a 0)+R210.upperArc (b 0)-z 1|≤(2*C)*δ^2:=by
    rw [←h,show R210.upperArc (a 0)+R210.upperArc (b 0)-(b 1+a 1)=
      -(a 1-R210.upperArc (a 0))-(b 1-R210.upperArc (b 0)) by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg];linarith)
  have hA:=hh x y hxa hya (by linarith)
  have hA':=hh x' y' hxa' hya' (by linarith)
  have hv:0≤v:=by unfold v;positivity
  have hv':0≤v':=by unfold v';positivity
  have hvbound:|v^2-v'^2|≤4*C*δ^2:=by
    have H:=R210.arc_curvature_overlap_sq (s:=s) (v:=v) (v':=v') (ζ₂:=z 1) (C:=2*C) (δ:=δ) hv hv' (by positivity) hδ
    have A:(s+v)^2<1∧(s-v)^2<1∧ |R210.upperArc (s+v)+R210.upperArc (s-v)-z 1|≤2*C*δ^2:=by
      rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact hx,by rw [←hb];exact hy,by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact hy,by rw [←ha];exact hx,by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA⟩
    have A':(s+v')^2<1∧(s-v')^2<1∧ |R210.upperArc (s+v')+R210.upperArc (s-v')-z 1|≤2*C*δ^2:=by
      rcases Hside' with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨by rw [←ha];exact hx',by rw [←hb];exact hy',by rwa [←ha,←hb]⟩
      · exact ⟨by rw [←hb];exact hy',by rw [←ha];exact hx',by rw [←ha,←hb,add_comm (R210.upperArc _)];exact hA'⟩
    convert H A.1 A.2.1 A'.1 A'.2.1 A.2.2 A'.2.2 using 2 <;> ring
  convert hvbound using 2 <;> unfold v v' <;> ring

lemma raw_pair_positions_from_square {W:ℝ} {z x y x' y':Plane}
    (hW:0≤W)
    (hSep:|(|x 0-y 0|/2)-(|x' 0-y' 0|/2)|≤W)
    (h:x+y=z) (h':x'+y'=z):
    (|x 0-x' 0|≤W ∧ |y 0-y' 0|≤W) ∨
    (|x 0-y' 0|≤W ∧ |y 0-x' 0|≤W):=by
  let s:=z 0/2
  let v:=|x 0-y 0|/2
  let v':=|x' 0-y' 0|/2
  have h0:x 0+y 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h
  have h1:x 1+y 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h
  have h0':x' 0+y' 0=z 0:=congrArg (fun ξ:Plane=>ξ 0) h'
  have h1':x' 1+y' 1=z 1:=congrArg (fun ξ:Plane=>ξ 1) h'
  have Hside:(x 0=s+v∧y 0=s-v)∨(x 0=s-v∧y 0=s+v):=by
    by_cases h:y 0≤x 0
    · left;unfold s v;rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v;rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have Hside':(x' 0=s+v'∧y' 0=s-v')∨(x' 0=s-v'∧y' 0=s+v'):=by
    by_cases h:y' 0≤x' 0
    · left;unfold s v';rw [abs_of_nonneg (by linarith)];constructor <;> linarith
    · right;unfold s v';rw [abs_of_nonpos (by linarith)];constructor <;> linarith
  have hvbound:|v-v'|≤W:=hSep
  have hPlus:|s+v-(s+v')|≤W:=by
    rw [show s+v-(s+v')=v-v' by ring];exact hvbound
  have hMinus:|s-v-(s-v')|≤W:=by
    rw [show s-v-(s-v')= -(v-v') by ring,abs_neg];exact hvbound
  rcases Hside with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases Hside' with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hPlus,hMinus⟩
  · right;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩
  · left;rw [ha,hb,ha',hb'];exact ⟨hMinus,hPlus⟩

end
end R210.Actual

end

/-! ## R210.ActualMultiscaleCount -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 3000000

def dyadicD (m:ℕ):ℝ:=2^m
def dyadicH (δ:ℝ) (m:ℕ):ℝ:=δ/dyadicD m
lemma dyadicD_pos (m:ℕ):0<dyadicD m:=pow_pos (by norm_num) _
lemma dyadicD_one (m:ℕ):1≤dyadicD m:=one_le_pow₀ (show (1:ℝ)≤2 by norm_num)
lemma dyadicH_pos {δ:ℝ} (hδ:0<δ) (m:ℕ):0<dyadicH δ m:=div_pos hδ (dyadicD_pos m)

/-- One genuine scale of fine separated arc packets, counted without a
width/thickness loss. Inactive padded cells may have arbitrary centers. -/
theorem multiscale_single_count {I:Type*} [Fintype I] {δ C:ℝ} (hδ:0<δ) (hC:0≤C)
    (m:ℕ) (cell:I → Set Plane) (r:I → ℝ) (good:I → I → Prop)
    (hCell:∀ i x,x∈cell i → (x 0)^2<1∧|x 1-R210.upperArc (x 0)|≤C*δ^2∧|r i-x 0|≤dyadicH δ m)
    (hSep:∀ i j,i≠j → (cell i).Nonempty → (cell j).Nonempty → dyadicH δ m≤|r i-r j|)
    (hGood:∀ i j x y,good i j → x∈cell i → y∈cell j → (2 ≤ m) → dyadicD m*δ/2≤|x 0-y 0|)
    (z:Plane):
    ((univ.filter fun ij:I×I=>good ij.1 ij.2∧z∈cell ij.1+cell ij.2).card:ℝ)≤
      2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2:=by
  let T:=univ.filter fun ij:I×I=>good ij.1 ij.2∧z∈cell ij.1+cell ij.2
  let h:=dyadicH δ m
  let K:=1+16*C+2*Real.sqrt (4*C)
  let W:=K*h
  have hh:0<h:=dyadicH_pos hδ m
  have hK0:0≤K:=by dsimp [K];positivity
  have hW:0≤W:=mul_nonneg hK0 hh.le
  by_cases hEmpty:T.Nonempty
  · obtain ⟨ij,hij⟩:=hEmpty
    obtain ⟨gij,hz⟩:=(mem_filter.mp hij).2
    obtain ⟨x,hx,y,hy,hxy⟩:=hz
    let U:=univ.filter (fun i:I=>(cell i).Nonempty∧|r i-x 0|≤W)
    let V:=univ.filter (fun i:I=>(cell i).Nonempty∧|r i-y 0|≤W)
    have hU:(U.card:ℝ)≤1+2*K:=by
      have H:=separated_window_card U r hh hW (fun i hi j hj hh=>hSep i j hh (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1)
        (fun i hi=>(mem_filter.mp hi).2.2)
      apply (mul_le_mul_iff_of_pos_right hh).mp
      exact H.trans_eq (by unfold W;ring)
    have hV:(V.card:ℝ)≤1+2*K:=by
      have H:=separated_window_card V r hh hW (fun i hi j hj hh=>hSep i j hh (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1)
        (fun i hi=>(mem_filter.mp hi).2.2)
      apply (mul_le_mul_iff_of_pos_right hh).mp
      exact H.trans_eq (by unfold W;ring)
    have hSub:T⊆U×ˢV∪V×ˢU:=by
      intro kl hkl
      obtain ⟨gkl,hz'⟩:=(mem_filter.mp hkl).2
      obtain ⟨x',hx',y',hy',hxy'⟩:=hz'
      have HS:=raw_pair_separation_square hδ.le hC (hCell _ _ hx).1 (hCell _ _ hy).1 (hCell _ _ hx').1 (hCell _ _ hy').1
        (hCell _ _ hx).2.1 (hCell _ _ hy).2.1 (hCell _ _ hx').2.1 (hCell _ _ hy').2.1 hxy hxy'
      let v:=|x 0-y 0|/2
      let v':=|x' 0-y' 0|/2
      have hv:0≤v:=by unfold v;positivity
      have hv':0≤v':=by unfold v';positivity
      have HS':|v^2-v'^2|≤4*C*δ^2:=by convert HS using 2 <;> unfold v v' <;> ring
      have hDist:|v-v'|≤(K-1)*h:=by
        by_cases hm:2 ≤ m
        · have Hlower:dyadicD m*δ/4≤v+v':=by
            have H:=hGood _ _ _ _ gij hx hy hm
            unfold v v';linarith [abs_nonneg (x' 0-y' 0)]
          rw [show v^2-v'^2=(v-v')*(v+v') by ring,abs_mul,abs_of_nonneg (add_nonneg hv hv')] at HS'
          have H:= (mul_le_mul_of_nonneg_left Hlower (abs_nonneg (v-v'))).trans HS'
          have hDp:=dyadicD_pos m
          have H1:|v-v'|≤16*C*h:=by
            apply le_of_mul_le_mul_right (a:=dyadicD m*δ/4) _ (by positivity)
            refine H.trans_eq ?_
            unfold h dyadicH;field_simp [hDp.ne'];ring
          exact H1.trans (mul_le_mul_of_nonneg_right (by unfold K;linarith [Real.sqrt_nonneg (4*C)]) hh.le)
        · have hD:dyadicD m≤2:=by interval_cases m <;> norm_num [dyadicD]
          have H:=R210.sq_abs_sub_le_abs_sq_sub hv hv'
          have H1:=Real.sqrt_le_sqrt (H.trans HS')
          rw [Real.sqrt_sq (abs_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq hδ.le] at H1
          have H2:Real.sqrt (4*C)*δ≤2*Real.sqrt (4*C)*h:=by
            have hE:h*dyadicD m=δ:=div_mul_cancel₀ _ (dyadicD_pos m).ne'
            rw [←hE]
            nlinarith [mul_nonneg (Real.sqrt_nonneg (4*C)) (mul_nonneg hh.le (sub_nonneg.mpr hD))]
          exact H1.trans (H2.trans (mul_le_mul_of_nonneg_right (by unfold K;linarith) hh.le))
      have H:=raw_pair_positions_from_square (mul_nonneg (show 0≤K-1 by unfold K;linarith [Real.sqrt_nonneg (4*C)]) hh.le) hDist hxy hxy'
      have HC (i:I) {p:Plane} (hp:p∈cell i) {a:ℝ} (H:|p 0-a|≤(K-1)*h):|r i-a|≤W:=
        (abs_sub_le _ _ _).trans ((add_le_add (hCell i p hp).2.2 H).trans_eq (by unfold W;ring))
      rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
      · apply mem_union.mpr;left
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,⟨⟨x',hx'⟩,HC _ hx' (by rwa [abs_sub_comm])⟩⟩,
          mem_filter.mpr ⟨mem_univ _,⟨⟨y',hy'⟩,HC _ hy' (by rwa [abs_sub_comm])⟩⟩⟩
      · apply mem_union.mpr;right
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,⟨⟨x',hx'⟩,HC _ hx' (by rwa [abs_sub_comm])⟩⟩,
          mem_filter.mpr ⟨mem_univ _,⟨⟨y',hy'⟩,HC _ hy' (by rwa [abs_sub_comm])⟩⟩⟩
    have hCard:T.card≤(U×ˢV).card+(V×ˢU).card:=(Finset.card_le_card hSub).trans (card_union_le _ _)
    rw [card_product,card_product] at hCard
    have hR:(T.card:ℝ)≤(U.card:ℝ)*(V.card:ℝ)+(V.card:ℝ)*(U.card:ℝ):=by exact_mod_cast hCard
    have HM:=mul_le_mul hU hV (Nat.cast_nonneg _) (by positivity:0≤1+2*K)
    change (T.card:ℝ)≤2*(1+2*K)^2
    nlinarith
  · have H:T=∅:=not_nonempty_iff_eq_empty.mp hEmpty
    change (T.card:ℝ)≤_
    rw [H,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R210.Actual

end

/-! ## R210.ActualMultiscaleAll -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2800000

lemma dyadic_scale_close {δ C:ℝ} (hδ:0<δ) (hC:0≤C) {L m n:ℕ} (hL:2≤L)
    (hLC:64*(1+C)≤dyadicD L^2) {u v:ℝ}
    (hu:0≤u) (hv:0≤v)
    (hSq:|u^2/4-v^2/4|≤4*C*δ^2)
    (hUp:v≤4*dyadicD n*δ) (hLow:2 ≤ m → dyadicD m*δ/2≤u):
    m ≤ n+L:=by
  by_cases hm:2 ≤ m
  · have H1:=pow_le_pow_left₀ (by unfold dyadicD;positivity:0≤dyadicD m*δ/2) (hLow hm) 2
    have H2:=pow_le_pow_left₀ hv hUp 2
    have H3:dyadicD m^2*δ^2≤(64*dyadicD n^2+64*C)*δ^2:=by
      nlinarith [le_of_abs_le hSq]
    have H4:dyadicD m^2≤64*dyadicD n^2+64*C:=(mul_le_mul_iff_of_pos_right (sq_pos_of_pos hδ)).mp H3
    have H5:64*dyadicD n^2+64*C≤dyadicD L^2*dyadicD n^2:=by
      have Hn:=pow_le_pow_left₀ zero_le_one (dyadicD_one n) 2
      have H6:=mul_le_mul_of_nonneg_right hLC (sq_nonneg (dyadicD n))
      nlinarith [mul_nonneg (by positivity:0≤64*C) (show 0≤dyadicD n^2-1 by norm_num only [one_pow] at Hn;linarith)]
    have H6:dyadicD m≤dyadicD (n+L):=by
      have H:=H4.trans H5
      have hP:dyadicD (n+L)=dyadicD n*dyadicD L:=by unfold dyadicD;rw [pow_add]
      rw [hP]
      have h0:0≤dyadicD n*dyadicD L:=mul_nonneg (dyadicD_pos n).le (dyadicD_pos L).le
      have h1:0≤dyadicD m:=(dyadicD_pos m).le
      nlinarith
    by_contra H
    have HH:dyadicD (n+L)<dyadicD m:=by unfold dyadicD;exact pow_lt_pow_right₀ (by norm_num) (lt_of_not_ge H)
    linarith
  · omega

/-- Constant total overlap over ALL refinement scales. The scale count
uses actual arc curvature, not an assumed disjoint-annuli statement. -/
theorem multiscale_all_count {I:Type*} [Fintype I] (M:ℕ) {δ C:ℝ} (hδ:0<δ) (hC:0≤C)
    (L:ℕ) (hL:2≤L) (hLC:64*(1+C)≤dyadicD L^2)
    (cell:Fin M→I→Set Plane) (r:Fin M→I→ℝ) (good:Fin M→I→I→Prop)
    (hCell:∀ m i x,x∈cell m i→(x 0)^2<1∧|x 1-R210.upperArc (x 0)|≤C*δ^2∧|r m i-x 0|≤dyadicH δ m)
    (hSep:∀ m i j,i≠j→(cell m i).Nonempty→(cell m j).Nonempty→dyadicH δ m≤|r m i-r m j|)
    (hLow:∀ m i j x y,good m i j→x∈cell m i→y∈cell m j→(2 ≤ m.val)→dyadicD m*δ/2≤|x 0-y 0|)
    (hUp:∀ m i j x y,good m i j→x∈cell m i→y∈cell m j→|x 0-y 0|≤4*dyadicD m*δ)
    (z:Plane):
    ((univ.filter fun p:Fin M×(I×I)=>good p.1 p.2.1 p.2.2∧z∈cell p.1 p.2.1+cell p.1 p.2.2).card:ℝ)≤
      (2*(L:ℝ)+1)*(2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2):=by
  let T:=univ.filter fun p:Fin M×(I×I)=>good p.1 p.2.1 p.2.2∧z∈cell p.1 p.2.1+cell p.1 p.2.2
  let V:Fin M→Finset (I×I):=fun m=>univ.filter fun ij=>good m ij.1 ij.2∧z∈cell m ij.1+cell m ij.2
  let U:=univ.filter fun m:Fin M=>(V m).Nonempty
  let B:=2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2
  have HV:∀ m,((V m).card:ℝ)≤B:=fun m=>multiscale_single_count hδ hC m (cell m) (r m) (good m)
    (hCell m) (hSep m) (hLow m) z
  have hU:(U.card:ℝ)≤2*(L:ℝ)+1:=by
    by_cases hEmpty:U.Nonempty
    · obtain ⟨n,hn⟩:=hEmpty
      obtain ⟨ij,hij⟩:=(mem_filter.mp hn).2
      obtain ⟨gn,hz⟩:=(mem_filter.mp hij).2
      obtain ⟨x,hx,y,hy,hxy⟩:=hz
      have HU:∀ m∈U,m.val≤n.val+L∧n.val ≤ m.val+L:=by
        intro m hm
        obtain ⟨kl,hkl⟩:=(mem_filter.mp hm).2
        obtain ⟨gm,hz'⟩:=(mem_filter.mp hkl).2
        obtain ⟨x',hx',y',hy',hxy'⟩:=hz'
        have H:=raw_pair_separation_square hδ.le hC (hCell _ _ _ hx').1 (hCell _ _ _ hy').1 (hCell _ _ _ hx).1 (hCell _ _ _ hy).1
          (hCell _ _ _ hx').2.1 (hCell _ _ _ hy').2.1 (hCell _ _ _ hx).2.1 (hCell _ _ _ hy).2.1 hxy' hxy
        constructor
        · exact dyadic_scale_close hδ hC hL hLC (abs_nonneg _) (abs_nonneg _) H (hUp _ _ _ _ _ gn hx hy) (hLow _ _ _ _ _ gm hx' hy')
        · rw [abs_sub_comm] at H
          exact dyadic_scale_close hδ hC hL hLC (abs_nonneg _) (abs_nonneg _) H (hUp _ _ _ _ _ gm hx' hy') (hLow _ _ _ _ _ gn hx hy)
      have HC:U.card≤(range (2*L+1)).card:=by
        apply card_le_card_of_injOn (fun m:Fin M=>m.val+L-n.val)
        · intro m hm; apply Finset.mem_range.mpr; change m.val+L-n.val < 2*L+1; have H:=HU m hm;omega
        · intro m hm k hk he;apply Fin.ext;have H:=HU m hm;have H':=HU k hk;change m.val+L-n.val=k.val+L-n.val at he;omega
      rw [card_range] at HC
      exact_mod_cast HC
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty,Finset.card_empty,Nat.cast_zero]
      positivity
  have hCard:T.card=∑ m,(V m).card:=by
    simp_rw [Finset.card_eq_sum_ones]
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl;intro m hm;rw [←sum_filter]
  have hCard':∑ m,(V m).card=∑ m∈U,(V m).card:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have H:¬(V m).Nonempty:=by simpa [U] using hm'
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.card_empty]
  change (T.card:ℝ)≤_
  rw [hCard,hCard',Nat.cast_sum]
  have H:(∑ m∈U,((V m).card:ℝ))≤(U.card:ℝ)*B:=by
    rw [←nsmul_eq_mul,←sum_const];exact sum_le_sum (fun m _=>HV m)
  exact H.trans (mul_le_mul_of_nonneg_right hU (by unfold B;positivity))

end
end R210.Actual

end

/-! ## R210.ActualDyadicGrid -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

abbrev CoarseLabel (j:ℕ):=Fin (2^(j+1))
abbrev ScaleLabel (j:ℕ):=Fin (j+2)
abbrev FineLabel (j:ℕ):=CoarseLabel j × Fin (2^(j+1))
def coarseH (j:ℕ):ℝ:=2/(2^(j+1):ℝ)
def refineCount {j:ℕ} (m:ScaleLabel j):ℕ:=2^m.val
def fineH {j:ℕ} (m:ScaleLabel j):ℝ:=coarseH j/(refineCount m:ℝ)
def fineIndex {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):ℕ:=i.1.val*refineCount m+i.2.val
def fineValid {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Prop:=i.2.val<refineCount m

lemma coarseH_pos (j:ℕ):0<coarseH j:=by unfold coarseH;positivity
lemma refineCount_pos {j:ℕ} (m:ScaleLabel j):0<refineCount m:=by unfold refineCount;positivity
lemma refineCount_le {j:ℕ} (m:ScaleLabel j):refineCount m≤2^(j+1):=by
  unfold refineCount
  apply Nat.pow_le_pow_right (by norm_num)
  omega
lemma fineH_pos {j:ℕ} (m:ScaleLabel j):0<fineH m:=div_pos (coarseH_pos j) (by exact_mod_cast refineCount_pos m)
lemma fineH_eq {j:ℕ} (m:ScaleLabel j):fineH m=dyadicH (coarseH j) m.val:=by simp [fineH,dyadicH,dyadicD,refineCount]

lemma fine_index_div {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i):
    fineIndex m i/refineCount m=i.1.val:=by
  have hD:=refineCount_pos m
  unfold fineIndex
  rw [Nat.mul_comm i.1.val, Nat.mul_add_div hD, Nat.div_eq_of_lt hi,add_zero]

lemma fine_index_inj {j:ℕ} (m:ScaleLabel j) (i k:FineLabel j) (hi:fineValid m i) (hk:fineValid m k)
    (h:fineIndex m i=fineIndex m k):i=k:=by
  have h1:fineIndex m i/refineCount m=fineIndex m k/refineCount m:=congrArg (fun a=>a/refineCount m) h
  rw [fine_index_div m i hi,fine_index_div m k hk] at h1
  apply Prod.ext (Fin.ext h1)
  apply Fin.ext
  unfold fineIndex at h
  rw [h1] at h;omega

lemma fine_cell_subset_coarse {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i):
    gridCell (fineH m) (fineIndex m i)⊆gridCell (coarseH j) i.1.val:=by
  intro x hx
  have H:=grid_refine_cell (coarseH_pos j) (refineCount_pos m) hx
  rwa [fine_index_div m i hi] at H

def coarseSpectrum (s:Spectrum) (j:ℕ) (i:CoarseLabel j):Spectrum:=s.apply (gridSymbol (coarseH j) i.val)
def fineSpectrum (s:Spectrum) {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Spectrum:=
  if fineValid m i then s.apply (gridSymbol (fineH m) (fineIndex m i)) else zeroSpectrum

lemma coarse_grid_coverage {j:ℕ} {x:ℝ} (hx:-1<x) (hx':x≤1):
    ∃ i:CoarseLabel j,x∈gridCell (coarseH j) i.val:=by
  apply grid_exists (coarseH_pos j) hx
  have H:(2^(j+1):ℝ)*coarseH j=2:=by unfold coarseH;field_simp
  have H':((2^(j+1):ℕ):ℝ)=2^(j+1):=by norm_num
  rw [H',H];linarith

lemma fine_coverage {j:ℕ} (m:ScaleLabel j) {x:ℝ} (hx:-1<x) (hx':x≤1):
    ∃ i:FineLabel j,fineValid m i∧x∈gridCell (fineH m) (fineIndex m i):=by
  let D:=refineCount m
  let K:=2^(j+1)
  have hD:0<D:=refineCount_pos m
  have hK:0<K:=pow_pos (by norm_num) _
  have H:(K:ℝ)*(D:ℝ)*fineH m=2:=by
    unfold K D fineH coarseH
    norm_num [Nat.cast_pow]
    field_simp [show (refineCount m:ℝ)≠0 by exact_mod_cast hD.ne']
  obtain ⟨i,hi⟩:=grid_exists (fineH_pos m) hx (M:=K*D) (by rw [Nat.cast_mul,H];linarith)
  let k:CoarseLabel j:=⟨i.val/D,(Nat.div_lt_iff_lt_mul hD).mpr i.isLt⟩
  let l:Fin (2^(j+1)):=⟨i.val%D,(Nat.mod_lt _ hD).trans_le (refineCount_le m)⟩
  have he:fineIndex m (k,l)=i.val:=by
    unfold fineIndex k l
    change i.val/D*D+i.val%D=i.val
    rw [Nat.mul_comm,add_comm,Nat.mod_add_div]
  exact ⟨(k,l),Nat.mod_lt _ hD,by rwa [he]⟩

lemma coarse_spectrum_sum (s:Spectrum) (j:ℕ) (hs:∀ ξ, s ξ≠0→ -1<ξ 0∧ξ 0≤1):
    (sumSpectrum (coarseSpectrum s j)).inverse=s.inverse:=by
  apply Spectrum.inverse_eq_ae _ _
  apply Eventually.of_forall
  intro ξ
  change (∑ i:CoarseLabel j,gridSymbol (coarseH j) i.val ξ*s ξ)=s ξ
  rw [←sum_mul]
  by_cases h:s ξ=0
  · rw [h,mul_zero]
  have H:=hs ξ h
  rw [grid_sum_one (coarseH_pos j) H.1 (M:=2^(j+1)) (by
    have hC:((2^(j+1):ℕ):ℝ)*coarseH j=2:=by unfold coarseH;norm_num [Nat.cast_pow];field_simp
    rw [hC];linarith [H.2]),one_mul]

lemma fine_spectrum_refines (s:Spectrum) {j:ℕ} (hs:∀ ξ, s ξ≠0→ -1<ξ 0∧ξ 0≤1)
    (m:ScaleLabel j) (k:CoarseLabel j) (x:Plane):
    ∑ i∈univ.filter (fun i:FineLabel j=>i.1=k),(fineSpectrum s m i).inverse x=(coarseSpectrum s j k).inverse x:=by
  let F0:FineLabel j→Spectrum:=fun i=>if i.1=k then fineSpectrum s m i else zeroSpectrum
  have H:(sumSpectrum F0).inverse=(coarseSpectrum s j k).inverse:=by
    apply Spectrum.inverse_eq_ae _ _
    apply Eventually.of_forall
    intro ξ
    change (∑ i,F0 i ξ)=gridSymbol (coarseH j) k.val ξ*s ξ
    by_cases hz:s ξ=0
    · have HF:∀ i,F0 i ξ=0:=by intro i;unfold F0 fineSpectrum;split_ifs <;> simp [zeroSpectrum,hz,Spectrum.apply]
      simp [HF,hz]
    have hr:=hs ξ hz
    by_cases hc:ξ 0∈gridCell (coarseH j) k.val
    · obtain ⟨i,hi,hic⟩:=fine_coverage m hr.1 hr.2
      have hCoarse:=fine_cell_subset_coarse m i hi hic
      have hEq:i.1=k:=by
        by_contra hn
        exact Set.disjoint_left.mp (gridCell_disjoint (coarseH_pos j) (fun H=>hn (Fin.ext H))) hCoarse hc
      have HF:F0 i ξ=s ξ:=by
        unfold F0 fineSpectrum
        rw [if_pos hEq,if_pos hi]
        change gridSymbol (fineH m) (fineIndex m i) ξ*s ξ=s ξ
        rw [grid_symbol_value,if_pos hic,one_mul]
      rw [sum_eq_single i]
      · rw [HF,grid_symbol_value,if_pos hc,one_mul]
      · intro l hl hne
        unfold F0 fineSpectrum
        split_ifs with h1 h2
        · change gridSymbol (fineH m) (fineIndex m l) ξ*s ξ=0
          rw [grid_symbol_value,if_neg,zero_mul]
          intro hlc
          have hne':fineIndex m l≠fineIndex m i:=fun H=>hne (fine_index_inj m l i h2 hi H)
          exact Set.disjoint_left.mp (gridCell_disjoint (fineH_pos m) hne') hlc hic
        all_goals rfl
      · simp
    · have HF:∀ i,F0 i ξ=0:=by
        intro i
        unfold F0 fineSpectrum
        split_ifs with hi hv
        · change gridSymbol (fineH m) (fineIndex m i) ξ*s ξ=0
          rw [grid_symbol_value,if_neg,zero_mul]
          intro h
          have HH:=fine_cell_subset_coarse m i hv h
          rw [hi] at HH;exact hc HH
        all_goals rfl
      simp [HF,grid_symbol_value,hc]
  rw [←H,sumSpectrum_inverse,sum_filter]
  apply sum_congr rfl
  intro i hi
  unfold F0
  split_ifs <;> simp [zeroSpectrum_inverse]

end
end R210.Actual

end

/-! ## R210.ActualDyadicPairs -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

def pairClass {j:ℕ} (i k:CoarseLabel j):ScaleLabel j:=⟨
    Nat.log2 (Nat.dist i.val k.val+1),by
      apply (Nat.log2_lt (by omega)).mpr
      have H:Nat.dist i.val k.val+1≤2^(j+1):=by unfold Nat.dist;omega
      have HH:2^(j+1)<2^(j+2):=Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega⟩

def blockIndex {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):CoarseLabel j:=
    ⟨i.1.val/refineCount m,(Nat.div_le_self _ _).trans_lt i.1.isLt⟩

def blockNear {j:ℕ} (k l:CoarseLabel j):Prop:=Nat.dist k.val l.val≤3
lemma blockNear_sym {j:ℕ} (k l:CoarseLabel j):blockNear k l↔blockNear l k:=by unfold blockNear;rw [Nat.dist_comm]

lemma pair_class_size {j:ℕ} {m:ScaleLabel j} {i k:CoarseLabel j} (H:pairClass i k=m):
    refineCount m≤Nat.dist i.val k.val+1∧Nat.dist i.val k.val+1<2*refineCount m:=by
  have he:(pairClass i k).val=m.val:=congrArg Fin.val H
  change Nat.log2 (Nat.dist i.val k.val+1)=m.val at he
  unfold refineCount
  rw [←he]
  exact ⟨Nat.log2_self_le (by omega),by rw [mul_comm,←pow_succ];exact Nat.lt_log2_self⟩

lemma grid_distance_bounds {h:ℝ} (hh:0<h) {i k:ℕ} {x y:ℝ}
    (hx:x∈gridCell h i) (hy:y∈gridCell h k):
    ((Nat.dist i k:ℝ)-1)*h≤|x-y|∧|x-y|≤((Nat.dist i k:ℝ)+1)*h:=by
  have Hx:gridLeft h i<x∧x≤gridRight h i:=hx
  have Hy:gridLeft h k<y∧y≤gridRight h k:=hy
  unfold gridLeft gridRight at Hx Hy
  rcases le_total i k with hik|hik
  · have hN:Nat.dist i k=k-i:=Nat.dist_eq_sub_of_le hik
    rw [hN,Nat.cast_sub hik]
    constructor
    · exact (show ((k:ℝ)-i-1)*h≤ -(x-y) by linarith [Hx.2,Hy.1]).trans (neg_le_abs (x-y))
    · apply abs_le.mpr
      have H:(i:ℝ) ≤ k:=by exact_mod_cast hik
      constructor
      · linarith [Hx.1,Hy.2]
      · nlinarith [Hx.2,Hy.1,mul_nonneg (sub_nonneg.mpr H) hh.le]
  · have hN:Nat.dist i k=i-k:=by rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hik]
    rw [hN,Nat.cast_sub hik]
    constructor
    · exact (show ((i:ℝ)-k-1)*h≤x-y by linarith [Hy.2,Hx.1]).trans (le_abs_self _)
    · apply abs_le.mpr
      have H:(k:ℝ) ≤ i:=by exact_mod_cast hik
      constructor
      · nlinarith [Hx.1,Hy.2,mul_nonneg (sub_nonneg.mpr H) hh.le]
      · linarith [Hx.2,Hy.1]

lemma dyadic_pair_separation {j:ℕ} {m:ScaleLabel j} {i k:FineLabel j}
    (hi:fineValid m i) (hk:fineValid m k) (HC:pairClass i.1 k.1=m)
    {x y:ℝ} (hx:x∈gridCell (fineH m) (fineIndex m i))
    (hy:y∈gridCell (fineH m) (fineIndex m k)):
    |x-y|≤4*dyadicD m*coarseH j ∧
      ((2 ≤ m.val)→dyadicD m*coarseH j/2≤|x-y|):=by
  have H:=grid_distance_bounds (coarseH_pos j) (fine_cell_subset_coarse m i hi hx) (fine_cell_subset_coarse m k hk hy)
  have HC':=(pair_class_size HC)
  have he:(refineCount m:ℝ)=dyadicD m:=by unfold refineCount dyadicD;norm_num
  have H1:dyadicD m≤(Nat.dist i.1.val k.1.val:ℝ)+1:=by rw [←he];exact_mod_cast HC'.1
  have H2:(Nat.dist i.1.val k.1.val:ℝ)+1<2*dyadicD m:=by rw [←he];exact_mod_cast HC'.2
  have hD:=dyadicD_pos m
  refine ⟨H.2.trans (mul_le_mul_of_nonneg_right (by linarith) (coarseH_pos j).le),?_⟩
  intro hm
  have hD4:4≤dyadicD m:=by
    unfold dyadicD
    calc
      4=(2:ℝ)^2:=by norm_num
      _≤_:=pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hm
  calc
    _=(dyadicD m/2)*coarseH j:=by ring
    _≤((Nat.dist i.1.val k.1.val:ℝ)-1)*coarseH j:=mul_le_mul_of_nonneg_right (by linarith) (coarseH_pos j).le
    _≤_:=H.1

lemma pair_block_near {j:ℕ} {m:ScaleLabel j} {i k:FineLabel j} (H:pairClass i.1 k.1=m):
    blockNear (blockIndex m i) (blockIndex m k):=by
  have Hm:Nat.dist i.1.val k.1.val+1<2*refineCount m:=(pair_class_size H).2
  unfold blockNear blockIndex
  let D:=refineCount m
  have hD:0<D:=refineCount_pos m
  change Nat.dist (i.1.val/D) (k.1.val/D)≤3
  change Nat.dist i.1.val k.1.val+1<2*D at Hm
  rcases le_total i.1.val k.1.val with Hle|Hle
  · rw [Nat.dist_eq_sub_of_le (Nat.div_le_div_right Hle)]
    rw [Nat.dist_eq_sub_of_le Hle] at Hm
    have Hmod:=Nat.mod_add_div i.1.val D
    have Hmod':=Nat.mod_add_div k.1.val D
    have Ha:=Nat.mod_lt i.1.val hD
    have Hb:=Nat.mod_lt k.1.val hD
    by_contra! Hbad
    have Hc:i.1.val/D+4 ≤ k.1.val/D:=by omega
    have Hmul:=Nat.mul_le_mul_left D Hc
    rw [Nat.mul_add] at Hmul
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (Nat.div_le_div_right Hle)]
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le Hle] at Hm
    have Hmod:=Nat.mod_add_div i.1.val D
    have Hmod':=Nat.mod_add_div k.1.val D
    have Ha:=Nat.mod_lt i.1.val hD
    have Hb:=Nat.mod_lt k.1.val hD
    by_contra! Hbad
    have Hc:k.1.val/D+4 ≤ i.1.val/D:=by omega
    have Hmul:=Nat.mul_le_mul_left D Hc
    rw [Nat.mul_add] at Hmul
    omega

lemma blockNear_card {j:ℕ} (k:CoarseLabel j):
    ((univ.filter (blockNear k)).card:ℝ)≤7:=by
  have H:(univ.filter (blockNear k)).card≤(range 7).card:=by
    apply card_le_card_of_injOn (fun l:CoarseLabel j=>l.val+3-k.val)
    · intro l hl
      apply Finset.mem_range.mpr
      have HH:Nat.dist k.val l.val≤3:=(mem_filter.mp hl).2
      unfold Nat.dist at HH
      change l.val+3-k.val < 7
      omega
    · intro l hl q hq he
      apply Fin.ext
      have HH:Nat.dist k.val l.val≤3:=(mem_filter.mp hl).2
      have HH':Nat.dist k.val q.val≤3:=(mem_filter.mp hq).2
      unfold Nat.dist at HH HH'
      change l.val+3-k.val=q.val+3-k.val at he
      omega
  rw [card_range] at H
  exact_mod_cast H

end
end R210.Actual

end

/-! ## R210.ActualDyadicAnnulus -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 3000000

lemma fine_nonzero_valid (s:Spectrum) {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) (x:Plane)
    (hx:fineSpectrum s m i x≠0):
    fineValid m i∧s x≠0∧x 0∈gridCell (fineH m) (fineIndex m i):=by
  have hv:fineValid m i:=by
    by_contra h
    apply hx
    simp [fineSpectrum,h,zeroSpectrum]
  have hf:s x≠0:=by
    intro hh
    apply hx
    simp [fineSpectrum,hv,Spectrum.apply,hh]
  have hc:x 0∈gridCell (fineH m) (fineIndex m i):=by
    by_contra h
    apply hx
    unfold fineSpectrum
    rw [if_pos hv]
    change gridSymbol (fineH m) (fineIndex m i) x*s x=0
    rw [grid_symbol_value,if_neg h,zero_mul]
  exact ⟨hv,hf,hc⟩

/-- The genuine fourth-power annular geometric refinement estimate.
Coarse and fine spectra are now concrete dyadic sharp interval projections,
and the pair grouping/count are the actual arc geometry. -/
theorem actual_dyadic_annular_receiver (C:ℝ) (hC:0≤C):
    ∃ A:ℝ,0≤A∧∀ (j:ℕ) (s:Spectrum)
    (hs:∀ ξ,s ξ≠0→(ξ 0)^2<1∧|ξ 1-R210.upperArc (ξ 0)|≤C*(coarseH j)^2),
    (∫ x,‖s.inverse x‖^4)≤A*(∑ m:ScaleLabel j,∑ k:CoarseLabel j,
      ∫ x,(blockMass (blockIndex m) (fun i=>‖(fineSpectrum s m i).inverse x‖^2) k)^2):=by
  obtain ⟨L0,hL0⟩:=pow_unbounded_of_one_lt (64*(1+C)) (show (1:ℝ)<2 by norm_num)
  let L:=L0+2
  have hL:2≤L:=by unfold L;omega
  have hLC:64*(1+C)≤dyadicD L^2:=by
    have h1:(2:ℝ)^L0≤2^L:=pow_le_pow_right₀ (by norm_num) (by unfold L;omega)
    have h2:1≤dyadicD L:=dyadicD_one L
    have h3:0<dyadicD L:=dyadicD_pos L
    unfold dyadicD at *
    have H:=mul_nonneg h3.le (sub_nonneg.mpr h2)
    nlinarith
  let R:ℝ:=(2*(L:ℝ)+1)*(2*(1+2*(1+16*C+2*Real.sqrt (4*C)))^2)
  have hR:0≤R:=by unfold R;positivity
  refine ⟨R*7,by positivity,?_⟩
  intro j s hs
  let cell:ScaleLabel j→FineLabel j→Set Plane:=fun m i=>Function.support (fineSpectrum s m i).fn
  let r:ScaleLabel j→FineLabel j→ℝ:=fun m i=>gridLeft (fineH m) (fineIndex m i)+fineH m/2
  let good:ScaleLabel j→FineLabel j→FineLabel j→Prop:=fun m i k=>pairClass i.1 k.1=m
  have hCell:∀ m i x,x∈cell m i→(x 0)^2<1∧|x 1-R210.upperArc (x 0)|≤C*(coarseH j)^2∧|r m i-x 0|≤dyadicH (coarseH j) m.val:=by
    intro m i x hx
    obtain ⟨hv,hf,hg⟩:=fine_nonzero_valid s m i x hx
    have H:=hs x hf
    refine ⟨H.1,H.2,?_⟩
    have hh:fineH m>0:=fineH_pos m
    rw [←fineH_eq]
    change gridLeft (fineH m) (fineIndex m i)<x 0∧x 0≤gridRight (fineH m) (fineIndex m i) at hg
    unfold r gridLeft gridRight at *
    exact abs_le.mpr ⟨by linarith [hg.1,hg.2],by linarith [hg.1,hg.2]⟩
  have hSep:∀ m i k,i≠k→(cell m i).Nonempty→(cell m k).Nonempty→dyadicH (coarseH j) m.val≤|r m i-r m k|:=by
    intro m i k hne ⟨x,hx⟩ ⟨y,hy⟩
    have H1: fineValid m i:=(fine_nonzero_valid s m i x hx).1
    have H2: fineValid m k:=(fine_nonzero_valid s m k y hy).1
    have hh:fineH m>0:=fineH_pos m
    have hidx:fineIndex m i≠fineIndex m k:=fun H=>hne (fine_index_inj m i k H1 H2 H)
    rw [←fineH_eq]
    unfold r gridLeft
    rcases lt_or_gt_of_ne hidx with H|H
    · have HC:(fineIndex m i:ℝ)+1≤fineIndex m k:=by exact_mod_cast H
      rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
      nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]
    · have HC:(fineIndex m k:ℝ)+1≤fineIndex m i:=by exact_mod_cast H
      rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
      nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]
  have hUp:∀ m i k x y,good m i k→x∈cell m i→y∈cell m k→|x 0-y 0|≤4*dyadicD m*coarseH j:=by
    intro m i k x y hg hx hy
    obtain ⟨h1,h2,h3⟩:=fine_nonzero_valid s m i x hx
    obtain ⟨h4,h5,h6⟩:=fine_nonzero_valid s m k y hy
    exact (dyadic_pair_separation h1 h4 hg h3 h6).1
  have hLow:∀ m i k x y,good m i k→x∈cell m i→y∈cell m k→(2 ≤ m.val)→dyadicD m*coarseH j/2≤|x 0-y 0|:=by
    intro m i k x y hg hx hy
    obtain ⟨h1,h2,h3⟩:=fine_nonzero_valid s m i x hx
    obtain ⟨h4,h5,h6⟩:=fine_nonzero_valid s m k y hy
    exact (dyadic_pair_separation h1 h4 hg h3 h6).2
  have hS:∀ ξ,((univ.filter fun p:ScaleLabel j×(FineLabel j×FineLabel j)=>classProduct (fun _ i=>i.1) pairClass (fineSpectrum s) p.1 p.2 ξ≠0).card:ℝ)≤R:=by
    intro ξ
    have H:=multiscale_all_count (j+2) (coarseH_pos j) hC L hL hLC cell r good hCell hSep hLow hUp ξ
    refine le_trans ?_ H
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    have H1:classProduct (fun _ i=>i.1) pairClass (fineSpectrum s) p.1 p.2 ξ≠0:=(mem_filter.mp hp).2
    have hg:good p.1 p.2.1 p.2.2:=by
      by_contra h;apply H1;unfold classProduct;rw [if_neg h];rfl
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨hg,?_⟩
    by_contra h
    apply H1
    unfold classProduct
    rw [if_pos hg]
    exact Spectrum.product_support (fun _ h=>not_ne_iff.mp h) (fun _ h=>not_ne_iff.mp h) ξ h
  have hSupp:∀ ξ,s ξ≠0→ -1<ξ 0∧ξ 0≤1:=by intro ξ h;constructor <;> nlinarith [(hs ξ h).1]
  have H:=actual_annular_receiver (I:=FineLabel j) (K:=CoarseLabel j) (M:=ScaleLabel j) (G:=CoarseLabel j) (fun _ i=>i.1) pairClass blockIndex blockNear blockNear_sym hR (by norm_num)
    blockNear_card (coarseSpectrum s j) (fineSpectrum s) (fun m k x=>by
      convert fine_spectrum_refines s hSupp m k x using 2
      ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and]) hS
    (fun m i k h=>pair_block_near h)
  have hSum:∀ x,∑ k,(coarseSpectrum s j k).inverse x=s.inverse x:=fun x=>by
    rw [←sumSpectrum_inverse,coarse_spectrum_sum s j hSupp]
  simp_rw [hSum] at H
  have hd:(fun a b:CoarseLabel j=>Classical.propDecidable (a=b))=inferInstanceAs (DecidableEq (CoarseLabel j)):=Subsingleton.elim _ _
  rw [hd] at H
  exact H

end
end R210.Actual

end

/-! ## R210.ActualSmoothDiskProfiles -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def radialDeficit (x:Plane):ℝ:=1-(x 0)^2-(x 1)^2

lemma radialDeficit_norm (x:Plane):radialDeficit x=1-‖x‖^2:=by
  unfold radialDeficit
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp [Real.norm_eq_abs,sq_abs]
  ring

lemma coarseH_eq (j:ℕ):coarseH j=((2:ℝ)^j)⁻¹:=by
  unfold coarseH
  rw [pow_succ]
  field_simp <;> ring

lemma coarseH_le_one (j:ℕ):coarseH j≤1:=by
  rw [coarseH_eq,←one_div]
  apply (div_le_iff₀ (pow_pos (by norm_num:0<(2:ℝ)) _)).mpr
  simpa using (one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=j))

lemma coarseH_succ (j:ℕ):coarseH (j+1)=coarseH j/2:=by
  simp [coarseH_eq,pow_succ,div_eq_mul_inv] <;> ring

def discStep (t:ℝ):ℝ:=Real.smoothTransition (t-16)
def bandProfile (t:ℝ):ℝ:=discStep t-discStep (t/4)
def boundaryProfile (t:ℝ):ℝ:=(1-discStep t)*Real.smoothTransition (t+1)

lemma discStep_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) discStep:=Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
lemma bandProfile_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) bandProfile:=
  discStep_smooth.sub (discStep_smooth.comp (contDiff_id.div_const _))
lemma boundaryProfile_smooth:ContDiff ℝ (↑(⊤:ℕ∞)) boundaryProfile:=
  (contDiff_const.sub discStep_smooth).mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

lemma discStep_bounds (t:ℝ):discStep t∈Icc (0:ℝ) 1:=⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma bandProfile_bound (t:ℝ):|bandProfile t|≤1:=by
  unfold bandProfile;exact abs_le.mpr ⟨by linarith [(discStep_bounds t).1,(discStep_bounds (t/4)).2],by linarith [(discStep_bounds t).2,(discStep_bounds (t/4)).1]⟩
lemma boundaryProfile_bound (t:ℝ):|boundaryProfile t|≤1:=by
  unfold boundaryProfile
  rw [abs_mul,abs_of_nonneg (by linarith [(discStep_bounds t).2]),abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_mul (by linarith [(discStep_bounds t).1] :1-discStep t≤1) (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by norm_num)).trans_eq (by ring)

lemma discStep_zero {t:ℝ} (h:t≤16):discStep t=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
lemma discStep_one {t:ℝ} (h:17≤t):discStep t=1:=Real.smoothTransition.one_of_one_le (by linarith)
lemma bandProfile_support {t:ℝ} (h:bandProfile t≠0):16<t∧t<68:=by
  constructor
  · by_contra! hn;apply h;unfold bandProfile;rw [discStep_zero hn,discStep_zero (by linarith),sub_self]
  · by_contra! hn;apply h;unfold bandProfile;rw [discStep_one (by linarith),discStep_one (by linarith),sub_self]
lemma boundaryProfile_support {t:ℝ} (h:boundaryProfile t≠0): -1<t∧t<17:=by
  constructor
  · by_contra! hn;apply h;unfold boundaryProfile;rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
  · by_contra! hn;apply h;unfold boundaryProfile;rw [discStep_one hn,sub_self,zero_mul]
lemma boundaryProfile_inside {t:ℝ} (ht:0≤t):boundaryProfile t=1-discStep t:=by
  unfold boundaryProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

def smoothDiskFn (j:ℕ) (x:Plane):ℂ:=↑(discStep (radialDeficit x/(coarseH j)^2))
def bandFn (j:ℕ) (x:Plane):ℝ:=bandProfile (radialDeficit x/(coarseH j)^2)
def boundaryFn (j:ℕ) (x:Plane):ℝ:=boundaryProfile (radialDeficit x/(coarseH j)^2)

lemma band_telescoping (j:ℕ) (x:Plane):
    smoothDiskFn (j+1) x-smoothDiskFn j x=(bandFn (j+1) x:ℂ):=by
  unfold smoothDiskFn bandFn bandProfile
  rw [Complex.ofReal_sub]
  congr 1
  congr 1
  rw [coarseH_succ]
  field_simp [(coarseH_pos j).ne']
  ring

lemma smoothDiskFn_smooth (j:ℕ):ContDiff ℝ (↑(⊤:ℕ∞)) (smoothDiskFn j):=by
  unfold smoothDiskFn
  apply Complex.ofRealCLM.contDiff.comp
  exact discStep_smooth.comp (by unfold radialDeficit;fun_prop)

lemma smoothDiskFn_support (j:ℕ) (x:Plane) (h:x∉closedBall (0:Plane) 1):smoothDiskFn j x=0:=by
  unfold smoothDiskFn
  rw [radialDeficit_norm,discStep_zero,Complex.ofReal_zero]
  have hx:1<‖x‖:=by simpa [mem_closedBall,dist_zero_right,not_le] using h
  apply div_le_iff₀ (sq_pos_of_pos (coarseH_pos j)) |>.mpr
  nlinarith [sq_nonneg (coarseH j)]

def smoothDiskSchwartz (j:ℕ):𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (smoothDiskFn j) (smoothDiskFn_smooth j)
    (HasCompactSupport.intro (isCompact_closedBall _ _) (smoothDiskFn_support j))

lemma smoothDiskSchwartz_apply (j:ℕ) (x:Plane):smoothDiskSchwartz j x=smoothDiskFn j x:=rfl

lemma band_actual_support {j:ℕ} {x:Plane} (h:bandFn j x≠0):
    ‖x‖≤1∧16*(coarseH j)^2<radialDeficit x∧radialDeficit x<68*(coarseH j)^2:=by
  have H:=bandProfile_support h
  have hD:=sq_pos_of_pos (coarseH_pos j)
  have H1:16*(coarseH j)^2<radialDeficit x:=(lt_div_iff₀ hD).mp H.1
  have H2:radialDeficit x<68*(coarseH j)^2:=(div_lt_iff₀ hD).mp H.2
  exact ⟨by rw [radialDeficit_norm] at H1;nlinarith [norm_nonneg x],H1,H2⟩

lemma band_scale_overlap {j k:ℕ} {x:Plane} (hj:bandFn j x≠0) (hk:bandFn k x≠0):j≤k+2∧k≤j+2:=by
  have H1:=band_actual_support hj
  have H2:=band_actual_support hk
  have H (j k:ℕ) (h:k+2<j) :68*(coarseH j)^2≤16*(coarseH k)^2:=by
    have hP:(2:ℝ)^k*8≤2^j:=by
      rw [←show (2:ℝ)^3=8 by norm_num,←pow_add]
      exact pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega)
    have Hpos:0<(2:ℝ)^k:=pow_pos (by norm_num) _
    have Hpos':0<(2:ℝ)^j:=pow_pos (by norm_num) _
    have HH:coarseH j≤coarseH k/8:=by
      rw [coarseH_eq,coarseH_eq]
      rw [←one_div,←one_div]
      rw [div_div]
      exact (div_le_div_iff₀ Hpos' (mul_pos Hpos (by norm_num))).mpr (by simpa using hP)
    have Hsq:=pow_le_pow_left₀ (coarseH_pos j).le HH 2
    rw [div_pow] at Hsq
    nlinarith [sq_nonneg (coarseH k)]
  constructor
  · apply le_of_not_gt
    intro hh
    linarith [H j k hh,H1.2.2,H2.2.1]
  · apply le_of_not_gt
    intro hh
    linarith [H k j hh,H2.2.2,H1.2.1]

end
end R210.Actual

end

/-! ## R210.ActualUpperEdges -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Metric Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def upperEdges (N:ℕ) (α:ℝ):Finset ℤ:=
  Finset.Icc ⌈((1/16:ℝ)-α)/angleStep N⌉ ⌊(Real.pi-1/16-α)/angleStep N⌋

lemma upperEdges_iff {N:ℕ} (hN:0 < N) (α:ℝ) (j:ℤ):
    j∈upperEdges N α↔1/16≤normalAngle N α j∧normalAngle N α j≤Real.pi-1/16:=by
  unfold upperEdges
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ (angleStep_pos hN),le_div_iff₀ (angleStep_pos hN)]
  unfold normalAngle
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma halfAngle_small {N:ℕ} (hN:128 ≤ N):Real.pi/(N:ℝ)<1/32:=by
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0 < N)
  rw [div_lt_iff₀ hn]
  have H:128≤(N:ℝ):=by exact_mod_cast hN
  linarith [Real.pi_lt_four]

lemma upperEdge_angles {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    0<normalAngle N α j-Real.pi/(N:ℝ)∧normalAngle N α j+Real.pi/(N:ℝ)<Real.pi:=by
  have H:=(upperEdges_iff (by omega:0 < N) α j).mp hj
  have hA:=halfAngle_small hN
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

lemma upperEdges_nonempty {N:ℕ} (hN:128 ≤ N) (α:ℝ):(upperEdges N α).Nonempty:=by
  obtain ⟨j,hj⟩:=nearest_normal (by omega:0 < N) α (Real.pi/2)
  have H:=abs_le.mp hj
  have hA:=halfAngle_small hN
  refine ⟨j,(upperEdges_iff (by omega:0 < N) α j).mpr ⟨?_,?_⟩⟩ <;> linarith [H.1,H.2,Real.pi_gt_three]

lemma upperEdges_card {N:ℕ} (hN:0 < N) (α:ℝ):(upperEdges N α).card≤N:=by
  by_cases H:(upperEdges N α).Nonempty
  · let lo:=⌈((1/16:ℝ)-α)/angleStep N⌉
    let hi:=⌊(Real.pi-1/16-α)/angleStep N⌋
    have hLo:lo∈upperEdges N α:=Finset.mem_Icc.mpr ⟨le_rfl,by obtain ⟨x,hx⟩:=H;exact (Finset.mem_Icc.mp hx).1.trans (Finset.mem_Icc.mp hx).2⟩
    have hHi:hi∈upperEdges N α:=Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hLo).2,le_rfl⟩
    have H1:=(upperEdges_iff hN α lo).mp hLo
    have H2:=(upperEdges_iff hN α hi).mp hHi
    have hStep:0<angleStep N:=angleStep_pos hN
    have H3:((hi:ℝ)-(lo:ℝ))*angleStep N≤Real.pi-1/8:=by unfold normalAngle at H1 H2;linarith [H1.1,H2.2]
    have H4:(hi-lo:ℤ)<(N:ℤ):=by
      by_contra! hn
      have h5:((N:ℕ):ℝ)≤(hi:ℝ)-(lo:ℝ):=by exact_mod_cast hn
      have h6:=mul_le_mul_of_nonneg_right h5 hStep.le
      have HE:(N:ℝ)*angleStep N=2*Real.pi:=by unfold angleStep;field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
      rw [HE] at h6
      linarith [Real.pi_pos]
    unfold upperEdges
    rw [Int.card_Icc]
    exact Int.toNat_le.mpr (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.card_empty];omega

lemma upperEdge_sin_lower {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    Real.sin (1/16)≤Real.sin (normalAngle N α j):=by
  have H:=(upperEdges_iff (by omega:0 < N) α j).mp hj
  rcases le_total (normalAngle N α j) (Real.pi/2) with h|h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h H.1
  · rw [←Real.sin_pi_sub (normalAngle N α j)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith [H.2])

lemma upperEdge_sin_pos {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    0<Real.sin (normalAngle N α j):=
  (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).trans_le (upperEdge_sin_lower hN hj)

lemma upperEdge_disjoint {N:ℕ} (hN:128 ≤ N) {α:ℝ} {j k:ℤ}
    (hj:j∈upperEdges N α) (hk:k∈upperEdges N α) (hjk:j<k):
    edgeRight N α k≤edgeLeft N α j:=by
  have H1:=upperEdge_angles hN hj
  have H2:=upperEdge_angles hN hk
  have H:normalAngle N α j+Real.pi/(N:ℝ)≤normalAngle N α k-Real.pi/(N:ℝ):=by
    have hJK:(j:ℝ)+1 ≤ k:=by exact_mod_cast (by omega:j+1 ≤ k)
    unfold normalAngle angleStep
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0 < N)
    apply (le_of_sub_nonneg _)
    ring_nf
    have H : 0 ≤ Real.pi * ((k:ℝ) - (j:ℝ) - 1) / N := div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hn.le
    convert mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) H using 1 <;> ring
  have hp:0≤Real.pi/(N:ℝ):=by positivity
  have HC:=Real.strictAntiOn_cos.antitoneOn
    (show normalAngle N α j+Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨by linarith [H1.1,hp],H1.2.le⟩)
    (show normalAngle N α k-Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨H2.1.le,by linarith [H2.2,hp]⟩) H
  unfold edgeRight edgeLeft
  rw [vertex_previous]
  exact HC

lemma upperEdge_coverage {N:ℕ} (hN:128 ≤ N) (α:ℝ) {x:ℝ} (hx:|x|≤98/100):
    ∃ j∈upperEdges N α,x∈Set.Icc (edgeLeft N α j) (edgeRight N α j):=by
  let t:=Real.arccos x
  have hT:0≤t∧t≤Real.pi:=⟨Real.arccos_nonneg x,Real.arccos_le_pi x⟩
  have hcos:Real.cos t=x:=Real.cos_arccos (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  have ht:1/8≤t∧t≤Real.pi-1/8:=by
    have HC:98/100<Real.cos (1/8):=by linarith [Real.one_sub_sq_div_two_le_cos (x:=1/8)]
    constructor
    · by_contra! hn
      have H:=Real.strictAntiOn_cos.antitoneOn ⟨hT.1,hT.2⟩ ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ hn.le
      rw [hcos] at H
      linarith [(abs_le.mp hx).2]
    · by_contra! hn
      have H:=Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_gt_three],by linarith⟩ ⟨hT.1,hT.2⟩ hn.le
      rw [Real.cos_pi_sub,hcos] at H
      linarith [(abs_le.mp hx).1]
  obtain ⟨j,hj⟩:=nearest_normal (by omega:0 < N) α t
  have hA:=halfAngle_small hN
  have H:=abs_le.mp hj
  have hj':j∈upperEdges N α:=(upperEdges_iff (by omega:0 < N) α j).mpr ⟨by linarith [H.2,ht.1],by linarith [H.1,ht.2]⟩
  refine ⟨j,hj',?_⟩
  have Hangle:=upperEdge_angles hN hj'
  unfold edgeLeft edgeRight
  rw [vertex_previous]
  change Real.cos (normalAngle N α j+Real.pi/(N:ℝ))≤x∧x≤Real.cos (normalAngle N α j-Real.pi/(N:ℝ))
  rw [←hcos]
  exact ⟨Real.strictAntiOn_cos.antitoneOn ⟨hT.1,hT.2⟩ ⟨by linarith [Hangle.1,Real.pi_pos],Hangle.2.le⟩ (by linarith [H.2]),
    Real.strictAntiOn_cos.antitoneOn ⟨Hangle.1.le,by linarith [Hangle.2,Real.pi_pos]⟩ ⟨hT.1,hT.2⟩ (by linarith [H.1])⟩

end
end R210.Actual

end

/-! ## R210.ActualBoundaryGeometry -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Metric Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma apothem_large {N:ℕ} (hN:128≤N):98/100≤apothem N:=by
  unfold apothem
  have H:=halfAngle_small hN
  have H0:0≤Real.pi/(N:ℝ):=by positivity
  have G:=Real.one_sub_sq_div_two_le_cos (x:=Real.pi/(N:ℝ))
  nlinarith [mul_nonneg H0 (show 0≤1/32-Real.pi/(N:ℝ) by linarith)]

lemma apothem_deficit {N:ℕ} (hN:128≤N) {δ:ℝ} (hδ:1/(N:ℝ)≤δ):0≤1-apothem N^2∧1-apothem N^2≤16*δ^2:=by
  have hA:0<apothem N:=apothem_pos (by omega)
  have hA1:=apothem_le_one N
  have hP:0≤Real.pi/(N:ℝ):=by positivity
  have hS:0≤Real.sin (Real.pi/(N:ℝ)):=Real.sin_nonneg_of_nonneg_of_le_pi hP (by linarith [halfAngle_small hN,Real.pi_gt_three])
  have hs:=Real.sin_le hP
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have H:Real.pi/(N:ℝ)≤4*δ:=by calc
    _≤4/(N:ℝ):=div_le_div_of_nonneg_right Real.pi_lt_four.le hn.le
    _=4*(1/(N:ℝ)):=by ring
    _≤_:=by linarith
  have H2:=pow_le_pow_left₀ hS (hs.trans H) 2
  constructor
  · nlinarith
  · unfold apothem;nlinarith [Real.sin_sq_add_cos_sq (Real.pi/(N:ℝ))]

lemma boundary_support_geometry {j:ℕ} {ξ:Plane} (hd:coarseH j≤1/128)
    (h:boundaryFn j ξ≠0) (hy:1/4<ξ 1):
    |ξ 0|≤98/100∧0≤ξ 1∧‖ξ‖≤2∧|ξ 1-R210.upperArc (ξ 0)|≤68*(coarseH j)^2:=by
  have hδ:=coarseH_pos j
  have hδsq:=pow_le_pow_left₀ hδ.le hd 2
  obtain ⟨hL,hU⟩:=boundaryProfile_support h
  have hL':-(coarseH j)^2<radialDeficit ξ:=by
    have K: -1*(coarseH j)^2<radialDeficit ξ:=(lt_div_iff₀ (sq_pos_of_pos hδ)).mp hL
    linarith
  have hU':radialDeficit ξ<17*(coarseH j)^2:=(div_lt_iff₀ (sq_pos_of_pos hδ)).mp hU
  have hY:(1/4:ℝ)^2<(ξ 1)^2:=pow_lt_pow_left₀ hy (by norm_num) (by norm_num)
  have hx:|ξ 0|≤98/100:=by
    by_contra! hh
    have hX:=pow_lt_pow_left₀ hh (by norm_num:0≤(98/100:ℝ)) (by norm_num:2≠0)
    unfold radialDeficit at hL'
    nlinarith [sq_abs (ξ 0)]
  have hnorm:‖ξ‖≤2:=by rw [radialDeficit_norm] at hL';nlinarith [norm_nonneg ξ]
  have hRoot:0≤1-(ξ 0)^2:=by
    have HX:=pow_le_pow_left₀ (abs_nonneg (ξ 0)) hx 2
    rw [sq_abs] at HX;linarith
  have hR:=Real.sq_sqrt hRoot
  let t:=R210.upperArc (ξ 0)
  have ht:0≤t:=Real.sqrt_nonneg _
  have E:(ξ 1-t)*(ξ 1+t)= -(radialDeficit ξ):=by
    unfold radialDeficit t R210.upperArc;linear_combination -hR
  have hA:|(ξ 1-t)*(ξ 1+t)|≤17*(coarseH j)^2:=by
    rw [E,abs_neg];exact abs_le.mpr ⟨by linarith [sq_nonneg (coarseH j)],hU'.le⟩
  rw [abs_mul,abs_of_nonneg (by linarith:0≤ξ 1+t)] at hA
  have hA':|ξ 1-t| * (1/4:ℝ)≤17*(coarseH j)^2:=(mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hA
  exact ⟨hx,by linarith,hnorm,by linarith⟩

lemma upperEdge_width {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {δ:ℝ} (hd1:1/(N:ℝ)≤δ) (hd2:δ≤2/(N:ℝ)):
    2*Real.sin (1/16)*δ≤edgeRight N α j-edgeLeft N α j∧edgeRight N α j-edgeLeft N α j≤8*δ:=by
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
  have hP:0≤Real.pi/(N:ℝ):=by positivity
  have hS:2/(N:ℝ)≤Real.sin (Real.pi/(N:ℝ)):=by
    have H:=Real.mul_le_sin hP (by linarith [halfAngle_small hN,Real.pi_gt_three])
    have E:2/Real.pi*(Real.pi/(N:ℝ))=2/(N:ℝ):=by field_simp [Real.pi_ne_zero]
    rwa [E] at H
  have Hθ:=upperEdge_sin_lower hN hj
  have Hsin:=Real.sin_pos_of_pos_of_lt_pi (by norm_num:0<(1/16:ℝ)) (by linarith [Real.pi_gt_three])
  have hδ:0≤δ:=(div_nonneg (by norm_num) hn.le).trans hd1
  rw [edge_length]
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left Hθ (by norm_num)) (hd2.trans hS) hδ (by linarith [Hθ])
  · have H:=mul_le_mul (mul_le_mul_of_nonneg_left (Real.sin_le_one (normalAngle N α j)) (by norm_num:0≤(2:ℝ))) (Real.sin_le hP) (by linarith [hS]) (by norm_num)
    have hp:Real.pi/(N:ℝ)≤4*δ:=by calc
      _≤4/(N:ℝ):=div_le_div_of_nonneg_right Real.pi_lt_four.le hn.le
      _=4*(1/(N:ℝ)):=by ring
      _≤_:=by linarith
    linarith

lemma upperEdge_range {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    -1<edgeLeft N α j∧edgeRight N α j<1:=by
  have H:=upperEdge_angles hN hj
  have hp:0≤Real.pi/(N:ℝ):=by positivity
  unfold edgeLeft edgeRight
  rw [vertex_previous]
  change -1<Real.cos (normalAngle N α j+Real.pi/(N:ℝ))∧Real.cos (normalAngle N α j-Real.pi/(N:ℝ))<1
  have H1:=Real.strictAntiOn_cos (show normalAngle N α j+Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨by linarith [H.1],H.2.le⟩)
      (show Real.pi∈Set.Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) H.2
  have H2:=Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show normalAngle N α j-Real.pi/(N:ℝ)∈Set.Icc 0 Real.pi from ⟨H.1.le,by linarith [H.2]⟩) H.1
  simpa using And.intro H1 H2

def edgeArcCell (N:ℕ) (α:ℝ) (J:ℕ) (j:ℤ):Set Plane:=
  {ξ| ξ 0∈Set.Icc (edgeLeft N α j) (edgeRight N α j)∧1/4<ξ 1∧boundaryFn J ξ≠0}

def edgeCount (N:ℕ) (α:ℝ):ℕ:=(upperEdges N α).card-1

lemma edgeCount_eq {N:ℕ} (hN:128≤N) (α:ℝ):edgeCount N α+1=(upperEdges N α).card:=by
  unfold edgeCount
  have H:=Finset.card_pos.mpr (upperEdges_nonempty hN α)
  omega

def edgeNumber {N:ℕ} (hN:128≤N) (α:ℝ) (i:Fin (edgeCount N α+1)):ℤ:=
  ((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm i).val

lemma edgeNumber_mem {N:ℕ} (hN:128≤N) (α:ℝ) (i:Fin (edgeCount N α+1)):
    edgeNumber hN α i∈upperEdges N α:=((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm i).property

lemma edgeNumber_strictMono {N:ℕ} (hN:128≤N) (α:ℝ):StrictMono (edgeNumber hN α):=by
  intro i j hij
  exact ((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm).strictMono hij

lemma edgeNumber_surj {N:ℕ} (hN:128≤N) (α:ℝ) (j:ℤ) (hj:j∈upperEdges N α):
    ∃ i:Fin (edgeCount N α+1),edgeNumber hN α i=j:=by
  obtain ⟨i,hi⟩:=((upperEdges N α).orderIsoOfFin (edgeCount_eq hN α).symm).surjective ⟨j,hj⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def edgeAngle {N:ℕ} (hN:128≤N) (α:ℝ) (i:ℕ):ℝ:=
  normalAngle N α (edgeNumber hN α ⟨min i (edgeCount N α),by omega⟩)

lemma edgeAngle_fin {N:ℕ} (hN:128≤N) (α:ℝ) (i:Fin (edgeCount N α+1)):
    edgeAngle hN α i=normalAngle N α (edgeNumber hN α i):=by
  unfold edgeAngle
  congr 2
  apply Fin.ext
  dsimp
  exact min_eq_left (by omega)

lemma edgeAngle_monotone {N:ℕ} (hN:128≤N) (α:ℝ):Monotone (edgeAngle hN α):=by
  intro i j hij
  have H : min i (edgeCount N α) ≤ min j (edgeCount N α) := min_le_min_right _ hij
  have H':(edgeNumber hN α ⟨min i (edgeCount N α),by omega⟩:ℝ)≤edgeNumber hN α ⟨min j (edgeCount N α),by omega⟩:=by
    exact_mod_cast (edgeNumber_strictMono hN α).monotone (show (⟨min i (edgeCount N α),by omega⟩:Fin (edgeCount N α+1))≤(⟨min j (edgeCount N α),by omega⟩:Fin (edgeCount N α+1)) from H)
  unfold edgeAngle normalAngle
  exact add_le_add_right (mul_le_mul_of_nonneg_left H' (angleStep_pos (by omega:0<N)).le) _

lemma edgeAngle_range {N:ℕ} (hN:128≤N) (α:ℝ) (i:ℕ):edgeAngle hN α i∈Icc (0:ℝ) (2*Real.pi):=by
  have H:=(upperEdges_iff (by omega:0<N) α _).mp (edgeNumber_mem hN α ⟨min i (edgeCount N α),by omega⟩)
  unfold edgeAngle
  exact ⟨by linarith [H.1],by linarith [H.2,Real.pi_pos]⟩

def actualEdgeCells {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (hδ:coarseH J≤1/128)
    (hd1:1/(N:ℝ)≤coarseH J) (hd2:coarseH J≤2/(N:ℝ)):
    ArcCells (edgeCount N α+1) (coarseH J) (2*Real.sin (1/16)) 8 68 where
  left i:=edgeLeft N α (edgeNumber hN α i)
  right i:=edgeRight N α (edgeNumber hN α i)
  hWidth i:=(upperEdge_width hN (edgeNumber_mem hN α i) hd1 hd2).1
  hWidth' i:=(upperEdge_width hN (edgeNumber_mem hN α i) hd1 hd2).2
  hDisjoint i j hij:=by
    rcases lt_or_gt_of_ne hij with h|h
    · exact Or.inr (upperEdge_disjoint hN (edgeNumber_mem hN α i) (edgeNumber_mem hN α j) ((edgeNumber_strictMono hN α) h))
    · exact Or.inl (upperEdge_disjoint hN (edgeNumber_mem hN α j) (edgeNumber_mem hN α i) ((edgeNumber_strictMono hN α) h))
  hLeft i:=(upperEdge_range hN (edgeNumber_mem hN α i)).1
  hRight i:=(upperEdge_range hN (edgeNumber_mem hN α i)).2
  cell i:=edgeArcCell N α J (edgeNumber hN α i)
  hCell i ξ h:=⟨h.1,(boundary_support_geometry hδ h.2.2 h.2.1).2.2.2⟩

end
end R210.Actual

end

/-! ## R210.ActualEdgeNormalize -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

def edgeCenter (N:ℕ) (α:ℝ) (j:ℤ):Plane:=apothem N • normal (normalAngle N α j)

def edgeMid (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=(edgeLeft N α j+edgeRight N α j)/2

lemma edgeMid_eq (N:ℕ) (α:ℝ) (j:ℤ):edgeMid N α j=apothem N*Real.cos (normalAngle N α j):=by
  unfold edgeMid edgeLeft edgeRight
  rw [vertex_previous]
  change (Real.cos (normalAngle N α j+Real.pi/(N:ℝ))+Real.cos (normalAngle N α j-Real.pi/(N:ℝ)))/2=_
  rw [Real.cos_add,Real.cos_sub]
  unfold apothem;ring

lemma edgeCenter_coord (N:ℕ) (α:ℝ) (j:ℤ):coord (normalAngle N α j) (edgeCenter N α j)=apothem N:=by
  unfold coord edgeCenter normal
  simp [PiLp.smul_apply,smul_eq_mul]
  calc _=apothem N*(Real.cos (normalAngle N α j)^2+Real.sin (normalAngle N α j)^2):=by ring
       _=_:=by rw [Real.cos_sq_add_sin_sq];ring

lemma edgeCenter_tac (N:ℕ) (α:ℝ) (j:ℤ):tac (normalAngle N α j) (edgeCenter N α j)=0:=by
  unfold tac edgeCenter normal
  simp [PiLp.smul_apply,smul_eq_mul]
  ring

lemma tac_sub (θ:ℝ) (x y:Plane):tac θ (x-y)=tac θ x-tac θ y:=by
  unfold tac;simp [PiLp.sub_apply];ring

lemma upperEdge_horizontal_close {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {δ:ℝ} (h1:1/(N:ℝ)≤δ) (h2:δ≤2/(N:ℝ)) {x:ℝ}
    (hx:x∈Icc (edgeLeft N α j) (edgeRight N α j)):
    |x-edgeCenter N α j 0|≤4*δ:=by
  have H:edgeCenter N α j 0=edgeMid N α j:=by rw [edgeMid_eq];simp [edgeCenter,normal,PiLp.smul_apply,smul_eq_mul]
  rw [H]
  have HW:edgeRight N α j-edgeLeft N α j≤8*δ:=(upperEdge_width hN hj h1 h2).2
  unfold edgeMid
  exact abs_le.mpr ⟨by linarith [hx.1,HW],by linarith [hx.2,HW]⟩

lemma edgeCenter_norm_sq (N:ℕ) (α:ℝ) (j:ℤ):‖edgeCenter N α j‖^2=apothem N^2:=by
  have H:=coord_tac_sq (normalAngle N α j) (edgeCenter N α j)
  rw [edgeCenter_coord,edgeCenter_tac] at H
  nlinarith

lemma edgeCenter_ypos {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α):
    0≤edgeCenter N α j 1:=by
  change 0≤apothem N*Real.sin (normalAngle N α j)
  exact mul_nonneg (apothem_pos (by omega)).le (upperEdge_sin_pos hN hj).le

lemma boundary_support_deficit {J:ℕ} {ξ:Plane} (h:boundaryFn J ξ≠0):
    |radialDeficit ξ|≤17*(coarseH J)^2:=by
  obtain ⟨hL,hU⟩:=boundaryProfile_support h
  have hA:= (lt_div_iff₀ (sq_pos_of_pos (coarseH_pos J))).mp hL
  have hB:= (div_lt_iff₀ (sq_pos_of_pos (coarseH_pos J))).mp hU
  exact abs_le.mpr ⟨by linarith [sq_nonneg (coarseH J)],hB.le⟩

lemma norm_plane_sq (x:Plane):‖x‖^2=(x 0)^2+(x 1)^2:=by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]

lemma edge_local_coordinates {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {J:ℕ} (hd:coarseH J≤1/1024) (h1:1/(N:ℝ)≤coarseH J) (h2:coarseH J≤2/(N:ℝ))
    {ξ:Plane} (hξ:ξ∈edgeArcCell N α J j):
    |tac (normalAngle N α j) (ξ-edgeCenter N α j)|≤168*coarseH J ∧
    |coord (normalAngle N α j) (ξ-edgeCenter N α j)|≤30000*(coarseH J)^2:=by
  let δ:=coarseH J
  let θ:=normalAngle N α j
  let c:=edgeCenter N α j
  let a:=apothem N
  have hδ:0<δ:=coarseH_pos J
  have hδsq:δ^2≤δ:=by nlinarith [mul_nonneg hδ.le (show 0≤1-δ by linarith)]
  have hA:=apothem_large hN
  have hA1:=apothem_le_one N
  have hpos:=apothem_pos (by omega:3≤N)
  have hcx:|c 0|≤1:=by
    change |a*Real.cos θ|≤1
    rw [abs_mul,abs_of_pos hpos]
    exact (mul_le_mul hA1 (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have Hξ:=boundary_support_geometry (show coarseH J≤1/128 by linarith) hξ.2.2 hξ.2.1
  have hx:=upperEdge_horizontal_close hN hj h1 h2 hξ.1
  have hcy:=edgeCenter_ypos hN hj
  have HR:=boundary_support_deficit hξ.2.2
  have HA:=apothem_deficit hN h1
  have Hdiff:|‖ξ‖^2-‖c‖^2|≤33*δ^2:=by
    rw [edgeCenter_norm_sq]
    rw [radialDeficit_norm] at HR
    calc
      _=|(1-apothem N^2)-(1-‖ξ‖^2)|:=by congr 1;ring
      _≤|1-apothem N^2|+|1-‖ξ‖^2|:=abs_sub _ _
      _≤_:=by rw [abs_of_nonneg HA.1];linarith [HA.2,HR]
  have Hxsq:|(ξ 0)^2-(c 0)^2|≤8*δ:=by
    rw [show (ξ 0)^2-(c 0)^2=(ξ 0-c 0)*(ξ 0+c 0) by ring,abs_mul]
    have Hsum:|ξ 0+c 0|≤2:=(abs_add_le _ _).trans (by linarith [Hξ.1,hcx])
    exact (mul_le_mul hx Hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have Hysq:|(ξ 1)^2-(c 1)^2|≤41*δ:=by
    rw [norm_plane_sq,norm_plane_sq] at Hdiff
    calc
      _=|((ξ 0)^2+(ξ 1)^2-((c 0)^2+(c 1)^2))-((ξ 0)^2-(c 0)^2)|:=by congr 1;ring
      _≤_:=by exact abs_sub _ _
      _≤_:=by linarith [Hdiff,Hxsq,hδsq]
  have hy:|ξ 1-c 1|≤164*δ:=by
    rw [show (ξ 1)^2-(c 1)^2=(ξ 1-c 1)*(ξ 1+c 1) by ring,abs_mul,
      abs_of_nonneg (show 0≤ξ 1+c 1 by change 0≤c 1 at hcy;linarith [Hξ.2.1,hcy])] at Hysq
    have HH:|ξ 1-c 1| *(1/4:ℝ)≤41*δ:=(mul_le_mul_of_nonneg_left (by linarith [hξ.2.1,hcy]) (abs_nonneg _)).trans Hysq
    linarith
  have hT:|tac θ (ξ-c)|≤168*δ:=by
    unfold tac
    simp only [PiLp.sub_apply]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_neg]
    have H1:=mul_le_mul hx (abs_le.mpr ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩) (abs_nonneg _) (by positivity)
    have H2:=mul_le_mul hy (abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) (abs_nonneg _) (by positivity)
    linarith
  have hC:|coord θ (ξ-c)|≤168*δ:=by
    unfold coord
    simp only [PiLp.sub_apply]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have H1:=mul_le_mul hx (abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) (abs_nonneg _) (by positivity)
    have H2:=mul_le_mul hy (abs_le.mpr ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩) (abs_nonneg _) (by positivity)
    linarith
  have HC:coord θ c=a:=edgeCenter_coord N α j
  have HT:tac θ c=0:=edgeCenter_tac N α j
  rw [coord_sub,HC] at hC
  rw [tac_sub,HT,sub_zero] at hT
  have hDom:1≤coord θ ξ+a:=by
    have H:= (abs_le.mp hC).1
    change |coord θ ξ-a|≤168*δ at hC
    have hd':δ≤1/1024:=hd
    linarith [hA,H,hd']
  have Hsq:|coord θ ξ^2-a^2|≤30000*δ^2:=by
    have HE:=coord_tac_sq θ ξ
    have hTT:=pow_le_pow_left₀ (abs_nonneg _) hT 2
    rw [sq_abs] at hTT
    calc
      _=|(‖ξ‖^2-a^2)-(tac θ ξ)^2|:=by congr 1;linear_combination HE
      _≤|‖ξ‖^2-a^2|+|(tac θ ξ)^2|:=abs_sub _ _
      _≤_:=by rw [edgeCenter_norm_sq] at Hdiff;rw [abs_of_nonneg (sq_nonneg (tac θ ξ))];nlinarith
  have Hfinal:|coord θ ξ-a|≤30000*δ^2:=by
    rw [show coord θ ξ^2-a^2=(coord θ ξ-a)*(coord θ ξ+a) by ring,abs_mul,abs_of_nonneg (show 0≤coord θ ξ+a by linarith)] at Hsq
    exact (le_mul_of_one_le_right (abs_nonneg _) hDom).trans Hsq
  exact ⟨by rw [tac_sub,HT,sub_zero];exact hT,by rw [coord_sub,HC];exact Hfinal⟩

def edgeForward (δ θ:ℝ) (hδ:0<δ):Plane≃ₗ[ℝ]Plane:=
  LinearEquiv.ofBijective (shiftLinear δ⁻¹ (δ^2)⁻¹ θ) (by
    constructor
    · intro x y hh
      have H:=tac_shift δ⁻¹ (δ^2)⁻¹ θ x
      have H':=tac_shift δ⁻¹ (δ^2)⁻¹ θ y
      rw [hh, H',div_inv_eq_mul,div_inv_eq_mul] at H
      have G:=coord_shift δ⁻¹ (δ^2)⁻¹ θ x
      have G':=coord_shift δ⁻¹ (δ^2)⁻¹ θ y
      rw [hh,G',div_inv_eq_mul,div_inv_eq_mul] at G
      apply PiLp.ext
      intro i;fin_cases i
      · exact mul_right_cancel₀ hδ.ne' H.symm
      · exact mul_right_cancel₀ (sq_pos_of_pos hδ).ne' G.symm
    · intro x
      refine ⟨!₂[tac θ x/δ,coord θ x/δ^2],?_⟩
      rw [shiftLinear_apply]
      unfold shift
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,div_inv_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,tangent,normal,div_mul_cancel₀ _ hδ.ne',div_mul_cancel₀ _ (sq_pos_of_pos hδ).ne',tac,coord]
      · linear_combination (x 0) * (Real.cos_sq_add_sin_sq θ)
      · linear_combination (x 1) * (Real.cos_sq_add_sin_sq θ))

def edgeNormalization (δ θ:ℝ) (hδ:0<δ):Plane≃ₗ[ℝ]Plane:=(edgeForward δ θ hδ).symm

lemma edgeForward_apply (δ θ:ℝ) (hδ:0<δ) (z:Plane):
    edgeForward δ θ hδ z=(δ*z 0)•tangent θ+(δ^2*z 1)•normal θ:=by
  change shiftLinear δ⁻¹ (δ^2)⁻¹ θ z=_
  rw [shiftLinear_apply]
  unfold shift
  simp [div_inv_eq_mul,mul_comm]

lemma edgeNormalization_apply (δ θ:ℝ) (hδ:0<δ) (x:Plane):
    edgeNormalization δ θ hδ x=!₂[tac θ x/δ,coord θ x/δ^2]:=by
  let z:=edgeNormalization δ θ hδ x
  have hz:edgeForward δ θ hδ z=x:=LinearEquiv.apply_symm_apply _ _
  change shiftLinear δ⁻¹ (δ^2)⁻¹ θ z=x at hz
  have H:=tac_shift δ⁻¹ (δ^2)⁻¹ θ z
  have H':=coord_shift δ⁻¹ (δ^2)⁻¹ θ z
  rw [hz,div_inv_eq_mul] at H H'
  apply PiLp.ext
  intro i
  fin_cases i
  · change z 0=tac θ x/δ
    rw [H,mul_div_cancel_right₀ _ hδ.ne']
  · change z 1=coord θ x/δ^2
    rw [H',mul_div_cancel_right₀ _ (sq_pos_of_pos hδ).ne']

lemma edgeNormalization_jacobian (δ θ:ℝ) (hδ:0<δ):
    jacobian (edgeNormalization δ θ hδ)=δ*δ^2:=by
  unfold jacobian edgeNormalization
  rw [det_equiv_symm,inv_inv]
  change |LinearMap.det (shiftLinear δ⁻¹ (δ^2)⁻¹ θ)|=_
  rw [shiftLinear_det (inv_pos.mpr hδ) (inv_pos.mpr (sq_pos_of_pos hδ)),abs_neg,_root_.mul_inv_rev,inv_inv,inv_inv,abs_of_pos (by positivity)]
  ring

lemma edgeNormalization_adjoint (δ θ:ℝ) (hδ:0<δ) (x:Plane):
    LinearMap.adjoint (edgeNormalization δ θ hδ).symm.toLinearMap x=!₂[δ*tac θ x,δ^2*coord θ x]:=by
  let y:=LinearMap.adjoint (edgeNormalization δ θ hδ).symm.toLinearMap x
  let z:Plane:=!₂[δ*tac θ x,δ^2*coord θ x]
  have H:∀ v:Plane,inner ℝ v y=inner ℝ v z:=by
    intro v
    unfold y
    rw [LinearMap.adjoint_inner_right]
    change inner ℝ (edgeForward δ θ hδ v) x=_
    rw [edgeForward_apply]
    unfold z
    simp [PiLp.inner_apply,Fin.sum_univ_two,tangent,normal,tac,coord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have H' := H (y-z)
  have H'' : inner ℝ (y-z) (y-z)=0:=by rw [inner_sub_right,H',sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp H'')

end
end R210.Actual

end

/-! ## R210.ActualEdgePackets -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def boundaryUBump : ContDiffBump (0:ℝ):=⟨168,169,by norm_num,by norm_num⟩
def boundaryVBump : ContDiffBump (0:ℝ):=⟨30000,30001,by norm_num,by norm_num⟩

def edgeParameters (δ a θ:ℝ):PacketParameter:=
  ![(1-a^2)/δ^2,0,-2*a,-1,0,-δ^2,
    a*Real.cos θ,-δ*Real.sin θ,δ^2*Real.cos θ,
    a*Real.sin θ,δ*Real.cos θ,δ^2*Real.sin θ]

lemma edgeParameters_bound {N:ℕ} (hN:128≤N) {δ θ:ℝ}
    (hδ:0<δ) (hδ1:δ≤1) (hd:1/(N:ℝ)≤δ):
    ∀ i,|edgeParameters δ (apothem N) θ i|≤16:=by
  have H:=apothem_deficit hN hd
  have hA:0≤apothem N:=(apothem_pos (by omega)).le
  have hA1:=apothem_le_one N
  have hs:|Real.sin θ|≤1:=abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hc:|Real.cos θ|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hδsq:δ^2≤1:=pow_le_pow_left₀ hδ.le hδ1 2 |>.trans_eq (by norm_num)
  have H0:|(1-apothem N^2)/δ^2|≤16:=by rw [abs_of_nonneg (div_nonneg H.1 (sq_nonneg _))];exact (div_le_iff₀ (sq_pos_of_pos hδ)).mpr H.2
  have H1:|apothem N*Real.cos θ|≤1:=by rw [abs_mul,abs_of_nonneg hA];exact (mul_le_mul hA1 hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H2:|apothem N*Real.sin θ|≤1:=by rw [abs_mul,abs_of_nonneg hA];exact (mul_le_mul hA1 hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H3:|δ*Real.sin θ|≤1:=by rw [abs_mul,abs_of_pos hδ];exact (mul_le_mul hδ1 hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H4:|δ*Real.cos θ|≤1:=by rw [abs_mul,abs_of_pos hδ];exact (mul_le_mul hδ1 hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H5:|δ^2*Real.sin θ|≤1:=by rw [abs_mul,abs_of_nonneg (sq_nonneg _)];exact (mul_le_mul hδsq hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H6:|δ^2*Real.cos θ|≤1:=by rw [abs_mul,abs_of_nonneg (sq_nonneg _)];exact (mul_le_mul hδsq hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  intro i
  fin_cases i <;> simp [edgeParameters,abs_mul,abs_of_nonneg hA,abs_of_pos hδ,abs_of_nonneg (sq_nonneg δ)] <;> try linarith [H0,H1,H2,H3,H4,H5,H6]
  all_goals nlinarith

lemma edgeAffine_eq (δ a θ:ℝ) (hδ:0<δ) (z:Plane):
    normalizedAffine (edgeParameters δ a θ) z=a•normal θ+edgeForward δ θ hδ z:=by
  rw [edgeForward_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [normalizedAffine,edgeParameters,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,normal,tangent] <;> ring

lemma edgePoly_eq (δ a θ:ℝ) (hδ:0<δ) (z:Plane):
    normalizedPoly (edgeParameters δ a θ) z=radialDeficit (a•normal θ+edgeForward δ θ hδ z)/δ^2:=by
  rw [edgeForward_apply]
  unfold normalizedPoly radialDeficit
  simp [edgeParameters,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,normal,tangent]
  field_simp [hδ.ne']
  linear_combination (a^2+2*a*δ^2*z 1+δ^4*(z 1)^2+δ^2*(z 0)^2)*(Real.cos_sq_add_sin_sq θ)

def edgeBase (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (δ a θ:ℝ):𝓢(Plane,ℂ):=
  normalizedPacketSchwartz boundaryProfile Q boundaryProfile_smooth hQ
    boundaryUBump boundaryVBump (edgeParameters δ a θ)

def edgePacket (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (δ a θ:ℝ) (hδ:0<δ):Spectrum:=
  (spectrumOfSchwartz (pullSchwartz (edgeNormalization δ θ hδ) (edgeBase Q hQ δ a θ))).translate (a•normal θ)

lemma edgePacket_apply (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (J:ℕ) (a θ:ℝ) (ξ:Plane):
    edgePacket Q hQ (coarseH J) a θ (coarseH_pos J) ξ =
      ↑(boundaryFn J ξ*Q ξ*
        boundaryUBump (tac θ (ξ-a•normal θ)/(coarseH J))*
        boundaryVBump (coord θ (ξ-a•normal θ)/(coarseH J)^2)):=by
  let δ:=coarseH J
  let hδ:=coarseH_pos J
  let z:=edgeNormalization δ θ hδ (ξ-a•normal θ)
  have he:edgeForward δ θ hδ z=ξ-a•normal θ:=LinearEquiv.apply_symm_apply _ _
  have hE:a•normal θ+edgeForward δ θ hδ z=ξ:=by rw [he];abel
  change normalizedPacketFamily boundaryProfile Q boundaryUBump boundaryVBump (edgeParameters δ a θ,z)=_
  unfold normalizedPacketFamily
  rw [edgeAffine_eq δ a θ hδ,edgePoly_eq δ a θ hδ,hE]
  have H:=edgeNormalization_apply δ θ hδ (ξ-a•normal θ)
  change z=!₂[tac θ (ξ-a•normal θ)/δ,coord θ (ξ-a•normal θ)/δ^2] at H
  rw [H]
  rfl

lemma edgePacket_support (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (J:ℕ) (a θ:ℝ) (ξ:Plane)
    (h:ξ-a•normal θ∉rectangle (coarseH J) ((coarseH J)^2) θ 30001):
    edgePacket Q hQ (coarseH J) a θ (coarseH_pos J) ξ=0:=by
  rw [edgePacket_apply]
  have hδ:=coarseH_pos J
  change ¬(|tac θ (ξ-a•normal θ)|≤30001*coarseH J∧|coord θ (ξ-a•normal θ)|≤30001*(coarseH J)^2) at h
  by_cases hU : |tac θ (ξ-a•normal θ)|≤30001*coarseH J
  · have hV : 30001*(coarseH J)^2 < |coord θ (ξ-a•normal θ)|:=lt_of_not_ge (fun hh=>h ⟨hU,hh⟩)
    have H:boundaryVBump (coord θ (ξ-a•normal θ)/(coarseH J)^2)=0:=by
      apply boundaryVBump.zero_of_le_dist
      change (30001:ℝ)≤dist _ 0
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos hδ)]
      exact ((le_div_iff₀ (sq_pos_of_pos hδ)).mpr hV.le)
    simp [H]
  · have hU' : 30001*coarseH J < |tac θ (ξ-a•normal θ)|:=lt_of_not_ge hU
    have H:boundaryUBump (tac θ (ξ-a•normal θ)/(coarseH J))=0:=by
      apply boundaryUBump.zero_of_le_dist
      change (169:ℝ)≤dist _ 0
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hδ]
      exact (le_div_iff₀ hδ).mpr (by linarith [hU',hδ])
    simp [H]

lemma edgePacket_cutoff_eq (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {J:ℕ} (hd:coarseH J≤1/1024) (h1:1/(N:ℝ)≤coarseH J) (h2:coarseH J≤2/(N:ℝ))
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) {ξ:Plane}
    (hx:ξ 0∈Icc (edgeLeft N α j) (edgeRight N α j)):
    edgePacket Q hQ (coarseH J) (apothem N) (normalAngle N α j) (coarseH_pos J) ξ=↑(boundaryFn J ξ*Q ξ):=by
  by_cases hB:boundaryFn J ξ=0
  · rw [edgePacket_apply,hB];simp
  by_cases hQ0:Q ξ=0
  · rw [edgePacket_apply,hQ0];simp
  have H:=edge_local_coordinates hN hj hd h1 h2 (show ξ∈edgeArcCell N α J j from ⟨hx,hQsup ξ hQ0,hB⟩)
  have hδ:=coarseH_pos J
  have HU:boundaryUBump (tac (normalAngle N α j) (ξ-edgeCenter N α j)/coarseH J)=1:=by
    apply boundaryUBump.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hδ]
    change _≤(168:ℝ)
    exact (div_le_iff₀ hδ).mpr H.1
  have HV:boundaryVBump (coord (normalAngle N α j) (ξ-edgeCenter N α j)/(coarseH J)^2)=1:=by
    apply boundaryVBump.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hδ)]
    change _≤(30000:ℝ)
    exact (div_le_iff₀ (sq_pos_of_pos hδ)).mpr H.2
  rw [edgePacket_apply]
  rw [←show edgeCenter N α j=apothem N•normal (normalAngle N α j) from rfl,HU,HV,mul_one,mul_one]

theorem actual_edge_kernel_uniform (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q):
    ∃ C:ℝ,0≤C∧∀ {N:ℕ} (hN:128≤N) (δ θ:ℝ) (hδ:0<δ),δ≤1→1/(N:ℝ)≤δ→∀ z,
      ‖(edgePacket Q hQ δ (apothem N) θ hδ).inverse z‖≤C*kernelP δ (δ^2) θ z:=by
  obtain ⟨B,hB,HB⟩:=normalizedPacket_uniform_energy boundaryProfile Q boundaryProfile_smooth hQ boundaryUBump boundaryVBump 16
  refine ⟨729*B,by positivity,?_⟩
  intro N hN δ θ hδ hd hd' z
  let a:=apothem N
  let A:=edgeNormalization δ θ hδ
  let p:=edgeParameters δ a θ
  let s:=edgeBase Q hQ δ a θ
  have hP:=edgeParameters_bound hN hδ hd hd' (θ:=θ)
  have H:=actual_kernel_decay s hB (by simpa [s,edgeBase,p,partialIter] using HB p hP 0 0 1 (by norm_num) (by norm_num) (by norm_num))
    (fun i=>by simpa [s,edgeBase,p] using HB p hP i 6 1 (by norm_num) (by norm_num) (by norm_num))
  unfold edgePacket
  rw [Spectrum.inverse_translate_norm,actual_linear_kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (jacobian_pos A)]
  change jacobian A*‖(spectrumOfSchwartz s).inverse (LinearMap.adjoint A.symm.toLinearMap z)‖≤_
  rw [edgeNormalization_jacobian,edgeNormalization_adjoint]
  have HH:=mul_le_mul_of_nonneg_left (H (!₂[δ*tac θ z,δ^2*coord θ z])) (by positivity:0≤δ*δ^2)
  refine HH.trans_eq ?_
  unfold kernelP weight weightScale
  simp [abs_mul,abs_of_pos hδ,abs_of_nonneg (sq_nonneg δ)]
  ring

end
end R210.Actual

end

/-! ## R210.ActualShearNormalize -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def shearMap (h d slope:ℝ):Plane→ₗ[ℝ]Plane:=
  Matrix.toEuclideanLin !![h⁻¹,0; -slope/d,d⁻¹]

lemma shearMap_apply (h d slope:ℝ) (x:Plane):
    shearMap h d slope x=!₂[x 0/h,(x 1-slope*x 0)/d]:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [shearMap,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

def shearEquiv (h d slope:ℝ) (hh:0<h) (hd:0<d):Plane≃ₗ[ℝ]Plane:=
  LinearEquiv.ofBijective (shearMap h d slope) (by
    constructor
    · intro x y H
      rw [shearMap_apply,shearMap_apply] at H
      have H0:=congrArg (fun x:Plane=>x 0) H
      have H1:=congrArg (fun x:Plane=>x 1) H
      simp at H0 H1
      have E0:x 0=y 0:=(div_left_inj' hh.ne').mp H0
      have E1:x 1=y 1:=by have HX:=(div_left_inj' hd.ne').mp H1;rw [E0] at HX;linarith
      apply PiLp.ext;intro i;fin_cases i <;> assumption
    · intro y
      refine ⟨!₂[h*y 0,d*y 1+slope*h*y 0],?_⟩
      rw [shearMap_apply]
      apply PiLp.ext;intro i;fin_cases i <;> simp <;> field_simp [hh.ne',hd.ne'] <;> ring)

lemma shearEquiv_apply (h d slope:ℝ) (hh:0<h) (hd:0<d) (x:Plane):
    shearEquiv h d slope hh hd x=!₂[x 0/h,(x 1-slope*x 0)/d]:=shearMap_apply h d slope x

def fineParameters (t h δ slope:ℝ):PacketParameter:=
  ![0, -2*h*(t+R210.upperArc t*slope)/δ^2, -2*R210.upperArc t,
    -(h^2/δ^2)*(1+slope^2), -2*h*slope, -δ^2,
    t,h,0,R210.upperArc t,h*slope,δ^2]

lemma fine_normalizedAffine (t h δ slope:ℝ) (hh:0<h) (hδ:0<δ) (ξ:Plane):
    let A:=shearEquiv h (δ^2) slope hh (sq_pos_of_pos hδ)
    let c:=!₂[t,R210.upperArc t]
    normalizedAffine (fineParameters t h δ slope) (A ξ-A c)=ξ:=by
  intro A c
  rw [←map_sub]
  unfold A
  rw [shearEquiv_apply]
  unfold normalizedAffine fineParameters c
  apply PiLp.ext;intro i;fin_cases i <;> simp [PiLp.sub_apply] <;> field_simp [hh.ne',hδ.ne'] <;> ring

lemma fine_normalizedPoly (t h δ slope:ℝ) (hh:0<h) (hδ:0<δ) (ht:|t|≤1) (ξ:Plane):
    let A:=shearEquiv h (δ^2) slope hh (sq_pos_of_pos hδ)
    let c:=!₂[t,R210.upperArc t]
    normalizedPoly (fineParameters t h δ slope) (A ξ-A c)=
      (1-(ξ 0)^2-(ξ 1)^2)/δ^2:=by
  intro A c
  let z:=A ξ-A c
  have HAF:normalizedAffine (fineParameters t h δ slope) z=ξ:=fine_normalizedAffine t h δ slope hh hδ ξ
  have HX:=congrArg (fun x:Plane=>x 0) HAF
  have HY:=congrArg (fun x:Plane=>x 1) HAF
  change t+h*z 0+0*z 1=ξ 0 at HX
  change R210.upperArc t+h*slope*z 0+δ^2*z 1=ξ 1 at HY
  simp at HX
  change normalizedPoly (fineParameters t h δ slope) z=_
  rw [←HX,←HY]
  unfold normalizedPoly fineParameters
  simp
  have H:(R210.upperArc t)^2=1-t^2:=Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])
  field_simp [hδ.ne']
  linear_combination H

lemma fine_parameter_bound {t h δ D slope:ℝ} (ht:|t|≤1) (hh:0<h) (hδ:0<δ) (hδ1:δ≤1) (hhδ:h≤δ)
    (hD:0<D) (hHD:h*D=δ) (hSlope:|slope|≤10)
    (hSlopeErr:|slope+t/R210.upperArc t|≤1010*D*δ)
    (hb:0<R210.upperArc t) (hb1:R210.upperArc t≤1):
    ∀ i:Fin 12,|fineParameters t h δ slope i|≤10000:=by
  let b:=R210.upperArc t
  have H1:|t+b*slope|≤1010*D*δ:=by
    have hb0 : b ≠ 0 := hb.ne'
    rw [show t+b*slope=b*(slope+t/b) by field_simp [hb0] <;> ring,abs_mul,abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)).trans (by simpa using hSlopeErr)
  have H2:|(-2*h*(t+b*slope)/δ^2)|≤2020:=by
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_pos hh,abs_of_nonneg (sq_nonneg δ)]
    apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
    have H:=mul_le_mul_of_nonneg_left H1 (by positivity:0≤2*h)
    rw [show 2*h*(1010*D*δ)=2020*(h*D)*δ by ring,hHD] at H
    nlinarith
  have hSq:(h^2/δ^2)≤1:=(div_le_one (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hh.le hhδ 2)
  have hSlope2:slope^2≤100:=by have H:=pow_le_pow_left₀ (abs_nonneg _) hSlope 2;rw [sq_abs] at H;norm_num at H;exact H
  have H3:(h^2/δ^2)*(1+slope^2)≤101:=by
    exact (mul_le_mul_of_nonneg_right hSq (by positivity)).trans (by nlinarith)
  intro i
  fin_cases i <;> simp only [fineParameters,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,abs_zero,abs_neg] <;> try norm_num
  · have HH:=H2.trans (by norm_num: (2020:ℝ)≤10000)
    simpa [abs_div,abs_mul,abs_neg] using HH
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + slope ^ 2)]
    exact H3.trans (by norm_num : (101:ℝ) ≤ 10000)
  · rw [abs_of_pos hh]
    nlinarith [mul_le_mul hhδ hSlope (abs_nonneg slope) hδ.le]
  · nlinarith [sq_nonneg δ]
  · exact ht.trans (by norm_num)
  · rw [abs_of_pos hh];linarith
  · rw [abs_of_pos hb];linarith
  · rw [abs_of_pos hh];nlinarith [mul_le_mul hhδ hSlope (abs_nonneg slope) hδ.le]
  · nlinarith [sq_nonneg δ]

end
end R210.Actual

end

/-! ## R210.ActualArcPackets -/

@[expose] public section
namespace R210.Actual
open Set Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Quantitative tube around the true upper arc, in coordinates suitable
for a common-block affine normalization of fine packets. -/
theorem actual_arc_packet_geometry {δ h D C c L:ℝ}
    (hδ:0<δ) (hδ1:δ≤1) (hh:0<h) (hhδ:h≤δ) (hD:0<D) (hHD:h*D≤δ)
    (hC:0≤C) (hc:0<c) (hL:0≤L)
    {t t0 slope x y:ℝ} (ht:|t|≤1) (hx:|x|≤1) (hy:0≤y)
    (hY:c≤R210.upperArc t)
    (hArc:|x^2+y^2-1|≤C*δ^2)
    (hX:|x-t|≤h)
    (hSlope:|slope+t/R210.upperArc t|≤L*D*δ):
    |y-R210.upperArc t-slope*(x-t)|≤
      ((C+1+((C+2)/c)^2)/(2*c)+L)*δ^2:=by
  let b:=R210.upperArc t
  have hB:b^2=1-t^2:=Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])
  have hb:0<b:=hc.trans_le hY
  have hA:|x^2-t^2|≤2*h:=by
    rw [show x^2-t^2=(x-t)*(x+t) by ring,abs_mul]
    have H:|x+t|≤2:=(abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul hX H (abs_nonneg _) hh.le).trans_eq (by ring)
  have hY2:|y^2-b^2|≤C*δ^2+2*h:=by
    rw [show y^2-b^2=(x^2+y^2-1)-(x^2-t^2) by linarith [hB]]
    exact (abs_sub _ _).trans (by linarith)
  have hY1:|y-b|≤((C+2)/c)*δ:=by
    rw [show y^2-b^2=(y-b)*(y+b) by ring,abs_mul,abs_of_nonneg (by linarith:0≤y+b)] at hY2
    have H:|y-b| * c≤|y-b| * (y+b):=mul_le_mul_of_nonneg_left (by linarith [hY]) (abs_nonneg _)
    have H':C*δ^2+2*h≤(C+2)*δ:=by
      have HH:=mul_nonneg hC (mul_nonneg hδ.le (sub_nonneg.mpr hδ1))
      nlinarith
    apply le_of_mul_le_mul_right (a:=c) _ hc
    calc
      _≤(C+2)*δ:=(H.trans hY2).trans H'
      _=_:=by field_simp [hc.ne'] <;> ring
  have hX2:(x-t)^2≤δ^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hX.trans hhδ) 2
    rwa [sq_abs] at H
  have hYsq:(y-b)^2≤((C+2)/c)^2*δ^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) hY1 2
    rwa [sq_abs,mul_pow] at H
  have R:2*b*(y-b+(t/b)*(x-t))=(x^2+y^2-1)-(x-t)^2-(y-b)^2:=by
    field_simp [hb.ne'];linear_combination -hB
  have hR:|y-b+(t/b)*(x-t)|≤((C+1+((C+2)/c)^2)/(2*c))*δ^2:=by
    have H:=abs_sub ((x^2+y^2-1)-(x-t)^2) ((y-b)^2)
    have H':|2*b*(y-b+(t/b)*(x-t))|≤(C+1+((C+2)/c)^2)*δ^2:=by
      rw [R]
      refine H.trans ?_
      rw [abs_of_nonneg (sq_nonneg (y-b))]
      have H0:=abs_sub (x^2+y^2-1) ((x-t)^2)
      rw [abs_of_nonneg (sq_nonneg (x-t))] at H0
      nlinarith
    rw [abs_mul,abs_of_nonneg (by positivity:0≤2*b)] at H'
    have H0:=mul_le_mul_of_nonneg_right (show 2*c≤2*b by linarith) (abs_nonneg (y-b+(t/b)*(x-t)))
    have HT:=H0.trans H'
    apply le_of_mul_le_mul_left (a:=2*c) _ (by positivity)
    calc
      _≤_ :=HT
      _=_:=by field_simp [hc.ne'] <;> ring
  have hS:|(slope+t/b)*(x-t)|≤L*δ^2:=by
    rw [abs_mul]
    have H:=mul_le_mul hSlope hX (abs_nonneg _) (by positivity)
    have H2:=mul_le_mul_of_nonneg_left hHD (mul_nonneg hL hδ.le)
    nlinarith
  change |y-b-slope*(x-t)|≤_
  rw [show y-b-slope*(x-t)=(y-b+(t/b)*(x-t))-(slope+t/b)*(x-t) by ring]
  exact (abs_sub _ _).trans (by nlinarith)

end
end R210.Actual

end

/-! ## R210.ActualFineCenters -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2300000

def fineCenter {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):ℝ:=gridLeft (fineH m) (fineIndex m i)+fineH m/2
def activeFine {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Prop:=
  fineValid m i∧|fineCenter m i|≤99/100
def groupActive {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):Set (FineLabel j):=
  {i|activeFine m i∧blockIndex m i=k}

lemma fineCenter_close {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) {x:ℝ} (hx:x∈gridCell (fineH m) (fineIndex m i)):
    |x-fineCenter m i|≤fineH m/2:=by
  change gridLeft (fineH m) (fineIndex m i)<x∧x≤gridRight (fineH m) (fineIndex m i) at hx
  unfold fineCenter gridLeft gridRight at *
  exact abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩

lemma fineCenter_separated {j:ℕ} (m:ScaleLabel j) {i k:FineLabel j}
    (hi:fineValid m i) (hk:fineValid m k) (hij:i≠k):
    fineH m≤|fineCenter m i-fineCenter m k|:=by
  have hh:=fineH_pos m
  have hidx:fineIndex m i≠fineIndex m k:=fun H=>hij (fine_index_inj m i k hi hk H)
  unfold fineCenter gridLeft
  rcases lt_or_gt_of_ne hidx with H|H
  · have HC:(fineIndex m i:ℝ)+1 ≤ fineIndex m k:=by exact_mod_cast H
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
    nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]
  · have HC:(fineIndex m k:ℝ)+1 ≤ fineIndex m i:=by exact_mod_cast H
    rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le])]
    nlinarith [mul_nonneg (sub_nonneg.mpr HC) hh.le]

lemma upperArc_large {t:ℝ} (ht:|t|≤99/100):1/10≤R210.upperArc t:=by
  have H:0≤1-t^2:=by nlinarith [sq_abs t,abs_nonneg t]
  have hS:0≤R210.upperArc t:=Real.sqrt_nonneg _
  have hSq:(R210.upperArc t)^2=1-t^2:=Real.sq_sqrt H
  nlinarith [sq_abs t,abs_nonneg t]

lemma upperArc_le_one {t:ℝ}:R210.upperArc t≤1:=by unfold R210.upperArc;exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t] :1-t^2≤1)).trans_eq Real.sqrt_one

lemma arcSlope_bound {t:ℝ} (ht:|t|≤99/100):|(-t/R210.upperArc t)|≤10:=by
  have hb:0<R210.upperArc t:=lt_of_lt_of_le (by norm_num) (upperArc_large ht)
  rw [abs_div,abs_neg,abs_of_pos hb]
  exact (div_le_iff₀ hb).mpr (by linarith [upperArc_large ht])

lemma slope_lipschitz {t u:ℝ} (ht:|t|≤99/100) (hu:|u|≤99/100):
    |t/R210.upperArc t-u/R210.upperArc u|≤1010*|t-u|:=by
  let a:=R210.upperArc t
  let b:=R210.upperArc u
  have ha:1/10≤a:=upperArc_large ht
  have hb:1/10≤b:=upperArc_large hu
  have ha0:0<a:=by linarith
  have hb0:0<b:=by linarith
  have ha2:a^2=1-t^2:=Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])
  have hb2:b^2=1-u^2:=Real.sq_sqrt (by nlinarith [sq_abs u,abs_nonneg u])
  have H:|a-b|≤10*|t-u|:=by
    have H1:|a-b| * (a+b)=|u-t| * |u+t|:=by
      rw [←abs_of_nonneg (show 0≤a+b by linarith),←abs_mul,←abs_mul]
      congr 1;linarith [ha2,hb2]
    have H2:|u+t|≤2:=(abs_add_le _ _).trans (by linarith)
    rw [abs_sub_comm u t] at H1
    have H3:=mul_le_mul_of_nonneg_left (show 1/5≤a+b by linarith) (abs_nonneg (a-b))
    have H4:=mul_le_mul_of_nonneg_left H2 (abs_nonneg (t-u))
    nlinarith
  have H1:|t-u|/a≤10*|t-u|:=(div_le_iff₀ ha0).mpr (by nlinarith [mul_nonneg (abs_nonneg (t-u)) (show 0≤10*a-1 by linarith)])
  have Hab:1/100≤a*b:=by nlinarith [mul_nonneg (show 0≤a-1/10 by linarith) (show 0≤b-1/10 by linarith)]
  have H2:|u*(b-a)/(a*b)|≤1000*|t-u|:=by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos ha0 hb0),abs_sub_comm b a]
    apply (div_le_iff₀ (mul_pos ha0 hb0)).mpr
    have H0:=mul_le_mul (show |u|≤1 by linarith) H (abs_nonneg _) (by norm_num:0≤(1:ℝ))
    have H3:=mul_le_mul_of_nonneg_left Hab (show 0≤1000*|t-u| by positivity)
    linarith
  change |t/a-u/b|≤_
  rw [show t/a-u/b=(t-u)/a+u*(b-a)/(a*b) by field_simp;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos ha0]
  linarith

/-- Same coarse block implies actual fine-center distance at most Dδ,
including the padded index convention. -/
lemma same_block_center_close {j:ℕ} (m:ScaleLabel j) (i k:FineLabel j) (hi:fineValid m i) (hk:fineValid m k)
    (H:blockIndex m i=blockIndex m k):
    |fineCenter m i-fineCenter m k|≤dyadicD m*coarseH j:=by
  let D:=refineCount m
  have hD:0<D:=refineCount_pos m
  have Hq:i.1.val/D=k.1.val/D:=congrArg Fin.val H
  have H1:=Nat.mod_add_div i.1.val D
  have H2:=Nat.mod_add_div k.1.val D
  have Hmod1:=Nat.mod_lt i.1.val hD
  have Hmod2:=Nat.mod_lt k.1.val hD
  have HI:i.2.val<D:=hi
  have HK:k.2.val<D:=hk
  -- It suffices to count the whole D-by-D block in fine index units.
  have H1':fineIndex m i<(i.1.val/D+1)*D^2:=by
    unfold fineIndex
    have H3:i.1.val<(i.1.val/D+1)*D:=by rw [Nat.add_mul,one_mul,Nat.mul_comm _ D];omega
    have H4:=Nat.mul_le_mul_right D (show i.1.val+1≤(i.1.val/D+1)*D by omega)
    rw [Nat.add_mul,one_mul] at H4
    rw [pow_two,←Nat.mul_assoc]
    change i.1.val*D+i.2.val<_
    omega
  have H2':fineIndex m k<(k.1.val/D+1)*D^2:=by
    unfold fineIndex
    have H3:k.1.val<(k.1.val/D+1)*D:=by rw [Nat.add_mul,one_mul,Nat.mul_comm _ D];omega
    have H4:=Nat.mul_le_mul_right D (show k.1.val+1≤(k.1.val/D+1)*D by omega)
    rw [Nat.add_mul,one_mul] at H4
    rw [pow_two,←Nat.mul_assoc]
    change k.1.val*D+k.2.val<_
    omega
  have Hlo (l:FineLabel j): l.1.val/D*D^2≤fineIndex m l:=by
    unfold fineIndex
    rw [pow_two,←Nat.mul_assoc]
    change l.1.val/D*D*D≤l.1.val*D+l.2.val
    have H:=Nat.mul_le_mul_right D (Nat.div_mul_le_self l.1.val D)
    omega
  have Hdiff:|(fineIndex m i:ℝ)-fineIndex m k|≤(D:ℝ)^2:=by
    have H3:=Hlo i
    have H4:=Hlo k
    rw [Hq] at H1' H3
    rw [Nat.add_mul,one_mul] at H1' H2'
    have HA:fineIndex m i≤fineIndex m k+D^2:=by omega
    have HB:fineIndex m k≤fineIndex m i+D^2:=by omega
    have HA':(fineIndex m i:ℝ)≤(fineIndex m k:ℝ)+(D:ℝ)^2:=by exact_mod_cast HA
    have HB':(fineIndex m k:ℝ)≤(fineIndex m i:ℝ)+(D:ℝ)^2:=by exact_mod_cast HB
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hEq:(D:ℝ)=dyadicD m:=by unfold D refineCount dyadicD;norm_num
  unfold fineCenter gridLeft
  rw [show -1+(fineIndex m i:ℝ)*fineH m+fineH m/2-(-1+(fineIndex m k:ℝ)*fineH m+fineH m/2)=
    ((fineIndex m i:ℝ)-fineIndex m k)*fineH m by ring,abs_mul,abs_of_pos (fineH_pos m)]
  refine (mul_le_mul_of_nonneg_right Hdiff (fineH_pos m).le).trans_eq ?_
  unfold fineH
  rw [hEq]
  field_simp [show (refineCount m:ℝ)≠0 by exact_mod_cast hD.ne',←hEq] <;> ring

end
end R210.Actual

end

/-! ## R210.ActualFinePackets -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def fineBump : ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
def verticalBump : ContDiffBump (0:ℝ):=⟨3000000,3000001,by norm_num,by norm_num⟩

def groupSlope {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):ℝ:=
  if H:(groupActive m k).Nonempty then
    -(fineCenter m H.choose)/R210.upperArc (fineCenter m H.choose) else 0

lemma groupSlope_bound {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):|groupSlope m k|≤10:=by
  unfold groupSlope
  split_ifs with H
  · exact arcSlope_bound H.choose_spec.1.2
  · norm_num

lemma groupSlope_error {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (hi:i∈groupActive m k):
    |groupSlope m k+fineCenter m i/R210.upperArc (fineCenter m i)|≤1010*dyadicD m*coarseH j:=by
  have H:(groupActive m k).Nonempty:=⟨i,hi⟩
  unfold groupSlope
  rw [dif_pos H]
  have HH:=slope_lipschitz hi.1.2 H.choose_spec.1.2
  rw [show -fineCenter m H.choose/R210.upperArc (fineCenter m H.choose)+fineCenter m i/R210.upperArc (fineCenter m i)=
    fineCenter m i/R210.upperArc (fineCenter m i)-fineCenter m H.choose/R210.upperArc (fineCenter m H.choose) by ring]
  refine HH.trans ?_
  have h1:=same_block_center_close m i H.choose hi.1.1 H.choose_spec.1.1 (hi.2.trans H.choose_spec.2.symm)
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)

def groupShear {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j):Plane≃ₗ[ℝ]Plane:=
  shearEquiv (fineH m) ((coarseH j)^2) (groupSlope m k) (fineH_pos m) (sq_pos_of_pos (coarseH_pos j))

def packetCenter {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Plane:=!₂[fineCenter m i,R210.upperArc (fineCenter m i)]

lemma fine_active_param_bound {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (hi:i∈groupActive m k):
    ∀ a:Fin 12,|fineParameters (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k) a|≤10000:=by
  apply fine_parameter_bound (hi.1.2.trans (by norm_num)) (fineH_pos m) (coarseH_pos j) (coarseH_le_one j)
    _ (dyadicD_pos m) _ (groupSlope_bound m k) (groupSlope_error m k i hi)
    (lt_of_lt_of_le (by norm_num) (upperArc_large hi.1.2)) upperArc_le_one
  · rw [fineH_eq];exact (div_le_self (coarseH_pos j).le (dyadicD_one m))
  · rw [fineH_eq];exact div_mul_cancel₀ _ (dyadicD_pos m).ne'

def fineBase (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j):𝓢(Plane,ℂ):=
  if i∈groupActive m k then normalizedPacketSchwartz bandProfile Q bandProfile_smooth hQ fineBump verticalBump
    (fineParameters (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k)) else 0

lemma fineBase_support (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    tsupport (⇑(fineBase Q hQ m k i))⊆packetBox fineBump verticalBump:=by
  unfold fineBase
  split_ifs
  · exact normalizedPacketSchwartz_tsupp _ _ _ _ _ _ _
  · change closure (Function.support (fun _ :Plane=>(0:ℂ)))⊆_
    simp

lemma fineBase_compact (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    HasCompactSupport (⇑(fineBase Q hQ m k i)):=
  (packetBox_compact _ _).of_isClosed_subset isClosed_closure (fineBase_support Q hQ m k i)

def finePacket (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j):Spectrum:=
  spectrumOfSchwartz (pullSchwartz (groupShear m k)
    (translateCompactSchwartz (fineBase Q hQ m k i) (fineBase_compact Q hQ m k i)
      (groupShear m k (packetCenter m i))))

lemma finePacket_fn (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j) (ξ:Plane):
    finePacket Q hQ m k i ξ=
      if i∈groupActive m k then
      (↑(bandFn j ξ*Q ξ*fineBump ((ξ 0-fineCenter m i)/fineH m)*
        verticalBump ((ξ 1-R210.upperArc (fineCenter m i)-groupSlope m k*(ξ 0-fineCenter m i))/(coarseH j)^2)):ℂ)
      else 0:=by
  unfold finePacket
  change pullSchwartz (groupShear m k) (translateCompactSchwartz _ _ _) ξ=_
  rw [pullSchwartz_apply,translateCompactSchwartz_apply]
  unfold fineBase
  split_ifs with H
  · rw [normalizedPacketSchwartz_apply]
    unfold normalizedPacketFamily
    have H1:=fine_normalizedPoly (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k)
      (fineH_pos m) (coarseH_pos j) (H.1.2.trans (by norm_num)) ξ
    have H2:=fine_normalizedAffine (fineCenter m i) (fineH m) (coarseH j) (groupSlope m k)
      (fineH_pos m) (coarseH_pos j) ξ
    change normalizedPoly _ (groupShear m k ξ-groupShear m k (packetCenter m i))=_ at H1
    change normalizedAffine _ (groupShear m k ξ-groupShear m k (packetCenter m i))=_ at H2
    dsimp only
    rw [H1,H2]
    have H3:groupShear m k ξ-groupShear m k (packetCenter m i)=groupShear m k (ξ-packetCenter m i):=by rw [map_sub]
    rw [H3]
    unfold groupShear
    rw [shearEquiv_apply]
    simp [packetCenter,PiLp.sub_apply,bandFn,radialDeficit]
  · rfl

lemma finePacket_bound (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQb:∀ ξ,|Q ξ|≤1) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (ξ:Plane):
    ‖finePacket Q hQ m k i ξ‖≤1:=by
  rw [finePacket_fn]
  split_ifs
  · rw [Complex.norm_real]
    simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg fineBump.nonneg,abs_of_nonneg verticalBump.nonneg]
    have H0:=mul_le_mul (bandProfile_bound (radialDeficit ξ/(coarseH j)^2)) (hQb ξ) (abs_nonneg _) (by norm_num:0≤(1:ℝ))
    have H1':|bandFn j ξ| * |Q ξ|≤1:=by simpa [bandFn] using H0
    have H2': |bandFn j ξ| * |Q ξ| * fineBump ((ξ 0-fineCenter m i)/fineH m)≤1:=by
      simpa using mul_le_mul H1' fineBump.le_one fineBump.nonneg (by norm_num:0≤(1:ℝ))
    exact (mul_le_mul H2' verticalBump.le_one verticalBump.nonneg (by norm_num:0≤(1:ℝ))).trans_eq (by ring)

  · simp

lemma finePacket_nonzero (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j)
    (i:FineLabel j) (ξ:Plane) (h:finePacket Q hQ m k i ξ≠0):
    i∈groupActive m k ∧ bandFn j ξ≠0∧ |ξ 0-fineCenter m i|≤2*fineH m:=by
  rw [finePacket_fn] at h
  split_ifs at h with H
  · refine ⟨H,?_,?_⟩
    · intro hh;rw [hh,zero_mul,zero_mul,zero_mul,Complex.ofReal_zero] at h;exact h rfl
    · by_contra hn
      have hW:fineBump ((ξ 0-fineCenter m i)/fineH m)=0:=fineBump.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (fineH_pos m)]
        exact (le_div_iff₀ (fineH_pos m)).mpr (le_of_not_ge hn))
      simp [hW] at h
  · exact (h rfl).elim

end
end R210.Actual

end

/-! ## R210.ActualFinePacketKernel -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

lemma fineBase_tsupport_active (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j) (z:Plane)
    (hz:z∈tsupport (⇑(fineBase Q hQ m k i))):i∈groupActive m k:=by
  by_contra H
  unfold fineBase at hz
  rw [if_neg H] at hz
  change z∈closure (Function.support (fun _ :Plane=>(0:ℂ))) at hz
  simp at hz

lemma normalized_center_first {j:ℕ} (m:ScaleLabel j) (k:CoarseLabel j) (i:FineLabel j):
    groupShear m k (packetCenter m i) 0=fineCenter m i/fineH m:=by
  unfold groupShear
  rw [shearEquiv_apply]
  rfl

/-- The concrete fine packet family on a common slope block satisfies the
uniform L∞ combination estimate. Constants are independent of annular depth,
refinement parameter, and number of packets. -/
theorem actual_fine_group_kernel (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q):
    ∃ C:ℝ,0<C∧∀ (j:ℕ) (m:ScaleLabel j) (k:CoarseLabel j) (c:FineLabel j→ℂ),
      (∑ i,‖c i‖^2)≤1→
      Integrable (fun z=>∑ i,c i*(finePacket Q hQ m k i).inverse z)∧
      (∫ z,‖∑ i,c i*(finePacket Q hQ m k i).inverse z‖)≤C:=by
  obtain ⟨B,hB,HB⟩:=normalizedPacket_uniform_energy bandProfile Q bandProfile_smooth hQ fineBump verticalBump 10000
  let C:=1+Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*5*B)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro j m k c hc
  let s:=fineBase Q hQ m k
  let A:=groupShear m k
  let center:=fun i:FineLabel j=>A (packetCenter m i)
  have hO:∀ ξ,((univ.filter fun i=>ξ-center i∈tsupport (⇑(s i))).card:ℝ)≤5:=by
    intro ξ
    let U:=univ.filter fun i=>ξ-center i∈tsupport (⇑(s i))
    let r:=fun i=>fineCenter m i/fineH m
    have hAct:∀ i∈U,i∈groupActive m k:=fun i hi=>fineBase_tsupport_active Q hQ m k i _ (mem_filter.mp hi).2
    have hWin:∀ i∈U,|r i-ξ 0|≤2:=by
      intro i hi
      have H:=fineBase_support Q hQ m k i (mem_filter.mp hi).2
      change |(ξ-center i) 0|≤2∧|(ξ-center i) 1|≤_ at H
      rw [PiLp.sub_apply,show center i 0=r i from normalized_center_first m k i,abs_sub_comm] at H
      exact H.1
    have hSep:∀ i∈U,∀ k'∈U,i≠k'→1≤|r i-r k'|:=by
      intro i hi k' hk' hne
      have H:=fineCenter_separated m (hAct i hi).1.1 (hAct k' hk').1.1 hne
      unfold r
      rw [←sub_div,abs_div,abs_of_pos (fineH_pos m)]
      exact (le_div_iff₀ (fineH_pos m)).mpr (by simpa using H)
    have H:=separated_window_card U r (show 0<(1:ℝ) by norm_num) (show 0≤(2:ℝ) by norm_num) hSep hWin
    change (U.card:ℝ)≤5
    linarith
  have hE:∀ i,∀ a:Fin 2,∀ n l:ℕ,n≤6→1≤ l→l≤2→(∫ ξ,‖partialIter a n (s i) ξ‖^l)≤B:=by
    intro i a n l hn hl hl'
    unfold s fineBase
    split_ifs with hi
    · exact HB _ (fine_active_param_bound m k i hi) a n l hn hl hl'
    · have hh:partialIter a n (0:𝓢(Plane,ℂ))=0:=by induction n with
        | zero=>rfl
        | succ n ih=>simp [partialIter,ih (by omega),specPartial]
      rw [hh]
      have H:l≠0:=by omega
      simp [H,hB]
  have H:=translated_packet_bessel s (fineBase_compact Q hQ m k) center hB hO (fun i=>hE i 0 0 2 (by norm_num) (by norm_num) (by norm_num))
    (fun a i=>hE i a 2 2 (by norm_num) (by norm_num) (by norm_num)) A c hc
  change Integrable (fun z=>∑ i,c i*(finePacket Q hQ m k i).inverse z)∧_ at H
  exact ⟨H.1,H.2.trans (by unfold C;linarith)⟩

end
end R210.Actual

end

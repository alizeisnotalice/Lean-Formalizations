module
public import R604.PublicPaperVocabulary
public import R604.ActualOperatorDefinitions
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! ## R604.HL.ActualMaximal -/

@[expose] public section
namespace R604.HL
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

-- Source declaration relocated unchanged to PublicPaperVocabulary: X

-- Source declaration relocated unchanged to PublicPaperVocabulary: unitVolume
lemma unitVolume_pos (d:ℕ):0< unitVolume d:=measure_ball_pos volume _ zero_lt_one
lemma unitVolume_ne_top (d:ℕ):unitVolume d≠⊤:=measure_ball_lt_top.ne

lemma volume_ball_scale {d:ℕ} [Nonempty (Fin d)] (x:X d) {r:ℝ} (hr:0< r):
    volume (ball x r)=ENNReal.ofReal (r^d)*unitVolume d := by
  rw [EuclideanSpace.volume_ball,unitVolume,EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin,one_pow,one_mul]
  rw [ENNReal.ofReal_pow hr.le,ENNReal.ofReal_one,one_pow,one_mul]

lemma volume_ball_continuousAt {d:ℕ} [Nonempty (Fin d)] (x:X d) {r:ℝ} (hr:0< r):
    ContinuousAt (fun s:ℝ=>volume (ball x s)) r := by
  have H:ContinuousAt (fun s:ℝ=>ENNReal.ofReal (s^d)*unitVolume d) r:=
    (ENNReal.continuous_mul_const (unitVolume_ne_top d)).continuousAt.comp (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_id.pow d))
  apply H.congr
  filter_upwards [Ioi_mem_nhds hr] with s hs using (volume_ball_scale x hs).symm

/-- Actual nonnegative average: extended values prevent accidental replacement
of the supremum of an unbounded real family by zero. -/
def posBallAvg {d:ℕ} (g:X d→ℝ≥0∞) (x:X d) (r:ℝ):ℝ≥0∞:=
  (∫⁻ z in ball x r,g z)/(volume (ball x r))

def posApertureAvg {d:ℕ} (α:ℝ) (g:X d→ℝ≥0∞) (r:ℝ) (x:X d):ℝ≥0∞:=
  ⨆ y:X d,if 0< r ∧ dist y x≤α*r then posBallAvg g y r else 0

def posMax {d:ℕ} (α:ℝ) (g:X d→ℝ≥0∞) (x:X d):ℝ≥0∞:=
  ⨆ r:ℝ,posApertureAvg α g r x

lemma posAvg_le_max {d:ℕ} {α r:ℝ} (hr:0< r) {g:X d→ℝ≥0∞} {x y:X d}
    (hxy:dist y x≤α*r):
    posBallAvg g y r≤ posMax α g x := by
  have h:=le_iSup (fun z:X d=>if 0< r ∧ dist z x≤α*r then posBallAvg g z r else 0) y
  rw [if_pos ⟨hr,hxy⟩] at h
  exact h.trans (le_iSup (fun s=>posApertureAvg α g s x) r)

lemma posMax_witness {d:ℕ} {α:ℝ} {g:X d→ℝ≥0∞} {x:X d} {c:ℝ≥0∞}
    (h:c< posMax α g x):
    ∃r:ℝ,0< r ∧ ∃y:X d,dist y x≤α*r ∧ c< posBallAvg g y r := by
  unfold posMax posApertureAvg at h
  obtain ⟨r,hr⟩:=lt_iSup_iff.mp h
  obtain ⟨y,hy⟩:=lt_iSup_iff.mp hr
  split_ifs at hy with hc
  · exact ⟨r,hc.1,y,hc.2,hy⟩
  · exact (not_lt_of_ge (zero_le : 0 ≤ c) hy).elim

lemma posAvg_mul_vol {d:ℕ} (g:X d→ℝ≥0∞) (x:X d) {r:ℝ} (hr:0< r):
    posBallAvg g x r * volume (ball x r) = ∫⁻ z in ball x r,g z := by
  unfold posBallAvg
  exact ENNReal.div_mul_cancel ((measure_ball_pos volume x hr).ne') measure_ball_lt_top.ne

lemma lt_posBallAvg_iff {d:ℕ} (g:X d→ℝ≥0∞) (x:X d) {r:ℝ} (hr:0< r) {c:ℝ≥0∞}:
    c< posBallAvg g x r ↔ c*volume (ball x r)<∫⁻ z in ball x r,g z := by
  rw [← posAvg_mul_vol g x hr]
  constructor
  · intro h
    simpa [mul_comm] using ENNReal.mul_lt_mul_right ((measure_ball_pos volume x hr).ne') measure_ball_lt_top.ne h
  · intro h
    by_contra! hle
    have hh : posBallAvg g x r * volume (ball x r) ≤ c * volume (ball x r) := by gcongr
    exact not_lt_of_ge hh h

lemma posBallAvg_compare_bigger {d:ℕ} (g:X d→ℝ≥0∞) {x y:X d} {r s:ℝ}
    (hr:0< r) (hs:0< s) (hB:ball x r⊆ball y s) {c:ℝ≥0∞}
    (h:c*volume (ball y s)<∫⁻ z in ball x r,g z):
    c< posBallAvg g y s :=
  (lt_posBallAvg_iff g y hs).mpr (h.trans_le (lintegral_mono_set hB))

/-- A lower level at the actual maximal operator remains true in an open
neighborhood, enlarging the original radius by an arbitrarily small amount. -/
theorem posMax_lowerSemicontinuous {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (g:X d→ℝ≥0∞):
    LowerSemicontinuous (posMax α g) := by
  intro x c hc
  obtain ⟨r,hr,y,hxy,havg⟩:=posMax_witness hc
  have hvol:= (lt_posBallAvg_iff g y hr).mp havg
  have hcfin:c≠⊤:=ne_top_of_lt havg
  have hC:ContinuousAt (fun s:ℝ=>c*volume (ball y s)) r:=
    (ENNReal.continuous_const_mul hcfin).continuousAt.comp (volume_ball_continuousAt y hr)
  have he:∀ᶠ s:ℝ in 𝓝 r,c*volume (ball y s)<∫⁻ z in ball y r,g z :=
    hC.eventually (Iio_mem_nhds hvol)
  have he':∀ᶠ s:ℝ in 𝓝[>] r,c*volume (ball y s)<∫⁻ z in ball y r,g z :=
    he.filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hsc,hrs⟩:=(he'.and (self_mem_nhdsWithin:∀ᶠ s in 𝓝[>] r,r< s)).exists
  have hs:0< s:=hr.trans hrs
  by_cases hz:α=0
  · subst α
    have hy:y=x:=dist_eq_zero.mp (le_antisymm (by simpa using hxy) dist_nonneg)
    subst y
    have he:∀ᶠ x':X d in 𝓝 x,dist x' x< s-r:=ball_mem_nhds _ (by linarith)
    filter_upwards [he] with x' hx'
    have hB:ball x r⊆ball x' s:=by
      intro z hz
      have h:=dist_triangle z x x'
      rw [dist_comm x x'] at h
      exact lt_of_le_of_lt h (by linarith [show dist z x< r from hz])
    have hV:volume (ball x' s)=volume (ball x s):=by rw [volume_ball_scale x' hs,volume_ball_scale x hs]
    have hAvg:=posBallAvg_compare_bigger g hr hs hB (hV.symm ▸ hsc)
    exact hAvg.trans_le (posAvg_le_max hs (by simp))
  · have hα0:0<α:=lt_of_le_of_ne hα (Ne.symm hz)
    have hxy':dist y x<α*s:=hxy.trans_lt (mul_lt_mul_of_pos_left hrs hα0)
    have hC:ContinuousAt (fun x':X d=>dist y x') x:=continuousAt_const.dist continuousAt_id
    have he:∀ᶠ x':X d in 𝓝 x,dist y x'<α*s:=hC.eventually (Iio_mem_nhds hxy')
    filter_upwards [he] with x' hx'
    exact (posBallAvg_compare_bigger g hr hs (ball_subset_ball hrs.le) hsc).trans_le
      (posAvg_le_max hs hx'.le)

theorem posMax_measurable {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (g:X d→ℝ≥0∞):
    Measurable (posMax α g):=(posMax_lowerSemicontinuous hα g).measurable

end
end R604.HL

end

/-! ## R604.HL.ActualWeakType -/

@[expose] public section
namespace R604.HL
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma radius_level_bound {d:ℕ} (hd:0< d) [Nonempty (Fin d)] (g:X d→ℝ≥0∞)
    (hg:(∫⁻ z,g z)≠⊤) {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤)
    {r:ℝ} (hr:0< r) (x:X d) (h:c< posBallAvg g x r):
    r ≤ max 1 ((∫⁻ z,g z).toReal/(c.toReal*(unitVolume d).toReal)) := by
  have hh:=((lt_posBallAvg_iff g x hr).mp h).le.trans
    (lintegral_mono' (Measure.restrict_le_self (s:=ball x r)) le_rfl)
  have hB:0<(unitVolume d).toReal:=ENNReal.toReal_pos (unitVolume_pos d).ne' (unitVolume_ne_top d)
  have hC:0< c.toReal:=ENNReal.toReal_pos hc.ne' hct
  have H:=ENNReal.toReal_mono hg hh
  rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity :0≤ r^d)] at H
  by_cases h1:r≤1
  · exact h1.trans (le_max_left _ _)
  · have h1':1≤ r:=le_of_not_ge h1
    have H2:r≤ r^d:=le_self_pow₀ h1' hd.ne'
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (mul_pos hC hB)).mpr
    have H3:=mul_le_mul_of_nonneg_right H2 (mul_nonneg hC.le hB.le)
    nlinarith only [H,H3]

theorem centered_weak_11 {d:ℕ} (hd:0< d) (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤)
    {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤):
    volume {x:X d|c< posMax 0 g x}≤(3:ℝ≥0∞)^d*(∫⁻ z,g z)/c := by
  letI : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let T:Set (X d×ℝ):={a|0< a.2 ∧ c< posBallAvg g a.1 a.2}
  let R:=max 1 ((∫⁻ z,g z).toReal/(c.toReal*(unitVolume d).toReal))
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) R
    (fun a ha=>radius_level_bound hd g hg hc hct ha.1 a.1 ha.2)
    (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  have hcoverage:{x:X d|c< posMax 0 g x}⊆⋃ a∈U,ball a.1 (3*a.2) := by
    intro x hx
    obtain ⟨r,hr,y,hxy,ha⟩:=posMax_witness hx
    have hy:y=x:=dist_eq_zero.mp (le_antisymm (by simpa using hxy) dist_nonneg)
    subst y
    obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,ha⟩
    obtain ⟨z,hzx,hzb⟩:=hint
    refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
    change dist x b.1<3*b.2
    have H:=dist_triangle x z b.1
    rw [dist_comm x z] at H
    change dist z x< r at hzx
    change dist z b.1< b.2 at hzb
    change r≤2*b.2 at hR
    linarith only [H,hzx,hzb,hR]
  have hScale (a: X d×ℝ) (ha:a∈U):
      volume (ball a.1 (3*a.2))=(3:ℝ≥0∞)^d*volume (ball a.1 a.2) := by
    have hp:0< a.2:=(hUT ha).1
    rw [volume_ball_scale a.1 (by positivity :0<3*a.2),volume_ball_scale a.1 hp,mul_pow,
      ENNReal.ofReal_mul (by positivity:0≤(3:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ))]
    norm_num
    rw [mul_assoc]
  have hBudget:(∑' a:U,c*volume (ball a.1.1 a.1.2))≤∫⁻ z,g z := by
    have H:(∑' a:U,c*volume (ball a.1.1 a.1.2))≤
        ∑' a:U,(∫⁻ z in ball a.1.1 a.1.2,g z):=
      ENNReal.tsum_le_tsum fun a=>((lt_posBallAvg_iff g a.1.1 (hUT a.2).1).mp (hUT a.2).2).le
    rw [← lintegral_biUnion hcount (fun _ _=>measurableSet_ball) hdisj] at H
    exact H.trans (lintegral_mono' (Measure.restrict_le_self (s:=⋃a∈U,ball a.1 a.2)) le_rfl)
  have hSum:∑' a:U,volume (ball a.1.1 a.1.2)≤(∫⁻ z,g z)/c := by
    rw [ENNReal.tsum_mul_left] at hBudget
    exact (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa [mul_comm] using hBudget)
  calc
    volume {x:X d|c< posMax 0 g x}≤ volume (⋃a∈U,ball a.1 (3*a.2)):=measure_mono hcoverage
    _≤∑' a:U,volume (ball a.1.1 (3*a.1.2)):=measure_biUnion_le volume hcount _
    _=(3:ℝ≥0∞)^d*(∑' a:U,volume (ball a.1.1 a.1.2)):=by
      rw [← ENNReal.tsum_mul_left]
      congr 1;funext a;exact hScale a.1 a.2
    _≤_:=by rw [mul_div_assoc];exact mul_le_mul_right hSum _

end
end R604.HL

end

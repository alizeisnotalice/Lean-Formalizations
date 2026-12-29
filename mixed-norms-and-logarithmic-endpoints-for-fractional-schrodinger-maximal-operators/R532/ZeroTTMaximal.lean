module
public import R532.ZeroTTSelected

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem zeroTT_alltime_power {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y,|T y|≤1)→∀f:GlideSchwartz,
      (∫⁻x,‖zeroTTSelected α q T f x‖ₑ^q)≤
        2*(ENNReal.ofReal C*eLpNorm f 2 volume)^q:=by
  obtain ⟨C,hC,hF⟩:=zeroTT_selected_full hα hα1 hq
  refine ⟨C,hC,?_⟩
  intro T hT ht f
  let U:=fun x:ℝ=>max 0 (T x)
  let V:=fun x:ℝ=>min 0 (T x)
  have hU:Measurable U:=measurable_const.max hT
  have hV:Measurable V:=measurable_const.min hT
  have hUt(y:ℝ):0≤U y ∧ U y≤1:=⟨le_max_left _ _,max_le (by norm_num) (abs_le.mp (ht y)).2⟩
  have hVt(y:ℝ):-1≤V y ∧ V y≤0:=⟨le_min (by norm_num) (abs_le.mp (ht y)).1,min_le_left _ _⟩
  have hUd(y z:ℝ):|U y-U z|≤1:=abs_le.mpr ⟨by linarith [(hUt y).1,(hUt z).2],by linarith [(hUt y).2,(hUt z).1]⟩
  have hVd(y z:ℝ):|V y-V z|≤1:=abs_le.mpr ⟨by linarith [(hVt y).1,(hVt z).2],by linarith [(hVt y).2,(hVt z).1]⟩
  have hq0:0<q:=by linarith
  have hPow (S:ℝ→ℝ)(hS:Measurable S)(hSd:∀y z,|S y-S z|≤1):
      (∫⁻x,‖zeroTTSelected α q S f x‖ₑ^q)≤(ENNReal.ofReal C*eLpNorm f 2 volume)^q:=by
    have H:=ENNReal.rpow_le_rpow (hF hS hSd f) hq0.le
    rw [←ENNReal.rpow_mul,show (1/q)*q=1 by field_simp,ENNReal.rpow_one] at H
    exact H
  calc
    _≤∫⁻x,‖zeroTTSelected α q U f x‖ₑ^q+‖zeroTTSelected α q V f x‖ₑ^q:=by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases h:0≤T x
      · have H:zeroTTSelected α q U f x=zeroTTSelected α q T f x:=by unfold zeroTTSelected U;rw [max_eq_right h]
        rw [H];exact le_add_right le_rfl
      · have H:zeroTTSelected α q V f x=zeroTTSelected α q T f x:=by unfold zeroTTSelected V;rw [min_eq_right (le_of_not_ge h)]
        rw [H];exact le_add_left le_rfl
    _=(∫⁻x,‖zeroTTSelected α q U f x‖ₑ^q)+(∫⁻x,‖zeroTTSelected α q V f x‖ₑ^q):=
      lintegral_add_left ((zeroTT_selected_measurable hα hq hU f).eNorm.pow_const _) _
    _≤_:=by rw [two_mul];exact add_le_add (hPow U hU hUd) (hPow V hV hVd)

def zeroTTSelect (α q:ℝ)(f:GlideSchwartz)(S:ℕ→ℝ):ℕ→ℝ→ℝ
  | 0=>fun _=>S 0
  | n+1=>fun x=>if ‖zeroTTSelected α q (zeroTTSelect α q f S n) f x‖≤
      ‖zeroTTSelected α q (fun _=>S (n+1)) f x‖ then S (n+1) else zeroTTSelect α q f S n x

theorem zeroTTSelect_measurable {α q:ℝ}(hα:0<α)(hq:4≤ q)(f:GlideSchwartz)(S:ℕ→ℝ):
    ∀n,Measurable (zeroTTSelect α q f S n):=by
  intro n
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    unfold zeroTTSelect
    exact Measurable.ite
      (measurableSet_le (zeroTT_selected_measurable hα hq ih f).norm (zeroTT_selected_measurable hα hq measurable_const f).norm)
      measurable_const ih

theorem zeroTTSelect_time (α q:ℝ)(f:GlideSchwartz)(S:ℕ→ℝ)(hS:∀n,|S n|≤1):
    ∀n x,|zeroTTSelect α q f S n x|≤1:=by
  intro n
  induction n with
  | zero=>intro x;exact hS 0
  | succ n ih=>
    intro x
    unfold zeroTTSelect
    split
    · exact hS _
    · exact ih x

theorem zeroTTSelect_norm (α q:ℝ)(f:GlideSchwartz)(S:ℕ→ℝ)(n:ℕ)(x:ℝ):
    ‖zeroTTSelected α q (zeroTTSelect α q f S (n+1)) f x‖=
      max ‖zeroTTSelected α q (zeroTTSelect α q f S n) f x‖
        ‖zeroTTSelected α q (fun _=>S (n+1)) f x‖:=by
  rw [zeroTTSelect.eq_2]
  -- Only the outermost recursive branch is to be unfolded.
  let F:=fun t=>actualEndpointMultiplier α (zeroTTWeight q) 0 0 0 t x f
  change ‖F (if ‖F (zeroTTSelect α q f S n x)‖≤‖F (S (n+1))‖ then S (n+1) else zeroTTSelect α q f S n x)‖=
    max ‖F (zeroTTSelect α q f S n x)‖ ‖F (S (n+1))‖
  split
  · rename_i h
    rw [max_eq_right h]
  · rename_i h
    rw [max_eq_left (le_of_not_ge h)]

theorem zeroTTSelect_sup (α q:ℝ)(f:GlideSchwartz)(S:ℕ→ℝ)(x:ℝ):
    (⨆n:ℕ,‖zeroTTSelected α q (zeroTTSelect α q f S n) f x‖ₑ)=
      ⨆n:ℕ,‖zeroTTSelected α q (fun _=>S n) f x‖ₑ:=by
  apply le_antisymm
  · apply iSup_le
    intro n
    induction n with
    | zero=>exact le_iSup (fun n:ℕ=>‖zeroTTSelected α q (fun _=>S n) f x‖ₑ) 0
    | succ n ih=>
      rw [←ofReal_norm,zeroTTSelect_norm,ENNReal.ofReal_max,ofReal_norm,ofReal_norm]
      exact max_le ih (le_iSup (fun n:ℕ=>‖zeroTTSelected α q (fun _=>S n) f x‖ₑ) (n+1))
  · apply iSup_le
    intro n
    refine le_trans ?_ (le_iSup (fun n:ℕ=>‖zeroTTSelected α q (zeroTTSelect α q f S n) f x‖ₑ) n)
    cases n with
    | zero=>exact le_rfl
    | succ n=>
      rw [←ofReal_norm,←ofReal_norm,zeroTTSelect_norm]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

theorem actual_zeroTime_p2_strong {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (1/2-1/q) 0 0 0 f) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm f 2 volume:=by
  obtain ⟨C,hC,hSelected⟩:=zeroTT_alltime_power hα hα1 hq
  have hq0:0<q:=by linarith
  refine ⟨(2:ℝ)^(1/q)*C,by positivity,?_⟩
  intro f
  obtain ⟨R,hR⟩:=exists_surjective_nat ℚ
  let S:=fun n:ℕ=>actualEndpointTime ((R n:ℚ):ℝ)
  let G:=fun n:ℕ=>fun x:ℝ=>‖zeroTTSelected α q (zeroTTSelect α q f S n) f x‖ₑ
  have hS:∀n,|S n|≤1:=fun n=>actualEndpointTime_abs _
  have hG:∀n,Measurable (G n):=fun n=>(zeroTT_selected_measurable hα hq (zeroTTSelect_measurable hα hq f S n) f).eNorm
  have hMono:Monotone G:=monotone_nat_of_le_succ (fun n x=>by
    unfold G
    rw [←ofReal_norm,←ofReal_norm,zeroTTSelect_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hEq(x:ℝ):actualEndpointMaximal α (zeroTTWeight q) 0 0 0 f x=⨆n:ℕ,G n x:=by
    rw [zeroTTSelect_sup]
    unfold actualEndpointMaximal
    apply le_antisymm
    · apply iSup_le
      intro t
      obtain ⟨n,hn⟩:=hR t
      refine le_trans ?_ (le_iSup (fun n:ℕ=>‖zeroTTSelected α q (fun _=>S n) f x‖ₑ) n)
      rw [zeroTTSelected,←ofReal_norm]
      simp [S,hn]
    · apply iSup_le
      intro n
      rw [zeroTTSelected,←ofReal_norm]
      exact le_iSup (fun t:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α (zeroTTWeight q) 0 0 0 (actualEndpointTime (t:ℝ)) x f‖) (R n)
  have H:(∫⁻x,(actualEndpointMaximal α (zeroTTWeight q) 0 0 0 f x)^q)≤
      2*(ENNReal.ofReal C*eLpNorm f 2 volume)^q:=by
    simp_rw [hEq,ENNReal.iSup_rpow_of_pos hq0]
    rw [lintegral_iSup (fun n=>(hG n).pow_const _) (fun i j hij x=>ENNReal.rpow_le_rpow (hMono hij x) hq0.le)]
    apply iSup_le
    intro n
    exact hSelected (zeroTTSelect_measurable hα hq f S n) (zeroTTSelect_time α q f S hS n) f
  have H':=ENNReal.rpow_le_rpow H (by positivity:0≤1/q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one] at H'
  have hM:=actualEndpointMaximal_measurable hα (zeroTTWeight_pos hq) 0 0 0 f
  change eLpNorm (actualEndpointMaximal α (zeroTTWeight q) 0 0 0 f) (ENNReal.ofReal q) volume≤_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top hM.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le,ENNReal.ofReal_mul (by positivity),mul_assoc,←ENNReal.ofReal_rpow_of_nonneg (by norm_num:0≤(2:ℝ)) (by positivity),ENNReal.ofReal_ofNat]
  exact H'

end
end R532

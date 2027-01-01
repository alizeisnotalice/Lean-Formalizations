module
public import Gap.Recovery.PhysicalWeakJetSeminorm

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- Genuine stationary weak input for the fixed coefficient resolvent, not
the already resolved marker. Retains both measures and actual Borel jet. -/
structure PhysicalCoefficientInput (ρ : Amb n→ℝ) where
  G : Lp ℝ 2 (weighted ρ)
  g : Amb n→ℝ
  dg : Amb n→Amb n
  hG : G=ᵐ[weighted ρ] g
  hJet : VolumeHOne g dg
  hdm : Measurable dg

namespace PhysicalCoefficientInput

def grad (U : PhysicalCoefficientInput ρ) : Lp (Amb n) 2 (round n) := U.hJet.2.1.toLp U.dg

def norm (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s) (U : PhysicalCoefficientInput ρ) : ℝ :=
  physicalWeakJetSeminorm pair hs U.grad

theorem norm_sq (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s) (U : PhysicalCoefficientInput ρ) :
    (U.norm pair hs)^2=s*(∫ x,‖U.dg x‖^2 ∂round n)+∫ x,weakStressEnergyDensity A U.dg x ∂weighted ρ :=
  physicalWeakJetSeminorm_sq_integral pair hs U.hJet.2.1

def clipped (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {c : ℝ} (hc : 0≤c) (u : RoundDomain n) :
    PhysicalCoefficientInput ρ := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  refine ⟨resolvedClippedInput p c u,fun x=>max (weightedH2Value p u x-c) 0,
    fun x=>positivePartJetFactor c (weightedH2Value p u x) • roundH2Gradient u x,?_ ,
    volumeHOne_positive_threshold (recovery_weighted_domain_jet p u) hc,?_⟩
  · unfold resolvedClippedInput
    filter_upwards [Lp.coeFn_posPart (weightedH2Value p u-Lp.const 2 (weighted ρ) c),
      Lp.coeFn_sub (weightedH2Value p u) (Lp.const 2 (weighted ρ) c),Lp.coeFn_const 2 (weighted ρ) c] with x h₁ h₂ h₃
    rw [h₁,h₂,Pi.sub_apply,h₃]
    rfl
  · exact ((positivePartJetFactor_measurable c).comp (Lp.stronglyMeasurable (weightedH2Value p u)).measurable).smul
      (Lp.stronglyMeasurable (roundH2Gradient u)).measurable

theorem clipped_norm_le (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s c : ℝ} (hs : 0≤s) (hc : 0≤c) (u : RoundDomain n) :
    (clipped p pair hc u).norm pair hs≤graphClipNorm p pair s u := by
  let d := roundH2Gradient u
  have hd := Lp.memLp d
  let b x := positivePartJetFactor c (weightedH2Value p u x)
  have hb : Measurable b := (positivePartJetFactor_measurable c).comp (Lp.stronglyMeasurable (weightedH2Value p u)).measurable
  have hm := physicalWeakJetSeminorm_contraction p pair hs hd hb.aestronglyMeasurable (fun x=>positivePartJetFactor_abs_le_one c _)
  have he : hd.toLp (⇑d)=d := by
    apply Lp.ext
    exact hd.coeFn_toLp
  rw [he] at hm
  exact hm.trans (physicalWeakJetSeminorm_roundGraph hn p pair hs u)

def add (U V : PhysicalCoefficientInput ρ) : PhysicalCoefficientInput ρ :=
  ⟨U.G+V.G,U.g+V.g,U.dg+V.dg,
    by filter_upwards [U.hG,V.hG,Lp.coeFn_add U.G V.G] with x hu hv h; rw [h,Pi.add_apply,Pi.add_apply,hu,hv],
    volumeHOne_add U.hJet V.hJet,U.hdm.add V.hdm⟩

def neg (U : PhysicalCoefficientInput ρ) : PhysicalCoefficientInput ρ :=
  ⟨-U.G,-U.g,-U.dg,
    by filter_upwards [U.hG,Lp.coeFn_neg U.G] with x hu h; rw [h,Pi.neg_apply,Pi.neg_apply,hu],
    by simpa only [neg_smul,one_smul] using volumeHOne_smul (-1) U.hJet,
    U.hdm.neg⟩

def zero : PhysicalCoefficientInput ρ :=
  ⟨0,0,0,Lp.coeFn_zero _ _ _,by
    simpa only [Finset.sum_empty] using (volumeHOne_finsetSum (∅ : Finset ℕ)
      (a:=fun _=>(0:Amb n→ℝ)) (da:=fun _=>(0:Amb n→Amb n)) (fun i hi=>(Finset.notMem_empty i hi).elim)),
    measurable_const⟩

def sum (D : Finset ℕ) (U : ℕ→PhysicalCoefficientInput ρ) : PhysicalCoefficientInput ρ := by
  refine ⟨∑ d∈D,(U d).G,∑ d∈D,(U d).g,∑ d∈D,(U d).dg,?_,
    volumeHOne_finsetSum D (fun d _=>(U d).hJet),(by rw [show (∑ d∈D,(U d).dg)=(fun x=>∑ d∈D,(U d).dg x) by funext x; rw [Finset.sum_apply]]; exact Finset.measurable_sum D (fun d _=>(U d).hdm))⟩
  filter_upwards [Lp.coeFn_finsetSum D (fun d=>(U d).G),
    (ae_ball_iff D.finite_toSet.countable).mpr (fun d _=>(U d).hG)] with x hx hu
  change (∑ d∈D,(U d).G) x=(∑ d∈D,(U d).g) x
  rw [hx,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl hu

theorem grad_add (U V : PhysicalCoefficientInput ρ) : (U.add V).grad=U.grad+V.grad := by
  apply Lp.ext
  filter_upwards [(U.add V).hJet.2.1.coeFn_toLp,U.hJet.2.1.coeFn_toLp,V.hJet.2.1.coeFn_toLp,Lp.coeFn_add U.grad V.grad] with x hh hu hv he
  change (U.add V).grad x=(U.grad+V.grad) x
  rw [he]
  change (U.add V).grad x=U.grad x+V.grad x
  change (U.add V).grad x=(U.add V).dg x at hh
  change U.grad x=U.dg x at hu
  change V.grad x=V.dg x at hv
  rw [hh,hu,hv]
  rfl

theorem grad_neg (U : PhysicalCoefficientInput ρ) : U.neg.grad= -U.grad := by
  apply Lp.ext
  filter_upwards [U.neg.hJet.2.1.coeFn_toLp,U.hJet.2.1.coeFn_toLp,Lp.coeFn_neg U.grad] with x hh hu he
  change U.neg.grad x=(-U.grad) x
  rw [he]
  change U.neg.grad x= -U.grad x
  change U.neg.grad x=U.neg.dg x at hh
  change U.grad x=U.dg x at hu
  rw [hh,hu]
  rfl

theorem grad_sum (D : Finset ℕ) (U : ℕ→PhysicalCoefficientInput ρ) :
    (sum D U).grad=∑ d∈D,(U d).grad := by
  apply Lp.ext
  filter_upwards [(sum D U).hJet.2.1.coeFn_toLp,Lp.coeFn_finsetSum D (fun d=>(U d).grad),
    (ae_ball_iff D.finite_toSet.countable).mpr (fun d _=>(U d).hJet.2.1.coeFn_toLp)] with x he hs hh
  change (sum D U).grad x= (∑ d∈D,(U d).grad) x
  change (sum D U).grad x=(sum D U).dg x at he
  change ∀ d∈D,(U d).grad x=(U d).dg x at hh
  rw [he,hs,Finset.sum_apply]
  change (∑ d∈D,(U d).dg) x=_
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>(hh d hd).symm)

theorem norm_add_le (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s) (U V : PhysicalCoefficientInput ρ) :
    (U.add V).norm pair hs≤U.norm pair hs+V.norm pair hs := by
  unfold norm
  rw [grad_add]
  exact map_add_le_add _ _ _

theorem norm_neg (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s) (U : PhysicalCoefficientInput ρ) :
    U.neg.norm pair hs=U.norm pair hs := by
  unfold norm
  rw [grad_neg,map_neg_eq_map]

theorem norm_sum_le (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s) (D : Finset ℕ)
    (U : ℕ→PhysicalCoefficientInput ρ) :
    (sum D U).norm pair hs≤∑ d∈D,(U d).norm pair hs := by
  unfold norm
  rw [grad_sum]
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert d D hd ih => rw [Finset.sum_insert hd,Finset.sum_insert hd]; exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)

end PhysicalCoefficientInput
end YauGap.Recovery

module

public import Gilbert.CrowdedLevels
public import Gilbert.AxialSquared
public import Gilbert.SubsetVariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! ## Gilbert.LightNormalize -/

@[expose] public section
noncomputable section
namespace GS.Multiscale
theorem light_normalize {p β A δ W M X Y Z:ℝ} (hp:1/2<p) (β0:0≤β) (β1:β≤1)
    (A0:0≤A)(A1:A≤1)(δ0:0≤δ)(δ1:δ≤1)(W0:0<W)(M0:0≤M)(MW:M≤W)
    (X0:0≤X)(Y0:0≤Y)(Z0:0≤Z)
    (margin:max (A^2) (β^(2*p-1))+9*δ ≤ 1)
    (ax:X≤A*M^p+δ*W^p) (tr:Y≤δ*M^p+Z)
    (low:Z^2≤(β*W)^(2*p-1)*(W-M)+(δ*W^p)^2) :
    X^2+Y^2 ≤ (W^p)^2 := by
  let F:=W^p
  let θ:=M/W
  let c:=β^(2*p-1)
  have fp:0<F:=Real.rpow_pos_of_pos W0 _
  have pp:0<p:=by linarith
  have e0:0<2*p-1:=by linarith
  have cp:0≤c:=Real.rpow_nonneg β0 _
  have c1:c≤1:=Real.rpow_le_one β0 β1 e0.le
  have θ0:0≤θ:=div_nonneg M0 W0.le
  have θ1:θ≤1:=(div_le_one W0).mpr MW
  have θp0:=Real.rpow_nonneg θ0 p
  have θp1:=Real.rpow_le_one θ0 θ1 pp.le
  have mEq:M=θ*W:=by dsimp only [θ];field_simp
  have mPower:M^p=θ^p*F := by rw [mEq,Real.mul_rpow θ0 W0.le]
  have θ2:(θ^p)^2≤θ := by
    rw [←Real.rpow_mul_natCast θ0]
    apply Real.rpow_le_self_of_le_one θ0 θ1 (by push_cast;linarith)
  have ax':X/F≤A*θ^p+δ := (div_le_iff₀ fp).mpr (by rw [mPower] at ax;dsimp only [F] at *;linarith only [ax])
  have tr':Y/F≤δ+Z/F := (div_le_iff₀ fp).mpr (by
    have z:Z/F*F=Z:=div_mul_cancel₀ _ fp.ne'
    have q:=mul_le_mul_of_nonneg_left θp1 (mul_nonneg δ0 fp.le)
    rw [mPower] at tr; rw [add_mul,z];linarith only [q,tr])
  have wrem:W-M=(1-θ)*W:=by rw [mEq];ring
  have power:W^(2*p-1)*W=F^2 := by dsimp only [F];rw [←Real.rpow_add_one W0.ne',show (2*p-1)+1=p*2 by ring,Real.rpow_mul W0.le,Real.rpow_two]
  have low':(Z/F)^2≤c*(1-θ)+δ^2 := by
    rw [div_pow];apply (div_le_iff₀ (sq_pos_of_pos fp)).mpr
    rw [Real.mul_rpow β0 W0.le,wrem] at low
    calc
      _ ≤ _ := low
      _ = _ := by change c*W^(2*p-1)*((1-θ)*W)+(δ*F)^2=_;rw [show c*W^(2*p-1)*((1-θ)*W)=c*(1-θ)*(W^(2*p-1)*W) by ring,power];ring
  have H:=light_glue θ0 θ1 θp0 θ2 A0 A1 cp c1 δ0 δ1 margin
    (div_nonneg X0 fp.le) (div_nonneg Y0 fp.le) (div_nonneg Z0 fp.le) ax' tr' low'
  rw [div_pow,div_pow,←add_div,div_le_one (sq_pos_of_pos fp)] at H
  exact H
end GS.Multiscale

end
end

/-! ## Gilbert.PhysicalLight -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
theorem physical_light {k q n:ℕ} {p x s₀ μ δ η β:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k) (xp:0<x)
    (sp:0<s₀) (μ0:0≤μ) (β0:0≤β)(β1:β≤1)(δ0:0≤δ)(δ1:δ≤1)(ηδ:η≤δ)
    (E:ℝ→Fin k→Space q) (unit:∀ r∈ladder n x,∀ i,‖E r i‖=1)
    (I:Finset (ℝ×(Fin k×Bool))) (ne:I.Nonempty) (inside:∀ i∈I,i.1∈ladder n x)
    (light:∀ r∈ladder n x,occupancy I r≤1/2) (nondominant:∀ i∈I,i.1≤β*(∑ j∈I,j.1))
    (coh:∀ i∈I,∀ j∈I,i≠j → ⟪anti (E i.1) i.2,anti (E j.1) j.2⟫≤μ)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (wbound:∀ r∈ladder n x,rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q))
    (margin:max (((2:ℝ)^(p-1))^2) (β^(2*p-1))+9*δ≤1)
    (error_ax:(2*(k:ℝ))^(p-1)*(s₀/(1-(1/2:ℝ)^p))≤δ)
    (error_tr:μ*(s₀/(1-(1/2:ℝ)^p))^2≤δ^2) :
    ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖ ≤ (∑ i∈I,i.1)^p := by
  classical
  let l:=floorScale n x
  let h:=fun r=>s₀≤((row I r).card:ℝ)
  let J:=keep I h
  let T:=keep I (fun r=>¬h r)
  let W:=∑ i∈I,i.1
  let M:=∑ i∈J,i.1
  let D:=s₀/(1-(1/2:ℝ)^p)
  have pp:0<p:=by linarith
  have Dp:0<D:=div_pos sp (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) pp))
  have mpos i (hi:i∈I):0 < i.1:=positive_levels _ (ladder_admissible n x xp).1 _ (inside _ hi)
  have Wp:0<W:=Finset.sum_pos (fun j hj=>mpos j hj) ne
  have hiT i (hi:i∈T) : i∈I := (Finset.mem_filter.mp hi).1
  have hiJ i (hi:i∈J) : i∈I := (Finset.mem_filter.mp hi).1
  have Mp:0≤M:=Finset.sum_nonneg (fun i hi=>(mpos i (hiJ i hi)).le)
  have WM:M+(∑ i∈T,i.1)=W:=Finset.sum_filter_add_sum_filter_not _ _ _
  have MT: M≤W := by linarith only [WM,Finset.sum_nonneg (fun i (hi:i∈T)=>(mpos i (hiT i hi)).le)]
  have hw:∀ i∈I,i.1 ≤ W := fun i hi=>Finset.single_le_sum (fun j hj=>(mpos j hj).le) hi
  have eq:T=keep I (fun r=>((row I r).card:ℝ)<s₀) := by ext i;simp [T,h,keep]
  have S:(∑ i∈T,i.1^p)≤D*W^p := by
    rw [eq];apply (low_mass_powers pp xp Wp sp.le I inside hw).trans_eq;dsimp only [D];ring
  have heavy:=crowded_levels hp p1 k0 xp E I inside light recv wbound
  have sparse:=sparse_axial k0 pp p1.le xp T (fun i hi=>inside i (hiT i hi)) S
  have split:=split_parts p l E I h
  have U:=Real.rpow_nonneg Wp.le p
  have axs:ax p l I≤(2:ℝ)^(p-1)*M^p+δ*W^p:=by
    rw [split.1]
    exact add_le_add heavy.1 (sparse.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right error_ax U))
  have trs:‖trn p l E I‖≤δ*M^p+‖trn p l E T‖ := by
    rw [split.2];exact (norm_add_le _ _).trans (add_le_add_left (heavy.2.trans (mul_le_mul_of_nonneg_right ηδ (Real.rpow_nonneg Mp _))) _)
  have A0:0≤ax p l I := Finset.sum_nonneg fun i hi=>by
    have c:=coeff_bounds pp p1.le (mpos i hi) (ladder_range xp (inside i hi)).1
    exact mul_nonneg (Real.rpow_nonneg (mpos i hi).le _) (mul_nonneg c.1 (by positivity))
  have g:=light_gram T (fun i=>anti (E i.1) i.2) (fun i=>i.1) (fun i=>scale (k:=k) p l i.1)
    hp μ0 (mul_nonneg β0 Wp.le) (mul_nonneg Dp.le U) (fun i hi=>(mpos i (hiT i hi)).le)
    (fun i hi=>nondominant i (hiT i hi)) (fun i hi=>scale_in_unit pp p1 k0 (mpos i (hiT i hi)) (ladder_range xp (inside i (hiT i hi))).1)
    (fun i hi=>(anti_norm (E i.1) (unit i.1 (inside i (hiT i hi))) i.2).le)
    (fun i hi j hj=>coh i (hiT i hi) j (hiT j hj))
    (W:=W-M) (by linarith only [WM]) S
  have G:‖trn p l E T‖^2≤(β*W)^(2*p-1)*(W-M)+(δ*W^p)^2 := by
    apply le_trans _ (add_le_add_right (by simpa [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right error_tr (sq_nonneg (W^p))) _)
    simpa only [trn,D,mul_pow,mul_assoc,one_div,mul_comm (scale (k:=k) p l _)] using g
  have N:=light_normalize hp β0 β1 (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) _) (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith : p-1≤0))
    δ0 δ1 Wp Mp MT A0 (norm_nonneg _) (norm_nonneg _) margin axs trs G
  rw [actual_parts];apply (sq_le_sq₀ (norm_nonneg _) U).mp
  rw [cat_norm];exact N
end GS.Multiscale

end
end

/-! ## Gilbert.FullSubset -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
/-- All subsets of the actual multilevel ladder. Inputs consist only of frame
properties and explicit scalar parameter restrictions, not candidate cuts. -/
theorem all_subsets {k q n:ℕ} {p x s₀ μ δ η β L:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k)
    (xp:0<x)(sp:0<s₀)(μ0:0≤μ)(β0:0<β)(β1:β≤1)(δ0:0≤δ)(δ1:δ≤1)(η0:0≤η)(ηδ:η≤δ)(L0:0≤L)
    (E:ℝ→Fin k→Space q) (unit:∀ r∈ladder n x,∀ i,‖E r i‖=1)
    (coh:∀ {a b:ℝ×(Fin k×Bool)},a.1∈ladder n x → b.1∈ladder n x → a≠b →
      ⟪anti (E a.1) a.2,anti (E b.1) b.2⟫≤μ)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (frame:∀ r∈ladder n x,∀ w:Word k,
       ‖∑ j,wordCoeff w j • E r j‖≤4*(Real.sqrt w.1.card+(w.1.card:ℝ)*Real.sqrt (1+Real.log ((2*k)/w.1.card))/Real.sqrt q))
    (choice:4*η^2≤p*Levels.δ p/(2*(1+Levels.δ p)))
    (size:4*(s₀*x^p/(1-(1/2:ℝ)^p))*(2*k)≤((2*(k:ℝ))^p)^2*(floorScale n x/2)^p*Levels.δ p)
    (margin:max (((2:ℝ)^(p-1))^2) (β^(2*p-1))+9*δ≤1)
    (error_ax:(2*(k:ℝ))^(p-1)*(s₀/(1-(1/2:ℝ)^p))≤δ)
    (error_tr:μ*(s₀/(1-(1/2:ℝ)^p))^2≤δ^2)
    (scale: (floorScale n x)^(p-1)≤L*x^(p-1))
    (small:2*(μ+((2*(k:ℝ))^(p-1))^2)*L≤p/2) (tiny:((1-β)/β)^(2*p-1)≤p/2) :
    ∀ I:Finset (ℝ×(Fin k×Bool)),(∀ i∈I,i.1∈ladder n x) →
       ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖ ≤ (∑ i∈I,i.1)^p := by
  classical
  have pp:0<p:=by linarith
  have ap:0<1-p:=sub_pos.mpr p1
  have dp:0<Levels.δ p:=by unfold Levels.δ;positivity
  intro I
  induction I using Finset.strongInductionOn
  rename_i I ih
  intro inside
  by_cases empty:I=∅
  · subst I;simp [Real.zero_rpow pp.ne']
  have frame' r (hr:r∈ladder n x) : rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q) := by
    unfold rowNorm count; rw [mask_sum];exact frame _ hr _
  by_cases big:∃ r∈ladder n x,1/2<occupancy I r
  · obtain ⟨r,hr,occ⟩:=big
    have fl:=floorScale_positive n xp
    have f: floorScale n x/2≤ selected (occupancy I) (ladder n x) := by
      have mx:=mul_le_mul (ladder_range xp hr).1 occ.le (by norm_num : 0≤(1/2:ℝ)) (positive_levels _ (ladder_admissible _ _ xp).1 _ hr).le
      exact (by simpa [div_eq_mul_inv] using mx : floorScale n x/2≤r*occupancy I r).trans (individual_budget xp _ (fun a _=>(occupancy_range k0 I a).1) hr)
    apply physical_majority hp p1 k0 xp sp η0 E unit I inside recv (fun r hr _=>frame' r hr) choice
    exact size.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) f pp.le) (sq_nonneg _)) dp.le)
  · push_neg at big
    by_cases dom:∃ u∈I,β*(∑ j∈I,j.1)<u.1
    · obtain ⟨u,hu,dm⟩:=dom
      exact physical_dominant hp p1 k0 xp μ0 β0 β1 tiny E I u hu inside unit dm
        (fun j hj=>coh (inside u hu) (inside j hj)) scale L0 small
        (ih _ (Finset.erase_ssubset hu) (fun j hj=>inside j (Finset.mem_erase.mp hj).2))
    · push_neg at dom
      exact physical_light hp p1 k0 xp sp μ0 β0.le β1 δ0 δ1 ηδ E unit I (Finset.nonempty_iff_ne_empty.mpr empty) inside big dom
        (fun i hi j hj=>coh (inside i hi) (inside j hj)) recv frame' margin error_ax error_tr
end GS.Multiscale

end
end

/-! ## Gilbert.MassStar -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
theorem distinct_of_test {α:Type*} {d:ℕ} {p:ℝ} (p1:p<1) (s:Finset α) (m:α→ℝ)(e:α→Space d)
    (pos:∀ i∈s,0 < m i) (unit:∀ i∈s,‖e i‖=1)
    (test:∀ t⊆s,‖∑ i∈t,(m i)^p • e i‖≤(∑ i∈t,m i)^p) :
    Set.InjOn e (s:Set α) := by
  classical
  intro i hi j hj eq; by_contra ij
  have b:=test {i,j} (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr ij), Finset.sum_singleton,eq,
    ←add_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (add_pos (Real.rpow_pos_of_pos (pos i hi) _) (Real.rpow_pos_of_pos (pos j hj) _)),unit j hj,mul_one] at b
  exact (not_lt.mpr b) (strict_mass_sum (pos _ hi) (pos _ hj) p1)

/-- A finite weighted family produces an actual global optimal network, with
the requested multiplicity and relative-range restrictions at its free vertex. -/
theorem realize_weighted {α:Type*} {d:ℕ} {p:ℝ} (pp:0<p)(p1:p<1)
    (s:Finset α)(m:α→ℝ)(e:α→Space d)(u:Space d)(size:2≤ s.card)
    (pos:∀ i∈s,0 < m i)(unit:∀ i∈s,‖e i‖=1)(uu:‖u‖=1)(sep:∀ i∈s,e i≠-u)
    (test:∀ t⊆s,‖∑ i∈t,(m i)^p • e i‖≤(∑ i∈t,m i)^p)
    (bal:∑ i∈s,(m i)^p • e i=(∑ i∈s,m i)^p • u)
    (H:Option ℕ)(R:Option ℝ)(hc:∀ h∈H,(s.image m).card≤h)
    (rc:∀ r∈R,∀ i∈s,∀ j∈s,m i ≤ r*m j) : s.card∈starSinkCounts d p H R := by
  classical
  let f:Fin s.card ≃ s := (s.equivFinOfCardEq rfl).symm
  let emb:Fin s.card ↪ α := f.toEmbedding.trans (Function.Embedding.subtype _)
  let M:=fun i=>m (emb i); let E:=fun i=>e (emb i)
  have mem (i:Fin s.card):emb i∈s:=(f i).2
  have valid (I:Finset (Fin s.card)) : I.map emb⊆s := by intro j hj;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hj;exact mem i
  have full:Finset.univ.map emb=s := by
    apply Finset.Subset.antisymm (valid _);intro i hi
    let j:s:=⟨i,hi⟩
    exact Finset.mem_map.mpr ⟨f.symm j,Finset.mem_univ _,congrArg Subtype.val (f.apply_symm_apply j)⟩
  have img:Finset.univ.image M=s.image m:=by
    ext b
    constructor
    · intro hb;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨emb i,mem i,rfl⟩
    · intro hb;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb
      let j':s:=⟨j,hj⟩
      exact Finset.mem_image.mpr ⟨f.symm j',Finset.mem_univ _,congrArg (fun x:s=>m x.val) (f.apply_symm_apply j')⟩
  have t (I:Finset (Fin s.card)) : ‖∑ i∈I,(M i)^p • E i‖≤(∑ i∈I,M i)^p := by simpa only [Finset.sum_map,M,E] using test _ (valid I)
  have b : ∑ i,(M i)^p • E i=(∑ i,M i)^p • u := by rw [←full] at bal;simpa only [Finset.sum_map,M,E] using bal
  have inj:=distinct_of_test p1 s m e pos unit test
  obtain ⟨G,j,opt,_,_,_,_,_,deg,ms,st⟩:=centralStar_optimal E M u (fun i=>pos _ (mem i)) (fun i=>unit _ (mem i))
    (fun i j eq=>emb.injective (inj (mem i) (mem j) eq)) uu (fun i=>sep _ (mem i)) (by omega) pp p1 b t
  refine ⟨G,-u,0,opt,st size,?_,deg⟩
  unfold Network.restricted;rw [ms,img]
  exact ⟨hc,fun r hr a ha b hb=>by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb;exact rc r hr i hi j hj⟩
end GS.Multiscale

end
end

/-! ## Gilbert.LadderStar -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
def leaves (k n:ℕ)(x:ℝ) := (ladder n x).toFinset ×ˢ (Finset.univ:Finset (Fin k×Bool))
theorem row_leaves {k n:ℕ} {x r:ℝ} (h:r∈ladder n x) : row (leaves k n x) r=Finset.univ := by
   ext j;simp [row,leaves,h]
theorem ladder_card (n:ℕ)(x:ℝ): (ladder n x).length=n := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>simp [ladder,ih]
theorem leaves_card (n k:ℕ){x:ℝ}(xp:0<x) : (leaves k n x).card=n*(2*k) := by
  rw [leaves,Finset.card_product,List.toFinset_card_of_nodup (ladder_nodup n xp),ladder_card]
  simp [mul_comm]
theorem full_occupancy {k n:ℕ}{x r:ℝ}(k0:0<k)(h:r∈ladder n x):occupancy (leaves k n x) r=1 := by
  rw [occupancy,row_leaves h];simp [mul_comm,show (k:ℝ)≠0 by positivity]
theorem axial_congr (xs:List ℝ) (p:ℝ)(f g:ℝ→ℝ)(h:∀ r∈xs,f r=g r) :
    axial p f xs=axial p g xs := by
  induction xs with
  | nil=>rfl
  | cons s xs ih =>simp only [axial,h _ List.mem_cons_self,ih (fun r hr=>h r (List.mem_cons_of_mem s hr))]
theorem ladder_network {k q n:ℕ}{p x:ℝ}(pp:0<p)(p1:p<1)(k0:0<k)(n0:0<n)(xp:0<x)
    (E:ℝ→Fin k→Space q)(unit:∀ r∈ladder n x,∀ j,‖E r j‖=1)
    (cut:∀ I:Finset (ℝ×(Fin k×Bool)),(∀ i∈I,i.1∈ladder n x) →
       ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖≤(∑ i∈I,i.1)^p)
    (H:Option ℕ)(R:Option ℝ)(size:∀ h∈H,n≤h)(ratio:∀ r∈R,x≤r*floorScale n x) :
    n*(2*k)∈starSinkCounts (q+1) p H R := by
  classical
  let A:=leaves k n x
  let l:=floorScale n x;let u:=cat 1 (0:Space q);let K:=2*(k:ℝ)
  have inA i (hi:i∈A) : i.1∈ladder n x := List.mem_toFinset.mp (Finset.mem_product.mp hi).1
  have unitDir i (hi:i∈A) := actual_direction pp p1 k0 E i (positive_levels _ (ladder_admissible n x xp).1 _ (inA i hi)) (ladder_range xp (inA i hi)).1 (unit _ (inA i hi))
  have uu:‖u‖=1 := by
    have base:= cat_norm 1 (0:Space q)
    dsimp only [u];simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),one_pow,add_zero] at base
    nlinarith [norm_nonneg (cat 1 (0:Space q))]
  have sep i (hi:i∈A) : dir p l E i≠-u := by
    intro eq;have h:=congrArg (fun v:Space (q+1)=>v 0) eq
    change coeff p l i.1*(2*(k:ℝ))^(p-1)= -1 at h;linarith only [h,(unitDir i hi).2.1]
  have occ r (hr:r∈ladder n x):occupancy A r=1 := full_occupancy k0 hr
  have F:selected (occupancy A) (ladder n x)=(ladder n x).sum := by
    rw [selected];calc
      _ = ((ladder n x).map id).sum := by
        apply congrArg List.sum;apply List.map_congr_left; intro r hr;simp [occ r hr]
      _ = _ := by simp
  have Ax:axial p (occupancy A) (ladder n x)=(ladder n x).sum^p :=
    (axial_congr _ p _ (fun _=>1) occ).trans (axial_full pp _)
  have bal : (∑ i∈A,i.1^p • dir p l E i)=(∑ i∈A,i.1)^p • u := by
    rw [actual_components k0 xp pp E A inA,Ax,row_mass k0 xp A inA,F,Real.mul_rpow (by positivity : 0≤2*(k:ℝ)) (sum_nonnegative _ (ladder_admissible n x xp).1)]
    dsimp only [u]; rw [cat_smul,mul_one,smul_zero];apply congrArg (cat _)
    apply Finset.sum_eq_zero;intro r hr
    rw [show row A r=Finset.univ from row_leaves (List.mem_toFinset.mp hr),anti_sum_all,smul_zero]
  rw [←leaves_card n k xp]
  apply realize_weighted pp p1 A Prod.fst (dir p l E) u (by rw [leaves_card n k xp];nlinarith [Nat.mul_le_mul (by omega : 1≤n) (by omega : 2≤2*k)]) (fun i hi=>positive_levels _ (ladder_admissible n x xp).1 _ (inA i hi))
    (fun i hi=>(unitDir i hi).1) uu sep (fun I h=>cut I (fun i hi=>inA i (h hi))) bal H R
  · intro h hh
    have sub:A.image Prod.fst⊆(ladder n x).toFinset:=by intro r hr;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hr;exact List.mem_toFinset.mpr (inA i hi)
    apply (Finset.card_le_card sub).trans
    rw [List.toFinset_card_of_nodup (ladder_nodup n xp),ladder_card];exact size h hh
  · intro r hr i hi j hj
    have f:=floorScale_positive n xp
    have r0:0≤r:=by by_contra bad;have z:=mul_neg_of_neg_of_pos (lt_of_not_ge bad) f;linarith only [z,ratio r hr,xp]
    exact ((ladder_range xp (inA i hi)).2.trans (ratio r hr)).trans (mul_le_mul_of_nonneg_left (ladder_range xp (inA j hj)).1 r0)
end GS.Multiscale

end
end

/-! ## Gilbert.FrameLift -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
def fullBit {k:ℕ} (w:Word k) (i:Fin k) := if h:i∈w.1 then w.2 ⟨i,h⟩ else false
def liftWord {k N:ℕ}(e:Fin k ↪ Fin N)(inv:Fin N→Fin k)(w:Word k) : Word N :=
  ⟨w.1.map e,fun j=>fullBit w (inv j.val)⟩
theorem lift_coeff {k N:ℕ}(e:Fin k ↪ Fin N)(inv:Fin N→Fin k)(left:Function.LeftInverse inv e)(w:Word k)(i:Fin k):
    wordCoeff (liftWord e inv w) (e i)=wordCoeff w i := by
  by_cases h:i∈w.1 <;> simp [wordCoeff,liftWord,fullBit,left i,h]
theorem word_subset {k q:ℕ} (w:Word k)(E:Fin k→Space q) :
    ∑ i,wordCoeff w i • E i=∑ i∈w.1,wordCoeff w i • E i := by
  apply (Finset.sum_subset (Finset.subset_univ _) _).symm
  intro i _ hi;simp [wordCoeff,hi]
theorem lift_sum {k N q:ℕ}(e:Fin k ↪ Fin N)(inv:Fin N→Fin k)(left:Function.LeftInverse inv e)(w:Word k)(E:Fin N→Space q) :
    ∑ i,wordCoeff (liftWord e inv w) i • E i=∑ j,wordCoeff w j • E (e j) := by
  rw [word_subset,word_subset w]
  change (∑ i∈w.1.map e,_) = _
  rw [Finset.sum_map];simp [lift_coeff e inv left]
end GS.Signs
namespace GS.Multiscale
open GS.Signs GS.EqualLadder GS.Levels
/-- Realize all transverse vectors on different mass scales by one rectangular
sign matrix. Different masses cannot use the same column. -/
theorem scale_frames {k q n:ℕ} {x μ:ℝ} (xp:0<x)(k0:0<k)(q0:0<q)(n0:0<n)(μ0:0<μ)(μ1:μ≤1)
    (budget:4*((n:ℝ)*k)^2*Real.exp (-(q:ℝ)*μ^2/18)+((n:ℝ)*k)*Real.exp (-2*(q:ℝ))<1) :
    ∃ E:ℝ→Fin k→Space q,(∀ r∈ladder n x,∀ i,‖E r i‖=1) ∧
    (∀ {a b:ℝ×(Fin k×Bool)},a.1∈ladder n x → b.1∈ladder n x → a≠b →
      ⟪anti (E a.1) a.2,anti (E b.1) b.2⟫≤μ) ∧
    ∀ r∈ladder n x,∀ w:Word k,‖∑ j,wordCoeff w j • E r j‖≤
      4*(Real.sqrt w.1.card+(w.1.card:ℝ)*Real.sqrt (1+Real.log ((2*k)/w.1.card))/Real.sqrt q) := by
  classical
  let S:Finset ℝ:=(ladder n x).toFinset
  let idx:S≃Fin n:=S.equivFinOfCardEq ((List.toFinset_card_of_nodup (ladder_nodup n xp)).trans (ladder_card _ _))
  let z:Fin n×Fin k≃Fin (n*k):= finProdFinEquiv
  let B (r:Fin n):Fin k ↪ Fin (n*k):=⟨fun i=>z (r,i),fun i j e=>congrArg Prod.snd (z.injective e)⟩
  let inv:Fin (n*k)→Fin k:=fun i=>(z.symm i).2
  have left r:Function.LeftInverse inv (B r):= fun i=>congrArg Prod.snd (z.symm_apply_apply (r,i))
  let blocks:=fun r=>Finset.univ.map (B r)
  have cardB r:(blocks r).card=k:=by simp [blocks]
  have bud : (4*((n*k:ℕ):ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)+(∑ j:Fin n,(blocks j).card*Real.exp (-2*(q:ℝ)))<1 := by
    simpa [cardB,nsmul_eq_mul,mul_assoc] using budget
  obtain ⟨U,unit,coh,family⟩:=multi_scope_frame q0 blocks μ μ0 μ1 bud
  let sidx : ℝ→Fin n:=fun r=>if hr:r∈S then idx ⟨r,hr⟩ else ⟨0,n0⟩
  have eid (r:ℝ)(hr:r∈ladder n x):sidx r=idx ⟨r,List.mem_toFinset.mpr hr⟩:=by
    have hs:r∈S:=List.mem_toFinset.mpr hr
    simp [sidx,hs]
  let E:=fun r i=>U (B (sidx r) i)
  refine ⟨E,fun r _ i=>unit _,?_,?_⟩
  · intro a b ha hb ab
    let a':Fin (n*k)×Bool:=(B (sidx a.1) a.2.1,a.2.2)
    let b':Fin (n*k)×Bool:=(B (sidx b.1) b.2.1,b.2.2)
    have ne:a'≠b':=by
      intro eq;have e1:=z.injective (congrArg Prod.fst eq);have e2:=congrArg Prod.snd eq
      have reg:sidx a.1=sidx b.1:=congrArg Prod.fst e1
      rw [eid _ ha,eid _ hb] at reg
      apply ab;apply Prod.ext (congrArg Subtype.val (idx.injective reg))
      exact Prod.ext (congrArg Prod.snd e1) e2
    exact anti_cross U unit μ0.le (fun i j ne=>(coh i j ne).le) ne
  · intro r hr w
    let b:=B (sidx r); let W:=liftWord b inv w
    have sc:W.1.card=w.1.card:=Finset.card_map _
    have sub:W.1⊆blocks (sidx r):=Finset.map_subset_map.mpr (Finset.subset_univ _)
    have sum:=lift_sum b inv (left _) w U
    by_cases pos:w.1.Nonempty
    · have posW:W.1.Nonempty:=Finset.card_pos.mp (sc.symm ▸ Finset.card_pos.mpr pos)
      have S:=family (sidx r) W sub posW
      have put:=norm_threshold q0 (Finset.card_pos.mpr posW) (Finset.card_le_card sub) _ S.le
      rw [cardB,sc] at put
      rw [sum] at put
      apply put.trans
      have sp:(0:ℝ)<w.1.card:=Nat.cast_pos.mpr (Finset.card_pos.mpr pos)
      have kp:(0:ℝ)<k:=Nat.cast_pos.mpr k0
      have L:=Real.log_le_log (div_pos kp sp) (div_le_div_of_nonneg_right (by linarith : (k:ℝ)≤2*k) sp.le)
      gcongr
    · have e:=Finset.not_nonempty_iff_eq_empty.mp pos
      rw [word_subset,e];simp
end GS.Multiscale

end
end

/-! ## Gilbert.NumberChoice -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace GS.Multiscale
/-- Fixed-p constants are all dimension-independent. The exponent t allows
up to t log₂ q mass scales; it is chosen strictly below both error budgets. -/
theorem core_parameters {p:ℝ}(hp:1/2<p)(p1:p<1):
    ∃ β δ η s₀ b t:ℝ, 0<β ∧ β≤1 ∧ 0<δ ∧ δ≤1 ∧ 0<η ∧ η≤δ ∧ 0<s₀ ∧ 0<b ∧ 0<t ∧ t≤1 ∧
    t*(1-p)<1/4 ∧ t*p<(1/(2*(1-p)))*(2*p-1) ∧
    max (((2:ℝ)^(p-1))^2) (β^(2*p-1))+9*δ≤1 ∧
    ((1-β)/β)^(2*p-1)≤p/2 ∧
    4*η^2≤p*GS.Levels.δ p/(2*(1+GS.Levels.δ p)) ∧
    ∀ {x K q:ℝ},0<x → 0<K → 0<q → K≤b*q^(1/(2*(1-p))) → ∀ n, Receiver p x K q 4 η s₀ n := by
  let h:=1/(2*(1-p)); let f:=2*p-1
  have pp:0<p:=by linarith
  have ap:0<1-p:=sub_pos.mpr p1
  have fp:0<f:=by dsimp only [f];linarith
  have h0:0<h:=by dsimp only [h];positivity
  let c:=(p/2)^(1/f);let β:=1/(1+c)
  have cp:0<c:=Real.rpow_pos_of_pos (by linarith) _
  have βp:0<β:=by dsimp only [β];positivity
  have β1:β<1:=by dsimp only [β];rw [div_lt_one (by positivity)];linarith
  have cP:c^f=p/2 := by dsimp only [c];rw [←Real.rpow_mul (by linarith),one_div_mul_cancel fp.ne',Real.rpow_one]
  have ratio:(1-β)/β=c:=by dsimp only [β];field_simp <;> ring
  let A:=(2:ℝ)^(p-1)
  have Ap:0<A:=Real.rpow_pos_of_pos (by norm_num) _
  have A1:A<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let m:=max (A^2) (β^f)
  have m0:0≤ m := (sq_nonneg A).trans (le_max_left _ _)
  have m1:m<1:=max_lt (by nlinarith only [mul_pos (sub_pos.mpr A1) (show 0<1+A by linarith)]) (Real.rpow_lt_one βp.le β1 fp)
  let δ:=(1-m)/10
  have δp:0<δ:=by dsimp only [δ];linarith
  have δ1:δ≤1:=by dsimp only [δ];linarith
  have Δp:0<GS.Levels.δ p:=by unfold GS.Levels.δ;positivity
  let κ:=p*GS.Levels.δ p/(2*(1+GS.Levels.δ p))
  have κp:0<κ:=by dsimp only [κ];positivity
  let η:=min δ (Real.sqrt κ/2)
  have ηp:0<η:=lt_min δp (div_pos (Real.sqrt_pos.mpr κp) (by norm_num))
  have es:=mul_self_le_mul_self ηp.le (min_le_right δ (Real.sqrt κ/2))
  have Y:4*η^2≤κ:=by nlinarith only [es,Real.sq_sqrt κp.le]
  obtain ⟨s₀,b,sp,bp,r⟩:=GS.Levels.uniform_transverse hp p1 (by norm_num : 0<(4:ℝ)) ηp
  let t:=min (1/8:ℝ) (h*f/(2*p))
  have tp:0<t:=lt_min (by norm_num) (by positivity)
  have t1:t≤1/8:=min_le_left _ _
  have ta:=mul_le_mul_of_nonneg_right t1 ap.le
  have tc:=mul_le_mul_of_nonneg_right (min_le_right (1/8:ℝ) (h*f/(2*p))) pp.le
  have exactC:h*f/(2*p)*p=h*f/2:=by field_simp <;> ring
  rw [exactC] at tc
  refine ⟨β,δ,η,s₀,b,t,βp,β1.le,δp,δ1,ηp,min_le_left _ _,sp,bp,tp,by linarith,by linarith,by
    change t*p≤h*f/2 at tc; change t*p<h*f;exact tc.trans_lt (half_lt_self (mul_pos h0 fp)),?_,?_,Y,?_⟩
  · change m+9*δ≤1;dsimp only [δ];linarith
  · rw [ratio];exact cP.le
  · intro x K q xp kp qp kb n Y yp; exact r xp yp kp qp kb n
end GS.Multiscale

end
end

/-! ## Gilbert.DimensionBudget -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
/-- Polynomially many pairs still admit coherence q^(-1/4), uniformly in
the total column count below C q^h. -/
theorem dimension_budget (h C:ℝ)(Cp:0<C) : ∀ᶠ q:ℕ in atTop,∀ N:ℝ,0≤N → N≤C*(q:ℝ)^h →
    4*N^2*Real.exp (-(q:ℝ)*((q:ℝ)^(-(1/4:ℝ)))^2/18)+N*Real.exp (-2*(q:ℝ))<1 := by
  have qT:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have st: Tendsto (fun q:ℕ=>(q:ℝ)^(1/2:ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num:0<(1/2:ℝ))).comp qT
  have first := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4*h) (1/18) (by norm_num)).comp st
  have second := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero h 2 (by norm_num)).comp qT
  have tend : Tendsto (fun q:ℕ =>4*C^2*(((q:ℝ)^(1/2:ℝ))^(4*h)*Real.exp (-(1/18)*(q:ℝ)^(1/2:ℝ)))+
      C*((q:ℝ)^h*Real.exp (-2*(q:ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (first.const_mul (4*C^2)).add (second.const_mul C)
  filter_upwards [eventually_ge_atTop (1:ℕ),tend.eventually_lt_const (by norm_num:(0:ℝ)<1)] with q hq hB N N0 Nu
  have qp:(0:ℝ)<q:=by exact_mod_cast hq
  have hpow: ((q:ℝ)^(1/2:ℝ))^(4*h)=((q:ℝ)^h)^2:=by
    rw [←Real.rpow_mul qp.le,←Real.rpow_mul_natCast qp.le]; norm_num;congr 1 <;> ring
  have prod:(q:ℝ)*((q:ℝ)^(-(1/4:ℝ)))^2=(q:ℝ)^(1/2:ℝ):=by
    rw [mul_comm,←Real.rpow_mul_natCast qp.le,←Real.rpow_add_one qp.ne'];norm_num
  rw [hpow] at hB
  have e: -(q:ℝ)*((q:ℝ)^(-(1/4:ℝ)))^2/18= -(1/18)*(q:ℝ)^(1/2:ℝ):=by rw [←prod];ring
  rw [e]; apply lt_of_le_of_lt _ hB
  have A:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ N0 Nu 2) (by positivity:0≤4*Real.exp (-(1/18)*(q:ℝ)^(1/2:ℝ)))
  have B:=mul_le_mul_of_nonneg_right Nu (Real.exp_pos (-2*(q:ℝ))).le
  rw [mul_pow] at A;linarith only [A,B]
end GS.Multiscale

end
end

/-! ## Gilbert.ScalarBudgets -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
theorem powvanish {e:ℝ}(ep:e<0) : Tendsto (fun q:ℕ=>(q:ℝ)^e) atTop (𝓝 0) := by
  simpa only [Function.comp_def,neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr ep)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem scalar_budgets {p D δ a t Δ:ℝ}(hp:1/2<p)(p1:p<1)(Dp:0<D)(δp:0<δ)(ap:0<a)(Δp:0<Δ)
    (t1:t*(1-p)<1/4)(t2:t*p<(1/(2*(1-p)))*(2*p-1)) :
    ∀ᶠ q:ℕ in atTop,∀ K l:ℝ, a*(q:ℝ)^(1/(2*(1-p)))≤K → (q:ℝ)^(-t)≤l →
      4*D*K≤(K^p)^2*(l/2)^p*Δ ∧ K^(p-1)*D≤δ ∧ (q:ℝ)^(-(1/4:ℝ))*D^2≤δ^2 ∧
      l^(p-1)≤(q:ℝ)^(t*(1-p)) ∧
      2*((q:ℝ)^(-(1/4:ℝ))+(K^(p-1))^2)*(q:ℝ)^(t*(1-p))≤p/2 := by
  let h:=1/(2*(1-p));let f:=2*p-1; let v:=t*(1-p)
  have pp:0<p:=by linarith
  have fp:0<f:=by dsimp only [f];linarith
  have α:0<1-p:=sub_pos.mpr p1
  have sh : h*(p-1)= -(1/2:ℝ):=by dsimp only [h];field_simp <;> ring
  have gap:0<h*f-t*p:=sub_pos.mpr t2
  have vsmall:v<1/4:=t1
  have A0:0<a^(p-1):=Real.rpow_pos_of_pos ap _
  have cnt: Tendsto (fun q:ℕ=>((a^f)/(2:ℝ)^p*Δ)*(q:ℝ)^(h*f-t*p)) atTop atTop :=
     ((tendsto_rpow_atTop gap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop (by positivity)
  have err1:= (powvanish (by norm_num : -(1/2:ℝ)<0)).const_mul (a^(p-1)*D)
  have err2:= (powvanish (by norm_num : -(1/4:ℝ)<0)).mul_const (D^2)
  have err3 := ((powvanish (by linarith : -(1/4:ℝ)+v<0)).add ((powvanish (by linarith : -1+v<0)).const_mul ((a^(p-1))^2))).const_mul 2
  filter_upwards [eventually_ge_atTop (1:ℕ),cnt.eventually (eventually_ge_atTop (4*D)),
    err1.eventually_le_const (by simpa using δp),err2.eventually_le_const (by simpa using sq_pos_of_pos δp),
    err3.eventually_le_const (show 2*(0+(a^(p-1))^2*0)<p/2 by simpa using half_pos pp)] with q hq sz er1 er2 er3 K l Kl ll
  have qp:(0:ℝ)<q:=by exact_mod_cast hq
  have Kp:0<K:=(mul_pos ap (Real.rpow_pos_of_pos qp _)).trans_le Kl
  have lp:0<l:=(Real.rpow_pos_of_pos qp _).trans_le ll
  have neg:=Real.rpow_le_rpow_of_nonpos (mul_pos ap (Real.rpow_pos_of_pos qp h)) Kl (sub_nonpos.mpr p1.le)
  rw [Real.mul_rpow ap.le (Real.rpow_nonneg qp.le h),←Real.rpow_mul qp.le,sh] at neg
  have pos:=Real.rpow_le_rpow (mul_nonneg ap.le (Real.rpow_nonneg qp.le h)) Kl fp.le
  rw [Real.mul_rpow ap.le (Real.rpow_nonneg qp.le h),←Real.rpow_mul qp.le] at pos
  have lo:=Real.rpow_le_rpow (Real.rpow_nonneg qp.le _) ll pp.le
  rw [←Real.rpow_mul qp.le] at lo
  have sz' : 4*D≤K^f*l^p/(2:ℝ)^p*Δ := by
    apply sz.trans
    have E : ((a^f)/(2:ℝ)^p*Δ)*(q:ℝ)^(h*f-t*p)=((a^f*(q:ℝ)^(h*f))*(q:ℝ)^(-t*p))/(2:ℝ)^p*Δ:=by rw [show h*f-t*p=h*f+(-t*p) by ring,Real.rpow_add qp];ring
    rw [E]
    gcongr
  constructor
  · have Z:=mul_le_mul_of_nonneg_right sz' Kp.le
    have pc:2*p=f+1:=by dsimp only [f];ring
    rw [←Real.rpow_mul_natCast Kp.le,show p*((2:ℕ):ℝ)=2*p by push_cast;ring,pc,Real.rpow_add_one Kp.ne',Real.div_rpow lp.le (by norm_num:0≤(2:ℝ))];apply Z.trans_eq;ring
  refine ⟨?_,?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right neg Dp.le).trans; simpa [mul_assoc,mul_left_comm,mul_comm] using er1
  · simpa using er2
  · apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos qp _) ll (sub_nonpos.mpr p1.le)).trans_eq
    rw [←Real.rpow_mul qp.le];congr 1 <;> ring
  · have M:=pow_le_pow_left₀ (Real.rpow_nonneg Kp.le _) neg 2
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right M _) (by norm_num:0≤(2:ℝ))) (Real.rpow_nonneg qp.le v))
    change 2*((q:ℝ)^(-(1/4:ℝ))+(a^(p-1)*(q:ℝ)^(-(1/2:ℝ)))^2)*(q:ℝ)^v≤p/2
    rw [mul_pow,←Real.rpow_mul_natCast qp.le,show -(1/2:ℝ)*((2:ℕ):ℝ)= -1 by norm_num]
    change 2*((q:ℝ)^(-(1/4:ℝ)+v)+(a^(p-1))^2*(q:ℝ)^(-1+v))≤p/2 at er3
    rw [Real.rpow_add qp,Real.rpow_add qp] at er3
    linarith only [er3]
end GS.Multiscale

end
end

/-! ## Gilbert.FeasibleLadders -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
/-- Each sublogarithmic dyadic mass ladder, up to a constant fraction of log q
levels, is simultaneously feasible. The network can vary with the ladder. -/
theorem feasible_ladders {p:ℝ}(hp:1/2<p)(p1:p<1):
    ∃ a t:ℝ,0<a ∧ 0<t ∧ t≤1 ∧ ∀ᶠ q:ℕ in atTop,
    ∃ k:ℕ, a*(q:ℝ)^(1/(2*(1-p)))≤2*k ∧
      ∀ j:ℕ,(2:ℝ)^j≤(q:ℝ)^t → ∀ H:Option ℕ,∀ R:Option ℝ,
        (∀ h∈H,j+1≤h) → (∀ r∈R,(2:ℝ)^j≤r) →
        (j+1)*(2*k)∈starSinkCounts (q+1) p H R := by
  obtain ⟨β,δ,η,s₀,b,t,βp,β1,δp,δ1,ηp,ηδ,sp,bp,tp,t1,ta,tf,margin,tiny,choice,recv⟩:=core_parameters hp p1
  let a:=b/2;let h:=1/(2*(1-p));let D:=s₀/(1-(1/2:ℝ)^p)
  have pp:0<p:=by linarith
  have hh:0<h:=by dsimp only [h];have :=sub_pos.mpr p1;positivity
  have ap:0<a:=half_pos bp
  have Dp:0<D:=div_pos sp (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) pp))
  have ap2:0<1-p:=sub_pos.mpr p1
  have Δp:0<Levels.δ p:=by unfold Levels.δ;positivity
  have bT:Tendsto (fun q:ℕ=>a*(q:ℝ)^h) atTop atTop:=((tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop ap
  refine ⟨a,t,ap,tp,t1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),bT.eventually (eventually_ge_atTop 2),dimension_budget (h+1) b bp,scalar_budgets hp p1 Dp δp ap Δp ta tf] with q hq big budget scalar
  let k:=⌊a*(q:ℝ)^h⌋₊
  have qp:(0:ℝ)<q:=by exact_mod_cast hq
  have q1:(1:ℝ)≤q:=by exact_mod_cast hq
  have ku:(k:ℝ)≤a*(q:ℝ)^h:=Nat.floor_le (by positivity)
  have kd:a*(q:ℝ)^h<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have kp:(0:ℝ)<k:=by linarith only [kd,big]
  have k0:0<k:=Nat.cast_pos.mp kp
  have Kl:a*(q:ℝ)^h≤2*(k:ℝ):=by linarith only [kd,big]
  have Ku:2*(k:ℝ)≤b*(q:ℝ)^h:=by dsimp only [a] at ku;linarith only [ku]
  refine ⟨k,Kl,?_⟩
  intro j levels H R Hn Rn
  have J:((j+1:ℕ):ℝ)≤(2:ℝ)^j:=by exact_mod_cast (show j+1≤2^j from Nat.lt_two_pow_self)
  have dims:((j+1:ℕ):ℝ)≤q:=(J.trans levels).trans (by simpa using Real.rpow_le_rpow_of_exponent_le q1 t1)
  have Nbound:((j+1:ℕ):ℝ)*k≤b*(q:ℝ)^(h+1):=by
    have K':(k:ℝ)≤b*(q:ℝ)^h:=by linarith only [Ku,kp]
    have m:=mul_le_mul dims K' (Nat.cast_nonneg _) qp.le
    rw [Real.rpow_add_one qp.ne'];linarith only [m]
  let μ:=(q:ℝ)^(-(1/4:ℝ))
  have μp:0<μ:=Real.rpow_pos_of_pos qp _
  have μ1:μ≤1:=Real.rpow_le_one_of_one_le_of_nonpos q1 (by norm_num)
  have lEq:floorScale (j+1) (1:ℝ)=((2:ℝ)^j)⁻¹:=by rw [floorScale,pow_succ];field_simp <;> ring
  have ll:(q:ℝ)^(-t)≤floorScale (j+1) (1:ℝ):=by
    rw [lEq,Real.rpow_neg qp.le];exact (inv_le_inv₀ (Real.rpow_pos_of_pos qp t) (by positivity)).mpr levels
  obtain ⟨E,unit,coh,fr⟩:=scale_frames (x:=1) (by norm_num) k0 hq (Nat.succ_pos j) μp μ1 (budget _ (by positivity) Nbound)
  obtain ⟨size,ax,tr,sc,sm⟩:=scalar (2*(k:ℝ)) _ Kl ll
  apply ladder_network pp p1 k0 (Nat.succ_pos j) (by norm_num:0<(1:ℝ)) E unit _ H R Hn
  · intro r hr;rw [lEq,←div_eq_mul_inv];exact (one_le_div (by positivity)).mpr (Rn r hr)
  · apply all_subsets (s₀:=s₀) (β:=β) (δ:=δ) (η:=η) (μ:=μ) (L:=(q:ℝ)^(t*(1-p))) hp p1 k0 (by norm_num) sp μp.le βp β1 δp.le δ1 ηp.le ηδ (Real.rpow_nonneg qp.le _)
      E unit coh (recv (by norm_num) (by positivity) qp Ku _) fr choice _ margin ax tr _ sm tiny
    · simpa [D] using size
    · simpa using sc
end GS.Multiscale

end
end

/-! ## Gilbert.LevelChoice -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
/-- Turn the three independent caps (ambient dimension, mass diversity and
mass ratio) into an integer number of actual dyadic scales. -/
theorem choose_levels {t:ℝ}(tp:0<t)(t1:t≤1){q:ℕ}(hq:4≤q)(H:Option ℕ)(R:Option ℝ)
    (H1:∀ h∈H,1≤h)(R1:∀ r∈R,1≤r):
    ∃ j:ℕ,(2:ℝ)^j≤(q:ℝ)^t ∧ (∀ h∈H,j+1≤h) ∧ (∀ r∈R,(2:ℝ)^j≤r) ∧
      (t/8)*massFactor (q+1) H R≤j+1 := by
  let M:=massFactor (q+1) H R
  have q4:(4:ℝ)≤q:=by exact_mod_cast hq
  have qp:(0:ℝ)<q:=by linarith
  have log2p:0<Real.log 2:=Real.log_pos (by norm_num)
  have log2l:Real.log 2≤1:=by linarith only [Real.log_two_lt_d9]
  have logq:1≤Real.log q:=by
    have c:=Real.log_le_log (by norm_num:0<(4:ℝ)) q4
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at c
    linarith only [c,Real.log_two_gt_d9]
  have logD:1≤Real.log ((q+1:ℕ):ℝ):=by apply logq.trans (Real.log_le_log qp _);push_cast;linarith
  have M1:1≤M:=by
    unfold M massFactor;apply le_min logD;apply le_min
    · cases H with
      | none=>exact logD
      | some h=>change (1:ℝ)≤h;exact_mod_cast H1 h rfl
    · cases R with
      | none=>exact logD
      | some r=>simpa using add_le_add_right (Real.log_nonneg (R1 r rfl)) 1
  have MD:M≤Real.log ((q+1:ℕ):ℝ):=min_le_left _ _
  have Dq:Real.log ((q+1:ℕ):ℝ)≤2*Real.log q:=by
    rw [two_mul,←Real.log_mul qp.ne' qp.ne'];apply Real.log_le_log (by positivity)
    push_cast;nlinarith only [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) (show 0≤(q:ℝ) by positivity),q4]
  let y:=t/4*(M-1);let j:=⌊y⌋₊
  have y0:0≤y:=mul_nonneg (by positivity) (sub_nonneg.mpr M1)
  have J:(j:ℝ)≤y:=Nat.floor_le y0
  have Y:y<(j:ℝ)+1:=Nat.lt_floor_add_one y
  have yM:y≤M-1:=by apply (mul_le_mul_of_nonneg_right (show t/4≤1 by linarith) (sub_nonneg.mpr M1)).trans_eq;ring
  have logJ:(j:ℝ)*Real.log 2≤y:=(mul_le_mul_of_nonneg_left log2l (Nat.cast_nonneg j)).trans (by simpa using J)
  have pj:Real.log ((2:ℝ)^j)=(j:ℝ)*Real.log 2:=Real.log_pow _ _
  refine ⟨j,?_,?_,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos qp t)).mp
    rw [pj,Real.log_rpow qp];apply logJ.trans
    have m: M-1≤4*Real.log q:=by linarith only [logq,MD,Dq]
    have b:=mul_le_mul_of_nonneg_left m (show 0≤t/4 by positivity)
    change t/4*(M-1)≤_;linarith only [b]
  · intro h hh
    cases H with
    | none=>contradiction
    | some g=>
      have eq:g=h:=Option.some.inj hh
      subst h
      have m:M≤(g:ℝ):=(min_le_right _ _).trans (min_le_left _ _)
      exact_mod_cast (show (j:ℝ)+1≤g by linarith only [J,yM,m])
  · intro r hr
    cases R with
    | none=>contradiction
    | some s=>
      have eq:s=r:=Option.some.inj hr
      subst r
      have m:M≤1+Real.log s:=(min_le_right _ _).trans (min_le_right _ _)
      apply (Real.log_le_log_iff (by positivity) (lt_of_lt_of_le (by norm_num:0<(1:ℝ)) (R1 s rfl))).mp
      rw [pj];linarith only [logJ,yM,m]
  · change t/8*M≤(j:ℝ)+1
    dsimp only [y] at Y
    have j0:0≤(j:ℝ):=Nat.cast_nonneg _
    linarith only [Y,j0,t1]
end GS.Multiscale

end
end

/-! ## Gilbert.FixedTheorem -/

@[expose] public section
noncomputable section
open Filter Set
namespace GS
/-- V2 Theorem 1.1: every optimal finite transport network obeys the upper
bound and genuine optimal stars attain the matching order, uniformly in
the outgoing mass spectrum restrictions. -/
theorem actual_fixed_exponent : FixedExponentClaim := by
  intro p hp p1
  obtain ⟨a,t,ap,tp,t1,lo⟩:=Multiscale.feasible_ladders hp p1
  obtain ⟨B,Bp,up⟩:=uniform_restricted_upper hp p1
  obtain ⟨A,Ap,glob⟩:=unrestricted_fixed_upper hp p1
  let h:=1/(2*(1-p));let c:=a*(t/8)/(2:ℝ)^h
  have pp:0<p:=by linarith
  have hh:0<h:=by dsimp only [h];have :=sub_pos.mpr p1;positivity
  have cp:0<c:=by dsimp only [c];positivity
  refine ⟨c,max A B,cp,Ap.trans_le (le_max_left _ _),?_⟩
  obtain ⟨q₀,Q⟩:=eventually_atTop.mp lo
  apply eventually_atTop.mpr;refine ⟨q₀+5,?_⟩;intro d hd
  let q:=d-1
  have q4:4≤q:=by dsimp only [q];omega
  have qd:q+1=d:=by dsimp only [q];omega
  have d2:2≤d:=by omega
  obtain ⟨k,Kl,lad⟩:=Q q (by dsimp only [q];omega)
  have q0:(0:ℝ)≤q:=Nat.cast_nonneg _
  have Dpos:0<(d:ℝ)^h:=Real.rpow_pos_of_pos (by exact_mod_cast (by omega:0<d)) _
  have kdim: (d:ℝ)^h≤(2:ℝ)^h*(q:ℝ)^h:=by
    rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) q0]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hh.le
    exact_mod_cast (show d≤2*q by omega)
  have DL:0≤Real.log d:=Real.log_nonneg (by exact_mod_cast (by omega:1≤d))
  have sp:∀ H R,(∀ h∈H,1≤h) → (∀ r∈R,1≤r) →
      ∃ n∈starSinkCounts d p H R,c*((d:ℝ)^h*massFactor d H R)≤n:=by
    intro H R H1 R1
    obtain ⟨j,div,Hz,Rz,jl⟩:=Multiscale.choose_levels tp t1 q4 H R H1 R1
    rw [qd] at jl
    have M0:0≤ massFactor d H R:=by
      unfold massFactor;apply le_min DL;apply le_min
      · cases H with
        | none=>exact DL
        | some x=>exact Nat.cast_nonneg _
      · cases R with
        | none=>exact DL
        | some x=>have X:=Real.log_nonneg (R1 x rfl);change 0≤1+Real.log x;linarith
    have M:=mul_le_mul kdim jl (mul_nonneg (by positivity:0≤t/8) M0) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg q0 _))
    have F:0<(2:ℝ)^h:=Real.rpow_pos_of_pos (by norm_num) _
    have N:=lad j div H R Hz Rz
    rw [qd] at N
    refine ⟨(j+1)*(2*k),N,?_⟩
    have U:=mul_le_mul_of_nonneg_right Kl (show 0≤(j:ℝ)+1 by positivity)
    have V:=mul_le_mul_of_nonneg_left M (div_nonneg ap.le F.le)
    push_cast at *
    have M' :(a/(2:ℝ)^h)*((2:ℝ)^h*(q:ℝ)^h*((j:ℝ)+1)) = a*(q:ℝ)^h*((j:ℝ)+1):=by field_simp <;> ring
    rw [M'] at V
    dsimp only [c]
    calc
      _ = (a/(2:ℝ)^h)*((d:ℝ)^h*(t/8*massFactor d H R)):=by ring
      _ ≤ _ := V
      _ ≤ _ := by apply U.trans_eq;ring
  have pm : massFactor d none none=Real.log d:=by simp [massFactor]
  obtain ⟨n,ns,gm⟩:=sp none none (by simp) (by simp)
  rw [pm] at gm
  have source:=star_to_source pp p1 ns
  obtain ⟨G,z,v,op,star,_,eq⟩:=ns
  have br:n+1∈branchDegrees d p:=⟨G,v,op,star.2.1,eq⟩
  have bound (G:Network d) (v:Space d) (op:G.IsOptimal p):
      (G.degree v:ℝ)≤ max A B*((d:ℝ)^h*Real.log d):=by
    apply (glob d d2 G v op).trans
    rw [mul_assoc];gcongr;exact le_max_left _ _
  have lift:(n+1)∈(fun n:ℕ=>n+1) '' starSinkCounts d p none none:=⟨n,⟨G,z,v,op,star,by simp [Network.restricted],eq⟩,rfl⟩
  have nx:c*((d:ℝ)^h*Real.log d)≤((n+1:ℕ):ℝ):=by push_cast;linarith only [gm]
  refine ⟨⟨?_,n+1,br,nx⟩,⟨?_,n+1,lift,nx⟩,⟨?_,n,source,gm⟩,?_⟩
  · rintro m ⟨N,u,op,_,rfl⟩;exact bound N u op
  · rintro m ⟨s,⟨N,z,u,op,_,_,deg⟩,rfl⟩;change ((s+1:ℕ):ℝ)≤_;rw [←deg];exact bound N u op
  · rintro m ⟨N,u,op,_,_,rfl⟩;exact bound N u op
  · intro H R H1 R1
    obtain ⟨m,hs,lo⟩:=sp H R H1 R1
    have any (n:ℕ)(hn:n∈starSinkCounts d p H R ∨ n∈sourceDegrees d p H R):
        (n:ℝ)≤ max A B*((d:ℝ)^h*massFactor d H R):=by
      have U:=up d d2 H R R1 n hn
      have M0:0≤ massFactor d H R:=by
        apply le_of_not_gt;intro hnegative
        have Z:=mul_neg_of_pos_of_neg (mul_pos Bp Dpos) hnegative
        exact (not_lt_of_ge (Nat.cast_nonneg n)) (U.trans_lt Z)
      apply U.trans;rw [mul_assoc];gcongr;exact le_max_right _ _
    exact ⟨⟨fun n hn=>any n (Or.inl hn),m,hs,lo⟩,fun n hn=>any n (Or.inr hn),m,star_to_source pp p1 hs,lo⟩
end GS

end
end

/-! ## Gilbert.FixedMaxima -/

@[expose] public section
noncomputable section
open Filter Set
namespace GS
def maximumIn (S:Set ℕ)(l u:ℝ):Prop := ∃ b:ℕ,IsGreatest S b ∧ l≤(b:ℝ) ∧ (b:ℝ)≤u
theorem between_iff_maximum {S:Set ℕ} {l u:ℝ}: between S l u ↔ maximumIn S l u := by
  constructor
  · rintro ⟨upper,b,hb,bl⟩
    obtain ⟨m,hm⟩:=exists_nat_gt u
    have B:BddAbove S:=⟨m,fun j hj=>by exact_mod_cast (upper j hj).trans hm.le⟩
    have sm:=Nat.sSup_mem (show S.Nonempty from ⟨b,hb⟩) B
    exact ⟨_,⟨sm,fun j hj=>le_csSup B hj⟩,bl.trans (by exact_mod_cast le_csSup B hb),upper _ sm⟩
  · rintro ⟨b,g,lo,hi⟩
    exact ⟨fun j hj=>le_trans (by exact_mod_cast g.2 hj) hi,b,g.1,lo⟩

/-- V2, Theorem 1.1, with actual *attained* maxima for every one of
the five statements. -/
theorem theorem_1_1 : ∀ p:ℝ,1/2<p → p<1 → ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ᶠ d:ℕ in atTop,
    let D:=(d:ℝ)^(1/(2*(1-p)))
    let X:=D*Real.log d
    maximumIn (branchDegrees d p) (c*X) (C*X) ∧
    maximumIn ((fun j:ℕ=>j+1) '' starSinkCounts d p none none) (c*X) (C*X) ∧
    maximumIn (sourceDegrees d p none none) (c*X) (C*X) ∧
    ∀ H R,(∀ h∈H,1≤h) → (∀ r∈R,1≤r) →
      let Y:=D*massFactor d H R
      maximumIn (starSinkCounts d p H R) (c*Y) (C*Y) ∧ maximumIn (sourceDegrees d p H R) (c*Y) (C*Y) := by
  intro p hp p1
  obtain ⟨c,C,c0,C0,m⟩:=actual_fixed_exponent p hp p1
  refine ⟨c,C,c0,C0,?_⟩
  filter_upwards [m] with d hd
  obtain ⟨A,B,S,R⟩:=hd
  refine ⟨between_iff_maximum.mp A,between_iff_maximum.mp B,between_iff_maximum.mp S,?_⟩
  intro H r hH hr
  obtain ⟨X,Y⟩:=R H r hH hr
  exact ⟨between_iff_maximum.mp X,between_iff_maximum.mp Y⟩
end GS

end
end

/-! ## Gilbert.JointUpperGaussian -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped BigOperators RealInnerProductSpace ENNReal NNReal
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2200000

abbrev γ : Measure ℝ := gaussianReal 0 1

def gaussianSpace (d:ℕ) : Measure (Space d) :=
  (Measure.pi (fun _ : Fin d=>γ)).map (WithLp.equiv 2 (Fin d→ℝ)).symm

def coordEquiv (d:ℕ) : (Fin d→ℝ) ≃ᵐ Space d :=
  ((MeasurableEquiv.toLp 2 ((Fin d) → ℝ)).symm).symm

lemma coordEquiv_apply (d:ℕ) (x:Fin d→ℝ) (i:Fin d) :
    coordEquiv d x i=x i := rfl

instance (d:ℕ) : IsProbabilityMeasure (gaussianSpace d) := by
  unfold gaussianSpace
  exact (Measure.isProbabilityMeasure_map_iff (coordEquiv d).measurable.aemeasurable).mpr inferInstance

/-- Actual product Gaussian integral on Euclidean space. -/
theorem gaussian_prod {d:ℕ} {K:Type*} [RCLike K] (f:Fin d→ℝ→K)
    (hf:∀ i,Measurable (f i)) :
    (∫ x:Space d, ∏ i,f i (x i) ∂gaussianSpace d)=∏ i,∫ t, f i t ∂γ := by
  change (∫ x, (∏ i,f i (x i)) ∂Measure.map (coordEquiv d) (Measure.pi (fun _=>γ)))=_
  rw [integral_map (coordEquiv d).measurable.aemeasurable (by
    exact (Finset.measurable_prod _ fun i _=>(hf i).comp (by fun_prop)).aestronglyMeasurable)]
  simp only [coordEquiv_apply]
  exact integral_fintype_prod_eq_prod _

/-- Actual product Gaussian integrability on Euclidean space. -/
theorem gaussian_prod_integrable {d:ℕ} {K:Type*} [RCLike K] (f:Fin d→ℝ→K)
    (hf:∀ i,Integrable (f i) γ) :
    Integrable (fun x:Space d=>∏ i,f i (x i)) (gaussianSpace d) := by
  change Integrable _ (Measure.map (coordEquiv d) (Measure.pi (fun _=>γ)))
  rw [(coordEquiv d).measurableEmbedding.integrable_map_iff]
  simp only [Function.comp_def,coordEquiv_apply]
  exact Integrable.fintype_prod hf

theorem gaussian_char {d:ℕ} (u:Space d) :
    charFun (gaussianSpace d) u=Complex.exp (((-(‖u‖^2)/2:ℝ):ℂ)) := by
  rw [charFun_apply]
  have h (x:Space d) : Complex.exp ((inner ℝ x u:ℝ)*Complex.I)=
    ∏ i,Complex.exp ((u i*x i:ℝ)*Complex.I) := by
      rw [←Complex.exp_sum]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct,star_trivial,Complex.ofReal_sum,Finset.sum_mul] <;> rfl
  simp_rw [h]
  rw [gaussian_prod (fun i x => Complex.exp ((u i*x:ℝ)*Complex.I)) (by intro i; fun_prop)]
  have H (i:Fin d) : (∫ x,Complex.exp ((u i*x:ℝ)*Complex.I) ∂γ)=Complex.exp (-((u i:ℝ):ℂ)^2/2) := by
    change (∫ x,Complex.exp ((u i*x:ℝ)*Complex.I) ∂gaussianReal 0 1)=_
    simp_rw [Complex.ofReal_mul]
    rw [←charFun_apply_real,charFun_gaussianReal]
    simp
    ring
  simp_rw [H]
  rw [←Complex.exp_sum]
  congr 1
  have hnorm : ‖u‖^2=∑ i,(u i)^2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs,sq_abs]
  rw [hnorm,←Finset.sum_div,Finset.sum_neg_distrib]
  push_cast; rfl

/-- Rotation-invariance of the genuine d-dimensional Gaussian measure,
proved from its actual Fourier characteristic function. -/
theorem gaussian_rotation {d:ℕ} (T:Space d≃ₗᵢ[ℝ] Space d) :
    (gaussianSpace d).map T=gaussianSpace d := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply,integral_map T.continuous.measurable.aemeasurable (by fun_prop)]
  have h (x:Space d) : inner ℝ (T x) u=inner ℝ x (T.symm u) := by
    rw [←T.inner_map_map x (T.symm u),T.apply_symm_apply]
  simp_rw [h]
  rw [←charFun_apply,gaussian_char,gaussian_char,T.symm.norm_map]

/-- Standard one-dimensional Gaussian square moment, from mean/variance. -/
lemma gaussian_square : ∫ x:ℝ,x^2 ∂γ=1 := by
  have V := variance_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id.aemeasurable] at V
  simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at V
  exact V

lemma gaussian_sq_int : Integrable (fun x:ℝ=>x^2) γ := by
  have H : MemLp id 2 γ := memLp_id_gaussianReal (μ:=0) (v:=1) 2
  simpa [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).mp H

def capMass (t:ℝ) : ℝ := γ.real (Ici t)
def capSecond (t:ℝ) : ℝ := ∫ x in Ici t,x^2 ∂γ

lemma capMass_nonneg (t:ℝ) : 0 ≤ capMass t := measureReal_nonneg
lemma capSecond_nonneg (t:ℝ) : 0 ≤ capSecond t := integral_nonneg fun _=>sq_nonneg _
lemma capMass_le_one (t:ℝ) : capMass t ≤ 1 := by
  exact (measureReal_mono (subset_univ _) (by simp)).trans_eq (by simp)
lemma capMass_pos (t:ℝ) : 0 < capMass t := by
  have H : 0 < γ (Ioo t (t+1)) := by
    rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0)≠0)]
    apply ENNReal.ofReal_pos.mpr
    have hnon : 0 ≤ᵐ[(volume:Measure ℝ).restrict (Ioo t (t+1))] gaussianPDFReal 0 1 :=
      Eventually.of_forall (gaussianPDFReal_nonneg _ _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnon (integrable_gaussianPDFReal 0 1).integrableOn]
    have hs : Function.support (gaussianPDFReal 0 1)=univ := by
      ext x; simp only [Function.mem_support,Set.mem_univ,iff_true]
      exact (gaussianPDFReal_pos 0 1 x (by norm_num)).ne'
    rw [hs,univ_inter,Real.volume_Ioo]
    simp
  have hlt := H.trans_le (measure_mono (show Ioo t (t+1)⊆Ici t from fun x hx=>hx.1.le))
  exact ENNReal.toReal_pos hlt.ne' (measure_ne_top _ _)

end GS.JointUpper

end
end

/-! ## Gilbert.JointUpperMoments -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal NNReal
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 1800000

def selFun {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (j:Fin d) (x:ℝ) : ℝ :=
  if j=i then f x else 1
lemma sel_prod {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (x:Space d) :
    ∏ j,selFun i f j (x j)=f (x i) := by
  rw [Finset.prod_eq_single i]
  · simp [selFun]
  · intro j hj hji; simp [selFun,hji]
  · simp
lemma sel_int_prod {d:ℕ} (i:Fin d) (f:ℝ→ℝ) :
    ∏ j:Fin d, (∫ x,selFun i f j x ∂γ)=∫ x,f x ∂γ := by
  rw [Finset.prod_eq_single i]
  · simp [selFun]
  · intro j hj hji; simp [selFun,hji]
  · simp

lemma sel_meas {d:ℕ} (i j:Fin d) (f:ℝ→ℝ) (hf:Measurable f) : Measurable (selFun i f j) := by
  by_cases h:j=i
  · exact (show Measurable (fun x=>if j=i then f x else (1:ℝ)) by simpa only [if_pos h] using hf)
  · exact (show Measurable (fun x=>if j=i then f x else (1:ℝ)) by simp only [if_neg h]; exact measurable_const)
lemma sel_integrable {d:ℕ} (i j:Fin d) (f:ℝ→ℝ) (hf:Integrable f γ) : Integrable (selFun i f j) γ := by
  by_cases h:j=i
  · exact (show Integrable (fun x=>if j=i then f x else (1:ℝ)) γ by simpa only [if_pos h] using hf)
  · exact (show Integrable (fun x=>if j=i then f x else (1:ℝ)) γ by simp only [if_neg h]; exact integrable_const _)
theorem gaussian_single_integral {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (hf:Measurable f) :
    ∫ x:Space d,f (x i) ∂gaussianSpace d=∫ x,f x ∂γ := by
  simp_rw [←sel_prod i f]
  rw [gaussian_prod (selFun i f) (fun j=>sel_meas i j f hf),sel_int_prod]

theorem gaussian_single_integrable {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (hf:Integrable f γ) :
    Integrable (fun x:Space d=>f (x i)) (gaussianSpace d) := by
  simp_rw [←sel_prod i f]
  exact gaussian_prod_integrable (selFun i f) (fun j=>sel_integrable i j f hf)

lemma double_prod {d:ℕ} (i j:Fin d) (f h:ℝ→ℝ) (x:Space d) :
    ∏ k,selFun i f k (x k)*selFun j h k (x k)=f (x i)*h (x j) := by
  rw [Finset.prod_mul_distrib,sel_prod,sel_prod]
lemma sel_gauss_integral_mul {d:ℕ} (i j:Fin d) (hij:i≠j) (f h:ℝ→ℝ) (k:Fin d) :
    ∫ x,selFun i f k x*selFun j h k x ∂γ=
      (∫ x,selFun i f k x ∂γ)*(∫ x,selFun j h k x ∂γ) := by
  by_cases hi:k=i
  · subst k; simp [selFun,hij]
  · simp [selFun,hi]
theorem gaussian_double_integral {d:ℕ} (i j:Fin d) (hij:i≠j)
    (f h:ℝ→ℝ) (hf:Measurable f) (hh:Measurable h) :
    ∫ x:Space d,f (x i)*h (x j) ∂gaussianSpace d=
      (∫ x,f x ∂γ)*(∫ x,h x ∂γ) := by
  simp_rw [←double_prod i j f h]
  rw [gaussian_prod (fun k x=>selFun i f k x*selFun j h k x) (fun k=>(sel_meas i k f hf).mul (sel_meas j k h hh))]
  simp_rw [sel_gauss_integral_mul i j hij f h]
  rw [Finset.prod_mul_distrib,sel_int_prod,sel_int_prod]

theorem gaussian_double_integrable {d:ℕ} (i j:Fin d) (hij:i≠j)
    (f h:ℝ→ℝ) (hf:Integrable f γ) (hh:Integrable h γ) :
    Integrable (fun x:Space d=>f (x i)*h (x j)) (gaussianSpace d) := by
  simp_rw [←double_prod i j f h]
  apply gaussian_prod_integrable (fun k x=>selFun i f k x*selFun j h k x)
  intro k
  by_cases hi:k=i
  · subst k; simpa [selFun,hij] using hf
  · have H:=sel_integrable j k h hh
    simpa only [selFun,if_neg hi,one_mul] using! H

def step (t x:ℝ) : ℝ := if t ≤ x then 1 else 0
lemma step_meas (t:ℝ) : Measurable (step t) := by
  have he : step t = (Ici t).indicator (fun _ => (1:ℝ)) := by ext x; simp [step,Set.indicator]
  rw [he]; exact measurable_const.indicator measurableSet_Ici
lemma step_nonneg (t x:ℝ) : 0 ≤ step t x := by unfold step; split_ifs <;> norm_num
lemma step_le_one (t x:ℝ) : step t x ≤ 1 := by unfold step; split_ifs <;> norm_num
lemma step_int (t:ℝ) : Integrable (step t) γ := (integrable_const (1:ℝ) (μ:=γ)).mono' (step_meas _).aestronglyMeasurable
  (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (step_nonneg _ _)]; exact step_le_one _ _)
lemma integral_step (t:ℝ) : ∫ x,step t x ∂γ=capMass t := by
  have he : step t = (Ici t).indicator (fun _ => (1:ℝ)) := by ext x; simp [step,Set.indicator]
  rw [he,integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one]; rfl
lemma step_mul_second_int (t:ℝ) : Integrable (fun x=>step t x*x^2) γ := by
  have he : (fun x=>step t x*x^2)=(Ici t).indicator (fun x=>x^2) := by
    ext x; by_cases hx:t ≤ x <;> simp [step,hx,Set.indicator]
  rw [he]; exact (gaussian_sq_int).indicator measurableSet_Ici
lemma integral_step_second (t:ℝ) : (∫ x,step t x*x^2 ∂γ)=capSecond t := by
  have he : (fun x=>step t x*x^2)=(Ici t).indicator (fun x=>x^2) := by
    ext x; by_cases hx:t ≤ x <;> simp [step,hx,Set.indicator]
  rw [he,integral_indicator measurableSet_Ici]; rfl
lemma step_mul_first_int (t:ℝ) : Integrable (fun x=>step t x*x) γ := by
  have he : (fun x=>step t x*x)=(Ici t).indicator id := by
    ext x; by_cases hx:t ≤ x <;> simp [step,hx,Set.indicator]
  rw [he]
  exact ((memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ:=0) (v:=1) 1)).indicator measurableSet_Ici)

lemma step_first_lower (t:ℝ) : t*capMass t ≤ ∫ x,step t x*x ∂γ := by
  have ht (x:ℝ) : t*step t x ≤ step t x*x := by unfold step; split_ifs with hx <;> simp [hx]
  have H := integral_mono ((step_int t).const_mul _) (step_mul_first_int _) ht
  rw [integral_const_mul,integral_step] at H
  exact H

lemma gsNorm_sq (d:ℕ) (x:Space d) : ‖x‖^2=∑ i, (x i)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs,sq_abs]

lemma gaussian_normsq_int (d:ℕ) : Integrable (fun x:Space d=>‖x‖^2) (gaussianSpace d) := by
  simp_rw [gsNorm_sq]
  exact integrable_finsetSum _ fun i _=>gaussian_single_integrable i _ (gaussian_sq_int)

lemma gaussian_cap_coord {d:ℕ} (i:Fin d) (t:ℝ) :
    ∫ x:Space d, step t (x i) ∂gaussianSpace d=capMass t :=
  (gaussian_single_integral i _ (step_meas t)).trans (integral_step t)

lemma gaussian_cap_normsq_coord {d:ℕ} (i:Fin d) (t:ℝ) :
    ∫ x:Space d,step t (x i)*‖x‖^2 ∂gaussianSpace d=((d:ℝ)-1)*capMass t+capSecond t := by
  classical
  have hi (j:Fin d) : Integrable (fun x:Space d=>step t (x i)*(x j)^2) (gaussianSpace d) := by
    by_cases h:i=j
    · subst j; exact gaussian_single_integrable i _ (step_mul_second_int t)
    · exact gaussian_double_integrable i j h _ _ (step_int t) (gaussian_sq_int)
  simp_rw [gsNorm_sq,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _=>hi j),←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [gaussian_single_integral i (fun x=>step t x*x^2) ((step_meas _).mul (by fun_prop)),integral_step_second]
  have eq : ∀ j∈Finset.univ.erase i,
    (∫ x:Space d,step t (x i)*(x j)^2 ∂gaussianSpace d)=capMass t := by
    intro j hj
    rw [gaussian_double_integral i j (Finset.mem_erase.mp hj).1.symm (step t) (fun x:ℝ=>x^2) (step_meas t) (by fun_prop),
      integral_step,gaussian_square,mul_one]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by have h:=i.isLt; omega),Nat.cast_one]

lemma gaussian_coord_eq_dot {d:ℕ} (i:Fin d) (x:Space d) :
    inner ℝ x (EuclideanSpace.single i (1:ℝ))=x i := by simp [EuclideanSpace.inner_single_right]

def capSelect {d:ℕ} (t:ℝ) (z g:Space d) : ℝ := step (t*‖z‖) (inner ℝ g z)
lemma capSelect_meas {d:ℕ} (t:ℝ) (z:Space d) : Measurable (capSelect t z) :=
  (step_meas _).comp (by fun_prop)

theorem cap_axis {d:ℕ} (hd:0<d) {z:Space d} (hz:z≠0) :
    ∃ (i:Fin d) (T:Space d≃ₗᵢ[ℝ] Space d),
      (∀ g,inner ℝ (T g) z=‖z‖*g i) ∧ ∀ t g,capSelect t z (T g)=step t (g i) := by
  let i : Fin d := ⟨0,hd⟩
  let w : Space d := EuclideanSpace.single i 1
  let u : Space d := ‖z‖⁻¹ • z
  have hnorm : 0<‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖u‖=1 := by dsimp[u]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm),inv_mul_cancel₀ hnorm.ne']
  have hw : ‖w‖=1 := by simp[w]
  let T := (ℝ ∙ (w-u))ᗮ.reflection
  have hT : T w=u := Submodule.reflection_sub (by rw [hw,hu])
  have hz' : ‖z‖ • u=z := by dsimp[u]; rw [smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
  have he (g:Space d) : inner ℝ (T g) z=‖z‖*g i := by
    conv_lhs => rw [←hz',real_inner_smul_right,←hT,T.inner_map_map]
    exact congrArg (fun z':ℝ=>‖z‖*z') (gaussian_coord_eq_dot i g)
  refine ⟨i,T,he,?_⟩
  intro t g
  unfold capSelect step
  simp only [he]
  by_cases hh:t ≤ g i
  · simp [hh,show t*‖z‖ ≤ ‖z‖*g i by rw [mul_comm ‖z‖];exact mul_le_mul_of_nonneg_right hh hnorm.le]
  · simp [hh,show ¬ t*‖z‖ ≤ ‖z‖*g i by rw [mul_comm ‖z‖]; exact not_le.mpr (mul_lt_mul_of_pos_right (lt_of_not_ge hh) hnorm)]

lemma capSelect_nonneg {d:ℕ} (t:ℝ) (z g:Space d) : 0 ≤ capSelect t z g := step_nonneg _ _
lemma capSelect_le_one {d:ℕ} (t:ℝ) (z g:Space d) : capSelect t z g ≤ 1 := step_le_one _ _
lemma capSelect_int {d:ℕ} (t:ℝ) (z:Space d) : Integrable (capSelect t z) (gaussianSpace d) :=
  (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' (capSelect_meas t z).aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (capSelect_nonneg _ _ _)]; exact capSelect_le_one _ _ _)

lemma capSelect_normsq_int {d:ℕ} (t:ℝ) (z:Space d) :
    Integrable (fun x=>capSelect t z x*‖x‖^2) (gaussianSpace d) := by
  apply (gaussian_normsq_int d).mono' ((capSelect_meas _ _).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  change |capSelect t z x * ‖x‖^2| ≤ ‖x‖^2
  rw [abs_of_nonneg (mul_nonneg (capSelect_nonneg _ _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (capSelect_le_one _ _ _) (sq_nonneg _) |>.trans_eq (one_mul _)

lemma capSelect_inner_int {d:ℕ} (t:ℝ) (z:Space d) :
    Integrable (fun x=>capSelect t z x*inner ℝ x z) (gaussianSpace d) := by
  apply ((gaussian_normsq_int d).add (integrable_const 1) |>.const_mul ‖z‖).mono'
    ((capSelect_meas _ _).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  change |capSelect t z x * ⟪x,z⟫| ≤ ‖z‖*(‖x‖^2+1)
  rw [abs_mul,abs_of_nonneg (capSelect_nonneg _ _ _)]
  have H := abs_real_inner_le_norm x z
  have H' : ‖x‖ ≤ ‖x‖^2+1 := by nlinarith [sq_nonneg (‖x‖-1)]
  calc
    _ ≤ 1*(‖x‖*‖z‖) := mul_le_mul (capSelect_le_one _ _ _) H (abs_nonneg _) (by norm_num)
    _ ≤ ‖z‖*(‖x‖^2+1) := by rw [one_mul,mul_comm ‖x‖ ‖z‖]; exact mul_le_mul_of_nonneg_left H' (norm_nonneg _)

lemma gaussian_rotate_integral {d:ℕ} (T:Space d≃ₗᵢ[ℝ] Space d) (F:Space d→ℝ)
    (hF:Measurable F) :
    ∫ x,F (T x) ∂gaussianSpace d=∫ x,F x ∂gaussianSpace d := by
  rw [←integral_map T.continuous.measurable.aemeasurable hF.aestronglyMeasurable,gaussian_rotation]

theorem capSelect_moments {d:ℕ} (hd:0<d) {z:Space d} (hz:z≠0) (t:ℝ) :
    ((∫ g,capSelect t z g ∂gaussianSpace d)=capMass t) ∧
    t*capMass t*‖z‖ ≤ ∫ g,capSelect t z g*inner ℝ g z ∂gaussianSpace d ∧
    (∫ g,capSelect t z g*‖g‖^2 ∂gaussianSpace d)=((d:ℝ)-1)*capMass t+capSecond t := by
  obtain ⟨i,T,hT,hcap⟩ := cap_axis hd hz
  constructor
  · rw [←gaussian_rotate_integral T _ (capSelect_meas _ _)]
    simp_rw [hcap]; exact gaussian_cap_coord i t
  constructor
  · rw [←gaussian_rotate_integral T (fun g=>capSelect t z g*⟪g,z⟫) ((capSelect_meas _ _).mul (by fun_prop))]
    simp_rw [hcap,hT]
    have he : (fun g:Space d=>step t (g i)*(‖z‖*g i))=(fun g=>‖z‖*(step t (g i)*g i)) := by ext g; ring
    rw [he,integral_const_mul,gaussian_single_integral i (fun x=>step t x*x) ((step_meas _).mul measurable_id)]
    exact (by
      rw [mul_comm (t*capMass t) ‖z‖]
      exact mul_le_mul_of_nonneg_left (step_first_lower t) (norm_nonneg _))
  · rw [←gaussian_rotate_integral T (fun g=>capSelect t z g*‖g‖^2) ((capSelect_meas _ _).mul (by fun_prop))]
    simp_rw [hcap,T.norm_map]
    exact gaussian_cap_normsq_coord i t
end GS.JointUpper

end
end

/-! ## Gilbert.JointUpperFamily -/

@[expose] public section
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2000000

structure Family (d:ℕ) (ι:Type*) where
  s : Finset ι
  e : ι→Space d
  u : Space d
  p : ℝ
  pp : 1/2 < p
  p1 : p < 1
  card2 : 2 ≤ s.card
  unit : ‖u‖=1
  units : ∀ i∈s,‖e i‖=1
  balance : ∑ i∈s,e i = (s.card:ℝ)^p • u
  subsetTest : ∀ I ⊆ s, ‖∑ i∈I,e i‖ ≤ (I.card:ℝ)^p

namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
def N : ℝ := F.s.card
def a : ℝ := 1-F.p
def b : ℝ := F.N^(F.p-1)
def z (i:ι) : Space d := F.e i-F.b • F.u
def L : ℝ := (∑ i∈F.s,‖F.z i‖)/F.N
def U : ℝ := F.N^(2*F.a)-1
def C : ℝ := 1-F.b^2+2*F.a*F.b^2
lemma N_ge_two : 2 ≤ F.N := by unfold N; exact_mod_cast F.card2
lemma N_pos : 0 < F.N := by linarith [F.N_ge_two]
lemma a_pos : 0 < F.a := sub_pos.mpr F.p1
lemma a_half : F.a < 1/2 := by dsimp[a]; linarith [F.pp]
lemma b_pos : 0 < F.b := Real.rpow_pos_of_pos F.N_pos _
lemma b_lt_one : F.b < 1 := by
  unfold b
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [F.N_ge_two]) (by linarith [F.p1])
lemma N_b : F.N*F.b=F.N^F.p := by
  rw [b,Real.rpow_sub_one F.N_pos.ne']; field_simp [F.N_pos.ne']
lemma geom : (∑ i∈F.s,F.z i)=0 ∧ (∑ i∈F.s,‖F.z i‖^2)=F.N*(1-F.b^2) ∧
    ∀ i∈F.s,‖F.z i‖^2≤F.C := by
  have H := centered_geometry F.s F.e F.u F.unit (by linarith [F.pp] : 0<F.p)
    F.p1.le (by have := F.card2; omega : 0<F.s.card) F.units F.balance F.subsetTest
  exact H
lemma z_ne_zero {i:ι} (hi:i∈F.s) : F.z i≠0 := by
  intro hz
  have he : F.e i=F.b • F.u := sub_eq_zero.mp hz
  have hm := F.units i hi
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos F.b_pos,F.unit,mul_one] at hm
  linarith [F.b_lt_one]
lemma z_norm_le_two {i:ι} (hi:i∈F.s) : ‖F.z i‖≤2 := by
  have H := norm_sub_le (F.e i) (F.b • F.u)
  rw [F.units i hi,norm_smul,Real.norm_eq_abs,abs_of_pos F.b_pos,F.unit,mul_one] at H
  change ‖F.z i‖ ≤ 1+F.b at H
  linarith [F.b_lt_one]
lemma C_pos : 0<F.C := by
  dsimp[C]
  have H : F.b^2<1 := by nlinarith [F.b_pos,F.b_lt_one]
  nlinarith [mul_pos (show 0<2*F.a by linarith [F.a_pos]) (sq_pos_of_pos F.b_pos)]
lemma L_nonneg : 0≤F.L := div_nonneg (Finset.sum_nonneg fun _ _=>norm_nonneg _) F.N_pos.le
lemma L_lower : (1-F.b^2)/Real.sqrt F.C ≤ F.L := by
  have hc : 0<Real.sqrt F.C := Real.sqrt_pos.mpr F.C_pos
  have H : ∀ i∈F.s, ‖F.z i‖^2≤Real.sqrt F.C*‖F.z i‖ := by
    intro i hi
    have H1 := F.geom.2.2 i hi
    have H2 : ‖F.z i‖≤Real.sqrt F.C := (sq_le_sq₀ (norm_nonneg _) hc.le).mp (by
      rw [Real.sq_sqrt F.C_pos.le]; exact H1)
    simpa [sq] using mul_le_mul_of_nonneg_right H2 (norm_nonneg _)
  have Hsum := Finset.sum_le_sum H
  rw [F.geom.2.1,←Finset.mul_sum] at Hsum
  unfold L
  apply (div_le_div_iff₀ hc F.N_pos).mpr
  simpa [mul_comm] using Hsum
lemma U_nonneg : 0≤F.U := by
  dsimp[U]
  have H := Real.one_le_rpow (by linarith [F.N_ge_two] : 1≤F.N) (by linarith [F.a_pos] : 0≤2*F.a)
  linarith
lemma bU : F.b^2*(F.U+1)=1 := by
  rw [U,sub_add_cancel,b,←Real.rpow_natCast,←Real.rpow_mul F.N_pos.le,←Real.rpow_add F.N_pos]
  rw [show (F.p-1)*((2:ℕ):ℝ)+2*F.a=0 by dsimp[a]; norm_num; ring,Real.rpow_zero]
lemma C_formula : F.C=F.b^2*(F.U+2*F.a) := by
  dsimp[C]; nlinarith [F.bU]

def cutFrac (I:Finset ι) : ℝ := (I.card:ℝ)/F.N
def cutVec (I:Finset ι) : Space d := F.N⁻¹ • ∑ i∈I,F.z i
def quota (I:Finset ι) : ℝ := ‖F.cutVec I‖^2/F.cutFrac I

lemma cutFrac_nonneg (I:Finset ι) : 0≤F.cutFrac I := div_nonneg (Nat.cast_nonneg _) F.N_pos.le
lemma cutFrac_le_one {I:Finset ι} (hI:I⊆F.s) : F.cutFrac I≤1 :=
  (div_le_one F.N_pos).mpr (by unfold N; exact_mod_cast Finset.card_le_card hI)
lemma cutVec_le {I:Finset ι} (hI:I⊆F.s) : ‖F.cutVec I‖≤2*F.cutFrac I := by
  rw [cutVec,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr F.N_pos)]
  have H := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi=>F.z_norm_le_two (hI hi))
  rw [Finset.sum_const,nsmul_eq_mul] at H
  have h := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr F.N_pos.le)
  dsimp[cutFrac]; rw [div_eq_inv_mul]; nlinarith only [h]
lemma quota_bound {I:Finset ι} (hI:I⊆F.s) :
    0≤F.quota I ∧ F.quota I≤4 := by
  constructor
  · exact div_nonneg (sq_nonneg _) (F.cutFrac_nonneg _)
  · by_cases h : F.cutFrac I=0
    · simp [quota,h]
    · have hp : 0<F.cutFrac I := lt_of_le_of_ne (F.cutFrac_nonneg I) (Ne.symm h)
      have H := pow_le_pow_left₀ (norm_nonneg _) (F.cutVec_le hI) 2
      apply (div_le_iff₀ hp).mpr
      have hx := F.cutFrac_le_one hI
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx)]

/-- Actual normalized cut inequality with the linear term deliberately
retained. It is valid also for empty cuts, using zero division. -/
theorem cut_inequality {I:Finset ι} (hI:I⊆F.s) :
    2*F.b*inner ℝ F.u (F.cutVec I)+F.quota I ≤
      F.b^2*((F.cutFrac I)^(2*F.p-1)-F.cutFrac I) := by
  classical
  let x := F.cutFrac I
  let Z := F.cutVec I
  have hqpos : 0<2*F.p-1 := by linarith [F.pp]
  by_cases h : I.Nonempty
  · have hx : 0<x := div_pos (by exact_mod_cast Finset.card_pos.mpr h) F.N_pos
    have hnorm : ‖(F.b*x) • F.u+Z‖≤F.b*x^F.p := by
      have he : (F.b*x) • F.u+Z=F.N⁻¹ • ∑ i∈I,F.e i := by
        dsimp only [Z,cutVec,z,x,cutFrac]
        rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_sub,
          smul_smul,smul_smul]
        module
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr F.N_pos)]
      apply (mul_le_mul_of_nonneg_left (F.subsetTest I hI) (inv_nonneg.mpr F.N_pos.le)).trans_eq
      unfold b x cutFrac
      rw [Real.div_rpow (Nat.cast_nonneg _) F.N_pos.le,Real.rpow_sub_one F.N_pos.ne']
      field_simp [F.N_pos.ne', (Real.rpow_pos_of_pos F.N_pos F.p).ne'] <;> ring
    have sqH := mul_self_le_mul_self (norm_nonneg _) hnorm
    rw [←sq,←sq,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos F.b_pos hx),
      F.unit,mul_one,real_inner_smul_left] at sqH
    have ep : x^(2*F.p-1)*x=(x^F.p)^2 := by
      rw [Real.rpow_sub_one hx.ne',div_mul_cancel₀ _ hx.ne',←Real.rpow_natCast,←Real.rpow_mul hx.le]
      norm_num; congr 1; ring
    change 2*F.b*inner ℝ F.u Z+‖Z‖^2/x≤F.b^2*(x^(2*F.p-1)-x)
    apply (mul_le_mul_iff_of_pos_right hx).mp
    rw [add_mul,div_mul_cancel₀ _ hx.ne']
    nlinarith [show F.b^2*(x^(2*F.p-1)-x)*x=F.b^2*((x^F.p)^2-x^2) by rw [mul_assoc,sub_mul,ep];ring]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he,cutFrac,cutVec,quota,Real.zero_rpow hqpos.ne']
end Family
end GS.JointUpper

end
end

/-! ## Gilbert.JointUpperAverage -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal Classical
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2400000
namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
def chosen (t:ℝ) (g:Space d) : Finset ι := F.s.filter (fun i=>t*‖F.z i‖ ≤ inner ℝ g (F.z i))
def X (t:ℝ) (g:Space d) : ℝ := F.cutFrac (F.chosen t g)
def Z (t:ℝ) (g:Space d) : Space d := F.cutVec (F.chosen t g)
def Q (t:ℝ) (g:Space d) : ℝ := F.quota (F.chosen t g)
lemma chosen_subset (t:ℝ) (g:Space d) : F.chosen t g⊆F.s := Finset.filter_subset _ _
lemma X_sum (t:ℝ) (g:Space d) :
    F.X t g = F.N⁻¹*(∑ i∈F.s,capSelect t (F.z i) g) := by
  have h : ((F.chosen t g).card:ℝ)=∑ i∈F.chosen t g,(1:ℝ) := by simp
  unfold X cutFrac
  rw [h,chosen,Finset.sum_filter]
  simp only [capSelect,step]
  ring
lemma Z_sum (t:ℝ) (g:Space d) :
    F.Z t g= F.N⁻¹ • ∑ i∈F.s,capSelect t (F.z i) g • F.z i := by
  unfold Z cutVec chosen
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  unfold capSelect step
  split_ifs <;> simp
lemma X_meas (t:ℝ) : Measurable (F.X t) := by
  have H : F.X t = fun g=>F.N⁻¹*(∑ i∈F.s,capSelect t (F.z i) g) := funext (F.X_sum t)
  rw [H]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _=>capSelect_meas _ _)
lemma Z_meas (t:ℝ) : Measurable (F.Z t) := by
  have H : F.Z t = fun g=>F.N⁻¹ • ∑ i∈F.s,capSelect t (F.z i) g • F.z i := funext (F.Z_sum t)
  rw [H]
  have hMeas : Measurable (fun g : Space d=>∑ i∈F.s,capSelect t (F.z i) g • F.z i) := Finset.measurable_fun_sum _ (fun i _=>(capSelect_meas t (F.z i)).smul_const (F.z i))
  exact hMeas.const_smul F.N⁻¹
lemma Q_eq (t:ℝ) (g:Space d) : F.Q t g=‖F.Z t g‖^2/(F.X t g) := rfl
lemma Q_meas (t:ℝ) : Measurable (F.Q t) := by
  have H : F.Q t = fun g=>‖F.Z t g‖^2/(F.X t g) := funext (F.Q_eq t)
  rw [H]; exact ((F.Z_meas _).norm.pow_const _).div (F.X_meas _)
lemma X_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.X t g := F.cutFrac_nonneg _
lemma X_le_one (t:ℝ) (g:Space d) : F.X t g ≤ 1 := F.cutFrac_le_one (F.chosen_subset t g)
lemma Z_norm (t:ℝ) (g:Space d) : ‖F.Z t g‖ ≤ 2*F.X t g := F.cutVec_le (F.chosen_subset t g)
lemma Q_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.Q t g := (F.quota_bound (F.chosen_subset t g)).1
lemma Q_le_four (t:ℝ) (g:Space d) : F.Q t g ≤ 4 := (F.quota_bound (F.chosen_subset t g)).2
lemma X_int (t:ℝ) : Integrable (F.X t) (gaussianSpace d) := (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' (F.X_meas _).aestronglyMeasurable
  (Eventually.of_forall fun g=>by rw [Real.norm_eq_abs,abs_of_nonneg (F.X_nonneg _ _)]; exact F.X_le_one _ _)
lemma Q_int (t:ℝ) : Integrable (F.Q t) (gaussianSpace d) := (integrable_const (4:ℝ) (μ:=gaussianSpace d)).mono' (F.Q_meas _).aestronglyMeasurable
  (Eventually.of_forall fun g=>by rw [Real.norm_eq_abs,abs_of_nonneg (F.Q_nonneg _ _)]; exact F.Q_le_four _ _)
lemma Z_inner_int (t:ℝ) : Integrable (fun g=>inner ℝ F.u (F.Z t g)) (gaussianSpace d) := by
  apply (integrable_const (2:ℝ) (μ:=gaussianSpace d)).mono' ((innerSL ℝ F.u).continuous.measurable.comp (F.Z_meas _)).aestronglyMeasurable
  filter_upwards with g
  change ‖inner ℝ F.u (F.Z t g)‖ ≤ 2
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [F.unit,one_mul]; linarith [F.Z_norm t g,F.X_le_one t g])

lemma X_normsq_int (t:ℝ) : Integrable (fun g=>F.X t g*‖g‖^2) (gaussianSpace d) := by
  apply (gaussian_normsq_int d).mono' ((F.X_meas _).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with g
  change |F.X t g * ‖g‖^2| ≤ ‖g‖^2
  rw [abs_of_nonneg (mul_nonneg (F.X_nonneg _ _) (sq_nonneg _))]
  simpa using mul_le_mul_of_nonneg_right (F.X_le_one t g) (sq_nonneg ‖g‖)

lemma proj_int (t:ℝ) : Integrable (fun g=>inner ℝ g (F.Z t g)) (gaussianSpace d) := by
  simp_rw [Z_sum,real_inner_smul_right,inner_sum]
  simp_rw [real_inner_smul_right]
  exact (integrable_finsetSum _ fun i _=>capSelect_inner_int t (F.z i)).const_mul _

theorem X_mean (hd:0<d) (t:ℝ) :
    ∫ g,F.X t g ∂gaussianSpace d=capMass t := by
  simp_rw [X_sum]
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>capSelect_int _ _)]
  rw [Finset.sum_congr rfl (fun i hi=>(capSelect_moments hd (F.z_ne_zero hi) t).1),Finset.sum_const,nsmul_eq_mul]
  change F.N⁻¹*(F.N*capMass t)=_
  rw [←mul_assoc,inv_mul_cancel₀ F.N_pos.ne',one_mul]

theorem Z_linear_mean (hd:0<d) (t:ℝ) :
    ∫ g,inner ℝ F.u (F.Z t g) ∂gaussianSpace d=0 := by
  simp_rw [Z_sum,real_inner_smul_right,inner_sum,real_inner_smul_right]
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>(capSelect_int t (F.z i)).mul_const _)]
  simp_rw [integral_mul_const]
  rw [Finset.sum_congr rfl (fun i hi=>by
    rw [(capSelect_moments hd (F.z_ne_zero hi) t).1]),←Finset.mul_sum,←inner_sum,F.geom.1,inner_zero_right,mul_zero,mul_zero]

theorem proj_mean_lower (hd:0<d) (t:ℝ) :
    t*capMass t*F.L ≤ ∫ g,inner ℝ g (F.Z t g) ∂gaussianSpace d := by
  simp_rw [Z_sum,real_inner_smul_right,inner_sum,real_inner_smul_right]
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>capSelect_inner_int _ _)]
  have H := Finset.sum_le_sum (s:=F.s) fun i hi=>(capSelect_moments hd (F.z_ne_zero hi) t).2.1
  rw [←Finset.mul_sum] at H
  unfold L
  rw [div_eq_inv_mul]
  convert mul_le_mul_of_nonneg_left H (inv_nonneg.mpr F.N_pos.le) using 1
  ring

theorem X_normsq_mean (hd:0<d) (t:ℝ) :
    ∫ g,F.X t g*‖g‖^2 ∂gaussianSpace d=((d:ℝ)-1)*capMass t+capSecond t := by
  simp_rw [X_sum,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>capSelect_normsq_int _ _)]
  rw [Finset.sum_congr rfl (fun i hi=>(capSelect_moments hd (F.z_ne_zero hi) t).2.2),
    Finset.sum_const,nsmul_eq_mul]
  change F.N⁻¹*(F.N*(((d:ℝ)-1)*capMass t+capSecond t))=_
  rw [←mul_assoc,inv_mul_cancel₀ F.N_pos.ne',one_mul]

/-- Concavity tangent with no auxiliary assumption of Jensen. -/
lemma pow_tangent {x y q:ℝ} (hx:0 ≤ x) (hy:0<y) (hq:0 ≤ q) (hq':q ≤ 1) :
    x^q ≤ y^q+q*y^(q-1)*(x-y) := by
  have H := rpow_one_add_le_one_add_mul_self (s:=x/y-1) (by linarith [div_nonneg hx hy.le]) hq hq'
  rw [show 1+(x/y-1)=x/y by ring,Real.div_rpow hx hy.le] at H
  have h := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hy.le q)
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy q).ne'] at h
  rw [Real.rpow_sub_one hy.ne']
  apply h.trans_eq
  field_simp [hy.ne'] <;> ring

lemma power_mean_le (hd:0<d) (t:ℝ) {q:ℝ} (hq:0<q) (hq':q ≤ 1) :
    ∫ g,(F.X t g)^q ∂gaussianSpace d ≤ (capMass t)^q := by
  let τ := capMass t
  have hτ : 0<τ := capMass_pos t
  have hPow : Integrable (fun g=>(F.X t g)^q) (gaussianSpace d) := by
    apply (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' ((Real.continuous_rpow_const hq.le).measurable.comp (F.X_meas _)).aestronglyMeasurable
    filter_upwards with g
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (F.X_nonneg _ _) _)]
    exact Real.rpow_le_one (F.X_nonneg _ _) (F.X_le_one _ _) hq.le
  have H := integral_mono hPow ((integrable_const (τ^q)).add (((F.X_int t).sub (integrable_const τ)).const_mul _))
    (fun g=>pow_tangent (F.X_nonneg _ _) hτ hq.le hq')
  change (∫ g,(F.X t g)^q ∂gaussianSpace d) ≤
    ∫ g,τ^q+q*τ^(q-1)*(F.X t g-τ) ∂gaussianSpace d at H
  rw [integral_add (f:=fun _=>τ^q) (g:=fun g=>q*τ^(q-1)*(F.X t g-τ))
      (integrable_const _) (((F.X_int t).sub (integrable_const τ)).const_mul _),
    integral_const_mul,integral_sub (f:=F.X t) (g:=fun _=>τ) (F.X_int t) (integrable_const _),
    integral_const,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,one_smul,F.X_mean hd t] at H
  change _ ≤ τ^q+q*τ^(q-1)*(τ-τ) at H
  simpa using H

theorem Q_mean_upper (hd:0<d) (t:ℝ) :
    ∫ g,F.Q t g ∂gaussianSpace d ≤ F.b^2*((capMass t)^(2*F.p-1)-capMass t) := by
  let q := 2*F.p-1
  have hq : 0<q := by dsimp[q]; linarith [F.pp]
  have hq' : q ≤ 1 := by dsimp[q]; linarith [F.p1]
  have hPow : Integrable (fun g=>(F.X t g)^q) (gaussianSpace d) :=
    (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' ((Real.continuous_rpow_const hq.le).measurable.comp (F.X_meas _)).aestronglyMeasurable
      (Eventually.of_forall fun g=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (F.X_nonneg _ _) _)]
        exact Real.rpow_le_one (F.X_nonneg _ _) (F.X_le_one _ _) hq.le)
  have hp (g:Space d) : 2*F.b*inner ℝ F.u (F.Z t g)+F.Q t g ≤ F.b^2*((F.X t g)^q-F.X t g) :=
    F.cut_inequality (F.chosen_subset t g)
  have H := integral_mono (((F.Z_inner_int t).const_mul _).add (F.Q_int t))
    ((hPow.sub (F.X_int t)).const_mul _) hp
  change (∫ g,2*F.b*inner ℝ F.u (F.Z t g)+F.Q t g ∂gaussianSpace d) ≤
    ∫ g,F.b^2*((F.X t g)^q-F.X t g) ∂gaussianSpace d at H
  rw [integral_add (f:=fun g=>2*F.b*inner ℝ F.u (F.Z t g)) (g:=F.Q t)
      ((F.Z_inner_int t).const_mul _) (F.Q_int t),integral_const_mul,
    integral_const_mul,integral_sub (f:=fun g=>(F.X t g)^q) (g:=F.X t) hPow (F.X_int t),
    F.Z_linear_mean hd t,F.X_mean hd t,mul_zero,zero_add] at H
  exact H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (F.power_mean_le hd t hq hq') _) (sq_nonneg _))
end Family
end GS.JointUpper

end
end

/-! ## Gilbert.JointUpperInequality -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2000000
namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
def A (t:ℝ) (g:Space d) := Real.sqrt (F.X t g*‖g‖^2)
def B (t:ℝ) (g:Space d) := Real.sqrt (F.Q t g)
lemma A_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.A t g := Real.sqrt_nonneg _
lemma B_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.B t g := Real.sqrt_nonneg _
lemma A_sq (t:ℝ) (g:Space d) : (F.A t g)^2=F.X t g*‖g‖^2 :=
  Real.sq_sqrt (mul_nonneg (F.X_nonneg _ _) (sq_nonneg _))
lemma B_sq (t:ℝ) (g:Space d) : (F.B t g)^2=F.Q t g := Real.sq_sqrt (F.Q_nonneg _ _)
lemma A_lp (t:ℝ) : MemLp (F.A t) 2 (gaussianSpace d) := by
  have hm : Measurable (F.A t) :=
    Real.continuous_sqrt.measurable.comp ((F.X_meas _).mul (by fun_prop))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (F.A_nonneg t _),F.A_sq]
  exact F.X_normsq_int t
lemma B_lp (t:ℝ) : MemLp (F.B t) 2 (gaussianSpace d) := by
  have hm : Measurable (F.B t) := Real.continuous_sqrt.measurable.comp (F.Q_meas _)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (F.B_nonneg t _),F.B_sq]
  exact F.Q_int t
lemma proj_le_AB (t:ℝ) (g:Space d) : inner ℝ g (F.Z t g) ≤ F.A t g*F.B t g := by
  have H := real_inner_le_norm g (F.Z t g)
  by_cases hx:F.X t g=0
  · have hz:‖F.Z t g‖=0 := le_antisymm (by simpa [hx] using F.Z_norm t g) (norm_nonneg _)
    exact H.trans (by rw [hz,mul_zero]; exact mul_nonneg (F.A_nonneg _ _) (F.B_nonneg _ _))
  · have hxp:0<F.X t g := lt_of_le_of_ne (F.X_nonneg _ _) (Ne.symm hx)
    apply H.trans
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (F.A_nonneg _ _) (F.B_nonneg _ _))).mp
    rw [mul_pow,mul_pow,F.A_sq,F.B_sq,F.Q_eq]
    calc
      _ = (F.X t g*‖g‖^2)*(‖F.Z t g‖^2/F.X t g) := by field_simp [hx] <;> ring
      _ ≤ _ := le_rfl

lemma proj_cauchy (t:ℝ) :
    (∫ g,inner ℝ g (F.Z t g) ∂gaussianSpace d) ≤
      Real.sqrt (∫ g,F.X t g*‖g‖^2 ∂gaussianSpace d) *
      Real.sqrt (∫ g,F.Q t g ∂gaussianSpace d) := by
  have h := integral_mono (F.proj_int t) ((F.A_lp t).integrable_mul (F.B_lp t)) (F.proj_le_AB t)
  have hA : MemLp (F.A t) (ENNReal.ofReal 2) (gaussianSpace d) := by simpa using F.A_lp t
  have hB : MemLp (F.B t) (ENNReal.ofReal 2) (gaussianSpace d) := by simpa using F.B_lp t
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (F.A_nonneg t)) (Eventually.of_forall (F.B_nonneg t)) hA hB
  simp_rw [Real.rpow_two,F.A_sq,F.B_sq,←Real.sqrt_eq_rpow] at H
  exact h.trans H

theorem cap_bound (hd:0<d) {t:ℝ} (ht:0<t) :
    F.U^2/(F.U+2*F.a) ≤ (((d:ℝ)-1)+capSecond t/capMass t)*((capMass t)^(-2*F.a)-1)/t^2 := by
  let τ := capMass t
  let H := ((d:ℝ)-1)*τ+capSecond t
  let K := F.b^2*(τ^(2*F.p-1)-τ)
  have hτ : 0<τ := capMass_pos t
  have hτ1 : τ ≤ 1 := capMass_le_one t
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hH : 0 ≤ H := add_nonneg (mul_nonneg (sub_nonneg.mpr hd1) hτ.le) (capSecond_nonneg _)
  have hQ : (∫ g,F.Q t g ∂gaussianSpace d) ≤ K := F.Q_mean_upper hd t
  have hK : 0 ≤ K := (integral_nonneg (F.Q_nonneg t)).trans hQ
  have hmain : t*τ*F.L ≤ Real.sqrt H * Real.sqrt K := calc
    _ ≤ ∫ g,inner ℝ g (F.Z t g) ∂gaussianSpace d := F.proj_mean_lower hd t
    _ ≤ Real.sqrt (∫ g,F.X t g*‖g‖^2 ∂gaussianSpace d)*Real.sqrt (∫ g,F.Q t g ∂gaussianSpace d) := F.proj_cauchy t
    _ ≤ _ := by rw [F.X_normsq_mean hd t]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)
  have hLo : t*τ*((1-F.b^2)/Real.sqrt F.C) ≤ Real.sqrt H*Real.sqrt K :=
    (mul_le_mul_of_nonneg_left F.L_lower (mul_nonneg ht.le hτ.le)).trans hmain
  have hb2 : 0 ≤ 1-F.b^2 := by nlinarith [F.b_pos,F.b_lt_one]
  have hh := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht.le hτ.le)
    (div_nonneg hb2 (Real.sqrt_nonneg _))) hLo 2
  rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt F.C_pos.le,mul_pow,Real.sq_sqrt hH,Real.sq_sqrt hK] at hh
  have hU : 0<F.U+2*F.a := by linarith [F.U_nonneg,F.a_pos]
  have hτpow : τ^(2*F.p-1)-τ=τ*(τ^(-2*F.a)-1) := by
    have he : 2*F.p-1=1+(-2*F.a) := by dsimp [Family.a]; ring
    rw [he,Real.rpow_add hτ,Real.rpow_one,mul_sub,mul_one]
  have hbc : 1-F.b^2=F.b^2*F.U := by nlinarith [F.bU]
  dsimp only [H,K] at hh
  rw [hτpow,hbc,F.C_formula] at hh
  have hc : 0<F.b^2*(F.U+2*F.a) := mul_pos (sq_pos_of_pos F.b_pos) hU
  apply (div_le_div_iff₀ hU (sq_pos_of_pos ht)).mpr
  apply (mul_le_mul_iff_of_pos_left (show 0<F.b^4*τ^2 from mul_pos (pow_pos F.b_pos _) (sq_pos_of_pos hτ))).mp
  have h' := (div_le_iff₀ hc).mp (show (t^2*τ^2*(F.b^2*F.U)^2)/(F.b^2*(F.U+2*F.a)) ≤
      (((d:ℝ)-1)*τ+capSecond t)*(F.b^2*(τ*(τ^(-2*F.a)-1))) from by
        simpa [mul_div_assoc] using hh)
  change F.b^4*τ^2*(F.U^2*t^2) ≤ F.b^4*τ^2*(((d:ℝ)-1+capSecond t/τ)*(τ^(-2*F.a)-1)*(F.U+2*F.a))
  calc
    _ = t^2*τ^2*(F.b^2*F.U)^2 := by ring
    _ ≤ _ := h'
    _ = _ := by field_simp [hτ.ne'] <;> ring
end Family
end GS.JointUpper

end
end

/-! ## Gilbert.JointUpperRate -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal NNReal Topology
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2000000

lemma capMass_lower {t:ℝ} (ht:0 ≤ t) : gaussianPDFReal 0 1 (t+1) ≤ capMass t := by
  have hs : Icc t (t+1) ⊆ Ici t := fun x hx=>hx.1
  have hm : γ.real (Icc t (t+1)) ≤ capMass t :=
    measureReal_mono hs (measure_ne_top _ _)
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:NNReal)≠0),
    ENNReal.toReal_ofReal (integral_nonneg fun x=>gaussianPDFReal_nonneg _ _ _)] at hm
  have hl (x:ℝ) (hx:x∈Icc t (t+1)) :
      gaussianPDFReal 0 1 (t+1) ≤ gaussianPDFReal 0 1 x := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hx.1,hx.2,mul_nonneg (show 0 ≤ x by linarith [hx.1]) (show 0 ≤ t+1-x by linarith [hx.2])]
  have h := setIntegral_ge_of_const_le measurableSet_Icc (by simp : volume (Icc t (t+1))≠∞) hl
    (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_Icc,show t+1-t=1 by ring,max_eq_left (by norm_num : (0:ℝ) ≤ 1),one_smul] at h
  exact h.trans hm

def logTail (t:ℝ) := -2*Real.log (capMass t)
lemma logTail_nonneg (t:ℝ) : 0 ≤ logTail t := by
  unfold logTail
  nlinarith [Real.log_nonpos (capMass_pos t).le (capMass_le_one t)]
lemma logTail_bound {t:ℝ} (ht:0 ≤ t) :
    logTail t ≤ (t+1)^2+Real.log (2*Real.pi) := by
  have hl := Real.log_le_log (gaussianPDFReal_pos 0 1 (t+1) (by norm_num)) (capMass_lower ht)
  unfold gaussianPDFReal at hl
  simp only [NNReal.coe_one,mul_one,sub_zero] at hl
  rw [Real.log_mul (by positivity : (Real.sqrt (2*Real.pi))⁻¹≠0) (Real.exp_ne_zero _),
    Real.log_inv,Real.log_sqrt (by positivity : 0 ≤ 2*Real.pi),Real.log_exp] at hl
  unfold logTail
  linarith

lemma logTail_ratio {ε:ℝ} (hε:0<ε) :
    ∃ t:ℝ, 1 ≤ t ∧ logTail t/t^2 < 1+ε := by
  let C := 3+|Real.log (2*Real.pi)|
  let t := 1+C/ε
  have hC : 0<C := by dsimp[C]; positivity
  have ht : 1 ≤ t := by dsimp[t]; linarith [div_pos hC hε]
  refine ⟨t,ht,?_⟩
  have ht0 : 0<t := by linarith
  apply (div_lt_iff₀ (sq_pos_of_pos ht0)).mpr
  have H : C<ε*t := by dsimp[t]; field_simp [hε.ne']; nlinarith
  have h := logTail_bound ht0.le
  have hL := le_abs_self (Real.log (2*Real.pi))
  have hh : 2*t+1+Real.log (2*Real.pi) ≤ C*t := by
    dsimp[C]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ |Real.log (2*Real.pi)| by positivity)]
  have hm := mul_lt_mul_of_pos_right H ht0
  nlinarith

lemma exp_sub_one_le_mul {x:ℝ} (_hx:0 ≤ x) : Real.exp x-1 ≤ x*Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have H := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [add_mul,←Real.exp_add] at H
  simp at H
  nlinarith

lemma cap_power_bound (t:ℝ) {a:ℝ} (ha:0<a) :
    ((capMass t)^(-2*a)-1)/a ≤ logTail t * Real.exp (a*logTail t) := by
  have h : 0 ≤ a*logTail t := mul_nonneg ha.le (logTail_nonneg t)
  have hp := exp_sub_one_le_mul h
  rw [Real.rpow_def_of_pos (capMass_pos t),show Real.log (capMass t)*(-2*a)=a*logTail t by unfold logTail;ring]
  apply (div_le_iff₀ ha).mpr
  nlinarith only [hp]

namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
theorem finite_bound (hd:0<d) {t:ℝ} (ht:0<t) :
    F.U/(F.a*(d:ℝ)) ≤ 2/(d:ℝ) +
      (((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ) *
        (logTail t/t^2) * Real.exp (F.a*logTail t) := by
  have hD : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hU : 0<F.U+2*F.a := by linarith [F.U_nonneg,F.a_pos]
  have H := F.cap_bound hd ht
  have hshift : F.U ≤ F.U^2/(F.U+2*F.a)+2*F.a := by
    apply (mul_le_mul_iff_of_pos_right hU).mp
    -- Put the second term over the common denominator.
    rw [add_mul,div_mul_cancel₀ _ hU.ne']
    nlinarith [sq_nonneg F.a]
  have h := hshift.trans (add_le_add_left H _)
  have hC : 0 ≤ ((d:ℝ)-1)+capSecond t/capMass t :=
    add_nonneg (sub_nonneg.mpr hd1) (div_nonneg (capSecond_nonneg _) (capMass_pos _).le)
  have hp := cap_power_bound t F.a_pos
  have h0 := div_le_div_of_nonneg_right h (mul_nonneg F.a_pos.le hD.le)
  apply h0.trans
  calc
    _ = 2/(d:ℝ) + ((((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ)/t^2) *
      (((capMass t)^(-2*F.a)-1)/F.a) := by field_simp [F.a_pos.ne',hD.ne',ht.ne'] <;> ring
    _ ≤ 2/(d:ℝ) + ((((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ)/t^2) *
      (logTail t * Real.exp (F.a*logTail t)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hp (div_nonneg (div_nonneg hC hD.le) (sq_nonneg _))) _
    _ = _ := by ring
end Family

theorem actual_finite_bound {d n:ℕ} {p:ℝ} (hd:0<d) (hp:1/2<p) (hp':p<1)
    (hn:n∈equalMassCounts d p) {t:ℝ} (ht:0<t) :
    ((n:ℝ)^(2*(1-p))-1)/((1-p)*(d:ℝ)) ≤ 2/(d:ℝ) +
      (((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ) *
        (logTail t/t^2) * Real.exp ((1-p)*logTail t) := by
  obtain ⟨hn2,q,s,e,u,scard,units,unit,bal,tests⟩ := equal_mass_reduction (by linarith : 0<p) hn
  let F : Family d (Fin q) := ⟨s,e,u,p,hp,hp',by omega,unit,units,by rw [scard]; exact bal,tests⟩
  have H := F.finite_bound hd ht
  simpa [Family.U,Family.N,Family.a,F,scard] using H

end GS.JointUpper

namespace GS.JointUpper
/-- Sharp upper half of the joint dimension/exponent limit, for every
actual attainable equal-mass Gilbert–Steiner star, with no cap estimate
as an axiom or hypothesis. -/
theorem actual_joint_upper (d n:ℕ→ℕ) (p:ℕ→ℝ)
    (hd:Tendsto d atTop atTop)
    (hp:∀ j, p j∈Ioo (1/2:ℝ) 1)
    (hp1:Tendsto p atTop (𝓝 1))
    (hn:∀ j,n j∈equalMassCounts (d j) (p j)) :
    ∀ ε:ℝ, 0<ε → ∀ᶠ j in atTop,
      ((n j:ℝ)^(2*(1-p j))-1)/((1-p j)*(d j:ℝ)) ≤ 1+ε := by
  intro ε hε
  obtain ⟨t,ht,htail⟩ := logTail_ratio hε
  have ht0 : 0<t := by linarith
  have hD : Tendsto (fun j=>(d j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hi : Tendsto (fun j=>(d j:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hD
  let C := capSecond t/capMass t-1
  let B := logTail t/t^2
  have hA : Tendsto (fun j=>1-p j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=1)).sub hp1
  have he : Tendsto (fun j=>Real.exp ((1-p j)*logTail t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp (by simpa using hA.mul_const (logTail t))
  have H : Tendsto (fun j=>2*(d j:ℝ)⁻¹+(1+C*(d j:ℝ)⁻¹)*B*Real.exp ((1-p j)*logTail t)) atTop (𝓝 B) := by
    simpa using (hi.const_mul 2).add (((tendsto_const_nhds (x:=1)).add (hi.const_mul C)).mul_const B |>.mul he)
  have hlt : ∀ᶠ j in atTop, 2*(d j:ℝ)⁻¹+(1+C*(d j:ℝ)⁻¹)*B*Real.exp ((1-p j)*logTail t)<1+ε :=
    (tendsto_order.mp H).2 (1+ε) htail
  have hd' : ∀ᶠ j in atTop, 1 ≤ d j := hd.eventually (eventually_ge_atTop 1)
  filter_upwards [hlt,hd'] with j hj hdj
  have h := actual_finite_bound (by omega : 0<d j) (hp j).1 (hp j).2 (hn j) ht0
  have hh : (2/(d j:ℝ) + (((d j:ℝ)-1)+capSecond t/capMass t)/(d j:ℝ) *
        (logTail t/t^2) * Real.exp ((1-p j)*logTail t)) =
      2*(d j:ℝ)⁻¹+(1+C*(d j:ℝ)⁻¹)*B*Real.exp ((1-p j)*logTail t) := by
    dsimp [C,B]
    have hdn : (d j:ℝ)≠0 := by exact_mod_cast (show d j≠0 by omega)
    field_simp [hdn,ht0.ne',(capMass_pos t).ne'] <;> try ring <;> simp
  rw [hh] at h
  exact h.trans hj.le
-- Auxiliary axiom audit in scripts/auxiliary.json
end GS.JointUpper

end
end

/-! ## Gilbert.UniformRadius -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
open GS.JointUpper
/-- Gaussian cap averaging bounds the normalized excess by a constant
uniform in every exponent 1/2<p<1, not merely in exponents near 1. -/
theorem power_budget : ∃ K:ℝ,0<K ∧ ∀ {d n:ℕ} {p:ℝ},0<d → 1/2<p → p<1 →
    n∈equalMassCounts d p → (n:ℝ)^(2*(1-p))≤1+K*(d:ℝ) := by
  let C:=capSecond 1/capMass 1;let B:=logTail 1;let K:=2+(1+C)*B*Real.exp B
  have C0:0≤C:=div_nonneg (capSecond_nonneg _) (capMass_pos _).le
  have B0:0≤B:=logTail_nonneg _
  have Kp:0<K:=by dsimp only [K];positivity
  refine ⟨K,Kp,?_⟩;intro d n p hd hp p1 mem
  have d1:(1:ℝ)≤d:=by exact_mod_cast hd
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have ap:0<1-p:=sub_pos.mpr p1
  have H:=actual_finite_bound hd hp p1 mem (by norm_num:0<(1:ℝ))
  change _ ≤ 2/(d:ℝ)+(((d:ℝ)-1)+C)/(d:ℝ)*(B/(1:ℝ)^2)*Real.exp ((1-p)*B) at H
  rw [one_pow,div_one] at H
  have r:(((d:ℝ)-1)+C)/(d:ℝ)≤1+C:=by
    apply (div_le_iff₀ dp).mpr;nlinarith only [mul_nonneg (sub_nonneg.mpr d1) C0]
  have rp:0≤(((d:ℝ)-1)+C)/(d:ℝ):=div_nonneg (add_nonneg (sub_nonneg.mpr d1) C0) dp.le
  have e:Real.exp ((1-p)*B)≤Real.exp B:= Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0≤p by linarith) B0])
  have m:=mul_le_mul (mul_le_mul_of_nonneg_right r B0) e (Real.exp_pos _).le (mul_nonneg (by positivity) B0)
  have two:2/(d:ℝ)≤2:=by apply (div_le_iff₀ dp).mpr;linarith
  have H':((n:ℝ)^(2*(1-p))-1)/((1-p)*(d:ℝ))≤K:= H.trans (add_le_add two m)
  have b:=(div_le_iff₀ (mul_pos ap dp)).mp H'
  have s:K*((1-p)*(d:ℝ))≤K*d:=by apply mul_le_mul_of_nonneg_left _ Kp.le;nlinarith only [mul_nonneg (show 0≤p by linarith) dp.le]
  linarith only [b,s]
/-- Away from p=1 the cost of all candidate degrees is polynomial, uniformly
even at the lower endpoint p↓1/2. -/
theorem away_linear_rate {η:ℝ}(ηp:0<η) : ∀ᶠ d:ℕ in atTop,∀ p:ℝ, 1/2<p → p<1 → η≤1-p →
    ∀ n∈equalMassCounts d p, Real.log (n:ℝ)/(d:ℝ)≤1/2 := by
  obtain ⟨K,Kp,Ku⟩:=power_budget
  let C:=Real.log (1+K)
  have tr:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have inv:=tendsto_inv_atTop_zero.comp tr
  have logT:Tendsto (fun d:ℕ=>Real.log (d:ℝ)/(d:ℝ)) atTop (𝓝 0):=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tr
  have sm:Tendsto (fun d:ℕ => (C*(d:ℝ)⁻¹+Real.log (d:ℝ)/(d:ℝ))/(2*η)) atTop (𝓝 0):=by simpa using ((inv.const_mul C).add logT).div_const (2*η)
  filter_upwards [eventually_ge_atTop (1:ℕ),sm.eventually_le_const (by norm_num:0<(1/2:ℝ))] with d hd bound p hp p1 ap n nm
  obtain ⟨n2,_⟩:=equal_mass_reduction (show 0<p by linarith) nm
  have np:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have lg:0≤Real.log n:=Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have d1:(1:ℝ)≤d:=by exact_mod_cast hd
  have raw: (n:ℝ)^(2*(1-p))≤(1+K)*(d:ℝ):=(Ku hd hp p1 nm).trans (by nlinarith only [d1])
  have b:=Real.log_le_log (Real.rpow_pos_of_pos np _) raw
  rw [Real.log_rpow np,Real.log_mul (by positivity) dp.ne'] at b
  have et:=mul_le_mul_of_nonneg_right ap lg
  have bb: 2*η*Real.log n≤C+Real.log (d:ℝ):=by dsimp only [C];linarith only [b,et]
  have den:0<2*η:=by positivity
  apply le_trans _ bound
  rw [le_div_iff₀ den,←div_eq_mul_inv,←add_div,div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right dp).mpr (by linarith only [bb])
end GS.JointRate

end
end

/-! ## Gilbert.NearRadius -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
open GS.JointUpper
/-- Uniform sharp upper for all attainable equal-mass counts when maximizing
over the entire open interval of exponents. -/
theorem uniform_log_upper {ε:ℝ}(εp:0<ε):∀ᶠ d:ℕ in atTop,∀ p:ℝ,1/2<p → p<1 →
    ∀ n∈equalMassCounts d p,Real.log (n:ℝ)/(d:ℝ)≤1/2+ε := by
  obtain ⟨t,t1,ub⟩:=logTail_ratio εp
  let C:=capSecond t/capMass t-1;let B:=logTail t/t^2;let L:=logTail t
  have B0:0≤B:=div_nonneg (logTail_nonneg _) (sq_nonneg _)
  have L0:0≤L:=logTail_nonneg _
  have tp:0<t:=by linarith
  have hi:Tendsto (fun q:ℕ=>(q:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ei:Tendsto (fun q:ℕ=>B*Real.exp ((q:ℝ)⁻¹*L)) atTop (𝓝 B):=by
    simpa using (((Real.continuous_exp.tendsto 0).comp (by simpa using hi.mul_const L)).const_mul B)
  have EB:=ei.eventually_lt_const (show B<1+2*ε by change logTail t/t^2<_ ;linarith only [ub,εp])
  obtain ⟨q,hq,Eq⟩:=(EB.and (eventually_ge_atTop (1:ℕ))).exists
  let η:=(q:ℝ)⁻¹
  have ηp:0<η:=inv_pos.mpr (by exact_mod_cast Eq)
  let E:=Real.exp (η*L)
  have large:Tendsto (fun d:ℕ=>2*(d:ℝ)⁻¹+(1+C*(d:ℝ)⁻¹)*B*E) atTop (𝓝 (B*E)):=by
    simpa using (hi.const_mul 2).add ((((tendsto_const_nhds (x:=1)).add (hi.const_mul C)).mul_const B).mul_const E)
  have largest:=large.eventually_le_const hq
  filter_upwards [away_linear_rate ηp,largest,eventually_ge_atTop (1:ℕ)] with d away limit hd p hp p1 n nm
  by_cases low:η≤1-p
  · exact (away p hp p1 low n nm).trans (by linarith)
  have ap:0<1-p:=sub_pos.mpr p1
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have d1:(1:ℝ)≤d:=by exact_mod_cast hd
  have H:=actual_finite_bound hd hp p1 nm tp
  have AN:0≤((d:ℝ)-1)+capSecond t/capMass t:=
    add_nonneg (sub_nonneg.mpr d1) (div_nonneg (capSecond_nonneg _) (capMass_pos _).le)
  have Z:(((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ)=1+C*(d:ℝ)⁻¹:=by dsimp only [C];field_simp <;> ring
  rw [Z,div_eq_mul_inv (2:ℝ) (d:ℝ)] at H
  have E0:Real.exp ((1-p)*logTail t)≤E:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge low)) L0)
  have s:(1+C*(d:ℝ)⁻¹)*B≥0:=mul_nonneg (by rw [←Z];exact div_nonneg AN dp.le) B0
  have HH:=H.trans ((add_le_add_right (mul_le_mul_of_nonneg_left E0 s) _).trans limit)
  obtain ⟨n2,_⟩:=equal_mass_reduction (show 0<p by linarith) nm
  have np:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have lg:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos np (2*(1-p)))
  rw [Real.log_rpow np] at lg
  have G:= (div_le_iff₀ (mul_pos ap dp)).mp HH
  apply (div_le_iff₀ dp).mpr
  apply (mul_le_mul_iff_of_pos_left (show 0<2*(1-p) by positivity)).mp
  linarith only [lg,G]
end GS.JointRate

end
end

/-! ## Gilbert.JointRates -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
/-- Taking logarithms of the joint equivalent entails a removable 0/0
at c=0. Both endpoint inequalities are proved by logarithm inequalities. -/
theorem log_corollary {d n:ℕ→ℕ} {p:ℕ→ℝ} (hd:Tendsto d atTop atTop)
    (hp:∀ j,p j<1)(hn:∀ᶠ j in atTop,0<n j)
    (main:Tendsto (fun j=>((n j:ℝ)^(2*(1-p j))-1)/((1-p j)*(d j:ℝ))) atTop (𝓝 1))
    {c:ℝ}(c0:0≤c)(adc:Tendsto (fun j=>(1-p j)*(d j:ℝ)) atTop (𝓝 c)):
    Tendsto (fun j=>Real.log (n j)/(d j:ℝ)) atTop (𝓝 (if c=0 then 1/2 else Real.log (1+c)/(2*c))) := by
  let X:=fun j=>(n j:ℝ)^(2*(1-p j))-1
  let w:=fun j=>(1-p j)*(d j:ℝ)
  let v:=fun j=>X j/w j
  have vt:Tendsto v atTop (𝓝 1):=main
  have wt:Tendsto w atTop (𝓝 c):=adc
  have positive:∀ᶠ j in atTop, 0<w j ∧ 0<(n j:ℝ) ∧ 0≤X j:=by
    filter_upwards [hd.eventually (eventually_ge_atTop (1:ℕ)),hn] with j dj nj
    have np:(1:ℝ)≤n j:=by exact_mod_cast nj
    have ap:=sub_pos.mpr (hp j)
    exact ⟨mul_pos ap (by exact_mod_cast dj),by exact_mod_cast nj,sub_nonneg.mpr (Real.one_le_rpow np (by positivity))⟩
  have xt:Tendsto X atTop (𝓝 c):=by
    apply (show Tendsto (fun j=>v j*w j) atTop (𝓝 c) by simpa using vt.mul wt).congr'
    filter_upwards [positive] with j pos;exact div_mul_cancel₀ _ pos.1.ne'
  have relation:∀ᶠ j in atTop,Real.log (n j)/(d j:ℝ)=Real.log (1+X j)/(2*w j):=by
    filter_upwards [positive] with j pos
    have eq:1+X j=(n j:ℝ)^(2*(1-p j)):=by dsimp [X];ring
    rw [eq,Real.log_rpow pos.2.1]
    change Real.log (n j)/(d j:ℝ)=2*(1-p j)*Real.log (n j)/(2*((1-p j)*(d j:ℝ)))
    have ja:(1-p j)≠0:=sub_ne_zero.mpr (hp j).ne'
    by_cases zero:(d j:ℝ)=0
    · simp [zero]
    · field_simp [zero,ja] <;> ring
  by_cases h:c=0
  · subst c;simp only [if_pos rfl]
    have u:Tendsto (fun j=>v j/2) atTop (𝓝 (1/2)):=vt.div_const _
    have l:Tendsto (fun j=>v j/(X j+2)) atTop (𝓝 (1/2)):=by
      have H := vt.div (xt.add_const 2) (by norm_num:(0:ℝ)+2≠0)
      have he : (v / fun x=>X x+2) = (fun j=>v j/(X j+2)) := by funext j; rfl
      rw [he] at H
      simpa using H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [positive,relation] with j P eq
      rw [eq]
      have H:=Real.le_log_one_add_of_nonneg P.2.2
      have den:0<X j+2:=by linarith [P.2.2]
      apply (le_div_iff₀ (mul_pos (by norm_num) P.1)).mpr
      apply le_trans _ H
      apply le_of_eq;change (X j/w j)/(X j+2)*(2*w j)=2*X j/(X j+2)
      field_simp [P.1.ne',den.ne'] <;> ring
    · filter_upwards [positive,relation] with j P eq
      rw [eq]
      have H:=Real.log_le_sub_one_of_pos (show 0<1+X j by linarith [P.2.2])
      have H':Real.log (1+X j)≤X j:=by linarith
      dsimp [v];rw [div_div, mul_comm (w j) (2:ℝ)]
      exact div_le_div_of_nonneg_right H' (mul_nonneg (by norm_num) P.1.le)
  · rw [if_neg h]
    have lp:0<1+c:=by linarith
    have ex:Tendsto (fun j=>Real.log (1+X j)/(2*w j)) atTop (𝓝 (Real.log (1+c)/(2*c))):=
      (((Real.continuousAt_log lp.ne').tendsto).comp ((tendsto_const_nhds (x:=1)).add xt)).div (wt.const_mul 2) (mul_ne_zero (by norm_num) h)
    exact ex.congr' (relation.mono fun _ eq=>eq.symm)
end GS.JointRate

end
end

/-! ## Gilbert.JointAssemble -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
/-- Quantified lower half, formulated as *actual witnesses* and not as an
assumption that a maximum or its asymptotic exists. -/
def jointLowerWitnesses:Prop:= ∀ (d:ℕ→ℕ)(p:ℕ→ℝ),Tendsto d atTop atTop →
    (∀ i,p i∈Ioo (1/2:ℝ) 1) → Tendsto p atTop (𝓝 1) → ∀ ε:ℝ,0<ε →
    ∀ᶠ i in atTop,∃ n∈equalMassCounts (d i) (p i),1-ε≤((n:ℝ)^(2*(1-p i))-1)/((1-p i)*(d i:ℝ))
/-- Pure assembly of the analytic consequences and sharp uniform suprema
once the separate joint lower construction is supplied. -/
theorem assemble (lower:jointLowerWitnesses) : jointTarget := by
  classical
  obtain ⟨N,point,great⟩:=attained_maxima
  have main (d:ℕ→ℕ)(p:ℕ→ℝ)(hd:Tendsto d atTop atTop)(hp:∀ i,p i∈Ioo (1/2:ℝ) 1)
      (hp1:Tendsto p atTop (𝓝 1)):
      Tendsto (fun i=>((N (d i) (p i):ℝ)^(2*(1-p i))-1)/((1-p i)*(d i:ℝ))) atTop (𝓝 1):=by
    let d':=fun i=>max 2 (d i)
    have dg:∀ᶠ i in atTop,2≤d i:=hd.eventually (eventually_ge_atTop 2)
    have de:∀ᶠ i in atTop,d' i=d i:=dg.mono fun i H=>max_eq_right H
    have hdd:Tendsto d' atTop atTop:=hd.congr' (de.mono fun _ h=>h.symm)
    have U:=GS.JointUpper.actual_joint_upper d' (fun i=>N (d' i) (p i)) p hdd hp hp1 (fun i=>(point _ (le_max_left _ _) _ (hp i)).1)
    apply tendsto_order.2;constructor
    · intro r hr
      have εp:0<(1-r)/2:=by linarith
      filter_upwards [lower d p hd hp hp1 _ εp,dg] with i low hd2
      obtain ⟨n,mem,lo⟩:=low
      have le: (n:ℝ)≤(N (d i) (p i):ℝ):=by exact_mod_cast (point _ hd2 _ (hp i)).2 mem
      have ap:0<1-p i:=sub_pos.mpr (hp i).2
      have e:=div_le_div_of_nonneg_right (sub_le_sub_right (Real.rpow_le_rpow (Nat.cast_nonneg _) le (show 0≤2*(1-p i) by positivity)) 1) (mul_nonneg ap.le (Nat.cast_nonneg (d i)))
      linarith only [lo,e,hr]
    · intro r hr
      filter_upwards [U ((r-1)/2) (by linarith),de] with i lim eq
      rw [eq] at lim;linarith only [lim,hr]
  let D:=fun d=>sSup ((N d) '' Ioo (1/2:ℝ) 1)
  have gr (d:ℕ)(hd:2≤d):IsGreatest ((N d) '' Ioo (1/2:ℝ) 1) (D d):=by
    obtain ⟨u,h⟩:=great d hd
    rw [show D d=u from h.csSup_eq];exact h
  have rates (d:ℕ→ℕ)(p:ℕ→ℝ)(hd:Tendsto d atTop atTop)(hp:∀ i,p i∈Ioo (1/2:ℝ) 1)
      (hp1:Tendsto p atTop (𝓝 1)):= fun (c:ℝ)(c0:0≤c) (cv:Tendsto (fun i=>(1-p i)*(d i:ℝ)) atTop (𝓝 c)) =>
    log_corollary hd (fun i=>(hp i).2) (n:=fun i=>N (d i) (p i)) (by
      filter_upwards [hd.eventually (eventually_ge_atTop 2)] with i hi
      have h:2≤N (d i) (p i):=(point _ hi _ (hp i)).2 (pair_realized _ hi (by linarith [(hp i).1]) (hp i).2)
      omega) (main d p hd hp hp1) c0 cv
  refine ⟨N,point,fun d p hd hp hp1=>⟨main d p hd hp hp1,rates d p hd hp hp1⟩,D,gr,?_⟩
  let A:=fun d:ℕ=>(max 2 d:ℕ)
  let P:=fun d:ℕ=>1-((A d:ℝ)⁻¹)^2
  have A2 (d:ℕ): (2:ℝ)≤A d:=by exact_mod_cast le_max_left 2 d
  have ap(d:ℕ):0<(A d:ℝ):=by linarith only [A2 d]
  have hp(d:ℕ):P d∈Ioo (1/2:ℝ) 1:=by
    have ip:=inv_pos.mpr (ap d)
    have iu:(A d:ℝ)⁻¹≤(2:ℝ)⁻¹:=(inv_le_inv₀ (ap d) (by norm_num)).mpr (A2 d)
    have sq:=pow_le_pow_left₀ ip.le iu 2
    change 1/2<1-_ ∧ 1-_<1
    have su:((A d:ℝ)⁻¹)^2≤1/4:=sq.trans (by norm_num)
    constructor <;> linarith only [su,sq_pos_of_pos ip]
  have idT:Tendsto (fun d:ℕ=>d) atTop atTop:=tendsto_id
  have ae:∀ᶠ d:ℕ in atTop,A d=d:=(eventually_ge_atTop (2:ℕ)).mono fun _ h=>max_eq_right h
  have Ainv:Tendsto (fun d:ℕ=>(A d:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (idT.congr' (ae.mono fun _ e=>e.symm)))
  have P1:Tendsto P atTop (𝓝 1):=by simpa [P] using (tendsto_const_nhds (x:=(1:ℝ))).sub (Ainv.pow 2)
  have cv:Tendsto (fun j:ℕ=>(1-P j)*(j:ℝ)) atTop (𝓝 0):=by
    apply Ainv.congr'
    filter_upwards [ae] with d e
    change (A d:ℝ)⁻¹=(1-(1-((A d:ℝ)⁻¹)^2))*(d:ℝ)
    have dp:0<(d:ℝ):=by simpa only [e] using ap d
    rw [e];field_simp [dp.ne'] <;> ring
  have lows:=rates id P idT hp P1 0 (by norm_num) cv
  simp only [if_pos rfl,Function.id_def] at lows
  apply tendsto_order.2;constructor
  · intro r hr
    filter_upwards [(tendsto_order.mp lows).1 r hr,eventually_ge_atTop (2:ℕ)] with d H hd
    have mem:=Set.mem_image_of_mem (N d) (hp d)
    have up: N d (P d)≤D d:=(gr _ hd).2 mem
    have pos:0<(N d (P d):ℝ):=by
      have two:2≤N d (P d):=(point _ hd _ (hp d)).2 (pair_realized _ hd ((by norm_num : (0:ℝ)<1/2).trans (hp d).1) (hp d).2);exact_mod_cast (by omega:0<N d (P d))
    exact H.trans_le (div_le_div_of_nonneg_right (Real.log_le_log pos (by exact_mod_cast up)) (Nat.cast_nonneg _))
  · intro r hr
    filter_upwards [uniform_log_upper (ε:=(r-1/2)/2) (by linarith),eventually_ge_atTop (2:ℕ)] with d U hd
    obtain ⟨p,hp,h⟩:=(gr _ hd).1
    have H:=U _ hp.1 hp.2 _ (point _ hd _ hp).1
    rw [h] at H;linarith only [H,hr]
end GS.JointRate

end
end

/-! ## Gilbert.JointLowerReceiver -/

@[expose] public section
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 1800000

def lambda (n p s:ℝ) : ℝ := s*((n/s)^(2*(1-p))-1)/(n^(2*(1-p))-1)

def fbudget (n p x:ℝ) := x^(2*p)-x^2*(n^(p-1))^2

lemma normalized_budget {n p x:ℝ} (hn:0<n) (hx:0 ≤ x) :
    fbudget n p x=n^(2*p)*((x/n)^(2*p)-(x/n)^2) := by
  unfold fbudget
  rw [Real.div_rpow hx hn.le,div_pow,mul_sub,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn _).ne']
  have h : (n^(p-1))^2=n^(2*p)/n^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,show (p-1)*((2:ℕ):ℝ)=2*p-2 by norm_num;ring,
      Real.rpow_sub hn,Real.rpow_two]
  rw [h]
  ring

lemma rpow_fraction_mono {r x y:ℝ} (hr:0 ≤ r) (hr':r ≤ 1) (hx:0 ≤ x) (hxy:x ≤ y) (hy:y<1) :
    (x^r-x)/(1-x) ≤ (y^r-y)/(1-y) := by
  have hx1 : x<1 := hxy.trans_lt hy
  let a := (1-y)/(1-x)
  let b := (y-x)/(1-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hx1.le)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx1.le)
  have hab : a+b=1 := by dsimp[a,b];field_simp [sub_ne_zero.mpr hx1.ne'] <;> ring
  have he : a*x+b*1=y := by dsimp[a,b];field_simp [sub_ne_zero.mpr hx1.ne'] <;> ring
  have c := Real.concaveOn_rpow hr hr'
  have H := c.2 (show x∈Ici (0:ℝ) from hx)
    (show (1:ℝ)∈Ici 0 by norm_num) ha hb hab
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at H
  rw [show a*x+b=y by simpa using he] at H
  apply (div_le_div_iff₀ (sub_pos.mpr hx1) (sub_pos.mpr hy)).mpr
  have h := mul_le_mul_of_nonneg_right H (sub_pos.mpr hx1).le
  dsimp [a,b] at h
  field_simp [sub_ne_zero.mpr hx1.ne'] at h
  nlinarith

lemma normalized_mono {r x y:ℝ} (hr:0 ≤ r) (hr':r ≤ 1)
    (hx:0<x) (hxy:x ≤ y) (hyn:y ≤ 1-x) :
    x^(1+r)-x^2 ≤ y^(1+r)-y^2 := by
  have hx1 : x<1 := by linarith
  have hy0 : 0<y := hx.trans_le hxy
  have hy1 : y<1 := by linarith
  have hm := rpow_fraction_mono hr hr' hx.le hxy hy1
  have h0 : 0 ≤ (x^r-x)/(1-x) :=
    div_nonneg (sub_nonneg.mpr (by
      have H := Real.rpow_le_rpow_of_exponent_ge hx hx1.le hr'
      rw [Real.rpow_one] at H; exact H)) (sub_nonneg.mpr hx1.le)
  have hg : x*(1-x) ≤ y*(1-y) := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-x-y by linarith)]
  have hypos : 0 ≤ y*(1-y) := mul_nonneg hy0.le (sub_nonneg.mpr hy1.le)
  have H := mul_le_mul hg hm h0 hypos
  have eq (z:ℝ) (hz:0<z) (hz1:z<1) :
      z*(1-z)*((z^r-z)/(1-z))=z^(1+r)-z^2 := by
    rw [Real.rpow_add hz,Real.rpow_one]
    field_simp [sub_ne_zero.mpr hz1.ne'] <;> ring
  rwa [eq x hx hx1,eq y hy0 hy1] at H

lemma budget_mono {n p s t:ℝ} (hp:1/2<p) (hp':p<1)
    (hs:0<s) (hst:s ≤ t) (ht:t ≤ n-s) :
    fbudget n p s ≤ fbudget n p t := by
  have hn:0<n := by linarith
  have h := normalized_mono (r:=2*p-1) (by linarith) (by linarith)
    (div_pos hs hn) (div_le_div_of_nonneg_right hst hn.le)
    (show t/n ≤ 1-s/n by rw [←div_self hn.ne',←sub_div];exact div_le_div_of_nonneg_right ht hn.le)
  rw [show 1+(2*p-1)=2*p by ring] at h
  rw [normalized_budget hn hs.le,normalized_budget hn (hs.trans_le hst).le]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le _)

lemma lambda_identity {n p s:ℝ} (hn:1<n) (hp:p<1) (hs:0<s) :
    (1-(n^(p-1))^2)*(s*lambda n p s)=fbudget n p s := by
  have hn0:0<n := by linarith
  let a := 2*(1-p)
  have ha:0<a := by dsimp[a];linarith
  have hna:1<n^a := Real.one_lt_rpow hn ha
  have h : (n^(p-1))^2 = (n^a)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,show (p-1)*((2:ℕ):ℝ)= -a by dsimp[a];norm_num;ring,Real.rpow_neg hn0.le]
  change (1-(n^(p-1))^2)*(s*(s*((n/s)^a-1)/(n^a-1)))=fbudget n p s
  rw [fbudget,h,Real.div_rpow hn0.le hs.le]
  have hb : s^(2*p)=s^2/s^a := by
    rw [←Real.rpow_two,←Real.rpow_sub hs,show 2-a=2*p by dsimp[a];ring]
  rw [hb]
  field_simp [(sub_ne_zero.mpr hna.ne'),(Real.rpow_pos_of_pos hs a).ne',(Real.rpow_pos_of_pos hn0 a).ne'] <;> ring

/-- Exact signed subset receiver. No approximate inequality or restriction
on subset sizes besides the necessary antipodal signed mask. -/
theorem realized_lambda {k q:ℕ} (hk:0<k) (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    {p μ:ℝ} (hp:1/2<p) (hp':p<1) (μ0:0 ≤ μ) (μ1:μ<1)
    (coh:∀ i j,i≠j→|⟪E i,E j⟫| ≤ μ)
    (test:∀ w:Word k,w.1.Nonempty→‖∑ i,wordCoeff w i • E i‖^2 ≤
        (w.1.card:ℝ)*lambda (2*(k:ℝ)) p w.1.card) :
    2*k∈equalMassCounts (q+1) p := by
  classical
  have card : Fintype.card (Fin k×Bool)=2*k := by simp [mul_comm]
  rw [←card]
  apply realized (anti E) (anti_norm E unit) (anti_injective E unit μ0 μ1 coh)
    (anti_sum_all E) (by rw [card];omega) (by linarith) hp'
  intro I
  let n := 2*(k:ℝ)
  let t := (I.card:ℝ)
  let s := ((mask I).1.card:ℝ)
  let b := n^(p-1)
  have eq : (Fintype.card (Fin k×Bool):ℝ)=n := by rw [card];push_cast; rfl
  dsimp only; rw [eq]
  change (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget n p t
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn:1<n := by dsimp[n];linarith
  have ht:0 ≤ t := Nat.cast_nonneg _
  have htN:t ≤ n := by rw [←eq];dsimp[t];exact_mod_cast Finset.card_le_univ I
  have hm := mask_card I
  have tc : (Iᶜ.card:ℝ)=n-t := by rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ I),eq]
  have hs1 : s ≤ t := by dsimp[s,t];exact_mod_cast (le_trans hm (min_le_left _ _))
  have hs2 : s ≤ n-t := by rw [←tc];dsimp[s];exact_mod_cast (le_trans hm (min_le_right _ _))
  have hb0:0<b := Real.rpow_pos_of_pos (by linarith) _
  have hb1:b<1 := Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
  have hb:0 ≤ 1-b^2 := by nlinarith
  rw [mask_sum]
  by_cases h:(mask I).1.Nonempty
  · have hs:0<s := by dsimp[s];exact_mod_cast Finset.card_pos.mpr h
    have H := mul_le_mul_of_nonneg_left (test (mask I) h) hb
    change (1-b^2)*‖∑ i,wordCoeff (mask I) i • E i‖^2 ≤ (1-b^2)*(s*lambda n p s) at H
    rw [show b=n^(p-1) by rfl,lambda_identity hn hp' hs] at H
    exact H.trans (budget_mono hp hp' hs hs1 (by linarith))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have H : ∑ i,wordCoeff (mask I) i • E i=0 := by apply Finset.sum_eq_zero;intro i _;simp [wordCoeff,h]
    rw [H,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,normalized_budget (by linarith : 0<n) ht]
    apply mul_nonneg (Real.rpow_nonneg (show 0≤n by linarith) _)
    have htn : t/n ≤ 1 := (div_le_one (by linarith)).mpr htN
    by_cases htz:t=0
    · simp [htz,Real.zero_rpow (by linarith:2*p≠0)]
    · have htp:0<t := lt_of_le_of_ne ht (Ne.symm htz)
      have hh := Real.rpow_le_rpow_of_exponent_ge (div_pos htp (show 0<n by linarith)) htn (show 2*p ≤ 2 by linarith)
      rw [Real.rpow_two] at hh; exact sub_nonneg.mpr hh
end GS.JointLower

end
end

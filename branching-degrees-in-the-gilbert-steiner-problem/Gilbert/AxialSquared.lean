module

public import Gilbert.CoordinateCap
public import Gilbert.LocalFamily

/-! ## Gilbert.UniformFinite -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
set_option maxHeartbeats 800000
/-- Fixed-dimension part of Theorem 1.2. A deterministic two-cell cut in each
coordinate suffices for finiteness, though not for the manuscript's sharp joint constant. -/
theorem equal_mass_log_bound {d n : ℕ} {p : ℝ} (hp : 1/2<p) (hp' : p<1)
    (hn : n ∈ equalMassCounts d p) : Real.log (n:ℝ) ≤ 1+(d:ℝ)^2 := by
  classical
  obtain ⟨h2,q,s,e,u,sc,units,unit,bal,test⟩ := equal_mass_reduction (by linarith) hn
  rw [←sc] at bal ⊢
  let N : ℝ := s.card
  let a := 1-p
  let b := N^(p-1)
  let z := fun i => e i-b • u
  let C := (2:ℝ)^(2*a)-1
  let f := 1-b^2+2*a*b^2
  have N1 : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤ s.card by omega)
  have NP : 0<N := lt_of_lt_of_le zero_lt_one N1
  have sp : 0<s.card := by omega
  have A : 0<a := sub_pos.mpr hp'
  have B : 0<b := Real.rpow_pos_of_pos NP _
  have B1 : b≤1 := Real.rpow_le_one_of_one_le_of_nonpos N1 (by dsimp only [a] at A; linarith)
  have vpos : 0≤1-b^2 := by nlinarith [sq_nonneg (1-b),mul_nonneg B.le (sub_nonneg.mpr B1)]
  have fp : 0<f := by dsimp only [f]; nlinarith [mul_pos A (sq_pos_of_pos B)]
  have cpos : 0≤C := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))
  obtain ⟨Z,E,H⟩ := centered_geometry s e u unit (by linarith) hp'.le sp units bal test
  change ∑ i ∈ s,z i=0 at Z
  change (∑ i ∈ s,‖z i‖^2) = N*(1-b^2) at E
  change ∀ i ∈ s, ‖z i‖^2 ≤ f at H
  have cc := coordinate_cap s z Z (C:=N^2*b^2*C) (by positivity) (fun t ht =>
    subset_variance s e u unit hp hp' sp bal test t ht)
  have lc : N*(1-b^2) ≤ (∑ i ∈ s,‖z i‖)*Real.sqrt f := by
    rw [←E,Finset.sum_mul]
    apply Finset.sum_le_sum; intro i hi
    rw [sq]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.le_sqrt (norm_nonneg _) fp.le).mpr (H i hi)
  have lc' := mul_self_le_mul_self (mul_nonneg NP.le vpos) lc
  rw [←sq,←sq,mul_pow,mul_pow,Real.sq_sqrt fp.le] at lc'
  have hh := lc'.trans (mul_le_mul_of_nonneg_right cc fp.le)
  have red : (1-b^2)^2 ≤ f*(d:ℝ)^2*b^2*C := by
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos NP)).mp
    convert hh using 1 <;> ring
  let U := 1/b^2 - 1
  have rep : U*b^2=1-b^2 := by dsimp only [U]; field_simp
  have fp2 : f=(U+2*a)*b^2 := by dsimp only [f]; rw [add_mul,rep]
  have UU : U^2 ≤ (U+2*a)*(d:ℝ)^2*C := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (sq_pos_of_pos B))).mp
    rw [←mul_pow,rep]
    rw [fp2] at red
    convert red using 1 <;> ring
  have uk : U≤2*a+(d:ℝ)^2*C := by
    apply le_of_not_gt; intro bad
    have flag : (d:ℝ)^2*C<U-2*a := by linarith only [bad]
    have U0 : 0≤U := by linarith only [bad,A,mul_nonneg (sq_nonneg (d:ℝ)) cpos]
    have neg := mul_lt_mul_of_pos_left flag (show 0<U+2*a by linarith only [U0,A])
    nlinarith only [neg,UU,sq_nonneg a]
  have Cmax : C≤2*a := by
    have h := rpow_one_add_le_one_add_mul_self (s:=(1:ℝ)) (by norm_num) (show 0≤2*a by linarith) (show 2*a≤1 by dsimp only [a]; linarith)
    norm_num only [one_add_one_eq_two,mul_one] at h
    dsimp only [C]; linarith
  have powers : N^(2*a)=1/b^2 := by
    dsimp only [b,a]
    rw [show 2*(1-p)= -((p-1)*2) by ring,Real.rpow_neg NP.le,Real.rpow_mul NP.le,one_div,Real.rpow_two]
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos NP (2*a))
  rw [Real.log_rpow NP,powers] at hlog
  change 2*a*Real.log N ≤ U at hlog
  have hmono := mul_le_mul_of_nonneg_left Cmax (sq_nonneg (d:ℝ))
  apply (mul_le_mul_iff_of_pos_left (show 0<2*a by linarith)).mp
  change 2*a*Real.log N ≤ 2*a*(1+(d:ℝ)^2)
  nlinarith only [hlog,uk,hmono]

theorem equal_mass_counts_uniformly_bounded (d : ℕ) :
    ∃ M : ℕ, ∀ p ∈ Set.Ioo (1/2:ℝ) 1, ∀ n ∈ equalMassCounts d p, n≤M := by
  refine ⟨⌈Real.exp (1+(d:ℝ)^2)⌉₊,?_⟩
  intro p hp n hn
  have logbound := equal_mass_log_bound hp.1 hp.2 hn
  have h2 := (equal_mass_reduction (by linarith [hp.1] : 0<p) hn).1
  have N : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h := Real.exp_le_exp.mpr logbound
  rw [Real.exp_log N] at h
  exact_mod_cast h.trans (Nat.le_ceil _)
end GS

end
end

/-! ## Gilbert.Attainment -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
theorem equal_mass_of_vectors {d k : ℕ} (e : Fin k → Space d) (u : Space d) (hk : 2≤k)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (hu : ‖u‖=1) (sep : ∀ i,e i≠-u)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (bal : ∑ i,e i=(k:ℝ)^p • u)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,e i‖ ≤ (I.card:ℝ)^p) :
    k ∈ equalMassCounts d p := by
  classical
  obtain ⟨G,j,opt,_,_,_,_,_,deg,masses,star⟩ := centralStar_optimal e (fun _ => 1) u
    (fun _ => by norm_num) unit inj hu sep (by omega) hp hp'
    (by simpa using bal) (by simpa using test)
  refine ⟨G,-u,0,opt,star hk,?_,deg⟩
  have nonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have eq : G.outgoingMasses 0={1} := by rw [masses,Finset.image_const nonempty]
  constructor
  · intro h hh; simp only [Option.mem_def,Option.some.injEq] at hh; simp [eq,←hh]
  · intro r hr v hv w hw; simp only [Option.mem_def,Option.some.injEq] at hr
    simp only [eq,Finset.mem_singleton] at hv hw
    rw [←hr,hv,hw]; norm_num

/-- The two-sink equal-mass free branching star, in every ambient dimension at least two. -/
theorem pair_realized (d : ℕ) (hd : 2≤d) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    2 ∈ equalMassCounts d p := by
  classical
  let a : Fin d := ⟨0,by omega⟩
  let c : Fin d := ⟨1,by omega⟩
  have ac : a≠c := by intro h; have := congrArg Fin.val h; simp [a,c] at this
  let u : Space d := EuclideanSpace.single a 1
  let v : Space d := EuclideanSpace.single c 1
  have U : ‖u‖=1 := by simp [u,EuclideanSpace.single, PiLp.norm_single]
  have V : ‖v‖=1 := by simp [v,EuclideanSpace.single, PiLp.norm_single]
  have orth : ⟪u,v⟫=0 := by simp [u,v,EuclideanSpace.inner_single_left,PiLp.single_apply,ac]
  let b := (2:ℝ)^(p-1)
  let h := Real.sqrt (1-b^2)
  have bp : 0<b := Real.rpow_pos_of_pos (by norm_num) _
  have bl : b<1 := by simpa only [Real.rpow_zero] using
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) (show p-1<0 by linarith)
  have hsq : h^2=1-b^2 := Real.sq_sqrt (by nlinarith)
  have hpos : 0<h := Real.sqrt_pos.2 (by nlinarith)
  let x := b • u+h • v
  let y := b • u-h • v
  have cross : ⟪b • u,h • v⟫=0 := by rw [real_inner_smul_left,real_inner_smul_right,orth,mul_zero,mul_zero]
  have unitX : ‖x‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [show x=b • u+h • v from rfl,norm_add_sq_real,cross,norm_smul,norm_smul,U,V]
    simp only [Real.norm_eq_abs,abs_of_pos bp,abs_of_pos hpos,mul_one]; nlinarith
  have unitY : ‖y‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [show y=b • u-h • v from rfl,norm_sub_sq_real,cross,norm_smul,norm_smul,U,V]
    simp only [Real.norm_eq_abs,abs_of_pos bp,abs_of_pos hpos,mul_one]; nlinarith
  have xy : x≠y := by
    intro eq
    have E := congrArg (fun q : Space d => ⟪v,q⟫) eq
    simp only [x,y,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,V,one_pow,mul_one] at E
    linarith
  have xu : x≠ -u := by
    intro eq; have E := congrArg (fun q : Space d => ⟪u,q⟫) eq
    simp only [x,inner_add_right,real_inner_smul_right,orth,real_inner_self_eq_norm_sq,U,one_pow,mul_one,mul_zero,
      add_zero,inner_neg_right] at E; linarith
  have yu : y≠ -u := by
    intro eq; have E := congrArg (fun q : Space d => ⟪u,q⟫) eq
    simp only [y,inner_sub_right,real_inner_smul_right,orth,real_inner_self_eq_norm_sq,U,one_pow,mul_one,mul_zero,
      sub_zero,inner_neg_right] at E; linarith
  let e : Fin 2 → Space d := ![x,y]
  have twice : b+b=(2:ℝ)^p := by dsimp only [b]; rw [Real.rpow_sub_one (by norm_num)]; ring
  have bal : (∑ i,e i)=(2:ℝ)^p • u := by
    rw [Fin.sum_univ_two,←twice,add_smul]
    change (b • u+h • v)+(b • u-h • v)=b • u+b • u
    abel
  have E0 : e 0=x := rfl
  have E1 : e 1=y := rfl
  apply equal_mass_of_vectors e u (by decide) (fun i => by fin_cases i <;> first | exact unitX | exact unitY)
    (fun i j => by fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun h => (xy h).elim | exact fun h => (xy h.symm).elim)
    U (fun i => by fin_cases i <;> first | exact xu | exact yu) hp hp'
    (by simpa using bal)
  intro I
  have casesI : I=∅ ∨ I={0} ∨ I={1} ∨ I=Finset.univ := by decide +revert
  rcases casesI with rfl|rfl|rfl|rfl
  · simp [Real.zero_rpow hp.ne']
  · simp [E0,unitX]
  · simp [E1,unitY]
  · simp [bal,norm_smul,U,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p)]

/-- Greatest integer is attained, separately at fixed p and jointly over p in each fixed dimension. -/
theorem attained_maxima : ∃ N : ℕ → ℝ → ℕ,
    (∀ d ≥ 2, ∀ p ∈ Set.Ioo (1/2:ℝ) 1, IsGreatest (equalMassCounts d p) (N d p)) ∧
    ∀ d ≥ 2, ∃ D : ℕ, IsGreatest ((N d) '' Set.Ioo (1/2:ℝ) 1) D := by
  let N : ℕ → ℝ → ℕ := fun d p => sSup (equalMassCounts d p)
  have point (d : ℕ) (hd : 2≤d) {p : ℝ} (hp : p ∈ Set.Ioo (1/2:ℝ) 1) :
      IsGreatest (equalMassCounts d p) (N d p) := by
    obtain ⟨M,H⟩ := equal_mass_counts_uniformly_bounded d
    have B : BddAbove (equalMassCounts d p) := ⟨M,fun _ hn => H _ hp _ hn⟩
    have ne : (equalMassCounts d p).Nonempty := ⟨2,pair_realized _ hd (by linarith [hp.1]) hp.2⟩
    exact ⟨Nat.sSup_mem ne B,fun _ h => le_csSup B h⟩
  refine ⟨N,fun d hd _ hp => point d hd hp,?_⟩
  intro d hd
  obtain ⟨M,H⟩ := equal_mass_counts_uniformly_bounded d
  let s := (N d) '' Set.Ioo (1/2:ℝ) 1
  have B : BddAbove s := by
    refine ⟨M,?_⟩; rintro _ ⟨p,hp,rfl⟩
    exact H _ hp _ (point d hd hp).1
  have ne : s.Nonempty := ⟨_,(Set.mem_image_of_mem _ (show (3/4:ℝ) ∈ Set.Ioo (1/2:ℝ) 1 by constructor <;> norm_num))⟩
  exact ⟨sSup s,Nat.sSup_mem ne B,fun _ h => le_csSup B h⟩
end GS

end
end

/-! ## Gilbert.UniformUpper -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- A single constant for all outgoing-mass restrictions, including unlimited H or R. -/
theorem uniform_restricted_upper {p : ℝ} (hp : 1/2<p) (hp' : p<1) :
    ∃ C : ℝ, 0<C ∧ ∀ d : ℕ, 2≤d → ∀ H : Option ℕ, ∀ R : Option ℝ, (∀ r∈R,1≤r) →
      ∀ n : ℕ, n∈starSinkCounts d p H R ∨ n∈sourceDegrees d p H R →
      (n:ℝ) ≤ C*(d:ℝ)^(1/(2*(1-p)))*massFactor d H R := by
  classical
  obtain ⟨L,LP,LS⟩ := log_spacing hp hp'
  let W : ℝ := max L (2+1/Real.log 2)
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have wl : L ≤ W := le_max_left _ _
  have wb : 2+1/Real.log 2 ≤ W := le_max_right _ _
  have wp : 0<W := LP.trans_le wl
  have w1 : 1≤W := by linarith [show 0<1/Real.log 2 by positivity]
  let A := (2*blockK p)^(1/(2*(1-p)))
  have K := blockK_pos hp
  have Ap : 0<A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨W*A,mul_pos wp Ap,?_⟩
  intro d hd H R hR n hn
  have D : 0<d := by omega
  obtain ⟨G,v,opt,restr,num⟩ : ∃ (G : Network d) (v : Space d), G.IsOptimal p ∧ G.restricted v H R ∧
       (Finset.univ.filter fun j => G.tail j=v).card=n := by
    rcases hn with ⟨G,z,v,op,star,r,num⟩|⟨G,z,op,source,r,num⟩
    · refine ⟨G,v,op,r,?_⟩; have eq := G.star_outgoing_degree star; omega
    · exact ⟨G,z,op,r,(G.source_outgoing_degree (by linarith) op source).symm.trans num⟩
  let s := Finset.univ.filter (fun i => G.tail i=v)
  let f (j : Fin G.n) := classIndex d p (G.mass j)
  let Q : ℕ := (s.image f).card
  have sc : s.card=n := num
  have inc : ∀ j ∈ s, G.tail j=v ∨ G.head j=v := fun _ hj => Or.inl (Finset.mem_filter.mp hj).2
  have cap := G.count_by_occupied v hp hp' D opt s inc
  have eqCap : oneClassCap d p = A*(d:ℝ)^(1/(2*(1-p))) :=
    Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
  rw [sc,eqCap] at cap
  change (n:ℝ) ≤ Q*(A*(d:ℝ)^(1/(2*(1-p)))) at cap
  have allclasses : Q ≤ spacing d p := by
    have L := spacing_pos d p
    have incl : s.image f ⊆ Finset.Icc (0:ℤ) ((spacing d p:ℤ)-1) := by
      intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ (by exact_mod_cast L.ne'),?_⟩
      change shellLabel (G.mass i) % (spacing d p:ℤ) ≤ _
      have := Int.emod_lt_of_pos (shellLabel (G.mass i)) (by exact_mod_cast L : (0:ℤ)<spacing d p)
      omega
    have z := Finset.card_le_card incl
    dsimp only [Q]; rw [Int.card_Icc] at z; omega
  have lognon : 0≤Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1≤d))
  have base : (Q:ℝ) ≤ W*Real.log d :=
    (show (Q:ℝ)≤(spacing d p:ℝ) by exact_mod_cast allclasses).trans
      ((LS _ hd).trans (mul_le_mul_of_nonneg_right wl lognon))
  have limH : (Q:ℝ) ≤ W*(H.elim (Real.log d) fun h => (h:ℝ)) := by
    cases H with
    | none => exact base
    | some h =>
      have qq : Q ≤ h := by
        have im : Q ≤ (s.image G.mass).card := by
          change (s.image ((classIndex d p) ∘ G.mass)).card ≤ _
          rw [←Finset.image_image]; exact Finset.card_image_le
        exact im.trans (restr.1 h (by simp))
      exact (show (Q:ℝ)≤(h:ℝ) by exact_mod_cast qq).trans (le_mul_of_one_le_left (Nat.cast_nonneg h) w1)
  have limR : (Q:ℝ) ≤ W*(R.elim (Real.log d) fun r => 1+Real.log r) := by
    cases R with
    | none => exact base
    | some r =>
      have r1 : 1≤r := hR _ (by simp)
      have lr := Real.log_nonneg r1
      let k (j : Fin G.n) := shellLabel (G.mass j)
      have qk : Q ≤ (s.image k).card := by
        change (s.image ((fun z : ℤ => z%(spacing d p:ℤ)) ∘ k)).card ≤ _
        rw [←Finset.image_image]; exact Finset.card_image_le
      have qq := qk.trans (shell_count_ratio s G.mass (fun i _ => G.positive i) r1 (fun i hi j hj =>
        restr.2 r (by simp) _ (Finset.mem_image_of_mem G.mass hi) _ (Finset.mem_image_of_mem G.mass hj)))
      have qq' : (Q:ℝ) ≤ 1+(⌈Real.logb 2 r⌉₊:ℝ) := by exact_mod_cast qq
      have ceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) r1)).le
      rw [Real.logb] at ceil qq'
      have slope : 1/Real.log 2 ≤ W := by linarith
      have offset : 2≤W := by linarith [show 0<1/Real.log 2 by positivity]
      change (Q:ℝ)≤W*(1+Real.log r)
      nlinarith only [qq',ceil,offset,mul_le_mul_of_nonneg_right slope lr,show Real.log r/Real.log 2=(1/Real.log 2)*Real.log r by ring]
  have Qbound : (Q:ℝ) ≤ W * massFactor d H R := by
    rw [massFactor,mul_min_of_nonneg _ _ wp.le,mul_min_of_nonneg _ _ wp.le]
    exact le_min base (le_min limH limR)
  apply cap.trans
  convert mul_le_mul_of_nonneg_right Qbound (mul_nonneg Ap.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) using 1
  ring
end GS

end
end

/-! ## Gilbert.AxialGap -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS
/-- Pointwise strong concavity of t^p on [0,2], including the nondifferentiable endpoint 0. -/
theorem power_strong_concavity {p z φ : ℝ} (hp : 0<p) (hp' : p<1)
    (hz : z∈Set.Icc (0:ℝ) 1) (hφ : φ∈Set.Icc (0:ℝ) 1) :
    (p*(1-p)*(2:ℝ)^(p-2)/2)*φ*(1-φ) ≤ (z+φ)^p-(1-φ)*z^p-φ*(z+1)^p := by
  let c := p*(1-p)*(2:ℝ)^(p-2)/2
  let f := fun t : ℝ => t^p+c*t^2
  let g := fun t : ℝ => p*t^(p-1)+c*(2*t)
  let h := fun t : ℝ => p*((p-1)*t^(p-1-1))+c*2
  have conc : ConcaveOn ℝ (Set.Icc (0:ℝ) 2) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=g) (f'':=h) (convex_Icc ..)
    · exact ((Real.continuous_rpow_const hp.le).add (continuous_const.mul (continuous_id.pow 2))).continuousOn
    · intro t ht; rw [interior_Icc] at ht
      apply HasDerivAt.hasDerivWithinAt
      have D := (Real.hasDerivAt_rpow_const (p:=p) (Or.inl ht.1.ne')).add
        (((hasDerivAt_id t).pow 2).const_mul c)
      convert D using 1 <;> first | (funext y; rfl) | (simp [f,g, id_eq] <;> ring)
    · intro t ht; rw [interior_Icc] at ht
      apply HasDerivAt.hasDerivWithinAt
      have D := ((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl ht.1.ne')).const_mul p).add
        (((hasDerivAt_id t).const_mul 2).const_mul c)
      convert D using 1 <;> first | (funext y; rfl) | simp [g,h,id_eq]
    · intro t ht; rw [interior_Icc] at ht
      have lower := Real.rpow_le_rpow_of_nonpos ht.1 ht.2.le (show p-2≤0 by linarith)
      have ma := mul_le_mul_of_nonneg_left lower (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))
      dsimp only [h,c]
      rw [show p-1-1=p-2 by ring]; nlinarith only [ma]
  have expr := conc.2 (x:=z) (y:=z+1) (show z∈Set.Icc (0:ℝ) 2 from ⟨hz.1,by linarith [hz.2]⟩)
      (show z+1∈Set.Icc (0:ℝ) 2 from ⟨by linarith [hz.1],by linarith [hz.2]⟩)
      (show 0≤1-φ by linarith [hφ.2]) hφ.1 (show 1-φ+φ=1 by ring)
  simp only [smul_eq_mul,f] at expr
  rw [show (1-φ)*z+φ*(z+1)=z+φ by ring] at expr
  change c*φ*(1-φ)≤_
  nlinarith only [expr]

/-- Diminishing increments avoid a rearrangement/integration library:
A+t and T are complementary affine combinations of A and T+t. -/
theorem diminishing_increment {p A T t : ℝ} (hp : 0<p) (hp' : p≤1)
    (A0 : 0≤A) (AT : A≤T) (t0 : 0≤t) :
    (T+t)^p-T^p ≤ (A+t)^p-A^p := by
  by_cases pos : 0<T+t-A
  · let α := t/(T+t-A)
    have a0 : 0≤α := div_nonneg t0 pos.le
    have a1 : α≤1 := (div_le_one pos).mpr (by linarith)
    have conc := Real.concaveOn_rpow hp.le hp'
    have A' : A ∈ Set.Ici (0:ℝ) := A0
    have T' : T+t ∈ Set.Ici (0:ℝ) := by change 0≤T+t; linarith
    have u := conc.2 A' T' (show 0≤1-α by linarith) a0 (show 1-α+α=1 by ring)
    have v := conc.2 A' T' a0 (show 0≤1-α by linarith) (show α+(1-α)=1 by ring)
    have id : α*(T+t-A)=t := div_mul_cancel₀ t pos.ne'
    simp only [smul_eq_mul] at u v
    rw [show (1-α)*A+α*(T+t)=A+t by nlinarith only [id]] at u
    rw [show α*A+(1-α)*(T+t)=T by nlinarith only [id]] at v
    linarith
  · have : t=0 := by linarith
    simp [this]

/-- Local [T,T+x] contribution used to telescope the first axial-gap estimate.
Here A is the already selected mass below T, so A ≤ T. -/
theorem axial_step {p A T x φ : ℝ} (hp : 0<p) (hp' : p<1) (A0 : 0≤A)
    (AT : A≤T) (Tx : T≤x) (x0 : 0<x) (fr : φ∈Set.Icc (0:ℝ) 1) :
    φ*((T+x)^p-T^p)+(p*(1-p)*(2:ℝ)^(p-2)/4)*x^p*min φ (1-φ) ≤ (A+x*φ)^p-A^p := by
  let z := T/x
  have zbound : z∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (A0.trans AT) x0.le,(div_le_one x0).mpr Tx⟩
  have scaled := mul_le_mul_of_nonneg_left (power_strong_concavity hp hp' zbound fr)
    (Real.rpow_nonneg x0.le p)
  have norm (a : ℝ) (a0 : 0≤a) : x^p*(z+a)^p=(T+x*a)^p := by
    rw [←Real.mul_rpow x0.le (by linarith [zbound.1] : 0≤z+a),mul_add,show x*z=T by dsimp [z]; field_simp]
  have at0 := norm 0 le_rfl
  simp only [add_zero,mul_zero] at at0
  have at1 := norm 1 (by norm_num)
  simp only [mul_one] at at1
  have φnon : 0≤φ*(1-φ) := mul_nonneg fr.1 (by linarith [fr.2])
  have mn : min φ (1-φ) ≤ 2*(φ*(1-φ)) := by
    by_cases l : φ≤1/2
    · rw [min_eq_left (by linarith)]
      nlinarith only [mul_nonneg fr.1 (show 0≤1-2*φ by linarith)]
    · rw [min_eq_right (by linarith)]
      nlinarith only [mul_nonneg (show 0≤1-φ by linarith [fr.2]) (show 0≤2*φ-1 by linarith)]
  have gapPos : 0 < 1-p := sub_pos.mpr hp'
  have C : 0 ≤ (p*(1-p)*(2:ℝ)^(p-2)/4)*x^p := by positivity
  have small := mul_le_mul_of_nonneg_left mn C
  apply le_trans _ (diminishing_increment hp hp'.le A0 AT (mul_nonneg x0.le fr.1))
  have form : x^p*((z+φ)^p-(1-φ)*z^p-φ*(z+1)^p) =
      (T+x*φ)^p-(1-φ)*T^p-φ*(T+x)^p := by
    rw [←norm φ fr.1,←at0,←at1]; ring
  rw [form] at scaled
  nlinarith only [scaled,small]
end GS

end
end

/-! ## Gilbert.Levels -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS
namespace Levels
/-- Largest scale first; the next levels together carry at most the current scale.
The selection function may retain any fraction of each shell independently. -/
def Admissible : List ℝ → Prop
| [] => True
| x::xs => 0<x ∧ xs.sum≤x ∧ Admissible xs

def selected (φ : ℝ→ℝ) (xs : List ℝ) : ℝ := (xs.map fun x => x*φ x).sum
def defect (p : ℝ) (φ : ℝ→ℝ) (xs : List ℝ) : ℝ :=
  (xs.map fun x => x^p*min (φ x) (1-φ x)).sum
def axial (p : ℝ) (φ : ℝ→ℝ) : List ℝ → ℝ
| [] => 0
| x::xs => φ x*((xs.sum+x)^p-xs.sum^p) + axial p φ xs

theorem selected_bounds (φ : ℝ→ℝ) (xs : List ℝ) (h : Admissible xs) (fr : ∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    0≤ selected φ xs ∧ selected φ xs ≤ xs.sum := by
  induction xs with
  | nil => simp [selected]
  | cons x xs ih =>
    obtain ⟨xp,_,adm⟩ := h
    have f := fr x (List.mem_cons_self)
    have t := ih adm (fun r hr => fr r (List.mem_cons_of_mem _ hr))
    simp only [selected,List.map_cons,List.sum_cons] at t ⊢
    constructor
    · exact add_nonneg (mul_nonneg xp.le f.1) t.1
    · exact add_le_add (by simpa using mul_le_mul_of_nonneg_left f.2 xp.le) t.2

theorem first_gap (p : ℝ) (hp : 0<p) (hp' : p<1) (φ : ℝ→ℝ) (xs : List ℝ)
    (h : Admissible xs) (fr : ∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    axial p φ xs + (p*(1-p)*(2:ℝ)^(p-2)/4)*defect p φ xs ≤ (selected φ xs)^p := by
  induction xs with
  | nil => simp [axial,defect,selected,Real.zero_rpow hp.ne']
  | cons x xs ih =>
    obtain ⟨xp,Tx,adm⟩ := h
    have fr' := fun r (hr : r∈xs) => fr r (List.mem_cons_of_mem _ hr)
    have f := fr x (List.mem_cons_self)
    have T := selected_bounds φ xs adm fr'
    have localstep := axial_step hp hp' T.1 T.2 Tx xp f
    have prev := ih adm fr'
    simp only [axial,defect,selected,List.map_cons,List.sum_cons] at prev localstep ⊢
    rw [add_comm (x*φ x)] 
    linarith only [localstep,prev]

/-- Dyadic list (x,x/2,...); the exact number of levels is arbitrary. -/
def ladder : ℕ → ℝ → List ℝ
| 0,_ => []
| n+1,x => x::ladder n (x/2)

theorem ladder_admissible (n : ℕ) (x : ℝ) (xp : 0<x) :
    Admissible (ladder n x) ∧ (ladder n x).sum ≤ 2*x := by
  induction n generalizing x with
  | zero => simp [ladder,Admissible,xp.le]
  | succ n ih =>
    obtain ⟨a,t⟩ := ih (x/2) (by positivity)
    change (0<x ∧ (ladder n (x/2)).sum≤x ∧ Admissible (ladder n (x/2))) ∧ _
    refine ⟨⟨xp,by linarith,a⟩,?_⟩
    simp only [ladder,List.sum_cons]; linarith

theorem dyadic_first_gap {p : ℝ} (hp : 0<p) (hp' : p<1) (n : ℕ) (φ : ℝ→ℝ)
    (fr : ∀ x∈ladder n (1/2),φ x∈Set.Icc (0:ℝ) 1) :
    let xs := ladder n (1/2)
    axial p φ xs + (p*(1-p)*(2:ℝ)^(p-2)/4)*defect p φ xs ≤ (selected φ xs)^p :=
  first_gap p hp hp' φ _ (ladder_admissible n (1/2) (by norm_num)).1 fr
end Levels
end GS

end
end

/-! ## Gilbert.AxialSquared -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace GS.Levels
theorem positive_levels (xs : List ℝ) (h : Admissible xs) : ∀ x∈xs,0<x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact h.1; exact ih h.2.2 x hx

theorem axial_add (p : ℝ) (φ χ : ℝ→ℝ) (xs : List ℝ) :
    axial p (fun x => φ x+χ x) xs= axial p φ xs+axial p χ xs := by
  induction xs with
  | nil => simp [axial]
  | cons x xs ih => simp only [axial,ih]; ring

theorem selected_add (φ χ : ℝ→ℝ) (xs : List ℝ) :
    selected (fun x => φ x+χ x) xs= selected φ xs+selected χ xs := by
  induction xs with
  | nil => simp [selected]
  | cons x xs ih =>
    change x*(φ x+χ x)+selected (fun x => φ x+χ x) xs=(x*φ x+selected φ xs)+(x*χ x+selected χ xs)
    rw [ih]; ring

theorem sum_nonnegative (xs : List ℝ) (h : Admissible xs) : 0≤xs.sum :=
  List.sum_nonneg (fun x hx => (positive_levels xs h _ hx).le)

theorem axial_nonneg {p:ℝ} (hp : 0≤p) (φ : ℝ→ℝ) (xs : List ℝ) (h : Admissible xs)
    (fr : ∀ x∈xs,0≤φ x) : 0≤axial p φ xs := by
  induction xs with
  | nil => simp [axial]
  | cons x xs ih =>
    have T := sum_nonnegative xs h.2.2
    exact add_nonneg (mul_nonneg (fr _ List.mem_cons_self)
      (sub_nonneg.mpr (Real.rpow_le_rpow T (by linarith [h.1] : xs.sum≤xs.sum+x) hp)))
      (ih h.2.2 (fun r hr => fr _ (List.mem_cons_of_mem _ hr)))

theorem budget (p : ℝ) (hp : 0<p) (hp' : p≤1) (φ : ℝ→ℝ) (w : ℝ) (xs : List ℝ) (h : Admissible xs)
    (fr : ∀ x∈xs,0≤φ x) (cap : ∀ x ∈ xs, φ x * x^p ≤ w*(x*φ x)) :
    axial p φ xs ≤ w*selected φ xs := by
  induction xs with
  | nil => simp [axial,selected]
  | cons x xs ih =>
    have rem := ih h.2.2 (fun r hr => fr _ (List.mem_cons_of_mem _ hr)) (fun r hr => cap _ (List.mem_cons_of_mem _ hr))
    have lim := diminishing_increment hp hp' (A:=0) le_rfl (sum_nonnegative xs h.2.2) h.1.le
    simp only [zero_add,Real.zero_rpow hp.ne',sub_zero] at lim
    change φ x*((xs.sum+x)^p-xs.sum^p)+_ ≤ w*(x*φ x+_)
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left lim (fr _ List.mem_cons_self)).trans (cap _ List.mem_cons_self)) rem

theorem sum_cmp (xs : List ℝ) (f g : ℝ → ℝ) (h : ∀ x ∈ xs, f x≤g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact add_le_add (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem sum_scal (c : ℝ) (xs : List ℝ) (f : ℝ → ℝ) :
    (xs.map (fun x => c*f x)).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

theorem tangent_drop {p F Y : ℝ} (hp : 0<p) (hp' : p≤1) (FP : 0<F) (YF : Y≤F) :
    p*F^(p-1)*Y ≤ F^p-(F-Y)^p := by
  have hx : 0≤1+(-Y/F) := by
    have := (div_le_one FP).mpr YF
    rw [neg_div]; linarith
  have b := rpow_one_add_le_one_add_mul_self (s:=-Y/F) (by linarith) hp.le hp'
  have hpow : (F-Y)^p=F^p*(1+(-Y/F))^p := by
    rw [←Real.mul_rpow FP.le hx]; congr 1; field_simp; ring
  rw [hpow,Real.rpow_sub_one FP.ne']
  have bm := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg FP.le p)
  linarith only [bm,show F^p*(1+p*(-Y/F))=F^p-p*(F^p/F)*Y by ring]

def δ (p:ℝ) := p*(1-p)*(2:ℝ)^(p-2)/4

/-- A two-budget proof of the squared axial gap: classify levels by their
cost per unit mass rather than assuming a hard upper bound on all masses. -/
theorem second_gap {p : ℝ} (hp : 1/2<p) (hp' : p<1) (φ : ℝ→ℝ)
    (xs : List ℝ) (h : Admissible xs) (fr : ∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    let M := selected (fun x => min (φ x) (1-φ x)) xs
    (p*δ p/(2*(1+δ p)))*M^(2*p) ≤ (selected φ xs)^(2*p)-(axial p φ xs)^2 := by
  classical
  let F := selected φ xs
  let P := axial p φ xs
  let D := F^p-P
  let μ := fun x => min (φ x) (1-φ x)
  let M := selected μ xs
  let Δ := δ p
  have p0 : 0<p := by linarith
  have a0 : 0<1-p := by linarith
  have DP : 0<Δ := by dsimp only [Δ,δ]; positivity
  have hpows (t : ℝ) (ht : 0≤t) : t^(2*p)=(t^p)^2 := by
    rw [mul_comm (2:ℝ) p,Real.rpow_mul ht,Real.rpow_two]
  have m0 (x : ℝ) (hx : x∈xs) : 0≤μ x := le_min (fr _ hx).1 (by linarith [(fr _ hx).2])
  have mφ (x : ℝ) : μ x≤φ x := min_le_left _ _
  have MF : M≤F := sum_cmp xs _ _ (fun x hx => mul_le_mul_of_nonneg_left (mφ x) (positive_levels xs h x hx).le)
  have MP : 0≤M := (selected_bounds μ xs h (fun x hx => ⟨m0 x hx,(mφ x).trans (fr x hx).2⟩)).1
  have FP : 0≤F := (selected_bounds φ xs h fr).1
  have PP : 0≤P := axial_nonneg p0.le φ xs h (fun x hx => (fr x hx).1)
  have defect0 : 0≤defect p φ xs := List.sum_nonneg (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (positive_levels xs h x hx).le p) (m0 x hx))
  have gap := first_gap p p0 hp' φ xs h fr
  change P+Δ*defect p φ xs ≤ F^p at gap
  have Dpos : 0≤D := by dsimp only [D]; linarith [mul_nonneg DP.le defect0]
  change p*Δ/(2*(1+Δ))*M^(2*p) ≤ F^(2*p)-P^2
  by_cases F0 : F=0
  · have M0 : M=0 := by linarith
    have P0 : P=0 := by dsimp only [D] at Dpos; rw [F0,Real.zero_rpow p0.ne'] at Dpos; linarith
    simp [F0,M0,P0,Real.zero_rpow (show 2*p≠0 by positivity)]
  have fp := lt_of_le_of_ne FP (Ne.symm F0)
  let w := (p/2)*F^(p-1)
  have wp : 0<w := mul_pos (by linarith) (Real.rpow_pos_of_pos fp _)
  let big := fun x : ℝ => x^p ≤ w*x
  let A := fun x => if big x then φ x else 0
  let B := fun x => if big x then 0 else φ x
  have split : φ=fun x => A x+B x := by funext x; by_cases H : big x <;> simp [A,B,H]
  have frB (x : ℝ) (hx : x∈xs) : B x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases H : big x
    · simp [B,H]
    · simpa [B,H] using fr x hx
  have frA (x : ℝ) (hx : x∈xs) : A x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases H : big x
    · simpa [A,H] using fr x hx
    · simp [A,H]
  let Y := selected A xs
  have Fsplit : F=Y+selected B xs := by calc
    F=selected (fun x => A x+B x) xs := congrArg (fun g => selected g xs) split
    _=_ := selected_add .. 
  have YF : Y≤F := by linarith [(selected_bounds B xs h frB).1]
  have Abound : axial p A xs ≤ w*Y := by
    apply budget p p0 hp'.le A w xs h (fun x hx => (frA x hx).1)
    intro x hx; by_cases H : big x
    · change x^p≤w*x at H
      dsimp only [A]; rw [if_pos H]
      nlinarith only [mul_le_mul_of_nonneg_right H (fr x hx).1]
    · simp [A,H]
  have Bb := first_gap p p0 hp' B xs h frB
  have Bdef : 0≤defect p B xs := List.sum_nonneg (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (positive_levels xs h _ hx).le p)
      (le_min (frB x hx).1 (by linarith [(frB x hx).2])))
  have Bbound : axial p B xs ≤ (F-Y)^p := by
    rw [show F-Y=selected B xs by linarith]
    exact (le_add_of_nonneg_right (mul_nonneg DP.le Bdef)).trans Bb
  have Psplit : P=axial p A xs+axial p B xs := calc
    P=axial p (fun x => A x+B x) xs := congrArg (fun g => axial p g xs) split
    _=_ := axial_add ..
  have large : w*Y ≤ D := by
    have T := tangent_drop p0 hp'.le fp YF
    dsimp only [D,w] at *; nlinarith only [T,Psplit,Abound,Bbound]
  have a (x : ℝ) (hx : x∈xs) : w*(x*μ x) ≤ w*(x*A x)+x^p*μ x := by
    by_cases H : big x
    · rw [show A x=φ x by simp [A,H]]
      have L := mul_le_mul_of_nonneg_left (mφ x) (mul_nonneg wp.le (positive_levels xs h x hx).le)
      nlinarith only [L,mul_nonneg (Real.rpow_nonneg (positive_levels xs h x hx).le p) (m0 x hx)]
    · rw [show A x=0 by simp [A,H],mul_zero,mul_zero,zero_add]
      change ¬ x^p ≤ w*x at H
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp H)) (m0 x hx)]
  have b := sum_cmp xs _ _ a
  rw [sum_scal] at b
  have Bsum : (xs.map (fun x => w*(x*A x)+x^p*μ x)).sum = w*Y+defect p φ xs := by
    rw [List.sum_map_add,sum_scal]
    rfl
  rw [Bsum] at b
  change w*M ≤ w*Y+defect p φ xs at b
  have all : Δ*(w*M)≤(1+Δ)*D := by
    have c := mul_le_mul_of_nonneg_left b DP.le
    have l := mul_le_mul_of_nonneg_left large DP.le
    dsimp only [D] at *; nlinarith only [c,l,gap]
  have power : M^(2*p) ≤ M*F^(2*p-1) := by
    calc M^(2*p)=M^(2*p-1)*M := (congrArg (fun r : ℝ => M^r) (show 2*p=(2*p-1)+1 by ring)).trans
            (Real.rpow_add_one' MP (by linarith : 2*p-1+1≠0))
         _ ≤ _ := ?_
    calc M^(2*p-1)*M ≤ F^(2*p-1)*M := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow MP MF (by linarith)) MP
         _ = _ := mul_comm _ _
  have eps : F^(2*p-1)=F^p*F^(p-1) := by rw [←Real.rpow_add fp]; congr 1; ring
  rw [eps] at power
  have weighted := mul_le_mul_of_nonneg_left power (mul_nonneg p0.le DP.le)
  have paid := mul_le_mul_of_nonneg_left all (show 0≤2*F^p by positivity)
  have rhs : F^p*D ≤ F^(2*p)-P^2 := by
    rw [hpows F FP]; dsimp only [D] at *; nlinarith only [mul_nonneg PP Dpos]
  have divp : 0<2*(1+Δ) := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ divp]
  have R := mul_le_mul_of_nonneg_right rhs divp.le
  dsimp only [w] at paid
  apply weighted.trans
  apply le_trans _ R
  convert paid using 1 <;> ring
end GS.Levels

end
end

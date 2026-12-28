module
public import R564R566.ConvergenceSummable
public import R564R566.RecurrenceTensorBlock
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal
namespace PTZ.R564R566

structure ConvergenceTable (k:ℕ) where
  p : ℕ
  prime : p.Prime
  primeLarge : 1600 < p
  rows : Finset (PhysicalRow (2*p-2))
  zero_mem : physicalZero _ ∈ rows
  w : PMF rows
  ρ : ℝ
  ρ_nonneg : 0 ≤ ρ
  ρ_lt : ρ < 1
  decay : letI : Fact p.Prime := ⟨prime⟩;
    fixedTableTensorDecay (fun i:Fin (k+1)=>(i.val:ℤ))
      (fun e:rows=>e.val.1) (fun e:rows=>physicalStep e.val) w (labelQ p∘fun e:rows=>physicalStep e.val) ρ
  r : ℕ
  r_pos : 0 < r
  smallDecay : (p:ℝ)*((1+ρ)/2)^r ≤ (1/2:ℝ)^(2*k+6)
  D : ℕ
  D_large : ((k:ℝ)^2)*(1+Real.log (1+(r:ℝ))) ≤ (D:ℝ)

instance {k:ℕ} (T:ConvergenceTable k) : Fact T.p.Prime := ⟨T.prime⟩

theorem convergence_table_exists (k:ℕ) (hk:2 ≤ k) : Nonempty (ConvergenceTable k) := by
  classical
  obtain ⟨p,hp,hp2,hpL,S,h0,hSym,hDecay⟩ := arbitrarily_large_actual_table k 1600 hk
  letI : Fact p.Prime := ⟨hp⟩
  letI : Nonempty S := ⟨⟨physicalZero _,h0⟩⟩
  let w := Cslib.Probability.PMF.uniformOfFintype S
  have hFull : ∀ e,e∈w.support := by
    intro e
    rw [PMF.mem_support_iff,Cslib.Probability.PMF.uniformOfFintype_apply]
    simp [Fintype.card_ne_zero]
  obtain ⟨ρ,hρ,hρ1,hT⟩:=hDecay k le_rfl w hFull
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1+ρ)/2 by linarith) (show (1+ρ)/2 < 1 by linarith))
  have htp : Tendsto (fun n:ℕ=>(p:ℝ)*((1+ρ)/2)^n) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul ht
  obtain ⟨R,hR⟩:=eventually_atTop.mp (htp.eventually (gt_mem_nhds (show (0:ℝ)<(1/2:ℝ)^(2*k+6) by positivity)))
  let r:=R+1
  let D := Nat.ceil ((k:ℝ)^2*(1+Real.log (1+(r:ℝ))))
  exact ⟨⟨p,hp,hpL,S,h0,w,ρ,hρ,hρ1,hT,r,by dsimp [r];omega,
    (hR r (by dsimp [r];omega)).le,D,Nat.le_ceil _⟩⟩

def convergenceTable (i:ℕ) : ConvergenceTable (i+2) :=
  Classical.choice (convergence_table_exists (i+2) (by omega))

theorem convergenceTable_D_nonneg {k:ℕ} (T:ConvergenceTable k) : 0 ≤ (T.D:ℝ) := by positivity

abbrev convRows {k:ℕ} (T:ConvergenceTable k) : Type := Fin T.r → T.rows

def convH {k:ℕ} (T:ConvergenceTable k) (u:ℝ) : ℕ := stageH T.D u

theorem convH_pos {k:ℕ} (T:ConvergenceTable k) (u:ℝ) : 0 < convH T u :=
  (stageH_bounds (convergenceTable_D_nonneg T) u).1

def convDirection {k:ℕ} (T:ConvergenceTable k) (e:T.rows) : Lattice (2*T.p-2) := physicalStep e.val

def convJointPMF {k:ℕ} (T:ConvergenceTable k) (u:ℝ) :
    PMF ((Fin T.r→Fin (convH T u))×convRows T) :=
  jointMultiplierPMF (fun _=>convH T u) (fun _=>convH_pos T u) T.w

def convJointLabel {k:ℕ} (T:ConvergenceTable k) (u:ℝ)
    (a:(Fin T.r→Fin (convH T u))×convRows T) : ZMod T.p :=
  jointLabel (labelQ T.p∘convDirection T) (fun _=>convH T u) a

def convJointEffective {k:ℕ} (T:ConvergenceTable k) (u:ℝ)
    (a:(Fin T.r→Fin (convH T u))×convRows T) : Fin T.r→Lattice (2*T.p-2) :=
  jointEffective (convDirection T) (fun _=>convH T u) a

theorem convTable_hdir {k:ℕ} (T:ConvergenceTable k) (e:T.rows) :
    ∃ t:ℤ,(∃ i,convDirection T e=t • axis i) ∨ convDirection T e=t • diagonal (2*T.p-2) := by
  rcases physicalStep_direction e.val with ⟨i,t,h⟩|⟨t,h⟩
  · exact ⟨t,Or.inl ⟨i,h⟩⟩
  · exact ⟨t,Or.inr h⟩

theorem convTable_pτ_half {k:ℕ} (T:ConvergenceTable k) :
    (T.p:ℝ)*((1+T.ρ)/2)^T.r ≤ 1/2 := by
  refine T.smallDecay.trans ?_
  calc
    _ ≤ (1/2:ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _=_ := by norm_num

theorem convTable_label_mass {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) :
    1/(2*(T.p:ℝ)) ≤ labelRestricted (convJointPMF T u) (convJointLabel T u) b (fun _=>1) := by
  have h := multiplied_label_probability (fun i:Fin (k+1)=>(i.val:ℤ))
    (fun e:T.rows=>e.val.1) (convDirection T) T.w (labelQ T.p∘convDirection T)
    (fun _ : Fin T.r=>convH T u) (fun _=>convH_pos T u) T.ρ T.ρ_nonneg T.ρ_lt.le T.decay b
  have hP : 0 < (T.p:ℝ) := by exact_mod_cast T.prime.pos
  have hE := (abs_le.mp h).1
  have hτ : ((1+T.ρ)/2)^T.r ≤ 1/(2*(T.p:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [convTable_pτ_half T]
  change -((1+T.ρ)/2)^T.r ≤ labelRestricted (convJointPMF T u) (convJointLabel T u) b (fun _=>1)-1/(T.p:ℝ) at hE
  have hEq : (1:ℝ)/(T.p:ℝ)=2*(1/(2*(T.p:ℝ))) := by ring
  linarith

theorem convTable_effective_label {k:ℕ} (T:ConvergenceTable k) (u:ℝ)
    (a:(Fin T.r→Fin (convH T u))×convRows T) :
    convJointLabel T u a=∑j,labelQ T.p (convJointEffective T u a j) :=
  jointLabel_effective (labelQ T.p) (convDirection T)
    (fun e t=>directional_label_homogeneous (by linarith [T.primeLarge]) (convDirection T e) (convTable_hdir T e) t)
    (fun _ : Fin T.r=>convH T u) a

theorem convTable_conditioning {k:ℕ} (T:ConvergenceTable k) (u:ℝ)
    {Ω α:Type*} [MeasurableSpace Ω] [Fintype α] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (d:ℤ)
    (ha:∀i:Option α,d ≤ withZeroPosition a i ∧ withZeroPosition a i ≤ d+(k:ℤ))
    (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖ ≤ 1)
    (φ:(Fin T.r→Lattice (2*T.p-2))→+ℤ) (c:ℤ) (b:ZMod T.p) :
    Real.sqrt (∫x,‖conditionDiff (convJointPMF T u) (convJointLabel T u) b
      (fun v=>powerPoint V a f (c+φ (convJointEffective T u v))) x‖^2 ∂μ) ≤
      (1/2:ℝ)^k := by
  have h := (lemma_uniform_conditioning (by linarith [T.primeLarge]) (fun e:T.rows=>e.val.1) (convDirection T) T.w
     (convTable_hdir T) T.ρ T.ρ_nonneg T.ρ_lt T.decay (fun _ : Fin T.r=>convH T u) (fun _=>convH_pos T u)
      (convTable_pτ_half T)).2.2 μ V a d ha f hf hb φ c b
  refine h.trans ?_
  have he : 8*(T.p:ℝ)*((1+T.ρ)/2)^T.r ≤ ((1/2:ℝ)^k)^2 := by
    have hE:=T.smallDecay
    rw [show 2*k+6=k*2+6 by omega,pow_add,pow_mul] at hE
    norm_num at hE
    nlinarith [sq_nonneg ((1/2:ℝ)^k)]
  exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))

end PTZ.R564R566

module
public import R532.ActualCFJLZTubeRetention

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem cfjlzTube_tail_cauchy (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (W:ℝ)(hW:0<W)(i:ℕ)(v:ℝ)(N:ℕ)(z:Plane)(F:Finset ℤ)(M C R:ℝ)
    (hM:0≤M)(hC:0≤C)(hR:0<R)(hN:1≤N)
    (hMass:(∑'l:ℤ,cfjlzTubeMass T h W i l)≤M)
    (hRow:∑l∈F,(cfjlzTubeWeight W v N l z)^2≤C*(R^(2*(N-1)))⁻¹):
    ∑l∈F,Real.sqrt (W*cfjlzTubeMass T h W i l)*cfjlzTubeWeight W v N l z≤
      Real.sqrt (W*M*C)/(R^(N-1)):=by
  let p:=fun l:ℤ=>Real.sqrt (W*cfjlzTubeMass T h W i l)
  let w:=fun l:ℤ=>cfjlzTubeWeight W v N l z
  have hp:∀l,0≤p l:=fun l=>Real.sqrt_nonneg _
  have hw:∀l,0≤w l:=fun l=>cfjlzTubeWeight_nonneg hW N l z
  have hs:∑l∈F,cfjlzTubeMass T h W i l≤M:=((cfjlzTubeMass_hasSum T h hh hLp W hW i).summable.sum_le_tsum F
    (fun l _=>cfjlzTubeMass_nonneg T h W i l)).trans hMass
  have hp2:∑l∈F,p l^2≤W*M:=by
    have he:∀l,p l^2=W*cfjlzTubeMass T h W i l:=fun l=>Real.sq_sqrt (mul_nonneg hW.le (cfjlzTubeMass_nonneg T h W i l))
    simp_rw [he]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hs hW.le
  have hCS:=sum_mul_sq_le_sq_mul_sq (s:=F) p w
  have H:(∑l∈F,p l*w l)^2≤(W*M)*(C*(R^(2*(N-1)))⁻¹):=hCS.trans
    (mul_le_mul hp2 hRow (Finset.sum_nonneg (fun l _=>sq_nonneg _)) (mul_nonneg hW.le hM))
  have hRpow:0<R^(N-1):=pow_pos hR _
  have hB:0≤Real.sqrt (W*M*C)/(R^(N-1)):=by positivity
  apply nonneg_le_nonneg_of_sq_le_sq hB
  rw [←pow_two,←pow_two]
  rw [div_pow,Real.sq_sqrt (by positivity :0≤W*M*C),←pow_mul,Nat.mul_comm (N-1) 2]
  exact H.trans_eq (by ring)

theorem cfjlzTube_retained_error (N:ℕ)(hN:1≤N)(D:ℝ)(hD:0≤D)
    (Cphase:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1):
    ∃C:ℝ,0≤C∧∀(T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
      (K W k:ℝ),16≤T.H→T.H≤K→W=K^2/T.H→1≤k→k≤K→
      (∀j≤N,∀ξ,‖iteratedDeriv j m ξ‖≤D*k^j)→
      ∀i∈T.freqKeys,∀(z:Plane)(R:ℝ),1≤R→∀F:Finset ℤ,
      (∀l∉F,R≤cfjlzTubeRelDistance W (deriv φ (T.freq i)) l z)→
        ‖actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z-
            ∑l∈F,actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z‖≤
          C*Real.sqrt (W*(∑'l:ℤ,cfjlzTubeMass T h W i l))/T.H*(1+|z.2|/K^2)^N/(R^(N-1)):=by
  obtain ⟨B,hB,hDecay⟩:=cfjlzGroupedMode_decay N D hD Cphase c hC hC₀ hC₁
  obtain ⟨A,hA,hRow⟩:=cfjlzTubeWeight_tail_row
  let C:=B*Real.sqrt A
  refine ⟨C,by positivity,?_⟩
  intro T h hh hLp φ hφM hφ m hm K W k hH hHK hWdef hk hkK hMD i hi z R hR F hFar
  have hK0:0<K:=T.H_pos.trans_le hHK
  have hW:0<W:=by rw [hWdef];positivity [T.H_pos]
  let v:=deriv φ (T.freq i)
  let p:=cfjlzTubeMass T h W i
  let M:=∑'l:ℤ,p l
  have hM:0≤M:=tsum_nonneg (fun l=>cfjlzTubeMass_nonneg T h W i l)
  let f:=fun l:ℤ=>actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z
  let g:=actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z
  let b:=C*Real.sqrt (W*M)/T.H*(1+|z.2|/K^2)^N/(R^(N-1))
  have hS:HasSum f g:=cfjlzTube_reconstruction T h hh hLp W hW i φ hφM m hm.continuous z
  have hS':Tendsto (fun E:Finset ℤ=>∑l∈E,f l) atTop (𝓝 g):=hS
  have hLim:Tendsto (fun E:Finset ℤ=>‖(∑l∈E,f l)-(∑l∈F,f l)‖) atTop (𝓝 ‖g-(∑l∈F,f l)‖):=
    (hS'.sub tendsto_const_nhds).norm
  change ‖g-(∑l∈F,f l)‖≤b
  apply le_of_tendsto hLim
  filter_upwards [eventually_ge_atTop F] with E hFE
  have he: (∑l∈E,f l)-(∑l∈F,f l)=∑l∈E\F,f l:=by
    have H:=Finset.sum_sdiff (f:=f) hFE
    exact sub_eq_of_eq_add H.symm
  rw [he]
  let U:=E\F
  have hFar':∀l∈U,R≤cfjlzTubeRelDistance W v l z:=fun l hl=>hFar l (Finset.mem_sdiff.mp hl).2
  have hR':0<R:=by linarith
  have hCS:=cfjlzTube_tail_cauchy T h hh hLp W hW i v N z U M A R hM hA hR' hN le_rfl
    (hRow W v hW N hN R hR z U hFar')
  calc
    _≤∑l∈U,‖f l‖:=norm_sum_le _ _
    _≤∑l∈U,B*Real.sqrt (W*p l)/T.H*(1+|z.2|/K^2)^N*cfjlzTubeWeight W v N l z:=
      Finset.sum_le_sum (fun l _=>hDecay T h φ hφM hφ m hm K W k hH hHK hWdef hk hkK hMD i hi l z)
    _=B/T.H*(1+|z.2|/K^2)^N*(∑l∈U,Real.sqrt (W*p l)*cfjlzTubeWeight W v N l z):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl;ring
    _≤B/T.H*(1+|z.2|/K^2)^N*(Real.sqrt (W*M*A)/R^(N-1)):=mul_le_mul_of_nonneg_left hCS (by positivity [T.H_pos])
    _=b:=by unfold b C;rw [Real.sqrt_mul (mul_nonneg hW.le hM)];ring

end R532.CFJLZSelection

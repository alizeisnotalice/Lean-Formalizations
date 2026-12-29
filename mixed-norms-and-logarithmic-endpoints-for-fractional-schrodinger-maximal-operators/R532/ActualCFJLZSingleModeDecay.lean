module
public import R532.ActualCFJLZPacketOscBound

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff

def cfjlzTubeRelDistance (W v:ℝ)(l:ℤ)(z:Plane):ℝ:=|z.1+z.2*v-(l:ℝ)*W|/W
def cfjlzTubeWeight (W v:ℝ)(N:ℕ)(l:ℤ)(z:Plane):ℝ:=1/(1+cfjlzTubeRelDistance W v l z)^N

theorem cfjlzTubeWeight_nonneg {W v:ℝ}(hW:0<W)(N:ℕ)(l:ℤ)(z:Plane):
    0≤cfjlzTubeWeight W v N l z:=by unfold cfjlzTubeWeight cfjlzTubeRelDistance;positivity

/-- True (2.22) for a single mode and arbitrary scale-k smooth
multiplier, with the original angular frequency and full time factor. -/
theorem cfjlzSingleMode_decay (N:ℕ)(D:ℝ)(hD:0≤D)
    (Cphase:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1):
    ∃C:ℝ,0≤C∧∀(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass Cphase c φ)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
      (H K W k ν:ℝ),16≤H→H≤K→W=K^2/H→1≤k→k≤K→|ν|≤2→
      (∀j≤N,∀ξ,‖iteratedDeriv j m ξ‖≤D*k^j)→
      ∀(l j:ℤ),j∈cfjlzTubeGroup H W l→∀z:Plane,
        ‖actualPhaseEvolution φ (cfjlzSingleModeFrequency H ν j) m z‖≤
          C/H*(1+|z.2|/K^2)^N*cfjlzTubeWeight W (deriv φ ν) N l z:=by
  let M:=∑j∈Finset.range (N+1),Cphase j
  have hM:0≤M:=Finset.sum_nonneg (fun j _=>hC j)
  obtain ⟨A,hA,hKernel⟩:=cfjlzPacket_osc_inv_bound N D M hD hM
  let C:=max (2*D*3^N) (A*6^N)
  refine ⟨C,le_trans (by positivity) (le_max_left _ _),?_⟩
  intro φ hφ m hm H K W k ν hH hHK hWdef hk hkK hν hMD l j hj z
  have hH0:0<H:=by linarith
  have hK0:0<K:=hH0.trans_le hHK
  have hW:0<W:=by rw [hWdef];positivity
  have hHW:H≤W:=by rw [hWdef];apply (le_div_iff₀ hH0).mpr;nlinarith [pow_le_pow_left₀ hH0.le hHK 2]
  have hKW:K≤W:=by rw [hWdef];apply (le_div_iff₀ hH0).mpr;nlinarith only [mul_le_mul_of_nonneg_left hHK hK0.le]
  let S:=H/2
  have hS:0<S:=by dsimp [S];linarith
  let T:=1+|z.2|/K^2
  have hT:1≤T:=by dsimp [T];linarith [div_nonneg (abs_nonneg z.2) (sq_nonneg K)]
  let a:=4*(W/H)*T
  have hWH:1≤W/H:=(le_div_iff₀ hH0).mpr (by simpa using hHW)
  have ha:1≤a:=by dsimp [a];nlinarith only [one_le_mul_of_one_le_of_one_le hWH hT]
  have hkS:k/S≤a:=by
    have H1:k≤W:=hkK.trans hKW
    have H2:2*k/H≤2*W/H:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H1 (by norm_num)) hH0.le
    have hA:2*W/H≤a:=by
      dsimp [a]
      nlinarith only [mul_le_mul_of_nonneg_left hT (show 0≤W/H by positivity),show 2*W/H=2*(W/H) by ring,show 0≤W/H by positivity]
    have he:k/S=2*k/H:=by dsimp [S];ring
    exact (he ▸ H2).trans hA
  have ht:1+|z.2/S^2|≤a:=by
    have hWS:W*H=K^2:=by rw [hWdef];field_simp [hH0.ne']
    have H2:|z.2/S^2|=4*(W/H)*(|z.2|/K^2):=by
      rw [abs_div,abs_of_pos (sq_pos_of_pos hS)]
      dsimp [S]
      field_simp [hH0.ne',hK0.ne']
      nlinarith only [congrArg (fun x:ℝ=>4 * |z.2| * x) hWS]
    rw [H2]
    dsimp [a,T]
    nlinarith only [hWH]
  have hTest:∀j≤N,∀s∈Icc (-1:ℝ) 1,‖iteratedDeriv j (cfjlzPacketTest m ν S) s‖≤D*a^j:=by
    intro j hj s hs
    rw [cfjlzPacketTest_derivative m hm, norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hS.le) _)]
    calc
      _≤(S⁻¹)^j*(D*k^j):=mul_le_mul_of_nonneg_left (hMD j hj _) (pow_nonneg (inv_nonneg.mpr hS.le) _)
      _=D*(k/S)^j:=by rw [div_pow,inv_pow,div_eq_mul_inv];ring
      _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [show 0≤k by linarith]) hkS _) hD
  have hSClass:=scaled_phase_class hφ hC hC₀ hC₁ (show 8≤S by dsimp [S];linarith) hν
  have hPhase:∀j:ℕ,1≤j→j≤N→∀s∈Icc (-1:ℝ) 1,|iteratedDeriv j (scaledPhaseReal φ ν S) s|≤M:=by
    intro j hj hj' s hs
    exact (hSClass.bounds j s ⟨by linarith [hs.1],by linarith [hs.2]⟩).trans
      (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_range.mpr (by omega)))
  let u:ℝ:=(z.1+z.2*deriv φ ν-cfjlzTubeShift H j)/(2*Real.pi*S)
  let f:=cfjlzPacketOsc φ hφ.smooth m hm ν S z.2
  let r:=cfjlzTubeRelDistance W (deriv φ ν) l z
  have hr:0≤r:=by dsimp [r,cfjlzTubeRelDistance];positivity
  have hdec:(2*Real.pi*|u|)^N*‖𝓕⁻ f u‖≤A*a^N:=hKernel φ hφ.smooth m hm ν S z.2 a ha ht hS hTest hPhase u
  have htriv:‖𝓕⁻ f u‖≤2*D:=cfjlzPacket_osc_inv_trivial φ hφ.smooth m hm ν S z.2 D hD
    (fun s hs=>by simpa using hMD 0 (Nat.zero_le N) (ν+s/S)) u
  have hB:‖𝓕⁻ f u‖*(1+r)^N≤C*T^N:=by
    by_cases hr':r≤2
    · calc
        _≤(2*D)*3^N:=mul_le_mul htriv (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
        _≤C:=le_max_left _ _
        _≤C*T^N:=by simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hT (n:=N)) (show 0≤C by unfold C;positivity)
    · have hJ: (l:ℝ)*W≤cfjlzTubeShift H j∧cfjlzTubeShift H j≤((l:ℝ)+1)*W:=
        ⟨(cfjlzTubeGroup_mem hH0 l j).mp hj |>.1,(cfjlzTubeGroup_mem hH0 l j).mp hj |>.2.le⟩
      have hnear:|z.1+z.2*deriv φ ν-(l:ℝ)*W|≤|z.1+z.2*deriv φ ν-cfjlzTubeShift H j|+W:=by
        rw [show z.1+z.2*deriv φ ν-(l:ℝ)*W=(z.1+z.2*deriv φ ν-cfjlzTubeShift H j)+(cfjlzTubeShift H j-(l:ℝ)*W) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hJ.1)];linarith [hJ.2])
      have hR:r*W=|z.1+z.2*deriv φ ν-(l:ℝ)*W|:=by unfold r cfjlzTubeRelDistance;field_simp
      have hU:(2*Real.pi*|u|)*S=|z.1+z.2*deriv φ ν-cfjlzTubeShift H j|:=by
        unfold u
        rw [abs_div,abs_of_pos (by positivity:0<2*Real.pi*S)]
        field_simp [hS.ne',Real.pi_ne_zero]
      have hraw:(1+r)*W≤3*(2*Real.pi*|u|)*S:=by
        have hrW:2*W≤r*W:=mul_le_mul_of_nonneg_right (by linarith) hW.le
        nlinarith only [hrW,hnear,hR,hU]
      have hbase:1+r≤3*(S/W)*(2*Real.pi*|u|):=by
        calc
          _≤(3*(2*Real.pi*|u|)*S)/W:=(le_div_iff₀ hW).mpr hraw
          _=_:=by ring
      have hpow:=pow_le_pow_left₀ (show 0≤1+r by positivity) hbase N
      rw [mul_pow,mul_pow] at hpow
      have hNum:(S/W)*a=2*T:=by unfold S a;field_simp [hW.ne',hH0.ne'];ring
      calc
        _≤‖𝓕⁻ f u‖*(3^N*(S/W)^N*(2*Real.pi*|u|)^N):=mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _=(3^N*(S/W)^N)*((2*Real.pi*|u|)^N*‖𝓕⁻ f u‖):=by ring
        _≤(3^N*(S/W)^N)*(A*a^N):=mul_le_mul_of_nonneg_left hdec (by positivity)
        _=A*3^N*((S/W)*a)^N:=by rw [mul_pow (S/W) a];ring
        _=A*3^N*(2*T)^N:=by rw [hNum]
        _=A*6^N*T^N:=by rw [mul_pow];calc
          _=A*((3:ℝ)^N*2^N)*T^N:=by ring
          _=_:=by rw [←mul_pow];norm_num
        _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [cfjlzSingleMode_osc φ hφ.smooth m hm hH hν j z,norm_mul,norm_div,Complex.norm_exp]
  have hRe:(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ)).re=0:=by simp [Complex.mul_re]
  rw [hRe,Real.exp_zero,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (show 0≤H/2 from hS.le),Complex.norm_ofNat]
  change 1/(2*Real.pi*S)*‖𝓕⁻ f u‖≤C/H*T^N*(1/(1+r)^N)
  have hπ:1≤Real.pi:=(by linarith [Real.two_le_pi])
  have hc:1/(2*Real.pi*S)≤1/H:=by
    apply one_div_le_one_div_of_le hH0
    dsimp [S]
    nlinarith only [mul_le_mul_of_nonneg_right hπ hH0.le]
  calc
    _≤1/H*‖𝓕⁻ f u‖:=mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _≤_:=by
      rw [mul_one_div,le_div_iff₀ (by positivity:0<(1+r)^N)]
      have H' :=mul_le_mul_of_nonneg_left hB (show 0≤1/H by positivity)
      convert H' using 1 <;> ring

end R532.CFJLZSelection

module
public import R532.ActualCFJLZTubeTail

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def cfjlzSquareCenter (o:Plane)(W:ℝ)(i:GridIndex):Plane:=
  ((gridOrigin o W i).1+W/2,(gridOrigin o W i).2+W/2)

theorem cfjlzSquareCenter_dist (o:Plane){W:ℝ}(hW:0<W)(z:Plane):
    |z.1-(cfjlzSquareCenter o W (gridKey o W z)).1|≤W/2 ∧
    |z.2-(cfjlzSquareCenter o W (gridKey o W z)).2|≤W/2:=by
  have H:=mem_gridSquareAt o hW z
  unfold gridSquareAt gridSquare halfOpenSquare at H
  unfold cfjlzSquareCenter
  dsimp only at *
  exact ⟨abs_le.mpr ⟨by linarith [H.1.1],by linarith [H.1.2]⟩,
    abs_le.mpr ⟨by linarith [H.2.1],by linarith [H.2.2]⟩⟩

theorem cfjlzTubeRelDistance_compare (o:Plane){W:ℝ}(hW:0<W)(v V:ℝ)(hv:|v|≤V)(l:ℤ)(z:Plane):
    |cfjlzTubeRelDistance W v l z-cfjlzTubeRelDistance W v l (cfjlzSquareCenter o W (gridKey o W z))|≤1+V:=by
  let q:=cfjlzSquareCenter o W (gridKey o W z)
  have hD:=cfjlzSquareCenter_dist o hW z
  unfold cfjlzTubeRelDistance
  rw [←sub_div,abs_div,abs_of_pos hW]
  apply (div_le_iff₀ hW).mpr
  calc
    _≤|z.1+z.2*v-(l:ℝ)*W-(q.1+q.2*v-(l:ℝ)*W)|:=abs_abs_sub_abs_le_abs_sub _ _
    _=|(z.1-q.1)+(z.2-q.2)*v|:=by congr 1;ring
    _≤|z.1-q.1|+|(z.2-q.2)*v|:=abs_add_le _ _
    _≤W/2+(W/2)*V:=by rw [abs_mul];exact add_le_add hD.1 (mul_le_mul hD.2 hv (abs_nonneg _) (by positivity))
    _≤_:=by nlinarith only [hW,mul_nonneg hW.le (show 0≤V from (abs_nonneg _).trans hv)]

def cfjlzRetainedGroup (W v R:ℝ)(z:Plane):Finset ℤ:=
  Finset.Icc ⌈(z.1+z.2*v)/W-R⌉ ⌊(z.1+z.2*v)/W+R⌋

theorem cfjlzRetainedGroup_mem {W:ℝ}(hW:0<W)(v R:ℝ)(z:Plane)(l:ℤ):
    l∈cfjlzRetainedGroup W v R z↔cfjlzTubeRelDistance W v l z≤R:=by
  rw [cfjlzRetainedGroup,Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  unfold cfjlzTubeRelDistance
  rw [div_le_iff₀ hW,abs_le]
  constructor
  · intro hh
    have H1:((z.1+z.2*v)/W-R)*W≤(l:ℝ)*W:=mul_le_mul_of_nonneg_right hh.1 hW.le
    have H2:(l:ℝ)*W≤((z.1+z.2*v)/W+R)*W:=mul_le_mul_of_nonneg_right hh.2 hW.le
    rw [sub_mul,div_mul_cancel₀ _ hW.ne'] at H1
    rw [add_mul,div_mul_cancel₀ _ hW.ne'] at H2
    constructor <;> linarith
  · intro hh
    constructor
    · apply le_of_mul_le_mul_right _ hW
      rw [sub_mul,div_mul_cancel₀ _ hW.ne']
      linarith [hh.2]
    · apply le_of_mul_le_mul_right _ hW
      rw [add_mul,div_mul_cancel₀ _ hW.ne']
      linarith [hh.1]

def cfjlzRetainedAt (o:Plane)(T:BetaFrequencyTree)(W V ω:ℝ)(φ:ℝ→ℝ)(i:ℕ)(z:Plane):Finset ℤ:=
  cfjlzRetainedGroup W (deriv φ (T.freq i)) (2*(1+V)*T.H^ω)
    (cfjlzSquareCenter o W (gridKey o W z))

theorem cfjlzRetainedAt_far (o:Plane)(T:BetaFrequencyTree){W V ω:ℝ}(hW:0<W)(hω:0≤ω)
    (φ:ℝ→ℝ)(i:ℕ)(hv:|deriv φ (T.freq i)|≤V)(z:Plane)(l:ℤ)
    (hl:l∉cfjlzRetainedAt o T W V ω φ i z):
    T.H^ω≤cfjlzTubeRelDistance W (deriv φ (T.freq i)) l z:=by
  have hH:1≤T.H:=by rw [←T.scale_zero];exact T.scale_one_le _
  have hP:1≤T.H^ω:=Real.one_le_rpow hH hω
  have hV:0≤V:=(abs_nonneg _).trans hv
  have h:=cfjlzTubeRelDistance_compare o hW _ V hv l z
  unfold cfjlzRetainedAt at hl
  rw [cfjlzRetainedGroup_mem hW] at hl
  push_neg at hl
  have hn:1+V≤(1+V)*T.H^ω:=by simpa using mul_le_mul_of_nonneg_left hP (by linarith:0≤1+V)
  have hn':T.H^ω≤(1+V)*T.H^ω:=by simpa using mul_le_mul_of_nonneg_right (show 1≤1+V by linarith) (Real.rpow_nonneg T.H_pos.le _)
  nlinarith only [(abs_le.mp h).1,hl,hn,hn']

theorem cfjlzRetainedAt_near (o:Plane)(T:BetaFrequencyTree){W V ω:ℝ}(hW:0<W)(hω:0≤ω)
    (φ:ℝ→ℝ)(i:ℕ)(hv:|deriv φ (T.freq i)|≤V)(z:Plane)(l:ℤ)
    (hl:l∈cfjlzRetainedAt o T W V ω φ i z):
    cfjlzTubeRelDistance W (deriv φ (T.freq i)) l z≤3*(1+V)*T.H^ω:=by
  have hH:1≤T.H:=by rw [←T.scale_zero];exact T.scale_one_le _
  have hP:1≤T.H^ω:=Real.one_le_rpow hH hω
  have hV:0≤V:=(abs_nonneg _).trans hv
  have h:=cfjlzTubeRelDistance_compare o hW _ V hv l z
  unfold cfjlzRetainedAt at hl
  rw [cfjlzRetainedGroup_mem hW] at hl
  have hn:1+V≤(1+V)*T.H^ω:=by simpa using mul_le_mul_of_nonneg_left hP (by linarith:0≤1+V)
  nlinarith only [(abs_le.mp h).2,hl,hn]

def cfjlzRetainedMass (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(W V ω:ℝ)(φ:ℝ→ℝ)(i:ℕ)(z:Plane):ℝ:=
  ∑l∈cfjlzRetainedAt o T W V ω φ i z,cfjlzTubeMass T h W i l

theorem cfjlzRetainedMass_nonneg (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(W V ω:ℝ)(φ:ℝ→ℝ)(i:ℕ)(z:Plane):
    0≤cfjlzRetainedMass o T h W V ω φ i z:=Finset.sum_nonneg (fun l _=>cfjlzTubeMass_nonneg T h W i l)

theorem cfjlzRetainedMass_measurable (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ){W:ℝ}(hW:0<W)
    (V ω:ℝ)(φ:ℝ→ℝ)(i:ℕ):Measurable (cfjlzRetainedMass o T h W V ω φ i):=by
  have hF:Measurable (fun q:GridIndex=>∑l∈cfjlzRetainedGroup W (deriv φ (T.freq i)) (2*(1+V)*T.H^ω)
      (cfjlzSquareCenter o W q),cfjlzTubeMass T h W i l):=measurable_of_countable _
  exact hF.comp (gridKey_measurable o hW)

theorem cfjlzRetainedMass_const (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(W V ω:ℝ)(φ:ℝ→ℝ)(i:ℕ)
    {z z':Plane}(he:gridKey o W z=gridKey o W z'):
    cfjlzRetainedMass o T h W V ω φ i z=cfjlzRetainedMass o T h W V ω φ i z':=by
  unfold cfjlzRetainedMass cfjlzRetainedAt
  rw [he]

end R532.CFJLZSelection

import Ricci5.KummerOrbitBalanceSecant

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {M : Labels → IndependentMarking} {A : Labels → Mat}
    {P : BackgroundScale} {S : Set Labels} {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}

theorem BalanceFamily.site_gap (h : BalanceFamily M A P S)
    (b : ModeSite) (act : ∀ u ∈ S, b.active (M u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ S, ∀ w ∈ S, ∀ a d : OrbitSeq, AllFrames a → AllFrames d →
      ∀ x ∈ modeBall, ‖b.correction d x - b.correction a x‖^2 ≤
        C * (M v).LimitGap (M w) a d (b.point x) := by
  let Z := zoom b.o b.r b.t
  let L := liftTwo b.r b.t
  obtain ⟨B,bp,bd⟩ := h.patch b.i
    ((isCompact_closedBall (0:C2) (1/2)).image (zoom_smooth b.o b.r b.t).continuous)
  refine ⟨‖L‖^2*B,by positivity,?_⟩
  intro v hv w hw a d ca cd x hx
  let y := b.point x
  let F := b.frame (b.mem_region hx)
  have e : F.parameter.val = Z x := b.i.chart.right_inv (b.target hx)
  have ac : y ∈ F.index.active P.S := by
    rw [←h.atlas v]
    exact (act v hv hx).2
  have p := (bd v hv (Z x) (mem_image_of_mem _ (ball_subset_closedBall hx))).2 F rfl e ac
  obtain ⟨_,_,real,_⟩ := h.data v hv
  have l := (ca ((M v).atlas.frame y)).limit
  have r := (cd ((M v).atlas.frame y)).limit
  have m := (patchLimit_frame ca b.i b.o b.r b.t x (b.inside x hx)).1
  have n := (patchLimit_frame cd b.i b.o b.r b.t x (b.inside x hx)).1
  unfold LimitGap atlasLimit
  rw [show (M w).atlas = (M v).atlas from (h.atlas w).trans (h.atlas v).symm]
  apply le_of_tendsto_of_tendsto ((n.sub m).norm.pow 2)
    ((((M v).frameDensity_cont y).tendsto _).comp (r.sub l) |>.const_mul (‖L‖^2*B))
  filter_upwards with k
  simp only [Function.comp_apply,frameDensity_sub]
  let U := (d k).val - (a k).val
  have nn := (M v).tripleEnergy_nonneg real U y
  apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg (by positivity) nn)).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply Real.le_sqrt_of_sq_le
  have eq : exactTest (U i) b.i (Z x) =
      exactTest ((d k).val i) b.i (Z x) - exactTest ((a k).val i) b.i (Z x) := by
    have t := exactTest_sub_frame ((d k).property i) ((a k).property i) F
    rw [e] at t
    exact t
  have le : (M v).exactEnergy (U i) y ≤ (M v).tripleEnergy U y :=
    Finset.single_le_sum (f:=fun j => (M v).exactEnergy (U j) y)
      (fun j _ => (M v).exactEnergy_nonneg real _ _) (Finset.mem_univ i)
  change ‖L (exactTest ((d k).val i) b.i (Z x)) - L (exactTest ((a k).val i) b.i (Z x))‖^2 ≤ _
  rw [←map_sub,←eq]
  apply (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((p _ (smoothCovector_sub ((d k).property i)
    ((a k).property i))).trans (mul_le_mul_of_nonneg_left le bp.le)) (sq_nonneg _)


def secantWeight (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (v w : Labels) (y : Resolved) : ℝ :=
  ‖w-v‖^2 + (M v).LimitGap (M w) (correctionOrbit T v) (correctionOrbit T w) y

theorem EnergyLipschitz.secant_weight (en : EnergyLipschitz M T S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ S, ∀ w ∈ S,
      Integrable (secantWeight M T v w) flatMeasure ∧
      (∫ y, secantWeight M T v w y ∂flatMeasure) ≤ D * ‖w-v‖^2 := by
  obtain ⟨D,dp,h⟩ := en
  refine ⟨flatMeasure.real univ + D,add_nonneg measureReal_nonneg dp,?_⟩
  intro v hv w hw
  obtain ⟨_,_,hi,bd⟩ := h v hv w hw
  have c : Integrable (fun _ : Resolved => ‖w-v‖^2) flatMeasure := integrable_const _
  refine ⟨c.add hi,?_⟩
  unfold secantWeight
  rw [integral_add c hi,integral_const,smul_eq_mul,add_mul]
  rw [norm_sub_rev] at bd
  exact add_le_add le_rfl bd

def secantRow (b : ModeSite) (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (j : Fin 3) (u v w : Labels) (x : C2) :=
  let W := b.background M A
  let X := fun z => b.correction (correctionOrbit T z) x
  balanceVariation j (W (u,x)) (X u) (fderiv ℝ W (u,x) (w-v,0)) (X w-X v)

def EnergySecants (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ S, b.active (M u)) →
    ∀ K : Set C2, IsCompact K → Convex ℝ K → K ⊆ modeBall →
    ∀ j : Fin 3, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ S, ∀ v ∈ S, dist v u < δ → ∀ w ∈ S, dist w u < δ → ∀ x ∈ K,
        ‖secantRow b M A T j u v w x‖^2 ≤ ε * secantWeight M T v w (b.point x)

theorem BalanceSecants.energy (q : BalanceSecants M A T S) (h : BalanceFamily M A P S)
    (all : ∀ v ∈ S, AllFrames (correctionOrbit T v)) : EnergySecants M A T S := by
  intro b act K cp co sub j ε ep
  obtain ⟨C,cn,bd⟩ := h.site_gap b act
  have pos : 0 < ε/(1+C) := by positivity
  obtain ⟨δ,dp,sec⟩ := q b act K cp co sub j _ (Real.sqrt_pos.mpr pos)
  refine ⟨δ,dp,?_⟩
  intro u hu v hv dv w hw dw x hx
  let G := (M v).LimitGap (M w) (correctionOrbit T v) (correctionOrbit T w) (b.point x)
  have gap := bd v hv w hw _ _ (all v hv) (all w hw) x (sub hx)
  have nn : 0 ≤ G := by
    obtain ⟨_,_,r,_⟩ := h.data v hv
    let y := b.point x
    let F := (M v).atlas.frame y
    have l := (all v hv F).limit
    have t := (all w hw F).limit
    unfold G LimitGap atlasLimit
    rw [show (M w).atlas = (M v).atlas from (h.atlas w).trans (h.atlas v).symm]
    apply ge_of_tendsto (((M v).frameDensity_cont y).tendsto _ |>.comp (t.sub l))
    filter_upwards with n
    simp only [F,Function.comp_apply,frameDensity_sub]
    exact (M v).tripleEnergy_nonneg r _ _
  unfold secantRow
  apply (pow_le_pow_left₀ (norm_nonneg _) (sec u hu v hv dv w hw dw x hx) 2).trans
  rw [mul_pow,Real.sq_sqrt pos.le,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ep.le
  change _ ≤ (‖w-v‖^2+G)*(1+C)
  have qn := sq_nonneg ‖w-v‖
  change _ ≤ C * G at gap
  rcases max_choice ‖w-v‖ ‖b.correction (correctionOrbit T w) x -
      b.correction (correctionOrbit T v) x‖ with e|e <;> rw [e] <;>
    nlinarith only [gap,qn,nn,mul_nonneg qn cn,mul_nonneg nn cn]

end Ricci5.Kummer.Forms.IndependentMarking

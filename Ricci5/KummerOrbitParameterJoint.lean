import Ricci5.KummerOrbitParameterTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


theorem dense_moving_limit {E : Type} [MetricSpace E] {f : ℕ → C2 → E} {g : C2 → E}
    {L : ℝ} (lp : 0 ≤ L)
    (lip : ∀ n, ∀ x ∈ modeBall, ∀ y ∈ modeBall, dist (f n x) (f n y) ≤ L * dist x y)
    (cg : ContinuousOn g modeBall)
    (ae : ∀ᵐ z ∂windowHaar, z ∈ modeBall → Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    {x : C2} (hx : x ∈ modeBall) {z : ℕ → C2} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => f n (z n)) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let d := ε/6/(L+1)
  have dp : 0 < d := by unfold d;positivity
  have near : ∀ᶠ w in 𝓝 x, dist (g w) (g x) < ε/3 :=
    Metric.tendsto_nhds.mp (cg.continuousAt (isOpen_ball.mem_nhds hx)) _ (by positivity)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (ball_mem_nhds x dp) (isOpen_ball.mem_nhds hx)) near)
  obtain ⟨w,hw,good⟩ := (Measure.dense_of_ae ae).inter_open_nonempty _
    isOpen_ball (nonempty_ball.mpr rp)
  obtain ⟨⟨wd,wm⟩,wg⟩ := sub hw
  have bound {t : C2} (ht : t ∈ ball x d) : L * dist t x < ε/6 := by
    have h := (lt_div_iff₀ (by positivity : 0 < L+1)).mp (mem_ball.mp ht)
    linarith only [h,dist_nonneg (x:=t) (y:=x)]
  filter_upwards [hz.eventually (ball_mem_nhds x dp),hz.eventually (isOpen_ball.mem_nhds hx),
    Metric.tendsto_nhds.mp (good wm) (ε/3) (by positivity)] with n hn mn gn
  have a := (lip n (z n) mn x hx).trans_lt (bound hn)
  have b := (lip n w wm x hx).trans_lt (bound wd)
  rw [dist_comm] at b
  change dist (g w) (g x) < ε/3 at wg
  have c := dist_triangle4 (f n x) (f n w) (g w) (g x)
  exact (dist_triangle _ (f n x) _).trans_lt (by linarith only [a,b,c,wg,gn])

def SharedPatches (M : IndependentMarking) (w : ℕ → OrbitSeq) : Prop :=
  ∀ y : Resolved, ∃ (φ : ℕ → ℕ) (s : ModeSite) (D : ℝ), StrictMono φ ∧ y ∈ s.region ∧
    closedBall (0:C2) 2 ⊆ M.zoomDomain s.i s.o s.r s.t ∧
    ∀ n k : ℕ, SmoothWindow (chartTriple s.i s.o s.r s.t (w (φ n) (k+1))) D

theorem SharedPatches.moving {M : IndependentMarking} {w : ℕ → OrbitSeq} {a : OrbitSeq}
    (shared : SharedPatches M w) (cv : AllFrames a) (cw : ∀ n, AllFrames (w n))
    (patches : M.OrbitPatches a)
    (ae : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => M.atlasLimit (w n) y) atTop (𝓝 (M.atlasLimit a y)))
    (s : ModeSite) {x : C2} (hx : x ∈ modeBall) {z : ℕ → C2} (hz : Tendsto z atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => s.correction (w (φ n)) (z (φ n))) atTop
      (𝓝 (s.correction a x)) := by
  obtain ⟨φ,t,D,mono,ht,dom,reg⟩ := shared (s.point x)
  obtain ⟨C,_,bd⟩ := quantitative_patch
  have sp (n) : SpatialBound (t.correction (w (φ n))) (Real.sqrt (C*D)) :=
    bd M t.i t.o _ _ D dom _ (cw (φ n)) (reg n)
  have lip (n) (p) (hp : p ∈ modeBall) (q) (hq : q ∈ modeBall) :
      dist (t.correction (w (φ n)) p) (t.correction (w (φ n)) q) ≤ Real.sqrt (C*D) * dist p q := by
    rw [dist_eq_norm]
    rw [dist_eq_norm]
    apply (convex_ball (0:C2) (1/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      (fun z hz => ((sp n).1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) _ hq hp
    exact fun z hz => by simpa only [norm_iteratedFDeriv_one] using ((sp n).2 1 (by decide) z hz).1
  have lim := hz.comp mono.tendsto_atTop
  refine ⟨φ,mono,ModeSite.point_limit (w:=w ∘ φ) (z:=z ∘ φ) M cv
    (fun n => cw _) hx ht lim ?_⟩
  have sub := t.correction_ae M cv (w:=w ∘ φ) (fun _ => cw _)
    (ae.mono fun _ h => h.comp mono.tendsto_atTop)
  exact dense_moving_limit (Real.sqrt_nonneg _) lip (t.correction_continuous cv patches) sub ht.2
    ((t.coord_continuous ht).tendsto.comp
      ((s.point_continuous.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp lim))


variable {M : Labels → IndependentMarking}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}
  {u : Labels} {v : ℕ → Labels}

def CorrectionContinuous (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (S : Set Labels) : Prop :=
  ∀ s : ModeSite, ContinuousOn (fun z : Labels × C2 =>
    s.correction (correctionOrbit T z.1) z.2) (S ×ˢ modeBall)

theorem EnergyLipschitz.joint (e : EnergyLipschitz M T S)
    (atlas : ∀ u ∈ S, ∀ v ∈ S, (M u).atlas = (M v).atlas)
    (real : ∀ u ∈ S, ∃ p s, (M u).Realizes p s)
    (all : ∀ u ∈ S, AllFrames (correctionOrbit T u))
    (patches : ∀ u ∈ S, (M u).OrbitPatches (correctionOrbit T u))
    (shared : ∀ u ∈ S, ∀ v : ℕ → Labels, (∀ n, v n ∈ S) →
      SharedPatches (M u) (correctionOrbit T ∘ v)) : CorrectionContinuous T S := by
  intro s z hz
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨ψ,mp,good⟩ := Tendsto.subseq_mem (V:=fun _ => S ×ˢ modeBall)
    (fun _ => self_mem_nhdsWithin) ha
  let v := fun n => (a (ψ n)).1
  have hv (n) : v n ∈ S := (good n).1
  have lim := (ha.mono_right nhdsWithin_le_nhds).comp mp.tendsto_atTop
  obtain ⟨p,b,h⟩ := real _ hz.1
  obtain ⟨φ,mf,ae⟩ := e.subsequence hz.1 hv (continuous_fst.continuousAt.tendsto.comp lim) (fun n => atlas _ hz.1 _ (hv n)) h all
  let w := correctionOrbit T ∘ (v ∘ φ)
  have cv : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => (M z.1).atlasLimit (w n) y)
      atTop (𝓝 ((M z.1).atlasLimit (correctionOrbit T z.1) y)) := by
    filter_upwards [ae] with y hy
    apply hy.congr
    intro n
    unfold atlasLimit
    rw [atlas _ (hv (φ n)) _ hz.1]
    rfl
  obtain ⟨σ,_,tend⟩ := (shared _ hz.1 (v ∘ φ) (fun _ => hv _)).moving (all _ hz.1)
    (fun n => all _ (hv (φ n))) (patches _ hz.1) cv s hz.2 ((continuous_snd.continuousAt.tendsto.comp lim).comp mf.tendsto_atTop)
  exact ⟨ψ ∘ φ ∘ σ,tend⟩

end Ricci5.Kummer.Forms.IndependentMarking

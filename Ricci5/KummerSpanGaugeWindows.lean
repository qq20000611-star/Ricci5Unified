import Ricci5.KummerSpanGaugeRange

/-! # Freezing in representative windows at the transverse scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.SpanGauge

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock Estimate centerAt)
open CapScale (dilate)
open Heart (scale)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}
variable {Q : ℕ → C2}

namespace Family
variable (k : Family w f R Q)
include k

theorem placed : ∀ᶠ i in p, mark f R i ∈ slab 1 := by
  filter_upwards [k.fits] with i a using Weighted.sub _ a.mark

theorem center : ∃ t ∈ Icc (0:ℝ) 1, Tendsto (mark f R) p (𝓝 (t,(0:E))) := by
  obtain ⟨t,u,h⟩ := ultra_compact (p:=p) (u:=fun i => (mark f R i).1) isCompact_Icc
    (show ∀ᶠ i in p, (mark f R i).1 ∈ Icc (0:ℝ) 1 from k.placed)
  exact ⟨t,u,h.prodMk_nhds tendsto_const_nhds⟩

theorem timed (a : t ∈ Icc (0:ℝ) 1) :
    Timed p 1 (time w.toArchive) (start f R) R (t,0) := by
  refine ⟨k.pos,a,?_⟩
  filter_upwards [joint_fst.eventually k.fits,joint_snd.eventually self_mem_nhdsWithin]
    with y h l using h.maps l

theorem bounds (a : t ∈ Icc (0:ℝ) 1) : ∀ᶠ i in p,
    let A := mass w.toArchive (start f R) R (Heart.base f) (t,0) i
    let D := clock L (start f R) R (Heart.base f) (t,0) i
    (f i).mass/8 ≤ A ∧ A ≤ 8*(f i).mass ∧ D ≤ 2*(f i).size ∧ R i ≤ D := by
  filter_upwards [k.fits,k.short] with i h d
  obtain ⟨l,u,v⟩ := Rescaling.small_move (z:=(t,0)) (f:=f i) a (by simp) h d
  refine ⟨l,u,v,?_⟩
  let y := sample (f i) (start f R i) (R i) (t,0) (h.maps a)
  have m : Kummer.Terminal.Close (f i).pin y.pin (R i) := by
    rw [Focus.close]
    constructor
    · change |(f i).u+R i*(0:E) 0-(f i).u| ≤ R i
      simpa using h.pos.le
    change |Reading.start _ (R i) _ + R i^2*t-(f i).t| ≤ _
    rw [abs_le]
    constructor <;> nlinarith [h.left,h.right,mul_nonneg (sq_nonneg (R i)) a.1,
      mul_le_of_le_one_right (sq_nonneg (R i)) a.2]
  change R i ≤ y.size
  linarith [h.pos,y.less,((f i).comparable_extent y m (by linarith [h.pos])).1]

end Family

end Ricci5.SpanGauge

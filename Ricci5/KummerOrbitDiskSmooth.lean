import Ricci5.KummerOrbitModeLtwo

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

set_option synthInstance.maxHeartbeats 500000
local instance instDiskSmoothTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

abbrev diskMeasure (r : ℝ) := windowHaar.restrict (closedBall (0:C2) r)
abbrev DiskLp (r : ℝ) (E : Type) [NormedAddCommGroup E] := Lp E 2 (diskMeasure r)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Labels} {r R : ℝ}

def DiskSmooth (S : Set Labels) (r : ℝ) (f : Labels → C2 → E) : Prop :=
  ∃ X : Labels → DiskLp r E, ContDiffOn ℝ ∞ X S ∧
    ∀ u ∈ S, ∀ᵐ x ∂diskMeasure r, X u x = f u x

variable {f g : Labels → C2 → E} {A : Labels → C2 → E →L[ℝ] F}

theorem DiskSmooth.congr (h : DiskSmooth S r f)
    (eq : ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) r, f u x = g u x) : DiskSmooth S r g := by
  obtain ⟨X,d,e⟩ := h
  refine ⟨X,d,?_⟩
  intro u hu
  filter_upwards [e u hu,ae_restrict_mem measurableSet_closedBall] with x hx mx
  exact hx.trans (eq u hu x mx)

theorem DiskSmooth.add (h : DiskSmooth S r f) (k : DiskSmooth S r g) :
    DiskSmooth S r (fun u x => f u x + g u x) := by
  obtain ⟨X,d,e⟩ := h
  obtain ⟨Y,l,t⟩ := k
  refine ⟨fun u => X u + Y u,d.add l,?_⟩
  intro u hu
  filter_upwards [e u hu,t u hu,Lp.coeFn_add (X u) (Y u)] with x hx hy a
  rw [a,Pi.add_apply,hx,hy]

theorem DiskSmooth.sub (h : DiskSmooth S r f) (k : DiskSmooth S r g) :
    DiskSmooth S r (fun u x => f u x - g u x) := by
  obtain ⟨X,d,e⟩ := h
  obtain ⟨Y,l,t⟩ := k
  refine ⟨fun u => X u - Y u,d.sub l,?_⟩
  intro u hu
  filter_upwards [e u hu,t u hu,Lp.coeFn_sub (X u) (Y u)] with x hx hy a
  rw [a,Pi.sub_apply,hx,hy]

theorem disk_operator (op : IsOpen S)
    (reg : ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) r,
      ContDiffAt ℝ ∞ (fun z : Labels × C2 => A z.1 z.2) (u,x)) :
    ∃ B : Labels → DiskLp r E →L[ℝ] DiskLp r F, ContDiffOn ℝ ∞ B S ∧
      ∀ u ∈ S, ∀ X, ∀ᵐ x ∂diskMeasure r, B u X x = A u x (X x) := by
  classical
  let K := closedBall (0:C2) r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  by_cases h : K.Nonempty
  · let w := fun x => if hx : x ∈ K then (⟨x,hx⟩ : K) else ⟨h.choose,h.choose_spec⟩
    have e (x) (hx : x ∈ K) : (w x).val = x := by simp [w,hx]
    have c : ContinuousOn w K := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact continuousOn_id.congr e
    have hw : AEStronglyMeasurable w (diskMeasure r) := c.aestronglyMeasurable measurableSet_closedBall
    obtain ⟨B,d,hb⟩ := mode_multiply_smooth (f:=fun z : Labels × C2 => A z.1 z.2) op hw reg
    refine ⟨B,d,?_⟩
    intro u hu X
    filter_upwards [hb u hu X,ae_restrict_mem measurableSet_closedBall] with x hx mx
    rw [hx,e x mx]
  · refine ⟨fun _ => 0,contDiffOn_const,?_⟩
    intro u hu X
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx using (h ⟨x,hx⟩).elim

theorem DiskSmooth.apply (h : DiskSmooth S r f) (op : IsOpen S)
    (reg : ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) r,
      ContDiffAt ℝ ∞ (fun z : Labels × C2 => A z.1 z.2) (u,x)) :
    DiskSmooth S r (fun u x => A u x (f u x)) := by
  obtain ⟨X,d,e⟩ := h
  obtain ⟨B,c,hb⟩ := disk_operator op reg
  refine ⟨fun u => B u (X u),c.clm_apply d,?_⟩
  intro u hu
  filter_upwards [e u hu,hb u hu (X u)] with x hx b
  rw [b,hx]



theorem DiskSmooth.restrict (h : DiskSmooth S R f) (hr : r ≤ R) :
    DiskSmooth S r f := by
  obtain ⟨X,d,e⟩ := h
  have le : diskMeasure r ≤ (1:ENNReal) • diskMeasure R := by
    rw [one_smul]
    exact Measure.restrict_mono (closedBall_subset_closedBall hr) le_rfl
  let L : DiskLp R E →L[ℝ] DiskLp r E := Lp.LpToLpOfMeasureLeSMul (by simp) le
  refine ⟨L ∘ X,L.contDiff.comp_contDiffOn d,?_⟩
  intro u hu
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) le (X u),
    ae_restrict_of_ae_restrict_of_subset (closedBall_subset_closedBall hr) (e u hu)] with x hx hy
  exact hx.trans hy

theorem disk_graph_smooth [CompleteSpace E] [CompleteSpace F]
    (op : IsOpen S) {K : Submodule ℝ (E × F)} {X : Labels → E} {Y : Labels → F}
    (cx : ContDiffOn ℝ ∞ X S) (mem : ∀ u ∈ S, (X u,Y u) ∈ K)
    {C : ℝ} (low : ∀ z ∈ K, ‖z.2‖ ≤ C * ‖z.1‖) :
    ContDiffOn ℝ ∞ Y S := by
  let L := ContinuousLinearMap.fst ℝ E F
  let Z := fun u => (X u,Y u)
  have lower (u : Labels) (_ : u ∈ S) (z : E × F) (hz : z ∈ K) :
      ‖z‖ ≤ max 1 C * ‖L z‖ := by
    rw [Prod.norm_def]
    apply max_le
    · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    · exact (low z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have cz : ContDiffOn ℝ ∞ Z S := mode_affine_lift (B:=fun _ => L) op
    (lt_max_of_lt_left one_pos) contDiffOn_const cx (fun _ _ => rfl) 0
    (fun u hu => by rw [sub_zero]; exact mem u hu) lower
  exact cz.snd

end Ricci5.Kummer.Forms.IndependentMarking

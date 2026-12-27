import Ricci5.ShiftedSliceAssembly

/-! Smooth dependence of the assembled coefficients and gauge on
the family and the phase. Only neighbourhood regularity is used. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {A : E → CoordinateMatrix d} {b : E → CoordinateSpace d}

theorem assemble_smooth
    (h : ∀ i j, ContDiffAt ℝ 2 (fun x => A x i j) x)
    (c : ∀ i, ContDiffAt ℝ 2 (fun x => b x i) x) (n : ℝ) (i j : Fin (d+1)) :
    ContDiffAt ℝ 2 (fun y => assemble (A y) (b y) n i j) x := by
  have a (i) : ContDiffAt ℝ 2 (fun y => (A y *ᵥ b y) i) x :=
    ContDiffAt.sum (s:=Finset.univ) (fun k _ => (h i k).mul (c k))
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact contDiffAt_const.add (ContDiffAt.sum (s:=Finset.univ) fun k _ => (a k).mul (c k))
  · exact a _
  · exact a _
  · exact h _ _
end

variable {m : ℕ} {M : MetricFamily d m} {V : GaugeFamily d m}
  {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}

def pairZT (z t : ℝ) : CoordinateSpace 2 := ![z,t]

@[simp] theorem pair_eq (u : CoordinateSpace 2) : pairZT (u 0) (u 1)=u := by
  funext i
  fin_cases i <;> rfl

def spatialState (t : ℝ) (x : CoordinateSpace (d+1)) :
    CoordinateSpace 2 × CoordinateSpace d :=
  (pairZT (x 0) t,tailCov x)

theorem spatial_smooth (t : ℝ) :
    ContDiff ℝ 2 (spatialState (d:=d) t) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_const
  · exact contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

theorem time_smooth (x : CoordinateSpace (d+1)) :
    ContDiff ℝ 2 (fun t => spatialState t x) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_id
  · exact contDiff_const

theorem spatial_insert (u : CoordinateSpace 2) (q : CoordinateSpace d) :
    spatialState (u 1) (insertSlice (u 0) q)=(u,q) := by
  change (pairZT (u 0) (u 1),q)=(u,q)
  rw [pair_eq]

structure FamilyRegular (M : MetricFamily d m) (V : GaugeFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m) (u : CoordinateSpace 2)
    (q : CoordinateSpace d) : Prop where
  positive : ∀ᶠ v in 𝓝 (P u,q), (M v.1 v.2).PosDef
  metric : ∀ i j, ContDiffAt ℝ 2
    (fun v : CoordinateSpace m × CoordinateSpace d => M v.1 v.2 i j) (P u,q)
  fields : ∀ A i, ContDiffAt ℝ 2
    (fun v : CoordinateSpace m × CoordinateSpace d => V A v.1 v.2 i) (P u,q)
  phase : ∀ A, ContDiffAt ℝ 3 (fun w => P w A) u

def relativePoint (P : CoordinateSpace 2 → CoordinateSpace m)
    (w : CoordinateSpace 2 × CoordinateSpace d) := (P w.1,w.2)

theorem FamilyRegular.chart (h : FamilyRegular M V P u q) :
    ContDiffAt ℝ 2 (relativePoint P) (u,q) := by
  have a : ContDiffAt ℝ 2 P u :=
    contDiffAt_pi.mpr fun i => (h.phase i).of_le (by norm_num)
  exact (a.comp _ contDiffAt_fst).prodMk contDiffAt_snd

theorem FamilyRegular.near (h : FamilyRegular M V P u q) :
    ∀ᶠ y in 𝓝 (u,q), FamilyRegular M V P y.1 y.2 := by
  have t := h.chart.continuousAt
  have a := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h.metric i j).eventually (by norm_num)
  have b := eventually_all.mpr fun A => eventually_all.mpr fun i =>
    (h.fields A i).eventually (by norm_num)
  have c := eventually_all.mpr fun A => (h.phase A).eventually (by norm_num)
  have w : ContinuousAt (fun y : CoordinateSpace 2 × CoordinateSpace d => y.1) (u,q) :=
    continuousAt_fst
  filter_upwards [t.eventually (eventually_eventually_nhds.mpr h.positive),
    t.eventually a,t.eventually b,w.eventually c] with y hy hm hv hp
  exact ⟨hy,hm,hv,hp⟩

theorem FamilyRegular.speed (h : FamilyRegular M V P u q) (i : Fin 2) (A : Fin m) :
    ContDiffAt ℝ 2 (fun w => ShiftedSlice.speed P w i A) u :=
  ((h.phase A).fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

theorem FamilyRegular.lift (h : FamilyRegular M V P u q) (a : Fin 2) (k : Fin d) :
    ContDiffAt ℝ 2 (fun w : CoordinateSpace 2 × CoordinateSpace d =>
      pathLift V P w.1 a w.2 k) (u,q) :=
  ContDiffAt.sum (s:=Finset.univ) (fun A _ => ((h.fields A k).comp (f:=relativePoint P) (u,q) h.chart).mul
    ((h.speed a A).comp (f:=Prod.fst) (u,q) contDiffAt_fst))

end Ricci5.LocalMetric.ShiftedSlice

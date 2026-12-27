import Ricci5.ShiftedSliceQuadratic

/-! Identify the linear direction tensors from the actual metric
family and the vertical parameter fields. This does not assume that
the resulting modes already satisfy an elliptic equation. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric)
variable {V : GaugeFamily d m} {K : TensorFamily d m}

abbrev MetricFamily (d m : ℕ) :=
  CoordinateSpace m → CoordinateSpace d → CoordinateMatrix d
variable {M : MetricFamily d m}
variable {F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1)}

def modes (M : MetricFamily d m) (V : GaugeFamily d m) : TensorFamily d m :=
  fun A p q i j => D (fun y => M y q i j) A p -
    lieMetric (M p) (V A p) q i j

theorem lie_germ {a b : CoordinateSpace d → CoordinateMatrix d}
    {f w : CoordinateSpace d → CoordinateSpace d}
    (v : a =ᶠ[𝓝 q] b) (r : f =ᶠ[𝓝 q] w) (i j : Fin d) :
    lieMetric a f q i j = lieMetric b w q i j := by
  apply Finset.sum_congr rfl
  intro k _
  have c : (fun y => a y i j) =ᶠ[𝓝 q] (fun y => b y i j) :=
    v.mono fun _ e => congrArg (fun m => m i j) e
  have l : (fun y => f y k) =ᶠ[𝓝 q] (fun y => w y k) := r.mono fun _ e => congrFun e k
  rw [partial_germ_eq c,partial_germ_eq l,partial_germ_eq l,v.self_of_nhds,r.self_of_nhds]

theorem lie_lift (r : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q)
    (a : Fin 2) (i j : Fin d) :
    lieMetric (M (P u)) (pathLift V P u a) q i j =
      ∑ A, lieMetric (M (P u)) (V A (P u)) q i j * speed P u a A := by
  simp only [lieMetric,path_fibre r]
  simp only [pathLift,Finset.sum_mul,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun k _ => by ring

theorem modes_lift (h : DifferentiableAt ℝ P u)
    (a : ∀ i j, DifferentiableAt ℝ (fun p => M p q i j) (P u))
    (r : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q)
    (b : Fin 2) (i j : Fin d) :
    D (fun v => M (P v) q i j) b u - lieMetric (M (P u)) (pathLift V P u b) q i j =
      pathTensor (modes M V) P u b q i j := by
  rw [path_comp (a i j) h,lie_lift r,← Finset.sum_sub_distrib]
  unfold pathTensor modes
  exact Finset.sum_congr rfl fun A _ => by ring

structure MarkedPoint (F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (M : MetricFamily d m) (V : GaugeFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (q : CoordinateSpace d) : Prop where
  regular : RegularAt (F (u 1)) (insertSlice (u 0) q)
  metric : induced (F (u 1)) (u 0) q=M (P u) q
  shift : restrictedShift (F (u 1)) (u 0) q=pathLift V P u 0 q
  phase : DifferentiableAt ℝ P u
  param : ∀ i j, DifferentiableAt ℝ (fun p => M p q i j) (P u)
  spatial : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q

def Marked (F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (M : MetricFamily d m) (V : GaugeFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (q : CoordinateSpace d) :=
  ∀ᶠ w in 𝓝 (u,q), MarkedPoint F M V P w.1 w.2

theorem Marked.point (H : Marked F M V P u q) : MarkedPoint F M V P u q :=
  H.self_of_nhds

theorem Marked.fibre (H : Marked F M V P u q) :
    ∀ᶠ y in 𝓝 q, Marked F M V P u y := by
  have c : ContinuousAt (fun y => (u,y)) q := by fun_prop
  exact c.eventually (eventually_eventually_nhds.mpr H)

theorem coordLine_center (u : CoordinateSpace 2) (a : Fin 2) :
    coordLine u a (u a)=u := by simp [coordLine]

theorem coordLine_eq (u : CoordinateSpace 2) (a : Fin 2) (x : ℝ) :
    coordLine u a x a=x := by simp [coordLine]

theorem coordLine_other (u : CoordinateSpace 2) {a b : Fin 2} (h : b ≠ a) (x : ℝ) :
    coordLine u a x b=u b := by simp [coordLine,Pi.single_apply,h]

theorem Marked.along (H : Marked F M V P u q) (a : Fin 2) :
    ∀ᶠ r in 𝓝 (u a), Marked F M V P (coordLine u a r) q := by
  have c : ContinuousAt (fun r => (coordLine u a r,q)) (u a) := by
    unfold coordLine
    fun_prop
  have t : Tendsto (fun r => (coordLine u a r,q)) (𝓝 (u a)) (𝓝 (u,q)) := by
    simpa only [coordLine_center] using c.tendsto
  exact t.eventually (eventually_eventually_nhds.mpr H)

end Ricci5.LocalMetric.ShiftedSlice

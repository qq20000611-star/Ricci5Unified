import Ricci5.KummerB2Raise
import Ricci5.KummerBianchiMetricScale
import Ricci5.KummerPhysicalHomogeneity
import Ricci5.KummerRaisedResidual

/-! # The normalized Bianchi equation in the original coordinates -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m} {u v : Ω → Param m → V}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

open Schauder.SecondOrder.Change
open Concentration.Physical (rough_smul)

def cov (M : Marking A Ω m) (w : Ω) (i : ι) := M.s w i • M.read w i

def lap (M : Marking A Ω m) (c : Ω → Param m → ℝ) (w : Ω) (p : Param m) :=
  (c w p)⁻¹ • M.L w p

def Intrinsic (M : Marking A Ω m) (c : Ω → Param m → ℝ) (l : Fin m)
    (w : Ω) (p : Param m) (v : V) :=
  ∀ i x, x ∈ ball (0:X) A.R →
    roughOne (M.fibre c w i p) (M.cov w i v) x =
      bianchi (M.fibre c w i p) (ShiftedSlice.variation (M.fibre c w i) l p) x

def Separated (M : Marking A Ω m) :=
  ∀ w v, (∀ i x, x ∈ ball (0:X) A.R → M.cov w i v x = 0) → v = 0

theorem variation_scale (M : Marking A Ω m) (c : Ω → Param m → ℝ) (l w p i x j k) :
    ShiftedSlice.variation (M.fibre c w i) l p x j k =
      M.s w i^2 * M.changeH c l w p i x j k := by
  have e := congrFun (fderiv_const_smul_field (𝕜:=ℝ)
    (f:=fun q => M.H c w q i x j k) (M.s w i^2)) p
  exact congrArg (fun L : Param m →L[ℝ] ℝ => L (Pi.single l 1)) e

variable [shape : FlatShape]

theorem Scalar.bianchi (b : Scalar U a c) (h : M.SmoothMetric U)
    (l w p) (hp : p ∈ U.dom w) (i x) (hx : x ∈ ball (0:X) A.R) :
    ShiftedSlice.bianchi (M.fibre c w i p) (ShiftedSlice.variation (M.fibre c w i) l p) x =
      M.source l w p i x := by
  have e : ShiftedSlice.variation (M.fibre c w i) l p =
      fun z => M.s w i^2 • M.changeH c l w p i z := by
    funext z
    ext j k
    exact M.variation_scale c l w p i z j k
  rw [e]
  change ShiftedSlice.bianchi (fun z => M.s w i^2 • M.H c w p i z) _ x = _
  rw [bianchi_homothety _ _ _ (sq_pos_of_pos (M.radius _ _))]
  have v : M.changeH c l w p i =ᶠ[𝓝 x]
      fun z => D (c w) l p • M.G w p i z + c w p • M.delta l w p i z := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    ext j k
    exact b.dH h l w p hp i z hz j k
  funext j
  rw [bianchi_germ _ v j]
  exact congrFun (RealGeometry.bianchi_variable_scale (M.regular w p i x hx)
    (h.d_delta w p hp i x hx l) (b.pos w p hp) (D (c w) l p)) j

theorem Scalar.rough (b : Scalar U a c) (M : Marking A Ω m)
    (w p) (hp : p ∈ U.dom w) (i v x) (hx : x ∈ ball (0:X) A.R) :
    roughOne (M.fibre c w i p) (M.cov w i v) x = M.cov w i (M.lap c w p v) x := by
  have e : roughOne (M.G w p i) (M.read w i v) x =
      M.s w i^2 • M.read w i (M.L w p v) x := by
    simpa only [M.fixed,M.scale] using! A.rough (M.idx w p) i v x hx
  have s := M.radius w i
  change roughOne (fun z => M.s w i ^ 2 • c w p • M.G w p i z)
    (M.s w i • M.read w i v) x = _
  rw [rough_smul_metric _ _ _ (sq_pos_of_pos s),rough_smul_metric _ _ _ (b.pos w p hp),
    rough_smul,e]
  simp only [cov,lap,LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_smul]
  congr 1
  field_simp

namespace Correction
variable (B : M.Correction U)

theorem intrinsic (b : Scalar U a c) (h : M.SmoothMetric U)
    (l w p) (hp : p ∈ U.dom w) : M.Intrinsic c l w p (c w p • B.b l w p) := by
  intro i x hx
  rw [b.rough _ _ _ hp _ _ _ hx,b.bianchi h l _ _ hp i x hx,lap,LinearMap.smul_apply,
    map_smul (M.L w p),inv_smul_smul₀ (b.pos _ _ hp).ne']
  exact B.equation l w p hp i x hx

theorem gauge (b : Scalar U a c) (h : M.SmoothMetric U)
    (w p) (hp : p ∈ U.dom w) (i x) (hx : x ∈ ball (0:X) A.R) :
    GaugeEquation (M.fibre c w i) (B.vector w i) p x := by
  intro l j
  have e : lowerField (M.fibre c w i p) (B.vector w i l p) =ᶠ[𝓝 x]
      M.cov w i (c w p • B.b l w p) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [B.lower c w p i l y hy,map_smul]
    rfl
  rw [roughOne_germ _ e,B.intrinsic b h l w p hp i x hx]

end Correction
end Marking
end Ricci5.Kummer.AxialGauge

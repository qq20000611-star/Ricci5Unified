import Ricci5.EguchiHansonLiftedFlux
import Ricci5.EguchiHansonTensorProjection

/-! Smoothness of the full tensor and its covariant first derivative
in the desingularized bolt and angular variables is sufficient. There
is no need to supply a separate flux for each component. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms
variable {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

open AngularForms.FrameJet

def toNormal (a : ℝ) (x : Space4) : Space4 := ![normalS a (x 0),x 1,x 2,x 3]

theorem toNormal_smooth {p : Space4} (m : a<p 0) :
    ContDiffAt ℝ 2 (toNormal a) p := by
  have r : p 0-a≠0 := (sub_pos.mpr m).ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [toNormal,normalS] <;> fun_prop (disch:=assumption)

structure NormalMatrix (a : ℝ) (K : Field) (n : ℕ) where
  val : Field
  smooth : ∀ b k, ContDiff ℝ n (fun z => val z b k)
  agrees : ∀ y∈regularBox a, K (coords y)=val (normalPoint a y)
  phi : ∀ s>0, ∀ t∈Polar, ∀ q∈Az, val (coords (s,t,2*Real.pi,q))=val (coords (s,t,0,q))
  psi : ∀ s>0, ∀ t∈Polar, ∀ p∈Az, val (coords (s,t,p,2*Real.pi))=val (coords (s,t,p,0))

structure NormalTensor (a : ℝ) (T : Field) where
  tensor : NormalMatrix a T 2
  covariant : ∀ i, NormalMatrix a (frameNabla a T i) 1

variable {T : Field}

theorem NormalMatrix.c2 (r : NormalMatrix a T 2) {y : EulerShell} (m : y∈regularBox a) :
    C2 T (coords y) := by
  have c : Continuous euler := by unfold euler; fun_prop
  have g : T=ᶠ[𝓝 (coords y)](r.val ∘ toNormal a) := by
    have e : euler (coords y)∈regularBox a := m
    filter_upwards [c.continuousAt.eventually ((open_box a).mem_nhds e)] with p mp
    have u : coords (euler p)=p := by funext i; fin_cases i <;> rfl
    exact (congrArg T u.symm).trans (r.agrees _ mp)
  intro b k
  have h := (r.smooth b k).contDiffAt.comp (coords y)
    (toNormal_smooth (a:=a) (p:=coords y) m.1)
  exact h.congr_of_eventuallyEq (g.mono fun _ e => congrArg (fun A : Mat4 => A b k) e)

def NormalMatrix.project {n : ℕ} (r : NormalMatrix a T n) (i : Fin 3) (S : Field)
    (e : ∀ y∈regularBox a, component i (T (coords y))=S (coords y)) : NormalMatrix a S n where
  val z := component i (r.val z)
  smooth := component_smooth r.smooth i
  agrees y m := (e y m).symm.trans (congrArg (component i) (r.agrees y m))
  phi s hs t ht q hq := congrArg (component i) (r.phi s hs t ht q hq)
  psi s hs t ht p hp := congrArg (component i) (r.psi s hs t ht p hp)

def NormalTensor.project (r : NormalTensor a (chartTensor a Q)) (ha : 0<a)
    (h : ∀ i, CompactPair a (Q i) (U i) (B i)) (i : Fin 3) :
    NormalTensor a (representative a (Q i)) := by
  let m (j) := r.tensor.project j (representative a (Q j))
    (fun y my => proj_chart ha h (p:=coords y) my j)
  exact ⟨m i,fun k => (r.covariant k).project i _
    (fun y my => proj_derivative ha h my (fun j => (m j).c2 my) k i)⟩

end Ricci5.EguchiHanson.Link

-- trureturing-ref: f63f423f51b01163b5babcd3bb69cccefa128636
import Target
import CornerKernel
import CornerTrace
import EndpointGeometry
import EndpointKernel
import EndpointTrace

open MeasureTheory Set NullConeGravity
open D5.S3.Analytic.Fourier.CauchyCornerTrace
open D5.S3.Analytic.Fourier.CauchyCornerTail
open scoped ComplexConjugate InnerProductSpace

private theorem EndpointKernel.corner (m M : ℝ) :
    cauchyCornerKernel 1 m (some M) true =
      fun x y => tailKernel 1 m (Ioo 0 M) (x, y) := by
  funext x y
  by_cases hx : x ∈ Ioo (0 : ℝ) m <;> by_cases hy : y ∈ Ioo (0 : ℝ) M <;>
    simp [cauchyCornerKernel, cauchyLongInterval, cauchyRectangleKernel, cauchyOnRectangle,
      tailKernel, denom, hx, hy]

private theorem EndpointKernel.first_block {A m M : ℝ} (hs : m + M = A / 4) (x y : ℝ) :
    tailKernel 1 m (Ioo 0 M) (x - M, M - y) =
      cauchyOnRectangle (Ioo M (A / 4)) (Ioo 0 M)
        (fun u v => (1 - Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹) x y := by
  have hx' : x - M ∈ Ioo 0 m ↔ x ∈ Ioo M (A / 4) := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hy' : M - y ∈ Ioo 0 M ↔ y ∈ Ioo 0 M := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hd : denom 1 (x - M) (M - y) = 1 - Complex.I * ((x : ℂ) - (y : ℂ)) := by
    simp only [denom, Complex.ofReal_one, Complex.ofReal_sub]
    ring
  by_cases hx : x ∈ Ioo M (A / 4) <;> by_cases hy : y ∈ Ioo (0 : ℝ) M <;>
    simp [tailKernel, cauchyOnRectangle, hx', hy', hd, hx, hy]

private theorem EndpointKernel.second_block (A M x y : ℝ) :
    conj (cauchyOnRectangle (Ioo M (A / 4)) (Ioo 0 M)
      (fun u v => (1 - Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹) y x) =
      cauchyOnRectangle (Ioo 0 M) (Ioo M (A / 4))
        (fun u v => (1 - Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹) x y := by
  by_cases hx : x ∈ Ioo (0 : ℝ) M <;> by_cases hy : y ∈ Ioo M (A / 4) <;>
    simp [cauchyOnRectangle, hx, hy, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem EndpointKernel.normalization (A m M : ℝ) (hA : 0 < A) (hm : 0 < m)
    (hs : m + M = A / 4) :
    ∃ T C : CauchyCornerOperator,
      cauchyRepresents (cauchyEndpointCutKernel A M) T ∧
        cauchyRepresents (cauchyCornerKernel 1 m (some M) true) C ∧
        cauchyIsTraceClass T ∧ cauchyIsTraceClass C ∧
        cauchyFullTraceNorm T = (4 / A) * cauchyFullTraceNorm C := by
  let K := tailKernel 1 m (Ioo 0 M)
  obtain ⟨hK, hC, _⟩ := cauchy_corner_tail_trace 1 m 0 (Ioo 0 M) zero_lt_one hm.le
    le_rfl measurableSet_Ioo (fun _ hx => hx.1)
  let vol : Measure ℝ := volume
  let C := integralKernelOp vol K hK
  let e := MeasurableEquiv.subRight M
  let d := MeasurableEquiv.subLeft M
  have he : MeasurePreserving e vol vol := measurePreserving_sub_right vol M
  have he' : MeasurePreserving e.symm vol vol := measurePreserving_add_right vol M
  have hd : MeasurePreserving d vol vol := by
    change MeasurePreserving (fun x : ℝ => M - x) vol vol
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left vol M).comp (MeasureTheory.Measure.measurePreserving_neg vol)
  have hd' : MeasurePreserving d.symm vol vol := MeasurePreserving.symm d hd
  let R := K ∘ (e.prodCongr d)
  have hR : MemLp R 2 (vol.prod vol) := hK.comp_measurePreserving (he.prod hd)
  let Y := integralKernelOp vol R hR
  let L : ℝ × ℝ → ℂ := fun p => conj (R (p.2, p.1))
  have hL : MemLp L 2 (vol.prod vol) := KernelSections.memLp_conj_swap vol hR
  have hadj : star Y = integralKernelOp vol L hL :=
    integralKernelOp_adjoint vol R hR
  have hRpoint (x y : ℝ) : R (x, y) =
      cauchyOnRectangle (Ioo M (A / 4)) (Ioo 0 M)
        (fun u v => (1 - Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹) x y :=
    EndpointKernel.first_block hs x y
  have hLpoint (x y : ℝ) : L (x, y) =
      cauchyOnRectangle (Ioo 0 M) (Ioo M (A / 4))
        (fun u v => (1 - Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹) x y := by
    change conj (R (y, x)) = _
    rw [hRpoint, EndpointKernel.second_block]
  obtain ⟨hY, hsums⟩ := EndpointKernel.transport e d he he' hd hd' K hK hR hC
  change cauchyTraceSums (fun f g => ⟪g, Y f⟫_ℂ) =
    cauchyTraceSums (fun f g => ⟪g, C f⟫_ℂ) at hsums
  obtain ⟨hCreg, _⟩ := CornerTrace.norm_formula C hC
  have hYnorm : cauchyFullTraceNorm Y = cauchyFullTraceNorm C := by
    unfold cauchyFullTraceNorm
    rw [hsums]
  obtain ⟨hSum, hSumNorm⟩ := EndpointTrace.off_diagonal Y hY
    (by
      apply EndpointKernel.square_zero R hR M <;> intro x y h <;>
        simp [hRpoint, cauchyOnRectangle, h.not_gt])
  let b : ℂ := ((2 / A : ℝ) : ℂ)
  let T := b • (Y + star Y)
  obtain ⟨hTreg, hTnorm⟩ := CornerTrace.norm_formula T (isTraceClass_smul b hSum)
  refine ⟨T, C, ?_, ?_, hTreg, hCreg, ?_⟩
  · have hrep := EndpointKernel.represents_scaled_add R L hR hL b
    rw [← hadj] at hrep
    change cauchyRepresents _ T at hrep
    convert hrep using 1
    funext x y
    rw [hRpoint, hLpoint]
    by_cases hx : x ∈ Ioo M (A / 4) <;> by_cases hx' : x ∈ Ioo (0 : ℝ) M <;>
      by_cases hy : y ∈ Ioo M (A / 4) <;> by_cases hy' : y ∈ Ioo (0 : ℝ) M <;>
      simp [cauchyEndpointCutKernel, cauchyOnRectangle, b, hx, hx', hy, hy']
  · rw [EndpointKernel.corner]
    exact CornerKernel.represents K hK
  · rw [hTnorm, traceNorm_smul b hSum, hSumNorm, ← (CornerTrace.norm_formula Y hY).2,
      hYnorm, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / A)]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨A₀, hA₀, hgeometry⟩ := EndpointGeometry.select_cut
  refine ⟨A₀, hA₀, ?_⟩
  intro A ell n hA hell hell₁ hn
  obtain ⟨j, hj, hhigh, hlow, hm, hmM⟩ := hgeometry A ell n hA hell hell₁ hn
  refine ⟨j, hj, hhigh, hlow, hm, hmM, EndpointKernel.normalization A _ _ (by linarith) hm ?_⟩
  ring

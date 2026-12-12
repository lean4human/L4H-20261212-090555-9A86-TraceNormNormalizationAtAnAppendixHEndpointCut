import D5.S3.Quantum.Analysis.TraceClass.Dilation

open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace EndpointTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem abs_mul_abs_star (Y : H →L[ℂ] H) (hY : Y * Y = 0) :
    CFC.abs Y * CFC.abs (star Y) = 0 := by
  have hleft : CFC.abs Y = star (Polar.polarFactor Y) * Y :=
    (Polar.star_polarFactor_mul_self Y).symm
  have hright : CFC.abs (star Y) = Y * Polar.polarFactor (star Y) := by
    have h := congrArg star (Polar.star_polarFactor_mul_self (star Y))
    rw [star_mul, star_star, star_star] at h
    change _ = star (CFC.abs (star Y)) at h
    rw [(CFC.abs_nonneg (star Y)).isSelfAdjoint.star_eq] at h
    exact h.symm
  rw [hleft, hright, ← mul_assoc, mul_assoc (star (Polar.polarFactor Y)), hY,
    mul_zero, zero_mul]

theorem off_diagonal (Y : H →L[ℂ] H) (hY : IsTraceClass Y) (hzero : Y * Y = 0) :
    ∃ h : IsTraceClass (Y + star Y), traceNorm (Y + star Y) h = 2 * traceNorm Y hY := by
  have hY' := isTraceClass_star hY
  have h := isTraceClass_add hY hY'
  refine ⟨h, ?_⟩
  have hcross := abs_mul_abs_star Y hzero
  have hcross' := abs_mul_abs_star (star Y) (by simpa only [star_mul, star_zero] using congrArg star hzero)
  rw [star_star] at hcross'
  have habs : CFC.abs (Y + star Y) = CFC.abs Y + CFC.abs (star Y) := by
    change CFC.sqrt (star (Y + star Y) * (Y + star Y)) = _
    apply CFC.sqrt_unique _ (add_nonneg (CFC.abs_nonneg _) (CFC.abs_nonneg _))
    rw [add_mul, mul_add, mul_add, CFC.abs_mul_abs, CFC.abs_mul_abs, hcross, hcross',
      star_star, add_zero, zero_add, star_add, star_star, add_mul, mul_add, mul_add,
      hzero, show star Y * star Y = 0 by simpa only [star_mul, star_zero] using congrArg star hzero,
      add_zero, zero_add, add_comm]
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  rw [traceNorm_eq_of_hilbertBasis h b, habs]
  simp only [add_apply, inner_add_right, Complex.add_re]
  rw [Summable.tsum_add (summable_inner_abs_of_hilbertBasis hY b)
    (summable_inner_abs_of_hilbertBasis hY' b),
    ← traceNorm_eq_of_hilbertBasis hY b, ← traceNorm_eq_of_hilbertBasis hY' b,
    D5.S3.Quantum.Analysis.TraceClass.Dilation.traceNorm_star_eq hY, two_mul]

end EndpointTrace

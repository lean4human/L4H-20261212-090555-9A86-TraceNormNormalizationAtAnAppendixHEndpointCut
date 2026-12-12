import CornerKernel

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace EndpointKernel

private abbrev vol : Measure ℝ := volume
private abbrev H := CauchyCornerHilbert

private def liftIso (e : ℝ ≃ᵐ ℝ) (he : MeasurePreserving e vol vol)
    (he' : MeasurePreserving e.symm vol vol) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving _ he' f, ?_⟩
    change Lp.compMeasurePreserving _ he (Lp.compMeasurePreserving _ he' f) = f
    have hid : (e.symm : ℝ → ℝ) ∘ e = id := funext e.symm_apply_apply
    rw [← Lp.compMeasurePreserving_comp_apply f he' he]
    simp [hid])

private theorem liftIso_ae (e : ℝ ≃ᵐ ℝ) (he : MeasurePreserving e vol vol)
    (he' : MeasurePreserving e.symm vol vol) (f : H) :
    ⇑(liftIso e he he' f) =ᵐ[vol] f ∘ e :=
  Lp.coeFn_compMeasurePreserving f he

theorem transport (e d : ℝ ≃ᵐ ℝ)
    (he : MeasurePreserving e vol vol) (he' : MeasurePreserving e.symm vol vol)
    (hd : MeasurePreserving d vol vol) (hd' : MeasurePreserving d.symm vol vol)
    (K : ℝ × ℝ → ℂ) (hK : MemLp K 2 (vol.prod vol))
    (hK' : MemLp (K ∘ (e.prodCongr d)) 2 (vol.prod vol))
    (hT : IsTraceClass (integralKernelOp vol K hK)) :
    IsTraceClass (integralKernelOp vol (K ∘ (e.prodCongr d)) hK') ∧
    cauchyTraceSums (fun f g => ⟪g, integralKernelOp vol (K ∘ (e.prodCongr d)) hK' f⟫_ℂ) =
      cauchyTraceSums (fun f g => ⟪g, integralKernelOp vol K hK f⟫_ℂ) := by
  let U := liftIso d hd hd'
  let V := liftIso e he he'
  have hpair (f g : H) :
      ⟪V g, integralKernelOp vol (K ∘ (e.prodCongr d)) hK' (U f)⟫_ℂ =
        ⟪g, integralKernelOp vol K hK f⟫_ℂ := by
    rw [integralKernelOp_inner, integralKernelOp_inner]
    calc
      _ = ∫ p : ℝ × ℝ, conj (g (e p.1)) * K (e p.1, d p.2) * f (d p.2) ∂(vol.prod vol) := by
        apply integral_congr_ae
        filter_upwards [quasiMeasurePreserving_fst.ae_eq_comp (liftIso_ae e he he' g),
          quasiMeasurePreserving_snd.ae_eq_comp (liftIso_ae d hd hd' f)] with p hg hf
        change (V g) p.1 = g (e p.1) at hg
        change (U f) p.2 = f (d p.2) at hf
        rw [hg, hf]
        rfl
      _ = _ := (he.prod hd).integral_comp' (f := e.prodCongr d)
        (fun p => conj (g p.1) * K p * f p.2)
  let Y := integralKernelOp vol (K ∘ (e.prodCongr d)) hK'
  let T := integralKernelOp vol K hK
  let left := V.toContinuousLinearEquiv.toContinuousLinearMap
  let right := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hY : Y = left * T * right := by
    ext1 f
    apply ext_inner_left ℂ
    intro g
    change ⟪g, Y f⟫_ℂ = ⟪g, V (T (U.symm f))⟫_ℂ
    calc
      _ = ⟪V (V.symm g), Y (U (U.symm f))⟫_ℂ := by simp
      _ = ⟪V.symm g, T (U.symm f)⟫_ℂ := hpair _ _
      _ = _ := by rw [← V.inner_map_map (V.symm g) (T (U.symm f)), V.apply_symm_apply]
  have hTY : IsTraceClass Y := by
    rw [hY]
    exact isTraceClass_mul_mul hT
  refine ⟨hTY, ?_⟩
  ext q
  constructor
  · rintro ⟨n, u, v, hu, hv, hsum⟩
    refine ⟨n, U.symm ∘ u, V.symm ∘ v, U.symm.toLinearIsometry.orthonormal_comp_iff.mpr hu,
      V.symm.toLinearIsometry.orthonormal_comp_iff.mpr hv, ?_⟩
    simp only [Function.comp_apply, ← hpair, LinearIsometryEquiv.apply_symm_apply]
    exact hsum
  · rintro ⟨n, u, v, hu, hv, hsum⟩
    refine ⟨n, U ∘ u, V ∘ v, U.toLinearIsometry.orthonormal_comp_iff.mpr hu,
      V.toLinearIsometry.orthonormal_comp_iff.mpr hv, ?_⟩
    simpa only [Function.comp_apply, hpair] using hsum

theorem square_zero (K : ℝ × ℝ → ℂ) (hK : MemLp K 2 (vol.prod vol)) (c : ℝ)
    (hr : ∀ x y, x ≤ c → K (x, y) = 0)
    (hl : ∀ x y, c ≤ y → K (x, y) = 0) :
    integralKernelOp vol K hK * integralKernelOp vol K hK = 0 := by
  let Y := integralKernelOp vol K hK
  ext1 f
  apply Lp.ext
  filter_upwards [integralKernelOp_ae vol K hK (Y f), Lp.coeFn_zero ℂ 2 vol] with x hx hxzero
  change Y (Y f) x = (0 : H) x
  rw [hx, hxzero]
  change (∫ y : ℝ, K (x, y) * Y f y) = 0
  rw [← integral_zero (α := ℝ) (μ := vol) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [integralKernelOp_ae vol K hK f] with y hy
  by_cases hyc : c ≤ y
  · rw [hl x y hyc, zero_mul]
  · change Y f y = _ at hy
    rw [hy]
    have hzero : (fun z : ℝ => K (y, z) * f z) = 0 := by
      funext z
      rw [hr y z (le_of_not_ge hyc), zero_mul]
      rfl
    rw [hzero]
    change K (x, y) * (∫ z : ℝ, (0 : ℂ)) = 0
    rw [integral_zero, mul_zero]

theorem represents_scaled_add (K K' : ℝ × ℝ → ℂ)
    (hK : MemLp K 2 (vol.prod vol)) (hK' : MemLp K' 2 (vol.prod vol)) (b : ℂ) :
    cauchyRepresents (fun x y => b * K (x, y) + b * K' (x, y))
      (b • (integralKernelOp vol K hK + integralKernelOp vol K' hK')) := by
  let Y := integralKernelOp vol K hK
  let Y' := integralKernelOp vol K' hK'
  intro f g
  change ⟪g, b • (Y f + Y' f)⟫_ℂ = _
  unfold cauchyKernelPairing
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul b (Y f + Y' f), Lp.coeFn_add (Y f) (Y' f),
    integralKernelOp_ae vol K hK f, integralKernelOp_ae vol K' hK' f,
    KernelSections.kernel_section_memLp vol hK,
    KernelSections.kernel_section_memLp vol hK'] with x hsmul hadd hx hx' hsec hsec'
  rw [RCLike.inner_apply', hsmul]
  change star (g x) * (b * (Y f + Y' f) x) = _
  rw [show (Y f + Y' f) x = Y f x + Y' f x from hadd, hx, hx']
  simp_rw [add_mul, mul_assoc b]
  have hi : Integrable (fun y => b * (K (x, y) * f y)) vol :=
    (hsec.integrable_mul (Lp.memLp f)).const_mul b
  have hi' : Integrable (fun y => b * (K' (x, y) * f y)) vol :=
    (hsec'.integrable_mul (Lp.memLp f)).const_mul b
  rw [integral_add hi hi', integral_const_mul, integral_const_mul, mul_add]

end EndpointKernel

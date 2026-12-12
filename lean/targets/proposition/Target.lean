import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

noncomputable abbrev CauchyCornerHilbert := Lp ℂ 2 (volume : Measure ℝ)

abbrev CauchyCornerOperator := CauchyCornerHilbert →L[ℂ] CauchyCornerHilbert

noncomputable def cauchyKernelPairing (K : ℝ → ℝ → ℂ)
    (f g : CauchyCornerHilbert) : ℂ :=
  ∫ x : ℝ, star (g x) * (∫ y : ℝ, K x y * f y)

def cauchyRepresents (K : ℝ → ℝ → ℂ) (T : CauchyCornerOperator) : Prop :=
  ∀ f g : CauchyCornerHilbert, inner ℂ g (T f) = cauchyKernelPairing K f g

def cauchyTraceSums (pairing : CauchyCornerHilbert → CauchyCornerHilbert → ℂ) : Set ℝ :=
  {r | ∃ (n : ℕ) (input output : Fin n → CauchyCornerHilbert),
    Orthonormal ℂ input ∧ Orthonormal ℂ output ∧
      (∑ j, ‖pairing (input j) (output j)‖) = r}

def cauchyIsTraceClass (T : CauchyCornerOperator) : Prop :=
  BddAbove (cauchyTraceSums (fun f g => inner ℂ g (T f)))

noncomputable def cauchyFullTraceNorm (T : CauchyCornerOperator) : ℝ :=
  sSup (cauchyTraceSums (fun f g => inner ℂ g (T f)))

noncomputable def cauchyOnRectangle (left right : Set ℝ) (K : ℝ → ℝ → ℂ)
    (x y : ℝ) : ℂ :=
  left.indicator (fun u => right.indicator (K u) y) x

noncomputable def cauchyRectangleKernel (a : ℝ) (left right : Set ℝ) : ℝ → ℝ → ℂ :=
  cauchyOnRectangle left right
    (fun u v => ((a : ℂ) - Complex.I * ((u : ℂ) + (v : ℂ)))⁻¹)

def cauchyLongInterval : Option ℝ → Set ℝ
  | some b => Ioo 0 b
  | none => Ioi 0

def cauchyLengthAtLeast (m : ℝ) : Option ℝ → Prop
  | some b => m ≤ b
  | none => True

noncomputable def cauchyCornerKernel (a m : ℝ) (long : Option ℝ)
    (shortOutput : Bool) : ℝ → ℝ → ℂ :=
  if shortOutput then cauchyRectangleKernel a (Ioo 0 m) (cauchyLongInterval long)
  else cauchyRectangleKernel a (cauchyLongInterval long) (Ioo 0 m)

noncomputable def cauchyEndpointEdge (ell : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(j : ℝ) * ell / 2)

noncomputable def cauchyEndpointCutKernel (A c : ℝ) : ℝ → ℝ → ℂ :=
  fun x y =>
    let K : ℝ → ℝ → ℂ := fun u v =>
      ((2 / A : ℝ) : ℂ) * (1 - Complex.I * ((u : ℂ) - (v : ℂ)))⁻¹
    cauchyOnRectangle (Ioo c (A / 4)) (Ioo 0 c) K x y +
      cauchyOnRectangle (Ioo 0 c) (Ioo c (A / 4)) K x y

def wishpool_target_prop : Prop :=
  ∃ A₀ : ℝ, 1 < A₀ ∧
    ∀ (A ell : ℝ) (n : ℕ), A₀ ≤ A → 0 < ell → ell ≤ 1 →
      (n = ⌊(Real.log A - Real.log 2) / ell⌋₊ ∨ n = ⌊Real.log A / ell⌋₊) →
      ∃ j : ℕ, j < n ∧
        (let h := Real.sqrt (Real.log (Real.exp 1 * A) / A)
         let edge := cauchyEndpointEdge ell j
         let m := A * edge ^ 2 / 4
         let M := A * (1 - edge ^ 2) / 4
         10 * h ≤ edge ∧ cauchyEndpointEdge ell (j + 1) < 10 * h ∧
           0 < m ∧ m ≤ M ∧
           ∃ T C : CauchyCornerOperator,
             cauchyRepresents (cauchyEndpointCutKernel A M) T ∧
               cauchyRepresents (cauchyCornerKernel 1 m (some M) true) C ∧
               cauchyIsTraceClass T ∧ cauchyIsTraceClass C ∧
               cauchyFullTraceNorm T = (4 / A) * cauchyFullTraceNorm C)

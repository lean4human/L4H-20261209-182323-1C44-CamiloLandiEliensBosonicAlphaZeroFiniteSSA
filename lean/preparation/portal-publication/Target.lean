import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def BosonicAlphaZeroSSA.symplecticForm (n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun p q =>
    if p.1 = q.1 then
      if p.2 = q.2 then 0 else if p.2 = 0 then 1 else -1
    else 0

def BosonicAlphaZeroSSA.physicalCovariance {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) : Prop :=
  V.IsSymm ∧
    (V.map Complex.ofReal -
      Complex.I • (BosonicAlphaZeroSSA.symplecticForm n).map Complex.ofReal).PosSemidef

def BosonicAlphaZeroSSA.restrictModes {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (X : Finset (Fin n)) :
    Matrix {p : Fin n × Fin 2 // p.1 ∈ X} {p : Fin n × Fin 2 // p.1 ∈ X} ℝ :=
  V.submatrix Subtype.val Subtype.val

noncomputable def BosonicAlphaZeroSSA.symplecticOperator {ι : Type*}
    [Fintype ι] [DecidableEq ι] (V ω : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  CFC.sqrt (V.map Complex.ofReal) * (Complex.I • ω.map Complex.ofReal) *
    CFC.sqrt (V.map Complex.ofReal)

def BosonicAlphaZeroSSA.isMixed {ι : Type*}
    [Fintype ι] [DecidableEq ι] (V ω : Matrix ι ι ℝ) : Prop :=
  ∃ h : (BosonicAlphaZeroSSA.symplecticOperator V ω).IsHermitian,
    ∃ j, 1 < |h.eigenvalues j|

noncomputable def BosonicAlphaZeroSSA.modeEntropy (α ν : ℝ) : ℝ :=
  Real.log (((ν + 1) / 2) ^ α - ((ν - 1) / 2) ^ α) / (α - 1)

noncomputable def BosonicAlphaZeroSSA.entropy {ι : Type*}
    [Fintype ι] [DecidableEq ι] (α : ℝ) (V ω : Matrix ι ι ℝ) : ℝ :=
  if h : (BosonicAlphaZeroSSA.symplecticOperator V ω).IsHermitian then
    (1 / 2 : ℝ) * ∑ j, BosonicAlphaZeroSSA.modeEntropy α |h.eigenvalues j|
  else 0

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ),
    BosonicAlphaZeroSSA.physicalCovariance V →
    ∀ A B C : Finset (Fin n), Disjoint A B → Disjoint A C → Disjoint B C →
      let Vₓ := BosonicAlphaZeroSSA.restrictModes V
      let ωₓ := BosonicAlphaZeroSSA.restrictModes (BosonicAlphaZeroSSA.symplecticForm n)
      BosonicAlphaZeroSSA.isMixed (Vₓ (A ∪ B ∪ C)) (ωₓ (A ∪ B ∪ C)) →
      let S := fun (α : ℝ) (X : Finset (Fin n)) =>
        BosonicAlphaZeroSSA.entropy α (Vₓ X) (ωₓ X)
      ∃ L : ℝ, 0 ≤ L ∧
        Filter.Tendsto
          (fun α => S α (A ∪ B) + S α (B ∪ C) - S α (A ∪ B ∪ C) - S α B)
          (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) (nhds L)

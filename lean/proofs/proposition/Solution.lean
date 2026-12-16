import Target

open Filter Set
open scoped Topology

noncomputable def modeEntropy (α ν : ℝ) : ℝ :=
  Real.log (((ν + 1) / 2) ^ α - ((ν - 1) / 2) ^ α) / (α - 1)

theorem modeEntropy_one {α : ℝ} (hα : 0 < α) : modeEntropy α 1 = 0 := by
  norm_num [modeEntropy, Real.zero_rpow hα.ne']

theorem modeEntropy_no_finite_limit {ν : ℝ} (hν : 1 < ν) (L : ℝ) :
    ¬ Tendsto (fun α => 2 * modeEntropy α ν)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 L) := by
  intro hlim
  let F := nhdsWithin (0 : ℝ) (Ioo 0 1)
  let a : ℝ := (ν + 1) / 2
  let b : ℝ := (ν - 1) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : b < a := by dsimp [a, b]; linarith
  have ha : 0 < a := hb.trans hab
  have hA : Tendsto (fun α : ℝ => a ^ α) F (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (a := a) (b := 0) ha.ne').tendsto.mono_left (show F ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hB : Tendsto (fun α : ℝ => b ^ α) F (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (a := b) (b := 0) hb.ne').tendsto.mono_left (show F ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hzero : Tendsto (fun α : ℝ => a ^ α - b ^ α) F (𝓝 0) := by
    simpa using hA.sub hB
  have hId : Tendsto (fun α : ℝ => α) F (𝓝 0) := nhdsWithin_le_nhds
  have hFactor : Tendsto (fun α : ℝ => (α - 1) / 2) F (𝓝 (-1 / 2)) := by
    simpa using (hId.sub tendsto_const_nhds).div_const 2
  have hExp : Tendsto (fun α : ℝ => Real.exp (((α - 1) / 2) * (2 * modeEntropy α ν)))
        F (𝓝 (Real.exp ((-1 / 2) * L))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hFactor.mul hlim)
  have hEventually : ∀ᶠ α in F, α ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hEq : (fun α : ℝ => Real.exp (((α - 1) / 2) * (2 * modeEntropy α ν)))
      =ᶠ[F] (fun α : ℝ => a ^ α - b ^ α) := by
    filter_upwards [hEventually] with α hα
    have hpos : 0 < a ^ α - b ^ α := sub_pos.mpr (Real.rpow_lt_rpow hb.le hab hα.1)
    change 0 < α ∧ α < 1 at hα
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα.2.ne
    rw [modeEntropy]
    change Real.exp (((α - 1) / 2) * (2 * (Real.log (a ^ α - b ^ α) / (α - 1)))) =
      a ^ α - b ^ α
    rw [show (α - 1) / 2 * (2 * (Real.log (a ^ α - b ^ α) / (α - 1))) =
        Real.log (a ^ α - b ^ α) by field_simp]
    exact Real.exp_log hpos
  have hnontrivial : NeBot F := by
    dsimp [F]
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique (hExp.congr' hEq) hzero)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

abbrev Phase := Fin 3 × Fin 2

def sigma (m : Fin 3) : ℝ := if m = 1 then 4 else 1

noncomputable def covarianceWeight (m : Fin 3) : ℝ := if m = 1 then 4 else 17 / 8

def linked (p q : Fin 3) : Bool := (p == 0 && q == 2) || (p == 2 && q == 0)

noncomputable def squeeze : Matrix Phase Phase ℝ := fun p q =>
  if p.2 ≠ q.2 then 0 else
  if p.1 = q.1 then (if p.1 = 1 then 1 else 5 / 4) else
  if linked p.1 q.1 then (if p.2 = 0 then 3 / 4 else -3 / 4) else 0

noncomputable def exampleCovariance : Matrix Phase Phase ℝ := fun p q =>
  if p.2 ≠ q.2 then 0 else
  if p.1 = q.1 then covarianceWeight p.1 else
  if linked p.1 q.1 then (if p.2 = 0 then 15 / 8 else -15 / 8) else 0

def omega : Matrix Phase Phase ℝ := fun p q =>
  if p.1 = q.1 then if p.2 = q.2 then 0 else if p.2 = 0 then 1 else -1
  else 0

def iOmega : Matrix Phase Phase ℂ := Complex.I • omega.map Complex.ofReal

noncomputable def thermal : Matrix Phase Phase ℂ :=
  diagonal (fun p => (sigma p.1 : ℂ))

noncomputable def squeezeC : Matrix Phase Phase ℂ := squeeze.map Complex.ofReal

theorem squeezeC_hermitian : squeezeC.IsHermitian := by
  ext ⟨m, i⟩ ⟨n, j⟩
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [squeezeC, squeeze, linked, Matrix.conjTranspose_apply]

theorem exampleCovariance_symm : exampleCovariance.IsSymm := by
  ext ⟨m, i⟩ ⟨n, j⟩
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [exampleCovariance, covarianceWeight, linked, Matrix.transpose_apply]

theorem exampleCovariance_factored : exampleCovariance.map Complex.ofReal =
    squeezeC * thermal * squeezeC := by
  ext ⟨m, i⟩ ⟨n, j⟩
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [exampleCovariance, covarianceWeight, linked, squeezeC, squeeze, thermal,
      sigma, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.diagonal_apply]

theorem preserves_iOmega : squeezeC * iOmega * squeezeC = iOmega := by
  ext ⟨m, i⟩ ⟨n, j⟩
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [iOmega, omega, squeezeC, squeeze, linked, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

theorem thermal_nonneg : 0 ≤ thermal := by
  rw [Matrix.nonneg_iff_posSemidef, thermal, Matrix.posSemidef_diagonal_iff]
  intro i
  rcases i with ⟨m, q⟩
  fin_cases m <;> norm_num [sigma, Complex.le_def]

theorem iOmega_hermitian : iOmega.IsHermitian := by
  ext ⟨m, i⟩ ⟨n, j⟩
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    norm_num [iOmega, omega, Matrix.conjTranspose_apply, Complex.conj_I]

theorem thermal_iOmega_nonneg : (thermal - iOmega).PosSemidef := by
  let gram : Matrix Phase Phase ℂ := 1 - iOmega
  let excess : Matrix Phase Phase ℂ := diagonal (fun p => (sigma p.1 : ℂ) - 1)
  have hEx : excess.PosSemidef := by
    dsimp [excess]
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rcases i with ⟨m, q⟩
    fin_cases m <;> norm_num [sigma, Complex.le_def]
  have hG : (gramᴴ * gram).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self gram
  have hG' : ((1 / 2 : ℝ) • (gramᴴ * gram)).PosSemidef := hG.smul (by norm_num)
  have hEq : thermal - iOmega = (1 / 2 : ℝ) • (gramᴴ * gram) + excess := by
    ext ⟨m, i⟩ ⟨n, j⟩
    fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
      norm_num [gram, excess, iOmega, omega, thermal, sigma, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Complex.conj_I,
        Complex.real_smul, Complex.I_mul_I] <;>
      ring
  rw [hEq]
  exact hG'.add hEx

theorem covariance_phys_aux : (exampleCovariance.map Complex.ofReal - iOmega).PosSemidef := by
  have h := thermal_iOmega_nonneg.conjTranspose_mul_mul_same squeezeC
  rw [squeezeC_hermitian.eq, mul_sub, sub_mul, preserves_iOmega,
    ← exampleCovariance_factored] at h
  exact h

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def jBlock (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I * t; -(Complex.I * t), 0]

def signedWeight (t : ℝ) (q : Fin 2) : ℝ := if q = 0 then t else -t

def changeBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, -Complex.I; 1, 1]

noncomputable def changeBasisInv : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![-Complex.I, 1; Complex.I, 1]

theorem changeBasis_left_inv : changeBasisInv * changeBasis = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [changeBasis, changeBasisInv, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem jBlock_diagonal (t : ℝ) : changeBasis * diagonal (fun q => (signedWeight t q : ℂ)) *
    changeBasisInv = jBlock t := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [changeBasis, changeBasisInv, jBlock, signedWeight, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two, Complex.I_mul_I] <;>
    ring_nf

theorem charpoly_jBlocks {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    (blockDiagonal (fun i => jBlock (w i))).charpoly =
      (diagonal (fun q : Fin 2 × ι => (signedWeight (w q.2) q.1 : ℂ))).charpoly := by
  have hInv : blockDiagonal (fun _ : ι => changeBasisInv) *
      blockDiagonal (fun _ : ι => changeBasis) = 1 := by
    rw [← Matrix.blockDiagonal_mul]
    simp only [changeBasis_left_inv]
    exact Matrix.blockDiagonal_one
  have hEq : blockDiagonal (fun i => jBlock (w i)) =
      blockDiagonal (fun _ : ι => changeBasis) *
      diagonal (fun q : Fin 2 × ι => (signedWeight (w q.2) q.1 : ℂ)) *
      blockDiagonal (fun _ : ι => changeBasisInv) := by
    rw [← Matrix.blockDiagonal_diagonal (fun (i : ι) q => (signedWeight (w i) q : ℂ)),
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun i => (jBlock_diagonal (w i)).symm)
  rw [hEq, Matrix.charpoly_mul_comm, ← mul_assoc, hInv, one_mul]

theorem eigenvalues_multiset_of_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (d : κ → ℝ) (h : M.charpoly = (diagonal (fun k => (d k : ℂ))).charpoly) :
    Finset.univ.val.map hM.eigenvalues = Finset.univ.val.map d := by
  have hd : (diagonal (fun k => (d k : ℂ))).charpoly.roots =
      Finset.univ.val.map (fun k => (d k : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      simp
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero (d k : ℂ)
  have hrs := hM.roots_charpoly_eq_eigenvalues
  rw [h, hd] at hrs
  simpa [Multiset.map_map, Function.comp_def] using
    (congrArg (Multiset.map Complex.re) hrs).symm

theorem cfc_sandwich_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V J : Matrix ι ι ℂ} (hV : 0 ≤ V) :
    (CFC.sqrt V * J * CFC.sqrt V).charpoly = (J * V).charpoly := by
  rw [Matrix.charpoly_mul_comm (CFC.sqrt V * J), ← mul_assoc]
  rw [Matrix.charpoly_mul_comm (CFC.sqrt V * CFC.sqrt V), CFC.sqrt_mul_sqrt_self V hV]

theorem cfc_sandwich_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) {J : Matrix ι ι ℂ} (hJ : J.IsHermitian) :
    (CFC.sqrt V * J * CFC.sqrt V).IsHermitian := by
  have hs : (CFC.sqrt V).IsHermitian :=
    (CFC.sqrt_nonneg V).posSemidef.isHermitian
  simpa only [hs.eq] using Matrix.isHermitian_mul_mul_conjTranspose (CFC.sqrt V) hJ

abbrev CutPhase (X : Finset (Fin 3)) := {p : Phase // p.1 ∈ X}
abbrev CutModes (X : Finset (Fin 3)) := {m : Fin 3 // m ∈ X}

noncomputable def cutV (X : Finset (Fin 3)) : Matrix (CutPhase X) (CutPhase X) ℝ :=
  BosonicAlphaZeroSSA.restrictModes exampleCovariance X

def cutOmega (X : Finset (Fin 3)) : Matrix (CutPhase X) (CutPhase X) ℝ :=
  BosonicAlphaZeroSSA.restrictModes omega X

def cutJ (X : Finset (Fin 3)) : Matrix (CutPhase X) (CutPhase X) ℂ :=
  Complex.I • (cutOmega X).map Complex.ofReal

def cutOrder (X : Finset (Fin 3)) : CutPhase X ≃ Fin 2 × CutModes X where
  toFun p := (p.1.2, ⟨p.1.1, p.2⟩)
  invFun q := ⟨(q.2.1, q.1), q.2.2⟩
  left_inv := by rintro ⟨⟨a, b⟩, h⟩; rfl
  right_inv := by rintro ⟨a, b, h⟩; rfl

def fullOrder (X : Finset (Fin 3)) (h : X = Finset.univ) : Phase ≃ CutPhase X where
  toFun p := ⟨p, by simp [h]⟩
  invFun := Subtype.val
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

noncomputable def cutSymplectic (X : Finset (Fin 3)) :=
  BosonicAlphaZeroSSA.symplecticOperator (cutV X) (cutOmega X)

theorem exampleCovariance_nonneg : 0 ≤ exampleCovariance.map Complex.ofReal := by
  rw [Matrix.nonneg_iff_posSemidef, exampleCovariance_factored]
  simpa only [squeezeC_hermitian.eq] using
    thermal_nonneg.posSemidef.mul_mul_conjTranspose_same squeezeC

theorem cutV_nonneg (X : Finset (Fin 3)) : 0 ≤ (cutV X).map Complex.ofReal := by
  rw [Matrix.nonneg_iff_posSemidef]
  exact exampleCovariance_nonneg.posSemidef.submatrix Subtype.val

theorem cutJ_hermitian (X : Finset (Fin 3)) : (cutJ X).IsHermitian :=
  iOmega_hermitian.submatrix Subtype.val

theorem cutSymplectic_hermitian (X : Finset (Fin 3)) : (cutSymplectic X).IsHermitian :=
  cfc_sandwich_hermitian _ (cutJ_hermitian X)

theorem cutCharpoly (X : Finset (Fin 3)) :
    (cutSymplectic X).charpoly = (cutJ X * (cutV X).map Complex.ofReal).charpoly :=
  cfc_sandwich_charpoly (cutV_nonneg X)

theorem cutDiagonal (X : Finset (Fin 3)) (hSep : 0 ∉ X ∨ 2 ∉ X) :
    (cutV X).map Complex.ofReal =
      diagonal (fun p : CutPhase X => (covarianceWeight p.1.1 : ℂ)) := by
  ext ⟨⟨m, i⟩, hm⟩ ⟨⟨n, j⟩, hn⟩
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
    simp_all [cutV, BosonicAlphaZeroSSA.restrictModes, exampleCovariance, linked] <;>
    rcases hSep with hSep | hSep <;> exact hSep (by assumption)

theorem scaledCutCharpoly (X : Finset (Fin 3)) (w : Fin 3 → ℝ) :
    (cutJ X * diagonal (fun p : CutPhase X => (w p.1.1 : ℂ))).charpoly =
      (diagonal (fun q : Fin 2 × CutModes X =>
        (signedWeight (w q.2.1) q.1 : ℂ))).charpoly := by
  rw [← Matrix.charpoly_reindex (cutOrder X)]
  have hb : reindex (cutOrder X) (cutOrder X)
      (cutJ X * diagonal (fun p : CutPhase X => (w p.1.1 : ℂ))) =
        blockDiagonal (fun q : CutModes X => jBlock (w q.1)) := by
    ext ⟨i, ⟨m, hm⟩⟩ ⟨j, ⟨n, hn⟩⟩
    by_cases hmn : m = n
    · subst n
      fin_cases i <;> fin_cases j <;>
        simp [cutOrder, cutJ, cutOmega, BosonicAlphaZeroSSA.restrictModes, omega,
          Matrix.blockDiagonal, Matrix.mul_diagonal, jBlock]
    · have hsub : (⟨m, hm⟩ : CutModes X) ≠ ⟨n, hn⟩ := by
        intro heq
        exact hmn (congrArg Subtype.val heq)
      simp [cutOrder, cutJ, cutOmega, BosonicAlphaZeroSSA.restrictModes, omega,
        Matrix.blockDiagonal, Matrix.mul_diagonal, hmn, hsub]
  rw [hb, charpoly_jBlocks]

theorem fullScaled (X : Finset (Fin 3)) (hX : X = Finset.univ) :
    (cutJ X * (cutV X).map Complex.ofReal).charpoly =
      (cutJ X * diagonal (fun p : CutPhase X => (sigma p.1.1 : ℂ))).charpoly := by
  let e := fullOrder X hX
  have h1 : cutJ X * (cutV X).map Complex.ofReal =
      reindex e e (iOmega * exampleCovariance.map Complex.ofReal) := by
    rw [show cutJ X = reindex e e iOmega by rfl,
      show (cutV X).map Complex.ofReal = reindex e e (exampleCovariance.map Complex.ofReal) by rfl]
    exact (Matrix.reindexRingEquiv ℂ e).map_mul _ _ |>.symm
  have h2 : cutJ X * diagonal (fun p : CutPhase X => (sigma p.1.1 : ℂ)) =
      reindex e e (iOmega * thermal) := by
    rw [show cutJ X = reindex e e iOmega by rfl,
      show diagonal (fun p : CutPhase X => (sigma p.1.1 : ℂ)) = reindex e e thermal by
        ext p q
        simp [Matrix.reindex_apply, thermal, Matrix.diagonal_apply, e, fullOrder, Subtype.ext_iff]]
    exact (Matrix.reindexRingEquiv ℂ e).map_mul _ _ |>.symm
  rw [h1, h2, Matrix.charpoly_reindex, Matrix.charpoly_reindex,
    exampleCovariance_factored, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, preserves_iOmega]

theorem cutEntropies (X : Finset (Fin 3)) (w : Fin 3 → ℝ)
    (h : (cutSymplectic X).charpoly =
      (diagonal (fun q : Fin 2 × CutModes X => (signedWeight (w q.2.1) q.1 : ℂ))).charpoly)
    (hw : ∀ m, 0 ≤ w m) (α : ℝ) :
    BosonicAlphaZeroSSA.entropy α (cutV X) (cutOmega X) =
      ∑ m ∈ X, BosonicAlphaZeroSSA.modeEntropy α (w m) := by
  have hm := eigenvalues_multiset_of_charpoly (cutSymplectic_hermitian X) _ h
  have hs := congrArg (fun xs : Multiset ℝ =>
    (xs.map (fun x => BosonicAlphaZeroSSA.modeEntropy α |x|)).sum) hm
  have hs' :
      (∑ j, BosonicAlphaZeroSSA.modeEntropy α |(cutSymplectic_hermitian X).eigenvalues j|) =
      ∑ q : Fin 2 × CutModes X, BosonicAlphaZeroSSA.modeEntropy α
        |signedWeight (w q.2.1) q.1| := by
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using hs
  have hsign (m : CutModes X) (q : Fin 2) :
      |signedWeight (w m.1) q| = w m.1 := by
    fin_cases q <;> simp [signedWeight, abs_of_nonneg (hw _)]
  have hHerm : (BosonicAlphaZeroSSA.symplecticOperator (cutV X) (cutOmega X)).IsHermitian :=
    cutSymplectic_hermitian X
  unfold BosonicAlphaZeroSSA.entropy
  rw [dite_eq_left hHerm]
  change (1 / 2 : ℝ) *
    (∑ j, BosonicAlphaZeroSSA.modeEntropy α |(cutSymplectic_hermitian X).eigenvalues j|) = _
  rw [hs', Fintype.sum_prod_type]
  simp_rw [hsign]
  rw [Fin.sum_univ_two]
  simp only [Finset.univ_eq_attach]
  have hsum :
      (∑ x ∈ X.attach, BosonicAlphaZeroSSA.modeEntropy α (w x.1)) =
        ∑ m ∈ X, BosonicAlphaZeroSSA.modeEntropy α (w m) :=
    Finset.sum_attach X (fun m => BosonicAlphaZeroSSA.modeEntropy α (w m))
  rw [hsum]
  ring

theorem cutMixed (X : Finset (Fin 3)) (hX : X = Finset.univ) :
    BosonicAlphaZeroSSA.isMixed (cutV X) (cutOmega X) := by
  have hc := (cutCharpoly X).trans ((fullScaled X hX).trans (scaledCutCharpoly X sigma))
  have hm := eigenvalues_multiset_of_charpoly (cutSymplectic_hermitian X) _ hc
  have h4 : (4 : ℝ) ∈ Finset.univ.val.map (cutSymplectic_hermitian X).eigenvalues := by
    rw [hm, Multiset.mem_map]
    exact ⟨(0, ⟨1, by simp [hX]⟩), by simp, by simp [signedWeight, sigma]⟩
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp h4
  refine ⟨cutSymplectic_hermitian X, j, ?_⟩
  change 1 < |(cutSymplectic_hermitian X).eigenvalues j|
  rw [hj]
  norm_num

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let A : Finset (Fin 3) := {0}
  let B : Finset (Fin 3) := {1}
  let C : Finset (Fin 3) := {2}
  have hX : A ∪ B ∪ C = Finset.univ := by decide
  have hPhysical : BosonicAlphaZeroSSA.physicalCovariance exampleCovariance :=
    ⟨exampleCovariance_symm, covariance_phys_aux⟩
  obtain ⟨L, _, hlim⟩ := h 3 exampleCovariance hPhysical A B C
    (by decide) (by decide) (by decide) (cutMixed _ hX)
  have hSmall (X : Finset (Fin 3)) (hSep : 0 ∉ X ∨ 2 ∉ X) (α : ℝ) :=
    cutEntropies X covarianceWeight
      ((cutCharpoly X).trans ((congrArg Matrix.charpoly (congrArg (fun V => cutJ X * V)
        (cutDiagonal X hSep))).trans (scaledCutCharpoly X covarianceWeight)))
      (fun m => by unfold covarianceWeight; split <;> norm_num) α
  have hFull (α : ℝ) := cutEntropies _ sigma
      ((cutCharpoly _).trans ((fullScaled _ hX).trans (scaledCutCharpoly _ sigma)))
      (fun m => by unfold sigma; split <;> norm_num) α
  apply modeEntropy_no_finite_limit (ν := 17 / 8) (by norm_num) L
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioo 0 1)] with α hα
  change
    BosonicAlphaZeroSSA.entropy α (cutV (A ∪ B)) (cutOmega (A ∪ B)) +
    BosonicAlphaZeroSSA.entropy α (cutV (B ∪ C)) (cutOmega (B ∪ C)) -
    BosonicAlphaZeroSSA.entropy α (cutV (A ∪ B ∪ C)) (cutOmega (A ∪ B ∪ C)) -
    BosonicAlphaZeroSSA.entropy α (cutV B) (cutOmega B) = 2 * modeEntropy α (17 / 8)
  rw [hSmall (A ∪ B) (by decide), hSmall (B ∪ C) (by decide), hFull,
    hSmall B (by decide)]
  have hOne : BosonicAlphaZeroSSA.modeEntropy α 1 = 0 := modeEntropy_one hα.1
  simp [A, B, C, sigma, covarianceWeight, Finset.insert_union, Finset.sum_insert, hOne,
    show BosonicAlphaZeroSSA.modeEntropy α (17 / 8) = modeEntropy α (17 / 8) from rfl]
  ring

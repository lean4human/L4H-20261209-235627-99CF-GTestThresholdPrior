import Mathlib

open scoped BigOperators Matrix

noncomputable local instance GTestThresholdPrior.propDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

abbrev GTestThresholdPrior.Word (n d : ℕ) := Fin n → Fin d

abbrev GTestThresholdPrior.Operator (n d : ℕ) :=
  Matrix (GTestThresholdPrior.Word n d) (GTestThresholdPrior.Word n d) ℂ

private local instance GTestThresholdPrior.wordAction (n d : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (GTestThresholdPrior.Word n d) :=
  arrowAction

/-- All rearrangements of the reference word, with the subgroup action by position. -/
abbrev GTestThresholdPrior.WordOrbit {n d : ℕ} (w : GTestThresholdPrior.Word n d) :=
  ↥(MulAction.orbit (Equiv.Perm (Fin n)) w)

noncomputable def GTestThresholdPrior.wordCount {n d : ℕ}
    (w : GTestThresholdPrior.Word n d) : ℕ :=
  Fintype.card (GTestThresholdPrior.WordOrbit w)

noncomputable def GTestThresholdPrior.orbitCount {n d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (w : GTestThresholdPrior.Word n d) : ℕ :=
  Fintype.card (MulAction.orbitRel.Quotient G (GTestThresholdPrior.WordOrbit w))

noncomputable def GTestThresholdPrior.permutationMatrix {n d : ℕ} :
    Equiv.Perm (Fin n) →* GTestThresholdPrior.Operator n d :=
  (Matrix.permMatrixHom (n := GTestThresholdPrior.Word n d) (R := ℂ)).comp
    (MulAction.toPermHom (Equiv.Perm (Fin n)) (GTestThresholdPrior.Word n d))

noncomputable def GTestThresholdPrior.wordKet {n d : ℕ}
    (w : GTestThresholdPrior.Word n d) : GTestThresholdPrior.Word n d → ℂ :=
  Pi.single w 1

noncomputable def GTestThresholdPrior.tensorPower {d : ℕ} (n : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) : GTestThresholdPrior.Operator n d :=
  fun x y => ∏ j : Fin n, A (x j) (y j)

noncomputable def GTestThresholdPrior.repeatedKet {d : ℕ} (n : ℕ)
    (φ : Fin d → ℂ) : GTestThresholdPrior.Word n d → ℂ :=
  fun x => ∏ j : Fin n, φ (x j)

noncomputable def GTestThresholdPrior.equalState {d : ℕ} (n : ℕ)
    (φ : Fin d → ℂ) : GTestThresholdPrior.Operator n d :=
  Matrix.vecMulVec (GTestThresholdPrior.repeatedKet n φ)
    (star (GTestThresholdPrior.repeatedKet n φ))

/-- The G-test's equal outcome effect, given by equation (62). -/
noncomputable def GTestThresholdPrior.equalEffect {n d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) : GTestThresholdPrior.Operator n d :=
  Finset.expect Finset.univ
    (fun g : G => GTestThresholdPrior.permutationMatrix (d := d) (g : Equiv.Perm (Fin n)))

/-- The position average of the unequal input at a fixed common unitary. -/
noncomputable def GTestThresholdPrior.unequalState {n d : ℕ}
    (w : GTestThresholdPrior.Word n d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    GTestThresholdPrior.Operator n d :=
  let T := GTestThresholdPrior.tensorPower n (U : Matrix (Fin d) (Fin d) ℂ)
  let ket := GTestThresholdPrior.wordKet w
  Finset.expect Finset.univ (fun π : Equiv.Perm (Fin n) =>
    GTestThresholdPrior.permutationMatrix (d := d) π *
      (T * Matrix.vecMulVec ket (star ket) * T.conjTranspose) *
      GTestThresholdPrior.permutationMatrix (d := d) (π⁻¹))

noncomputable def GTestThresholdPrior.completeness {n d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (φ : Fin d → ℂ) : ℝ :=
  RCLike.re (Matrix.trace (GTestThresholdPrior.equalEffect G * GTestThresholdPrior.equalState n φ))

noncomputable def GTestThresholdPrior.soundnessError {n d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (w : GTestThresholdPrior.Word n d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  RCLike.re (Matrix.trace (GTestThresholdPrior.equalEffect G * GTestThresholdPrior.unequalState w U))

noncomputable def GTestThresholdPrior.success {n d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (w : GTestThresholdPrior.Word n d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (φ : Fin d → ℂ) (p : ℝ) : ℝ :=
  AffineMap.lineMap (1 - GTestThresholdPrior.soundnessError G w U)
    (GTestThresholdPrior.completeness G φ) p

noncomputable def GTestThresholdPrior.threshold {n d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (w : GTestThresholdPrior.Word n d) : ℝ :=
  let O : ℝ := GTestThresholdPrior.orbitCount G w
  O / ((GTestThresholdPrior.wordCount w : ℝ) + O)

/-- The orbit-count threshold comparison and the G-test's false acceptance probability. -/
def wishpool_target_prop : Prop :=
  ∀ (n d : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (w : GTestThresholdPrior.Word n d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (φ : Fin d → ℂ) (p : ℝ),
    (∃ i j : Fin n, w i ≠ w j) →
    star φ ⬝ᵥ φ = (1 : ℂ) →
    p ∈ Set.Icc (0 : ℝ) 1 →
    (((GTestThresholdPrior.success G w U φ p > 1 - p) ↔
        p > GTestThresholdPrior.threshold G w) ∧
      ((GTestThresholdPrior.success G w U φ p = 1 - p) ↔
        p = GTestThresholdPrior.threshold G w)) ∧
    Matrix.trace (GTestThresholdPrior.equalEffect G * GTestThresholdPrior.unequalState w U) =
      (GTestThresholdPrior.orbitCount G w : ℂ) / (GTestThresholdPrior.wordCount w : ℂ)

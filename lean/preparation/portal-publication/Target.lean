import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.NatCard

open scoped Nat

private def orbitSizedSubsets (G : Type*) (k : ℕ) := {s : Finset G // s.card = k}

private def orbitTranslation {G : Type*} [Group G] (g h : G) : G ≃ G :=
  (Equiv.mulLeft g).trans (Equiv.mulRight h)

private instance orbitSubsetAction {G : Type*} [Group G] (k : ℕ) :
    MulAction (G × G) (orbitSizedSubsets G k) where
  smul p s := ⟨s.val.map (orbitTranslation p.1 p.2⁻¹).toEmbedding, by simp [s.property]⟩
  one_smul s := by
    apply Subtype.ext
    change s.val.map (orbitTranslation 1 1⁻¹).toEmbedding = s.val
    ext x
    simp [orbitTranslation]
  mul_smul p q s := by
    apply Subtype.ext
    change s.val.map (orbitTranslation (p.1 * q.1) (p.2 * q.2)⁻¹).toEmbedding =
      (s.val.map (orbitTranslation q.1 q.2⁻¹).toEmbedding).map
        (orbitTranslation p.1 p.2⁻¹).toEmbedding
    rw [Finset.map_map]
    congr 1
    ext x
    simp [orbitTranslation, mul_assoc]

/-- The number of two-sided translation orbits of `k`-subsets of the symmetric group. -/
noncomputable def BouthatTripathiProblem2.orbitCount (n k : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient
    (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (orbitSizedSubsets (Equiv.Perm (Fin n)) k))

/-- The integer floor index of Corollary 1.2. -/
noncomputable def BouthatTripathiProblem2.floorIndex (n : ℕ) (x : ℝ) : ℤ :=
  ⌊(n ! : ℝ) / 2 + x * Real.sqrt ((n ! : ℝ) / 4)⌋

/-- The central binomial count divided by the square of the group cardinality. -/
noncomputable def BouthatTripathiProblem2.normalization (n : ℕ) : ℝ :=
  (Nat.choose (n !) (n ! / 2) : ℝ) / (n ! : ℝ) ^ 2

/-- The orbit profile of Corollary 1.2, extended by zero off the one-based index range. -/
noncomputable def BouthatTripathiProblem2.profile (n : ℕ) (x : ℝ) : ℝ :=
  let k := BouthatTripathiProblem2.floorIndex n x
  if 1 ≤ k ∧ k ≤ (n ! : ℤ)
  then (BouthatTripathiProblem2.orbitCount n k.toNat : ℝ) /
    BouthatTripathiProblem2.normalization n
  else 0

/-- Global log-concavity of the nonnegative orbit profile at a given `n`. -/
def BouthatTripathiProblem2.logConcave (n : ℕ) : Prop :=
  ∀ x y t : ℝ, 0 < t → t < 1 →
    BouthatTripathiProblem2.profile n x ^ (1 - t) * BouthatTripathiProblem2.profile n y ^ t ≤
      BouthatTripathiProblem2.profile n ((1 - t) * x + t * y)

/-- The existence assertion in Bouthat–Tripathi, Problem 2. -/
def wishpool_target_prop : Prop :=
  ∃ N : ℤ, ∀ n : ℕ, N ≤ (n : ℤ) → BouthatTripathiProblem2.logConcave n

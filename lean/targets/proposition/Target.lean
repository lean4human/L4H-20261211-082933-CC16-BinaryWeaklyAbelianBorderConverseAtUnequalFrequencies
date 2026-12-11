import Mathlib

def wishpool_target_prop : Prop :=
  ∀ w : ℕ → Fin 2,
    let countOne : ℕ → ℕ → ℕ := fun start length =>
      Finset.sum (Finset.range length) (fun offset =>
        if w (start + offset) = (1 : Fin 2) then 1 else 0)
    let height : ℕ → ℚ := fun n => 2 * (countOne 0 n : ℚ) - (n : ℚ)
    let boundedUnequalPeriodicity : Prop :=
      ∃ (cut : ℕ → ℕ) (blockBound : ℕ),
        let blockLength : ℕ → ℕ := fun i => cut (i + 1) - cut i
        let blockOnes : ℕ → ℕ := fun i => countOne (cut i) (blockLength i)
        (∀ i, cut i < cut (i + 1) ∧ blockLength i ≤ blockBound) ∧
        (∀ i j, blockOnes i * blockLength j = blockOnes j * blockLength i) ∧
        2 * blockOnes 0 ≠ blockLength 0
    let boundedStripVisits : Prop :=
      ∃ (slope lower upper : ℚ) (lowerGap upperGap : ℕ),
        (∀ n : ℕ, slope * (n : ℚ) + lower ≤ height n ∧
          height n ≤ slope * (n : ℚ) + upper) ∧
        (∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ i ≤ n + lowerGap ∧
          height i = slope * (i : ℚ) + lower) ∧
        (∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ j ≤ n + upperGap ∧
          height j = slope * (j : ℚ) + upper)
    boundedUnequalPeriodicity → boundedStripVisits →
      ∃ lengthBound : ℕ, ∀ start length : ℕ, lengthBound < length →
        ∃ prefixLength suffixLength : ℕ,
          0 < prefixLength ∧ prefixLength < length ∧
          0 < suffixLength ∧ suffixLength < length ∧
          countOne start prefixLength * suffixLength =
            countOne (start + (length - suffixLength)) suffixLength * prefixLength

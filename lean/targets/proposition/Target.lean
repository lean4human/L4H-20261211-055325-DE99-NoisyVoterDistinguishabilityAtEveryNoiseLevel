import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

inductive NoisyVoterObservationInput (V : Type)
  | initial : V → NoisyVoterObservationInput V
  | fresh : ℕ → V → NoisyVoterObservationInput V
  | refresh : ℕ → V → NoisyVoterObservationInput V
  | choice : ℕ → V → NoisyVoterObservationInput V

abbrev noisyVoterObservationValue {V : Type} (G : SimpleGraph V) :
    NoisyVoterObservationInput V → Type
  | .initial _ => Bool
  | .fresh _ _ => Bool
  | .refresh _ _ => Bool
  | .choice _ v => ↥(G.neighborSet v)

private instance noisyVoterObservationNeighborMeasurable {V : Type}
    (G : SimpleGraph V) (v : V) : MeasurableSpace ↥(G.neighborSet v) := ⊤

private instance noisyVoterObservationMeasurable {V : Type} (G : SimpleGraph V) :
    (i : NoisyVoterObservationInput V) → MeasurableSpace (noisyVoterObservationValue G i)
  | .initial _ => Bool.instMeasurableSpace
  | .fresh _ _ => Bool.instMeasurableSpace
  | .refresh _ _ => Bool.instMeasurableSpace
  | .choice _ v => noisyVoterObservationNeighborMeasurable G v

private instance noisyVoterObservationSingleton {V : Type} (G : SimpleGraph V) :
    (i : NoisyVoterObservationInput V) → MeasurableSingletonClass (noisyVoterObservationValue G i)
  | .initial _ => Bool.instMeasurableSingletonClass
  | .fresh _ _ => Bool.instMeasurableSingletonClass
  | .refresh _ _ => Bool.instMeasurableSingletonClass
  | .choice _ v => by
      change @MeasurableSingletonClass (G.neighborSet v) ⊤
      infer_instance

def wishpool_target_prop : Prop := by
  classical
  let acceptanceProbability (V : Type) (G : SimpleGraph V)
      (locallyFinite : G.LocallyFinite) (hasNeighbor : ∀ v, ∃ w, G.Adj v w)
      (u : V) (ε : unitInterval) (t : ℕ) (test : (Fin (t + 1) → Bool) → Bool) : ℝ≥0∞ := by
    letI : G.LocallyFinite := locallyFinite
    let fair : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let laws : (i : NoisyVoterObservationInput V) →
        {μ : Measure (noisyVoterObservationValue G i) // IsProbabilityMeasure μ} := fun
      | .initial _ => ⟨bernoulliMeasure true false fair, instIsProbabilityMeasureBernoulliMeasure⟩
      | .fresh _ _ => ⟨bernoulliMeasure true false fair, instIsProbabilityMeasureBernoulliMeasure⟩
      | .refresh _ _ => ⟨bernoulliMeasure true false ε, instIsProbabilityMeasureBernoulliMeasure⟩
      | .choice _ v => by
          letI : Nonempty (G.neighborSet v) := ⟨⟨(hasNeighbor v).choose, (hasNeighbor v).choose_spec⟩⟩
          let α := G.neighborSet v
          let uniform : PMF α := PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _))
          exact ⟨uniform.toMeasure, by infer_instance⟩
    let marginal (i : NoisyVoterObservationInput V) := (laws i).val
    letI : ∀ i, IsProbabilityMeasure (marginal i) := fun i => (laws i).property
    let Ω := (i : NoisyVoterObservationInput V) → noisyVoterObservationValue G i
    let opinion : ℕ → V → Ω → Bool :=
      Nat.rec (motive := fun _ => V → Ω → Bool) (fun v x => x (.initial v)) (fun t previous v x =>
        if x (.refresh (t + 1) v) then x (.fresh (t + 1) v)
        else previous (x (.choice (t + 1) v)).val x)
    exact (Measure.infinitePi marginal) {x : Ω | test (fun i => opinion i.val u x) = true}
  exact
    ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (locallyFinite₁ : G₁.LocallyFinite) (locallyFinite₂ : G₂.LocallyFinite),
      G₁.Connected → G₂.Connected →
      ∀ (hasNeighbor₁ : ∀ v, ∃ w, G₁.Adj v w) (hasNeighbor₂ : ∀ v, ∃ w, G₂.Adj v w)
        (u₁ : V₁) (u₂ : V₂),
        let distinguishable (ε : unitInterval) : Prop :=
          ∃ test : (t : ℕ) → (Fin (t + 1) → Bool) → Bool,
            Tendsto (fun t => acceptanceProbability V₁ G₁ locallyFinite₁ hasNeighbor₁ u₁ ε t (test t))
              atTop (𝓝 1) ∧
            Tendsto (fun t => acceptanceProbability V₂ G₂ locallyFinite₂ hasNeighbor₂ u₂ ε t (test t))
              atTop (𝓝 0)
        (∃ ε : unitInterval, 0 < (ε : ℝ) ∧ (ε : ℝ) < 1 ∧ distinguishable ε) →
          ∀ ε : unitInterval, 0 < (ε : ℝ) → (ε : ℝ) < 1 → distinguishable ε

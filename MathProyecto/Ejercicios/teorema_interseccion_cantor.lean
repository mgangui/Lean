import Mathlib

open Metric Set Filter Topology

theorem cantor_interseccion {E : Type*} [MetricSpace E] [CompleteSpace E]
    (A : ℕ → Set E)
    (hcerr : ∀ n, IsClosed (A n))
    (hacot : ∀ n, Bornology.IsBounded (A n))
    (hne   : ∀ n, (A n).Nonempty)
    (hmono : ∀ n, A (n + 1) ⊆ A n)
    (hdiam : Tendsto (fun n => Metric.diam (A n)) atTop (𝓝 0)) :
    ∃! x, x ∈ ⋂ n, A n := by
  have hanti : Antitone A := antitone_nat_of_succ_le hmono
  -- Existencia
  have hex : (⋂ n, A n).Nonempty := by
    apply IsComplete.nonempty_iInter_of_nonempty_biInter
      (hcerr 0).isComplete hcerr hacot _ hdiam
    intro N
    refine (hne N).mono ?_
    intro x hx
    simp only [mem_iInter]
    intro n hn
    exact hanti hn hx
  obtain ⟨x, hx⟩ := hex
  -- Unicidad
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hxy : ∀ n, dist y x ≤ Metric.diam (A n) := fun n =>
    dist_le_diam_of_mem (hacot n) (mem_iInter.1 hy n) (mem_iInter.1 hx n)
  have h0 : dist y x ≤ 0 := ge_of_tendsto' hdiam hxy
  exact dist_le_zero.1 h0

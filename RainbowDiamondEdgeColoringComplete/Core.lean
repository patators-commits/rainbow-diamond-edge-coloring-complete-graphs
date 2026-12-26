module

public import RainbowDiamondEdgeColoringComplete.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

namespace Matboy

variable {V : Type*}

/-- Лемма 1: в полном графе любые два ребра конфликтуют. -/
theorem top_dConflict [DecidableEq V] (e f : Sym2 V)
    (he : e ∈ (⊤ : SimpleGraph V).edgeSet) (hf : f ∈ (⊤ : SimpleGraph V).edgeSet) :
    DConflict (⊤ : SimpleGraph V) e f := by
  obtain ⟨⟨p, q⟩, hp⟩ := Quot.exists_rep e
  obtain ⟨⟨r, t⟩, hr⟩ := Quot.exists_rep f
  have e_eq : e = s(p, q) := hp.symm
  have f_eq : f = s(r, t) := hr.symm
  subst e_eq
  subst f_eq
  have hpq : p ≠ q := by simpa using he
  have hrt : r ≠ t := by simpa using hf
  rcases Classical.em (∃ v : V, v ∈ s(p, q) ∧ v ∈ s(r, t)) with hshare | hshare
  · exact Or.inl hshare
  · right
    have hpr : p ≠ r := fun h => hshare ⟨p, by simp, by simp [h]⟩
    have hpt : p ≠ t := fun h => hshare ⟨p, by simp, by simp [h]⟩
    have hqr : q ≠ r := fun h => hshare ⟨q, by simp, by simp [h]⟩
    have hqt : q ≠ t := fun h => hshare ⟨q, by simp, by simp [h]⟩
    have h1 : (⊤ : SimpleGraph V).Adj p r := by simpa using hpr
    have h2 : (⊤ : SimpleGraph V).Adj p q := by simpa using hpq
    have h3 : (⊤ : SimpleGraph V).Adj r q := by simpa using hqr.symm
    have h4 : (⊤ : SimpleGraph V).Adj p t := by simpa using hpt
    have h5 : (⊤ : SimpleGraph V).Adj r t := by simpa using hrt
    exact ⟨p, r, q, t, h1, h2, h3, h4, h5, hqt, rfl, rfl⟩

/-- Лемма 2: D-раскраска полного графа — это ровно инъективная раскраска рёбер. -/
theorem isDColoring_top_iff [DecidableEq V] {k : ℕ}
    (c : (⊤ : SimpleGraph V).edgeSet → Fin k) :
    IsDColoring (⊤ : SimpleGraph V) c ↔ Function.Injective c := by
  constructor
  · intro hc e f hef
    by_contra hne
    exact hc e f hne (top_dConflict e.1 f.1 e.2 f.2) hef
  · intro hinj e f hne _ hcef
    exact hne (hinj hcef)

/-- Лемма 3: инъективная раскраска рёбер — D-раскраска любого графа. -/
theorem exists_dColoring_of_card_le (G : SimpleGraph V) [Fintype G.edgeSet] {k : ℕ}
    (hk : Fintype.card G.edgeSet ≤ k) : ∃ c : G.edgeSet → Fin k, IsDColoring G c := by
  refine ⟨fun e => Fin.castLE hk (Fintype.equivFin G.edgeSet e), ?_⟩
  intro e f hne _ hc
  apply hne
  apply (Fintype.equivFin G.edgeSet).injective
  apply Fin.ext
  have h := congrArg Fin.val hc
  first
    | exact h
    | simpa using h

/-- Лемма 4: любая D-раскраска полного графа использует не меньше `|E|` цветов. -/
theorem card_le_of_dColoring_top [Fintype V] [DecidableEq V] {k : ℕ}
    (c : (⊤ : SimpleGraph V).edgeSet → Fin k) (hc : IsDColoring (⊤ : SimpleGraph V) c) :
    Fintype.card (⊤ : SimpleGraph V).edgeSet ≤ k := by
  have hinj : Function.Injective c := (isDColoring_top_iff c).mp hc
  have h := Fintype.card_le_of_injective c hinj
  rwa [Fintype.card_fin] at h

/-- Лемма 5: степень вершины полного графа. -/
theorem top_degree_eq [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  first
    | exact SimpleGraph.complete_graph_degree v
    | (simp; done)
    | (have hN : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
         ext w
         rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
         constructor
         · intro h
           exact ⟨fun hw => (by simpa using h : v ≠ w) hw.symm, Finset.mem_univ w⟩
         · intro h
           have hvw : v ≠ w := fun hw => h.1 hw.symm
           simpa using hvw
       rw [← SimpleGraph.card_neighborFinset_eq_degree, hN,
         Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])

/-- Лемма 6: `Δ(K_n) = n - 1` (включая `n = 0`). -/
theorem maxDegree_top_eq [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).maxDegree = Fintype.card V - 1 := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    exact (top_degree_eq v).le
  · by_cases h0 : Fintype.card V = 0
    · omega
    · obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
      rw [← top_degree_eq v]
      apply SimpleGraph.degree_le_maxDegree

/-- Лемма 7: число рёбер полного графа равно `C(n, 2)`. -/
theorem card_edgeSet_top [Fintype V] [DecidableEq V] :
    Fintype.card (⊤ : SimpleGraph V).edgeSet = (Fintype.card V).choose 2 := by
  first
    | (rw [← SimpleGraph.edgeFinset_card]
       exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two)
    | (rw [← Set.toFinset_card]
       exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two)
    | (simp; done)

/-- Арифметика: `C((n-1)+1, 2) = C(n, 2)` для всех `n`, включая `n = 0`. -/
theorem choose_pred_succ (n : ℕ) : (n - 1 + 1).choose 2 = n.choose 2 := by
  cases n with
  | zero =>
    first
      | rfl
      | decide
  | succ m =>
    have h : m + 1 - 1 + 1 = m + 1 := by omega
    rw [h]

/-- **Главная теорема (точность P):** `χ'_D(K_n) = C(Δ+1, 2)` для любого конечного `V`.
Существует D-раскраска в `C(Δ+1,2)` цветов, и меньшего числа цветов не хватает. -/
theorem dChromatic_top_exact [Fintype V] [DecidableEq V] :
    DColorable (⊤ : SimpleGraph V) (((⊤ : SimpleGraph V).maxDegree + 1).choose 2) ∧
    ∀ k : ℕ, DColorable (⊤ : SimpleGraph V) k →
      ((⊤ : SimpleGraph V).maxDegree + 1).choose 2 ≤ k := by
  have hB : ((⊤ : SimpleGraph V).maxDegree + 1).choose 2 =
      Fintype.card (⊤ : SimpleGraph V).edgeSet := by
    rw [maxDegree_top_eq, choose_pred_succ, card_edgeSet_top]
  rw [hB]
  refine ⟨exists_dColoring_of_card_le (⊤ : SimpleGraph V) le_rfl, ?_⟩
  rintro k ⟨c, hc⟩
  exact card_le_of_dColoring_top c hc

end Matboy

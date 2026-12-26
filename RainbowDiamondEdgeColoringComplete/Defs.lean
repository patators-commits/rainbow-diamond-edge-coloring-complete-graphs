module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

namespace Matboy

variable {V : Type*}

/-- Конфликт двух рёбер: общая вершина или противоположные стороны ромба. -/
def DConflict (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  (∃ v : V, v ∈ e ∧ v ∈ f) ∨
  ∃ a b x y : V, G.Adj a b ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y ∧ x ≠ y ∧
    e = s(a, x) ∧ f = s(b, y)

/-- D-раскраска: различные конфликтующие рёбра получают различные цвета. -/
def IsDColoring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → DConflict G e.1 f.1 → c e ≠ c f

/-- `G` допускает D-раскраску в `k` цветов. -/
def DColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin k, IsDColoring G c

end Matboy

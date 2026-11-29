module

public import ClaudesCyclesEven.HoRule
public import ClaudesCyclesEven.Circuits

@[expose] public section

namespace ClaudesCycles.Ho

/-- Within a return fiber we compare the section index, row, and position
on the horizontal run, in that order. -/
structure Key where
  sectionIndex : ℤ
  row : ℤ
  offset : ℤ

def earlier (a b : Key) : Prop :=
  a.sectionIndex < b.sectionIndex ∨
    (a.sectionIndex = b.sectionIndex ∧
      (a.row < b.row ∨ (a.row = b.row ∧ a.offset < b.offset)))

theorem earlier_trans {a b c : Key} : earlier a b → earlier b c → earlier a c := by
  unfold earlier
  omega

theorem earlier_irrefl (a : Key) : ¬ earlier a a := by simp [earlier]

open Certificate

/-- The outer index orders section points. Each excursion is ordered first by
its row and then along its horizontal runs, with a correction at the wrap. -/
def key0 (h x y : ℤ) : Key := ⟨pLabel0 h x y, y, pOffset0 h x y⟩
def key1 (h x y : ℤ) : Key := ⟨0, y, pOffset1 h x y⟩
def key2 (h x y : ℤ) : Key := ⟨pLabel2 h x y, y, pOffset2 h x y⟩

end ClaudesCycles.Ho

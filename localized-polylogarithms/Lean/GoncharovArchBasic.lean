import Mathlib

/-! # Coordinates at one embedding for each infinite place -/
noncomputable section
namespace GoncharovArch

abbrev Ambient (F : Type) [Field F] := NumberField.InfinitePlace F → ℂ

def emb (F : Type) [Field F] (x : F) : Ambient F := fun σ => σ.embedding x

end GoncharovArch
#print axioms GoncharovArch.emb

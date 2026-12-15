import DirectSymbol
import PeriodCriterion

/-!
# Integral joint images for the recursive Zagier symbols

At each weight we take the integral span of the simultaneous boundary
and period values at all nondegenerate arguments. The kernel of the
first projection is therefore the integral group of primitive classes.
The first boundary uses the exterior square of the multiplicative group.
-/
noncomputable section
open NumberField
open scoped TensorProduct Classical
namespace ZagierIntegral
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 3200

variable (F : Type) [Field F]

abbrev Args := {a : F // a ≠ 0 ∧ a ≠ 1}
abbrev Reg (j : ℕ) := PeriodCriterion.Place F (j+2) → ℝ
abbrev Values := ∀ j : ℕ, F → Reg F j
abbrev logZ := DirectSymbol.logValue (AddMonoidHom.id (Additive Fˣ))

def bot (a : F) : ⋀[ℤ]^2 (Additive Fˣ) :=
  exteriorPower.ιMulti ℤ 2 ![logZ F (1-a),logZ F a]

structure Packet (j : ℕ) where
  D : Type
  [addD : AddCommGroup D]
  B : Type
  [addB : AddCommGroup B]
  δ : B →+ D
  π : B →+ Reg F j
  s : F → B
  inj : ∀ b, δ b = 0 → π b = 0 → b = 0

attribute [instance] Packet.addD Packet.addB

section Build
variable {F} {Y : Type} [AddCommGroup Y] {j : ℕ} (d : F → Y) (p : F → Reg F j)

def joint := Finsupp.linearCombination ℤ (fun a : Args F => (d a.val,p a.val))

def build : Packet F j where
  D := Y
  B := LinearMap.range (joint d p)
  δ := ((LinearMap.fst ℤ Y (Reg F j)).domRestrict (LinearMap.range (joint d p))).toAddMonoidHom
  π := ((LinearMap.snd ℤ Y (Reg F j)).domRestrict (LinearMap.range (joint d p))).toAddMonoidHom
  s a := if ha : a ≠ 0 ∧ a ≠ 1 then
    (joint d p).rangeRestrict (Finsupp.single ⟨a,ha⟩ 1) else 0
  inj _ hd hp := Subtype.ext (Prod.ext hd hp)

theorem build_δ (a : F) (ha : a ≠ 0 ∧ a ≠ 1) :
    (build d p).δ ((build d p).s a) = d a := by
  simp [build,ha,joint,Finsupp.linearCombination_single]

theorem build_π (a : F) (ha : a ≠ 0 ∧ a ≠ 1) :
    (build d p).π ((build d p).s a) = p a := by
  simp [build,ha,joint,Finsupp.linearCombination_single]

end Build

variable (v : Values F)

/-- The index j denotes weight j+2. -/
def data : ∀ j, Packet F j
  | 0 => build (bot F) (v 0)
  | j+1 => build (fun a => (data j).s a ⊗ₜ[ℤ] logZ F a) (v (j+1))

abbrev D (j : ℕ) := (data F v j).D
abbrev B (j : ℕ) := (data F v j).B
abbrev δ (j : ℕ) : B F v j →+ D F v j := (data F v j).δ
abbrev π (j : ℕ) : B F v j →+ Reg F j := (data F v j).π
abbrev s (j : ℕ) : F → B F v j := (data F v j).s

def raw : ∀ j, F → D F v j
  | 0 => bot F
  | j+1 => fun a => s F v j a ⊗ₜ[ℤ] logZ F a

theorem inj (j : ℕ) (b : B F v j) : δ F v j b = 0 → π F v j b = 0 → b = 0 :=
  (data F v j).inj b

theorem δ_symbol (j : ℕ) (a : F) (ha : a ≠ 0 ∧ a ≠ 1) :
    δ F v j (s F v j a) = raw F v j a := by
  cases j with
  | zero => exact build_δ (bot F) (v 0) a ha
  | succ j => exact build_δ (fun x => s F v j x ⊗ₜ[ℤ] logZ F x) (v (j+1)) a ha

theorem π_symbol (j : ℕ) (a : F) (ha : a ≠ 0 ∧ a ≠ 1) :
    π F v j (s F v j a) = v j a := by
  cases j with
  | zero => exact build_π (bot F) (v 0) a ha
  | succ j => exact build_π (fun x => s F v j x ⊗ₜ[ℤ] logZ F x) (v (j+1)) a ha

theorem δ_two (a : F) (ha : a ≠ 0 ∧ a ≠ 1) :
    δ F v 0 (s F v 0 a) = bot F a := δ_symbol F v 0 a ha

theorem δ_succ (j : ℕ) (a : F) (ha : a ≠ 0 ∧ a ≠ 1) :
    δ F v (j+1) (s F v (j+1) a) = s F v j a ⊗ₜ[ℤ] logZ F a :=
  δ_symbol F v (j+1) a ha

end ZagierIntegral
#print axioms ZagierIntegral.inj
#print axioms ZagierIntegral.δ_symbol
#print axioms ZagierIntegral.π_symbol
#print axioms ZagierIntegral.δ_two
#print axioms ZagierIntegral.δ_succ

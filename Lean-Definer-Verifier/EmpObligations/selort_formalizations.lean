/-!
  Formalization of:
    Syntactic Entailment Logical Order Realization Theorem (SELORT)
    Author: Joshua Christopher Ryan (doi:10.5281/zenodo.21095281)

  Canonical Realization Chain:
    ⌈ Γ ⊢ ⇝ ⊨_p ⇝ T ⌉
    ⌈ ⊢ φ₁, φ₂, ..., φₙ = ψ ⇝ ⊨_p ψ ⇝ T ψ ⌉

  (Pure Core Lean 4 — zero external dependencies)
-/

namespace JCRIN.SELORT

/-! ### Step 0: Object-language Formulas and Premise Context Γ -/

inductive Formula where
  | atom : String → Formula
  | and  : Formula → Formula → Formula
  | imp  : Formula → Formula → Formula
  | bot  : Formula
  deriving DecidableEq, Repr

abbrev Context := List Formula

/-! ### Step 1 (⊢): Syntactic Entailment via Finite Proof Witnesses
       Introduction and Elimination Rules establish chronological syntax first. -/

inductive Proof : Context → Formula → Type where
  | assume      {Γ : Context} {φ : Formula} (h : φ ∈ Γ) : Proof Γ φ
  | andIntro    {Γ : Context} {φ ψ : Formula} (hp : Proof Γ φ) (hq : Proof Γ ψ) : Proof Γ (.and φ ψ)
  | andElimL    {Γ : Context} {φ ψ : Formula} (hpq : Proof Γ (.and φ ψ)) : Proof Γ φ
  | andElimR    {Γ : Context} {φ ψ : Formula} (hpq : Proof Γ (.and φ ψ)) : Proof Γ ψ
  | impIntro    {Γ : Context} {φ ψ : Formula} (h : Proof (φ :: Γ) ψ) : Proof Γ (.imp φ ψ)
  | modusPonens {Γ : Context} {φ ψ : Formula} (hpq : Proof Γ (.imp φ ψ)) (hp : Proof Γ φ) : Proof Γ ψ

/-- Step 1 Predicate: Syntactic entailment (Γ ⊢ φ) holds iff a finite derivation exists -/
def SyntacticEntailment (Γ : Context) (φ : Formula) : Prop :=
  Nonempty (Proof Γ φ)

notation:25 Γ " ⊢ " φ => SyntacticEntailment Γ φ

/-! ### Step 2 (⇝ ⊨_p): Internal Realization Map & Proof-Derived Semantic Entailment
       Semantic entailment is constituted strictly AFTER syntactic entailment. -/

structure RealizationWitness (Γ : Context) (φ : Formula) where
  witness : Proof Γ φ

/-- Realization map (⇝) takes a syntactic proof witness to internal semantic judgment -/
def realize {Γ : Context} {φ : Formula} (d : Proof Γ φ) : RealizationWitness Γ φ :=
  ⟨d⟩

/-- Step 2 Predicate: Proof-derived semantic entailment (Γ ⊨_p φ) -/
def SemanticEntailment (Γ : Context) (φ : Formula) : Prop :=
  Nonempty (RealizationWitness Γ φ)

notation:25 Γ " ⊨_p " φ => SemanticEntailment Γ φ

/-- Strict ordering theorem (Step 1 → Step 2): syntactic entailment realizes semantic entailment -/
theorem syntactic_realizes_semantic {Γ : Context} {φ : Formula} :
    (Γ ⊢ φ) → (Γ ⊨_p φ) := by
  intro ⟨d⟩
  exact ⟨realize d⟩

/-! ### Step 3 (⇝ T): Realized Truth Emerges Only After Full Sequencing -/

/-- Step 3 Predicate: Truth (T) is realized solely through verified syntactic-semantic sequencing -/
def RealizedTruth (Γ : Context) (φ : Formula) : Prop :=
  (Γ ⊢ φ) ∧ (Γ ⊨_p φ)

/-- Master SELORT Theorem: ⌈ Γ ⊢ ψ ⇝ ⊨_p ψ ⇝ T ψ ⌉ -/
theorem selort_realization_chain {Γ : Context} {ψ : Formula} (h_syn : Γ ⊢ ψ) :
    (Γ ⊨_p ψ) ∧ RealizedTruth Γ ψ := by
  have h_sem : Γ ⊨_p ψ := syntactic_realizes_semantic h_syn
  exact ⟨h_sem, ⟨h_syn, h_sem⟩⟩

/-! ### Rejection & Unidirectionality Rules
       1. No semantic entailment or truth without prior syntactic derivation.
       2. Unprovable claims from empty premises cannot skip to truth. -/

theorem rejection_no_semantic_without_proof {Γ : Context} {φ : Formula} :
    (Γ ⊨_p φ) → (Γ ⊢ φ) := by
  intro ⟨w⟩
  exact ⟨w.witness⟩

theorem rejection_no_truth_without_proof {Γ : Context} {φ : Formula} :
    RealizedTruth Γ φ → (Γ ⊢ φ) := by
  intro h
  exact h.1

/-! ### Worked Example from SELORT Rules:
       Γ = ["A ∧ B", "A"]  ⊢  ψ = "B"  ⇝  ⊨_p "B"  ⇝  T "B" -/

def A : Formula := .atom "A"
def B : Formula := .atom "B"
def Γ_example : Context := [.and A B, A]

def witness_B : Proof Γ_example B :=
  Proof.andElimR (Proof.assume (List.Mem.head _))

theorem example_syntactic_entailment : Γ_example ⊢ B :=
  ⟨witness_B⟩

theorem example_selort_verified :
    (Γ_example ⊨_p B) ∧ RealizedTruth Γ_example B :=
  selort_realization_chain example_syntactic_entailment

end JCRIN.SELORT

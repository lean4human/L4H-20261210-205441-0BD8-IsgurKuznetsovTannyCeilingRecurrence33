import Mathlib

/-- One summand is specified by an integer shift and a list of natural lags. -/
abbrev IsgurCeilingTerm := ℤ × List ℕ

def isgurCeilingOuterIndex (R : ℤ → ℤ) (n : ℤ) (term : IsgurCeilingTerm) : ℤ :=
  n - term.1 - (term.2.map fun lag => R (n - (lag : ℤ))).sum

def isgurCeilingRhs (terms : List IsgurCeilingTerm) (additiveOffset : ℤ) (R : ℤ → ℤ)
    (n : ℤ) : ℤ :=
  (terms.map fun term => R (isgurCeilingOuterIndex R n term)).sum + additiveOffset

/-- Every index used by a recursive step must be positive and strictly earlier. -/
def isgurCeilingLegalAt (terms : List IsgurCeilingTerm) (R : ℤ → ℤ) (n : ℤ) : Prop :=
  ∀ term ∈ terms,
    (∀ lag ∈ term.2, 0 < n - (lag : ℤ) ∧ n - (lag : ℤ) < n) ∧
    (0 < isgurCeilingOuterIndex R n term ∧ isgurCeilingOuterIndex R n term < n)

def isgurCeilingFollows (terms : List IsgurCeilingTerm) (additiveOffset : ℤ)
    (initial : List ℤ) (R : ℤ → ℤ) : Prop :=
  (∀ n : ℤ, 0 < n → n ≤ initial.length → R n = initial[(n - 1).toNat]?.getD 0) ∧
  (∀ n : ℤ, (initial.length : ℤ) < n → isgurCeilingLegalAt terms R n) ∧
  (∀ n : ℤ, (initial.length : ℤ) < n → R n = isgurCeilingRhs terms additiveOffset R n)

def isgurCeilingGenerates (terms : List IsgurCeilingTerm) (additiveOffset : ℤ)
    (initial : List ℤ) (R : ℤ → ℤ) : Prop :=
  isgurCeilingFollows terms additiveOffset initial R ∧
    ∀ S : ℤ → ℤ, isgurCeilingFollows terms additiveOffset initial S →
      ∀ n : ℤ, 0 < n → S n = R n

/-- Isgur–Kuznetsov–Tanny, arXiv:1204.6714v1, Conjecture 3.3. -/
def wishpool_target_prop : Prop :=
  ∀ r q : ℕ, 0 < r → 0 < q → r.Coprime q →
    ∀ (terms : List IsgurCeilingTerm) (additiveOffset : ℤ) (initial : List ℤ),
      terms ≠ [] →
      (∀ term ∈ terms, term.2 ≠ [] ∧ ∀ lag ∈ term.2, 0 < lag) →
      (∀ value ∈ initial, 0 < value) →
      isgurCeilingGenerates terms additiveOffset initial (fun n : ℤ => ⌈(r : ℚ) * n / q⌉) →
      r = 1

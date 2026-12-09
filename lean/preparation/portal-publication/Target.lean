import Mathlib

open scoped BigOperators

/- Coordinate definitions adapted from TrureTuring at the fixed revision.
   0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
   D5/S3/Geometry/AlphaGeometry/PositiveSimplexGeometryAndMixing.lean, lines 165–195. -/

/-- The simplex of strictly positive probability vectors. -/
noncomputable def GibiliscoIsolaLogSimplex.simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i = 1)}

/-- Simplex coordinates obtained by determining the last coordinate from the total mass. -/
noncomputable def GibiliscoIsolaLogSimplex.chart {n : ℕ} (t : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  fun k => if h : k.val < n - 1 then t ⟨k.val, h⟩ else 1 - ∑ i, t i

/-- The Euclidean pullback metric under the coordinatewise logarithm. -/
noncomputable def GibiliscoIsolaLogSimplex.metric {n : ℕ} (t : Fin (n - 1) → ℝ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  fun i j => ∑ k,
    (fderiv ℝ (fun s => Real.log (GibiliscoIsolaLogSimplex.chart s k)) t (Pi.single i 1)) *
      (fderiv ℝ (fun s => Real.log (GibiliscoIsolaLogSimplex.chart s k)) t (Pi.single j 1))

/-- Christoffel symbols of the pullback metric in the simplex coordinates. -/
noncomputable def GibiliscoIsolaLogSimplex.christoffel {n : ℕ}
    (t : Fin (n - 1) → ℝ) (k i j : Fin (n - 1)) : ℝ :=
  (1 / 2 : ℝ) * ∑ l,
    (GibiliscoIsolaLogSimplex.metric t)⁻¹ k l *
      (fderiv ℝ (fun s => GibiliscoIsolaLogSimplex.metric s l j) t (Pi.single i 1) +
       fderiv ℝ (fun s => GibiliscoIsolaLogSimplex.metric s l i) t (Pi.single j 1) -
       fderiv ℝ (fun s => GibiliscoIsolaLogSimplex.metric s i j) t (Pi.single l 1))

/-- The Ricci tensor in the simplex coordinates. -/
noncomputable def GibiliscoIsolaLogSimplex.ricci {n : ℕ}
    (t : Fin (n - 1) → ℝ) (i j : Fin (n - 1)) : ℝ :=
  ∑ k,
    (fderiv ℝ (fun s => GibiliscoIsolaLogSimplex.christoffel s k i j) t (Pi.single k 1) -
       fderiv ℝ (fun s => GibiliscoIsolaLogSimplex.christoffel s k i k) t (Pi.single j 1) +
       (∑ l, (GibiliscoIsolaLogSimplex.christoffel t k k l *
           GibiliscoIsolaLogSimplex.christoffel t l i j -
         GibiliscoIsolaLogSimplex.christoffel t k j l *
           GibiliscoIsolaLogSimplex.christoffel t l i k)))

/-- The scalar curvature obtained by contracting Ricci with the inverse metric. -/
noncomputable def GibiliscoIsolaLogSimplex.scalarCurvature {n : ℕ} (t : Fin (n - 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, (GibiliscoIsolaLogSimplex.metric t)⁻¹ i j * GibiliscoIsolaLogSimplex.ricci t i j

/-- The logarithmic scalar curvature at a simplex point. -/
noncomputable def GibiliscoIsolaLogSimplex.scalInfty {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  GibiliscoIsolaLogSimplex.scalarCurvature (fun i => x (Fin.castLE (Nat.sub_le n 1) i))

/-- The coordinates in decreasing order. -/
noncomputable def GibiliscoIsolaLogSimplex.desc {n : ℕ} (x : Fin n → ℝ) : List ℝ :=
  (List.ofFn x).mergeSort (fun a b => decide (b ≤ a))

noncomputable def GibiliscoIsolaLogSimplex.prefixSum (xs : List ℝ) (k : ℕ) : ℝ := (xs.take k).sum

/-- The majorization relation in the paper, with the more mixed vector first. -/
noncomputable def GibiliscoIsolaLogSimplex.moreMixed {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  (∀ k < n,
    GibiliscoIsolaLogSimplex.prefixSum (GibiliscoIsolaLogSimplex.desc x) k ≤
      GibiliscoIsolaLogSimplex.prefixSum (GibiliscoIsolaLogSimplex.desc y) k) ∧
    GibiliscoIsolaLogSimplex.prefixSum (GibiliscoIsolaLogSimplex.desc x) n =
      GibiliscoIsolaLogSimplex.prefixSum (GibiliscoIsolaLogSimplex.desc y) n

/-- Gibilisco–Isola Conjecture 4.1 at the logarithmic endpoint p = ∞. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ x y : Fin n → ℝ,
    x ∈ GibiliscoIsolaLogSimplex.simplex n → y ∈ GibiliscoIsolaLogSimplex.simplex n →
    GibiliscoIsolaLogSimplex.moreMixed x y →
      GibiliscoIsolaLogSimplex.scalInfty y ≤ GibiliscoIsolaLogSimplex.scalInfty x ∧
        ((¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) →
          GibiliscoIsolaLogSimplex.scalInfty y < GibiliscoIsolaLogSimplex.scalInfty x)

module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

/-!
Exact arithmetic for the distance-three and distance-four Rayleigh tests
in the minimum-order argument. Distance-sum bounds are inputs supplied by
the graph argument. All thresholds are checked by multiplication in
`Int` or by coefficient arithmetic with a formal square root.
-/

namespace Papers.wow284

@[expose] public section

namespace NeighborhoodTests

-- Cross sums collect both endpoint-to-opposite-neighborhood blocks and
-- the neighborhood-to-neighborhood block. Within is the sum over unordered
-- pairs inside the two neighborhoods.
theorem equalDegreeDistanceBound (k a b endpointCross neighborhoodCross within : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hEndpoint : 4*k ≤ endpointCross) (hNeighborhood : 2*k*k-k ≤ neighborhoodCross)
    (hWithin : within ≤ 2*k*(k-1)) :
    3*a*a + 2*(k*a*b) + k*b*b ≤
      3*a*a + (a*b)*endpointCross + (b*b)*neighborhoodCross
        - 2*(k*a*b) - (b*b)*within := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hEndpoint (Int.mul_nonneg ha hb)
  have h₂ := Int.mul_le_mul_of_nonneg_left hNeighborhood (Int.mul_nonneg hb hb)
  have h₃ := Int.mul_le_mul_of_nonneg_left hWithin (Int.mul_nonneg hb hb)
  have hEndpointIdentity : (a*b)*(4*k) = 4*(k*a*b) := by grind
  have hNeighborhoodIdentity :
      (b*b)*(2*k*k-k) = (b*b)*(2*k*(k-1)) + k*b*b := by grind
  omega

-- The pair (x₀,x₁) represents x₀ + x₁ r, with r² equal to radicand.
/-- Addition in the quadratic ring `ℤ[√r]` represented as pairs. -/
def add (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

/-- Integer scalar multiplication in `ℤ[√r]`. -/
def scale (c : Int) (x : Int × Int) : Int × Int := (c*x.1, c*x.2)

/-- Multiplication in `ℤ[√r]` with `r² = radicand`. -/
def mul (radicand : Int) (x y : Int × Int) : Int × Int :=
  (x.1*y.1 + radicand*x.2*y.2, x.1*y.2 + x.2*y.1)

/-- At a = 1+r and b = 1, the quotient equals 2+r for every k ≥ 0,
where r is the nonnegative square root of 1+k. Both denominator coefficients
ensure its positivity when evaluated at that root. -/
theorem equalDegreeQuotient (k : Int) (hk : 0 ≤ k) :
    let a : Int × Int := (1, 1)
    let b : Int × Int := (1, 0)
    let aa := mul (1+k) a a
    let ab := mul (1+k) a b
    let bb := mul (1+k) b b
    let numerator := add (add (scale 3 aa) (scale (2*k) ab)) (scale k bb)
    let denominator := add aa (scale k bb)
    numerator = mul (1+k) (2, 1) denominator ∧
      0 < denominator.1 ∧ 0 ≤ denominator.2 := by
  dsimp only [add, mul, scale]
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext <;> grind
  · omega
  · omega

/-- Numerator of the unequal-degree neighborhood Rayleigh test. -/
def unequalNumerator (k l a b : Int) : Int :=
  2*((3*a+2*k)*b*(l+1) - a*k - k*(k-1) - b*b*l*l)

/-- Squared norm denominator for the unequal-degree test vector. -/
def unequalNorm (k l a b : Int) : Int := a*a + k + (l+1)*b*b

-- EndpointCross includes v and its l chosen neighbors. NeighborCross
-- is measured from the k chosen neighbors of u to those same l+1 vertices.
-- RightWithin also includes the l unit distances from v to its neighbors.
theorem unequalDegreeDistanceBound
    (k l a b endpointCross neighborCross leftWithin rightWithin : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hEndpoint : 3*(l+1) ≤ endpointCross)
    (hNeighbor : 2*k*(l+1) ≤ neighborCross) (hLeft : leftWithin ≤ k*(k-1))
    (hRight : rightWithin ≤ l*l) :
    unequalNumerator k l a b ≤
      2*((a*b)*endpointCross + b*neighborCross - a*k - leftWithin - (b*b)*rightWithin) := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hEndpoint (Int.mul_nonneg ha hb)
  have h₂ := Int.mul_le_mul_of_nonneg_left hNeighbor hb
  have h₃ := Int.mul_le_mul_of_nonneg_left hRight (Int.mul_nonneg hb hb)
  have hCrossIdentity :
      (3*a+2*k)*b*(l+1) = (a*b)*(3*(l+1)) + b*(2*k*(l+1)) := by grind
  have hWithinIdentity : b*b*l*l = (b*b)*(l*l) := by grind
  unfold unequalNumerator
  rw [hCrossIdentity, hWithinIdentity]
  omega

theorem unequalDegreeTests :
    unequalNumerator 1 1 1 1 = 4 * unequalNorm 1 1 1 1 ∧
    2 * unequalNumerator 1 2 2 1 = 9 * unequalNorm 1 2 2 1 ∧
    5 * unequalNumerator 3 1 3 3 = 22 * unequalNorm 3 1 3 3 ∧
    0 < unequalNorm 1 1 1 1 ∧ 0 < unequalNorm 1 2 2 1 ∧ 0 < unequalNorm 3 1 3 3 := by
  decide

-- In the order-23 argument, h counts the high-degree neighbors of u.
-- At p=4, a=3, b=1, each extra unit adds one to the numerator of 55/13.
-- The competing upper bound is d*(u) = (16+h)/4.
theorem order23LowHighDegree (h extra : Int) (hh : h ≤ 1) (he : 1 ≤ extra) :
    13*(16+h) < 4*(55+extra) := by
  omega

/-- Sum of squares of entries in an integer vector. -/
def normSq (x : List Int) : Int := (x.map fun w => w*w).sum

/-- Explicit test vector for the diameter-four two-neighbor case. -/
def twoNeighborVector : List Int := [2, 1, 1, -2, -1, -1]

-- Left and right each include four units of weighted endpoint edges.
theorem diameterFourTwoNeighbors
    (left right fromLeft fromRight across : Int)
    (hLeft : left ≤ 2) (hRight : right ≤ 2)
    (hFromLeft : 6 ≤ fromLeft) (hFromRight : 6 ≤ fromRight) (hAcross : 8 ≤ across) :
    twoNeighborVector.sum = 0 ∧ normSq twoNeighborVector = 12 ∧
    2*(4+left + 4+right - (2*2*4 + 2*fromLeft + 2*fromRight + across))
      ≤ -6 * normSq twoNeighborVector := by
  refine ⟨by decide, by decide, ?_⟩
  change 2*(4+left + 4+right - (2*2*4 + 2*fromLeft + 2*fromRight + across)) ≤ -72
  omega

/-- For the isometric five-vertex path, the negative distance form at
(a,b,0,-b,-a), divided by two, is 4a²+4ab+2b². The squared norm divided by two
is a²+b². Taking a = 1+r, b = 2 gives the quotient 3+r for r² = 5, r ≥ 0. -/
theorem diameterFourPathQuotient :
    let a : Int × Int := (1, 1)
    let b : Int × Int := (2, 0)
    let aa := mul 5 a a
    let ab := mul 5 a b
    let bb := mul 5 b b
    let numerator := add (add (scale 4 aa) (scale 4 ab)) (scale 2 bb)
    let denominator := add aa bb
    numerator = mul 5 (3, 1) denominator ∧ 0 < denominator.1 ∧ 0 ≤ denominator.2 := by
  decide

-- The six terms are the unordered pairs on the nonzero support
-- of (a,b,0,-b,-a), in the order of the four nonzero coordinates.
theorem diameterFourPathForm (a b : Int) :
    -(a*b + 3*a*(-b) + 4*a*(-a) + 2*b*(-b) + 3*b*(-a) + (-b)*(-a)) =
      4*a*a + 4*a*b + 2*b*b := by
  grind

-- The integer vector (2,1,0,-1,-2) already forces the degree-six step.
theorem diameterFourPathIntegralTest :
    5 * normSq [2, 1, 0, -1, -2] < 2*(4*2*2 + 4*2*1 + 2*1*1) := by
  decide

/-- Explicit test vector for the diameter-four leaf case. -/
def leafVector : List Int := [6, 4, 1, 1, 1, 1, -4, -4, -2, -2, -2, -2]

-- Bounds on the nine distance blocks in row-major order. Left and right
-- are the per-side weighted sums over unordered pairs.
theorem diameterFourLeaf
    (left right m₁₁ m₁₂ m₁₃ m₂₁ m₂₂ m₂₃ m₃₁ m₃₂ m₃₃ : Int)
    (hLeft : left ≤ 6*4 + 6*8 + 4*4 + 12)
    (hRight : right ≤ 4*4 + 4*2*8 + 4*2*4 + 2*2*12)
    (h₁₁ : 4 ≤ m₁₁) (h₁₂ : 3 ≤ m₁₂) (h₁₃ : 12 ≤ m₁₃)
    (h₂₁ : 3 ≤ m₂₁) (h₂₂ : 2 ≤ m₂₂) (h₂₃ : 8 ≤ m₂₃)
    (h₃₁ : 8 ≤ m₃₁) (h₃₂ : 8 ≤ m₃₂) (h₃₃ : 28 ≤ m₃₃) :
    leafVector.sum = -2 ∧ normSq leafVector = 104 ∧
    2*(left+right - (6*(4*m₁₁+4*m₁₂+2*m₁₃) + 4*(4*m₂₁+4*m₂₂+2*m₂₃) +
      (4*m₃₁+4*m₃₂+2*m₃₃))) ≤ -632 ∧ -632 < -6 * normSq leafVector := by
  exact ⟨by decide, by decide, by omega, by decide⟩

end NeighborhoodTests

end

end Papers.wow284

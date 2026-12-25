module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier
Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel
Verification",
Hexagon 2612.01605v1 (2026), https://hexagonmath.org/2612.01605v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc
-/

public import Papers.dc2_minimal_quadratic.FormalQuadOp

/-!
# Compact Base-`2^360` Hex Limb Codec for Pure-`ℚ` Counterexample Data

Packs cleared-integer bivariate polynomials (`BPoly = List (List ℤ)`) as 360-bit natural-number
limbs (4 limbs per 3 signed 480-bit integers via zigzag encoding), keeping every source line
under 100 characters while decoding natively via GMP arithmetic in the Lean 4 kernel.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-- `2^120` shift factor for 360-bit limb unpacking. -/
def pow2E120 : ℕ := 0x1000000000000000000000000000000

/-- `2^240` shift factor for 360-bit limb unpacking. -/
def pow2E240 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000

/-- `2^360` limb radix for compact integer encoding. -/
def pow2E360 : ℕ :=
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Decode a zigzag-encoded natural number to a signed integer. -/
def zigzagToInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ)

/-- Unpack 360-bit limbs (4 limbs per 3 signed 480-bit integers) into a flat integer list. -/
def unpackLimbs : List ℕ → List ℤ
  | [] => []
  | [w0, w1] => [zigzagToInt (w0 + (w1 % pow2E120) * pow2E360)]
  | [w0, w1, w2] =>
    [zigzagToInt (w0 + (w1 % pow2E120) * pow2E360),
     zigzagToInt (w1 / pow2E120 + (w2 % pow2E240) * pow2E240)]
  | w0 :: w1 :: w2 :: w3 :: rest =>
    zigzagToInt (w0 + (w1 % pow2E120) * pow2E360) ::
    zigzagToInt (w1 / pow2E120 + (w2 % pow2E240) * pow2E240) ::
    zigzagToInt (w2 / pow2E240 + w3 * pow2E120) ::
    unpackLimbs rest
  | _ => []

/-- Partition a flat integer list into rows of prescribed lengths. -/
def splitRows : List ℕ → List ℤ → BPoly
  | [], _ => []
  | k :: ks, xs => xs.take k :: splitRows ks (xs.drop k)

/-- Unpack a cleared-integer bivariate polynomial `BPoly` from row lengths and 360-bit limbs. -/
def unpackBPoly (lens : List ℕ) (limbs : List ℕ) : BPoly :=
  splitRows lens (unpackLimbs limbs)

/-- Reconstruct a positive integer from low (`< 2^360`) and high 360-bit limbs. -/
def unpackPosInt (lo hi : ℕ) : ℤ :=
  ((lo + hi * pow2E360 : ℕ) : ℤ)

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic

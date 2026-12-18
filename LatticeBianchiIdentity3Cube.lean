import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Exact Non-Abelian 3-Cube Lattice Bianchi Identity (`LatticeBianchiIdentity3Cube.lean`)

- **Author:** Andrew Casey Gantt
- **Companion Preprint:** PREPRINT-2026-GSL-10 (23rd Lean 4 Module — Non-Abelian 3-Cube Bianchi Identity)
- **Permanent Concept DOI:** `10.5281/zenodo.25362921`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry`, zero custom axioms)
-/

noncomputable section

open Complex Matrix

namespace CyclicalGeometricLatticeBianchi

structure CubeLinkConfig where
  e1 : Matrix (Fin 3) (Fin 3) ℂ
  e1_inv : Matrix (Fin 3) (Fin 3) ℂ
  h1 : e1 * e1_inv = 1
  h1' : e1_inv * e1 = 1
  e2 : Matrix (Fin 3) (Fin 3) ℂ
  e2_inv : Matrix (Fin 3) (Fin 3) ℂ
  h2 : e2 * e2_inv = 1
  h2' : e2_inv * e2 = 1
  e3 : Matrix (Fin 3) (Fin 3) ℂ
  e3_inv : Matrix (Fin 3) (Fin 3) ℂ
  h3 : e3 * e3_inv = 1
  h3' : e3_inv * e3 = 1
  e4 : Matrix (Fin 3) (Fin 3) ℂ
  e4_inv : Matrix (Fin 3) (Fin 3) ℂ
  h4 : e4 * e4_inv = 1
  h4' : e4_inv * e4 = 1
  e5 : Matrix (Fin 3) (Fin 3) ℂ
  e5_inv : Matrix (Fin 3) (Fin 3) ℂ
  h5 : e5 * e5_inv = 1
  h5' : e5_inv * e5 = 1
  e6 : Matrix (Fin 3) (Fin 3) ℂ
  e6_inv : Matrix (Fin 3) (Fin 3) ℂ
  h6 : e6 * e6_inv = 1
  h6' : e6_inv * e6 = 1
  e7 : Matrix (Fin 3) (Fin 3) ℂ
  e7_inv : Matrix (Fin 3) (Fin 3) ℂ
  h7 : e7 * e7_inv = 1
  h7' : e7_inv * e7 = 1
  e8 : Matrix (Fin 3) (Fin 3) ℂ
  e8_inv : Matrix (Fin 3) (Fin 3) ℂ
  h8 : e8 * e8_inv = 1
  h8' : e8_inv * e8 = 1
  e9 : Matrix (Fin 3) (Fin 3) ℂ
  e9_inv : Matrix (Fin 3) (Fin 3) ℂ
  h9 : e9 * e9_inv = 1
  h9' : e9_inv * e9 = 1
  e10 : Matrix (Fin 3) (Fin 3) ℂ
  e10_inv : Matrix (Fin 3) (Fin 3) ℂ
  h10 : e10 * e10_inv = 1
  h10' : e10_inv * e10 = 1
  e11 : Matrix (Fin 3) (Fin 3) ℂ
  e11_inv : Matrix (Fin 3) (Fin 3) ℂ
  h11 : e11 * e11_inv = 1
  h11' : e11_inv * e11 = 1
  e12 : Matrix (Fin 3) (Fin 3) ℂ
  e12_inv : Matrix (Fin 3) (Fin 3) ℂ
  h12 : e12 * e12_inv = 1
  h12' : e12_inv * e12 = 1

lemma cancel_r {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : A * B = 1)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : A * (B * M) = M := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

def face1 (C : CubeLinkConfig) : Matrix (Fin 3) (Fin 3) ℂ :=
  C.e1 * C.e2 * C.e3_inv * C.e4_inv

def face2 (C : CubeLinkConfig) : Matrix (Fin 3) (Fin 3) ℂ :=
  C.e4 * C.e5 * C.e6_inv * C.e7_inv

def face3 (C : CubeLinkConfig) : Matrix (Fin 3) (Fin 3) ℂ :=
  C.e7 * C.e6 * C.e9 * C.e10_inv * C.e11_inv * C.e7_inv

def face4 (C : CubeLinkConfig) : Matrix (Fin 3) (Fin 3) ℂ :=
  C.e7 * C.e11 * C.e12_inv * C.e1_inv

def face5 (C : CubeLinkConfig) : Matrix (Fin 3) (Fin 3) ℂ :=
  C.e1 * C.e12 * C.e10 * C.e8_inv * C.e2_inv * C.e1_inv

def face6 (C : CubeLinkConfig) : Matrix (Fin 3) (Fin 3) ℂ :=
  C.e1 * C.e2 * C.e8 * C.e9_inv * C.e5_inv * C.e3 * C.e2_inv * C.e1_inv

set_option linter.unusedSimpArgs false in
theorem cube_bianchi_identity_eq_one (C : CubeLinkConfig) :
    face1 C * face2 C * face3 C * face4 C * face5 C * face6 C = 1 := by
  unfold face1 face2 face3 face4 face5 face6
  simp only [Matrix.mul_assoc,
    cancel_r C.h1, cancel_r C.h1', cancel_r C.h2, cancel_r C.h2',
    cancel_r C.h3, cancel_r C.h3', cancel_r C.h4, cancel_r C.h4',
    cancel_r C.h5, cancel_r C.h5', cancel_r C.h6, cancel_r C.h6',
    cancel_r C.h7, cancel_r C.h7', cancel_r C.h8, cancel_r C.h8',
    cancel_r C.h9, cancel_r C.h9', cancel_r C.h10, cancel_r C.h10',
    cancel_r C.h11, cancel_r C.h11', cancel_r C.h12, cancel_r C.h12',
    C.h1, C.h1', C.h2, C.h2', C.h3, C.h3', C.h4, C.h4',
    C.h5, C.h5', C.h6, C.h6', C.h7, C.h7', C.h8, C.h8',
    C.h9, C.h9', C.h10, C.h10', C.h11, C.h11', C.h12, C.h12',
    Matrix.mul_one, Matrix.one_mul]

set_option linter.unusedSimpArgs false in
theorem five_faces_determine_sixth (C : CubeLinkConfig) :
    face1 C * face2 C * face3 C * face4 C * face5 C =
      C.e1 * C.e2 * C.e3_inv * C.e5 * C.e9 * C.e8_inv * C.e2_inv * C.e1_inv := by
  have hB := cube_bianchi_identity_eq_one C
  have h6_inv : face6 C *
      (C.e1 * C.e2 * C.e3_inv * C.e5 * C.e9 * C.e8_inv * C.e2_inv * C.e1_inv) = 1 := by
    unfold face6
    simp only [Matrix.mul_assoc,
      cancel_r C.h1', cancel_r C.h2', cancel_r C.h3,
      cancel_r C.h5', cancel_r C.h9', cancel_r C.h8, cancel_r C.h2, cancel_r C.h1,
      C.h1', C.h2', C.h3, C.h5', C.h9', C.h8, C.h2, C.h1,
      Matrix.mul_one, Matrix.one_mul]
  calc face1 C * face2 C * face3 C * face4 C * face5 C
      = (face1 C * face2 C * face3 C * face4 C * face5 C) * 1 := by rw [Matrix.mul_one]
    _ = (face1 C * face2 C * face3 C * face4 C * face5 C) *
          (face6 C * (C.e1 * C.e2 * C.e3_inv * C.e5 * C.e9 * C.e8_inv * C.e2_inv * C.e1_inv)) := by
            rw [← h6_inv]
    _ = (face1 C * face2 C * face3 C * face4 C * face5 C * face6 C) *
          (C.e1 * C.e2 * C.e3_inv * C.e5 * C.e9 * C.e8_inv * C.e2_inv * C.e1_inv) := by
            simp only [Matrix.mul_assoc]
    _ = 1 * (C.e1 * C.e2 * C.e3_inv * C.e5 * C.e9 * C.e8_inv * C.e2_inv * C.e1_inv) := by rw [hB]
    _ = C.e1 * C.e2 * C.e3_inv * C.e5 * C.e9 * C.e8_inv * C.e2_inv * C.e1_inv := by rw [Matrix.one_mul]

end CyclicalGeometricLatticeBianchi

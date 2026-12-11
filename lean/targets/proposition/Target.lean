import Mathlib

-- Binary Pauli labels V_n from the conjecture introduction.
abbrev PauliLabel (n : ℕ) := Fin n → ZMod 2 × ZMod 2

-- The projective points of the binary symplectic geometry are its nonzero labels.
def pauliPoints (n : ℕ) : Finset (PauliLabel n) :=
  Finset.univ.erase 0

-- The form B in the conjecture introduction.
def symplecticPair {n : ℕ} (u v : PauliLabel n) : ZMod 2 :=
  ∑ j : Fin n, ((u j).1 * (v j).2 + (u j).2 * (v j).1)

-- The conjecture introduction defines L_n as the triples {u,v,u+v} with B(u,v)=0.
def isotropicLines (n : ℕ) : Finset (Finset (PauliLabel n)) :=
  (pauliPoints n).biUnion fun u =>
    ((pauliPoints n).filter fun v => u ≠ v ∧ symplecticPair u v = 0).image
      fun v => {u, v, u + v}

-- In the source's product of Pauli operators, moving X factors to the left of Z
-- factors adds two powers of i for each earlier Z and later X at one qubit.
def pauliCrossings {n : ℕ} : List (PauliLabel n) → ZMod 4
  | [] => 0
  | u :: rest => (rest.map fun v =>
      ∑ j : Fin n, ((u j).2.val : ZMod 4) * ((v j).1.val : ZMod 4)).sum
        + pauliCrossings rest

-- The source's scalar sign bit, used only on commuting zero-sum contexts.
-- Their product is -I exactly when the total phase is i^2.
noncomputable def pauliSign {n : ℕ} (C : Finset (PauliLabel n)) : ZMod 2 :=
  if (∑ v ∈ C, ∑ j : Fin n, ((v j).1.val : ZMod 4) * ((v j).2.val : ZMod 4))
      + 2 * pauliCrossings C.toList = 2
  then 1 else 0

-- The source's violation bit e_C, with additive assignments a_v = (-1)^f(v).
noncomputable def violationBit {n : ℕ}
    (f : PauliLabel n → ZMod 2) (C : Finset (PauliLabel n)) : ZMod 2 :=
  (∑ v ∈ C, f v) + pauliSign C

-- The set in the source's definition of d(C).
noncomputable def violatedContexts {n : ℕ}
    (C : Finset (Finset (PauliLabel n))) (f : PauliLabel n → ZMod 2) :
    Finset (Finset (PauliLabel n)) :=
  C.filter fun l => violationBit f l = 1

-- Contextuality degree d(C) is the minimum over all binary assignments.
-- Extending to the zero label does not change any count on the source contexts.
noncomputable def contextualityDegree {n : ℕ} (C : Finset (Finset (PauliLabel n))) : ℕ :=
  sInf (Set.range fun f : PauliLabel n → ZMod 2 => (violatedContexts C f).card)

-- The source's U is a three-dimensional totally isotropic binary subspace.
def isotropicPlane (U : Submodule (ZMod 2) (PauliLabel 3)) : Prop :=
  Module.finrank (ZMod 2) U = 3 ∧ ∀ x ∈ U, ∀ y ∈ U, symplecticPair x y = 0

-- The source's F_U is the seven-point projective Fano plane of U.
noncomputable def fanoPoints (U : Submodule (ZMod 2) (PauliLabel 3)) :
    Finset (PauliLabel 3) := by
  classical
  exact (pauliPoints 3).filter (fun v => v ∈ U)

-- Fano lines and their complements in the source's scalar-context geometry.
noncomputable def fanoLines (U : Submodule (ZMod 2) (PauliLabel 3)) :
    Finset (Finset (PauliLabel 3)) :=
  (isotropicLines 3).filter fun l => l ⊆ fanoPoints U

-- The source's 135 totally isotropic three-dimensional subspaces.
noncomputable def isotropicPlanes : Finset (Submodule (ZMod 2) (PauliLabel 3)) := by
  classical
  letI : Finite (Submodule (ZMod 2) (PauliLabel 3)) :=
    Finite.of_injective (fun U : Submodule (ZMod 2) (PauliLabel 3) => (U : Set (PauliLabel 3)))
      SetLike.coe_injective
  letI := Fintype.ofFinite (Submodule (ZMod 2) (PauliLabel 3))
  exact Finset.univ.filter isotropicPlane

-- The source's full affine geometry consists of the complements of Fano lines.
noncomputable def allAffineContexts : Finset (Finset (PauliLabel 3)) :=
  isotropicPlanes.biUnion fun U =>
    (fanoLines U).image fun l => fanoPoints U \ l

-- The source's S_p consists of nonzero labels orthogonal to p.
def perpPoints {n : ℕ} (p : PauliLabel n) : Finset (PauliLabel n) :=
  (pauliPoints n).filter fun q => symplecticPair p q = 0

-- The source's C_p consists of all isotropic lines contained in S_p.
def perpLines {n : ℕ} (p : PauliLabel n) : Finset (Finset (PauliLabel n)) :=
  (isotropicLines n).filter fun l => l ⊆ perpPoints p

-- The source's A_p is the set of lines of C_p through p.
def polePencil {n : ℕ} (p : PauliLabel n) : Finset (Finset (PauliLabel n)) :=
  (perpLines p).filter fun l => p ∈ l

-- The source's B_p is obtained from C_p by deleting A_p.
def reducedPerp {n : ℕ} (p : PauliLabel n) : Finset (Finset (PauliLabel n)) :=
  perpLines p \ polePencil p

-- The classical coordinate model in verify-affine.py, using the cited Plücker equations.
def parabolicLift (p : PauliLabel 3) : Fin 7 → ZMod 2 :=
  ![(p 0).1, (p 1).1, (p 2).1, (p 0).2, (p 1).2, (p 2).2,
    ∑ j : Fin 3, (p j).1 * (p j).2]

-- The Plücker coordinates of the two lifted points in verify-affine.py.
def hexagonPlucker (a b : PauliLabel 3) (i j : Fin 7) : ZMod 2 :=
  parabolicLift a i * parabolicLift b j + parabolicLift a j * parabolicLift b i

-- The classical isotropic lines in the source's coordinate model.
noncomputable def classicalModel : Finset (Finset (PauliLabel 3)) := by
  classical
  exact (isotropicLines 3).filter fun l =>
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧
      let p := hexagonPlucker a b
      p 5 1 = p 0 6 ∧ p 0 2 = p 6 1 ∧ p 1 3 = p 2 6 ∧
      p 2 4 = p 6 3 ∧ p 3 5 = p 4 6 ∧ p 4 0 = p 6 5 ∧
      p 0 3 + p 1 4 + p 2 5 = 0

-- A classical embedding of the split Cayley hexagon uses all ambient points,
-- preserves the split Cayley incidences and is planar at every point.
def classicalHexagon (H : Finset (Finset (PauliLabel 3))) : Prop :=
  H ⊆ isotropicLines 3 ∧
  (∃ e : PauliLabel 3 ≃ PauliLabel 3, e 0 = 0 ∧
    H = classicalModel.image (fun l => l.map e.toEmbedding)) ∧
  ∀ p, ∀ l ∈ H, ∀ m ∈ H, p ∈ l → p ∈ m →
    ∀ a ∈ l, ∀ b ∈ m, symplecticPair a b = 0

-- The pole Z⊗I⊗I⊗I and the lift Z^t⊗P_v in the four-qubit construction.
def poleZIII : PauliLabel 4 :=
  ![(0, 1), (0, 0), (0, 0), (0, 0)]

-- Forget the initial Z coordinate of the lifted four-qubit points.
def projectLift (v : PauliLabel 4) : PauliLabel 3 :=
  ![v 1, v 2, v 3]

-- Incidence of a support is membership of a participating point in one context.
def incidenceIsomorphic {n m : ℕ} (C : Finset (Finset (PauliLabel n)))
    (D : Finset (Finset (PauliLabel m))) : Prop :=
  ∃ e : {p // p ∈ C.biUnion id} ≃ {q // q ∈ D.biUnion id},
  ∃ g : {l // l ∈ C} ≃ {l // l ∈ D},
    ∀ p l, p.val ∈ l.val ↔ (e p).val ∈ (g l).val

def wishpool_target_prop : Prop :=   let B := reducedPerp poleZIII
  B.card = 1260 ∧ contextualityDegree B = 4 * contextualityDegree (isotropicLines 3) ∧
  contextualityDegree B = 252 ∧
  (∀ l ∈ isotropicLines 3, (B.filter fun L => L.image projectLift = l).card = 4) ∧
  ∀ H : Finset (Finset (PauliLabel 3)), classicalHexagon H →
    ∀ f : PauliLabel 3 → ZMod 2, violatedContexts (isotropicLines 3) f = H →
    let support := violatedContexts B (f ∘ projectLift)
    let points := support.biUnion id
    support = B.filter (fun L => L.image projectLift ∈ H) ∧ support.card = 252 ∧
    points.card = 126 ∧
    (∀ L ∈ support, L.card = 3) ∧
    (∀ p ∈ points, (support.filter fun L => p ∈ L).card = 6) ∧
    ¬ incidenceIsomorphic support (violatedContexts allAffineContexts f)

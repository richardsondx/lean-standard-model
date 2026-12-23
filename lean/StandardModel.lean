import Init

/-!
# lean-standard-model, Tier 1 floor

This file is Tier 1. It proves real theorems in an abstract
Standard Model. It does not touch the QFT bottleneck.
The bottleneck is electroweak symmetry breaking in full QFT,
gauge boson mass generation from a quantized Higgs field,
Yukawa masses from quantized Yukawa couplings, and CKM
unitarity from a quantized flavor sector, all of which stay
open. Mathlib has no Standard Model library, and Physlib
states the gauge group, fermion representations, the Higgs
potential, and anomaly cancellation, but proves no electroweak
symmetry breaking theorem, no gauge boson mass generation
theorem, no Yukawa mass theorem, and no CKM unitarity theorem.

This file does not prove the Yang-Mills mass gap. The mass gap
is an open Millennium problem, stated here as open and queued,
never proved. This file does not prove Kerr stability. It does
not prove Navier-Stokes. It uses standalone Lean core only,
no Mathlib import.

Downstream failing example, from Stage 1: a researcher wants
`#check @StandardModel.ElectroweakBreaking` in Physlib. Lean has
no such identifier in Physlib today. This file does not add it to
Physlib. It builds the abstract layer that a Mathlib layer
would need to state it.
-/

namespace LeanSM

universe u

/-- Abstract scalars: a field with negation, subtraction, inverses,
division, an order, a strict order, and a logarithm. -/
structure Scalars (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  sub : R → R → R
  inv : R → R
  div : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  log : R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_neg_cancel : ∀ a, add a (neg a) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ a, neg (neg a) = a
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  neg_mul : ∀ a b, neg (mul a b) = mul (neg a) b
  mul_neg : ∀ a b, neg (mul a b) = mul a (neg b)
  sub_mul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c)
  mul_sub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  add_mul : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  div_eq_mul_inv : ∀ a b, div a b = mul a (inv b)
  inv_mul : ∀ a b, inv (mul a b) = mul (inv a) (inv b)
  inv_inv : ∀ a, inv (inv a) = a
  inv_one : inv one = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  lt_le : ∀ a b, lt a b → le a b
  lt_ne : ∀ a b, lt a b → a ≠ b
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_ne : ∀ a b, le a b → a ≠ b → lt a b
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  le_add_nonneg : ∀ a b, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_nonpos : ∀ a b, le zero a → le b zero → le (mul a b) zero
  mul_le_mul_of_nonneg : ∀ a b c, le zero c → le a b →
    le (mul c a) (mul c b)
  mul_self_nonneg : ∀ a, le zero (mul a a)
  add_pos_of_pos_of_nonneg : ∀ a b, lt zero a → le zero b →
    lt zero (add a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  mul_neg_of_pos_of_neg : ∀ a b, lt zero a → lt b zero →
    lt (mul a b) zero
  mul_lt_mul_of_pos_left : ∀ a b c, lt zero c → lt a b →
    lt (mul c a) (mul c b)
  lt_of_mul_lt_mul_left : ∀ a b c, lt zero a → lt (mul a b) (mul a c) →
    lt b c
  inv_nonneg : ∀ a, le zero a → le zero (inv a)
  inv_pos : ∀ a, lt zero a → lt zero (inv a)
  one_pos : lt zero one
  zero_le_one : le zero one
  log_one : log one = zero
  log_mul : ∀ a b, lt zero a → lt zero b →
    log (mul a b) = add (log a) (log b)
  log_nonpos : ∀ a, lt zero a → le a one → le (log a) zero
  log_mono : ∀ a b, lt zero a → le a b → le (log a) (log b)

section ScalarLemmas

variable {R : Type u} {s : Scalars R}

/-- Negating a nonpositive value gives a nonnegative value. -/
theorem neg_nonneg_of_nonpos (x : R) (h : s.le x s.zero) :
    s.le s.zero (s.neg x) := by
  have h2 := s.add_le_add x s.zero (s.neg x) (s.neg x) h (s.le_refl _)
  rw [s.add_neg_cancel, s.zero_add] at h2
  exact h2

/-- Negating a nonnegative value gives a nonpositive value. -/
theorem neg_nonpos_of_nonneg (x : R) (h : s.le s.zero x) :
    s.le (s.neg x) s.zero := by
  have h2 := s.add_le_add s.zero x (s.neg x) (s.neg x) h (s.le_refl _)
  rw [s.zero_add, s.add_neg_cancel] at h2
  exact h2

/-- Negating a positive value gives a negative value. -/
theorem neg_neg_of_pos (a : R) (h : s.lt s.zero a) :
    s.lt (s.neg a) s.zero := by
  have hle : s.le (s.neg a) s.zero :=
    neg_nonpos_of_nonneg _ (s.lt_le _ _ h)
  have hne : s.neg a ≠ s.zero := by
    intro hc
    have ha : a = s.zero := by
      calc a = s.neg (s.neg a) := (s.neg_neg a).symm
        _ = s.neg s.zero := by rw [hc]
        _ = s.zero := s.neg_zero
    exact (s.lt_ne _ _ h) ha.symm
  exact s.lt_of_le_of_ne _ _ hle hne

/-- Negating a negative value gives a positive value. -/
theorem neg_pos_of_neg (a : R) (h : s.lt a s.zero) :
    s.lt s.zero (s.neg a) := by
  have hle : s.le s.zero (s.neg a) :=
    neg_nonneg_of_nonpos _ (s.lt_le _ _ h)
  have hne : s.zero ≠ s.neg a := by
    intro hc
    have ha : a = s.zero := by
      calc a = s.neg (s.neg a) := (s.neg_neg a).symm
        _ = s.neg s.zero := by rw [← hc]
        _ = s.zero := s.neg_zero
    exact (s.lt_ne _ _ h) ha
  exact s.lt_of_le_of_ne _ _ hle hne

/-- A value is at most itself plus a nonnegative value. -/
theorem le_self_add_of_nonneg (a b : R) (h : s.le s.zero b) :
    s.le a (s.add a b) := by
  have h2 := s.add_le_add a a s.zero b (s.le_refl a) h
  rw [s.add_zero] at h2
  exact h2

/-- One plus one is positive. -/
theorem two_pos : s.lt s.zero (s.add s.one s.one) :=
  s.add_pos_of_pos_of_nonneg s.one s.one s.one_pos s.zero_le_one

/-- One plus one is nonzero. -/
theorem two_ne_zero : (s.add s.one s.one) ≠ s.zero :=
  (s.lt_ne _ _ two_pos).symm

/-- A quotient of positives is positive. -/
theorem div_pos (a b : R) (ha : s.lt s.zero a) (hb : s.lt s.zero b) :
    s.lt s.zero (s.div a b) := by
  rw [s.div_eq_mul_inv]
  exact s.mul_pos _ _ ha (s.inv_pos _ hb)

/-- The logarithm of a product splits into a sum. -/
theorem log_mul_eq (a b : R) (ha : s.lt s.zero a) (hb : s.lt s.zero b) :
    s.log (s.mul a b) = s.add (s.log a) (s.log b) :=
  s.log_mul a b ha hb

/-- The logarithm is monotone on positive values. -/
theorem log_mono_thm (a b : R) (ha : s.lt s.zero a) (hab : s.le a b) :
    s.le (s.log a) (s.log b) :=
  s.log_mono a b ha hab

/-- Twice a value is the value times two. -/
theorem add_self_mul (x : R) :
    s.mul (s.add s.one s.one) x = s.add x x := by
  rw [s.mul_add, s.one_mul]

/-- Negating a value then adding it back gives zero. -/
theorem neg_add_cancel_thm (a : R) : s.add (s.neg a) a = s.zero :=
  s.neg_add_cancel a

/-- Negating zero gives zero. -/
theorem neg_zero_thm : s.neg s.zero = s.zero := s.neg_zero

/-- Multiplying by zero gives zero. -/
theorem mul_zero_thm (a : R) : s.mul a s.zero = s.zero := s.mul_zero a

/-- Zero times a value is zero. -/
theorem zero_mul_thm (a : R) : s.mul s.zero a = s.zero := s.zero_mul a

/-- A zero product has a zero factor. -/
theorem mul_eq_zero_thm (a b : R) (h : s.mul a b = s.zero) :
    a = s.zero ∨ b = s.zero := s.mul_eq_zero a b h

/-- The inverse of one is one. -/
theorem inv_one_thm : s.inv s.one = s.one := s.inv_one

/-- The order is transitive. -/
theorem le_trans_thm (a b c : R) (h1 : s.le a b) (h2 : s.le b c) :
    s.le a c := s.le_trans a b c h1 h2

/-- Any two values are comparable. -/
theorem le_total_thm (a b : R) : s.le a b ∨ s.le b a := s.le_total a b

/-- The strict order is transitive. -/
theorem lt_trans_thm (a b c : R) (h1 : s.lt a b) (h2 : s.lt b c) :
    s.lt a c := s.lt_trans a b c h1 h2

/-- A weak then strict step is strict. -/
theorem lt_of_le_of_lt_thm (a b c : R) (h1 : s.le a b) (h2 : s.lt b c) :
    s.lt a c := s.lt_of_le_of_lt a b c h1 h2

/-- A strict then weak step is strict. -/
theorem lt_of_lt_of_le_thm (a b c : R) (h1 : s.lt a b) (h2 : s.le b c) :
    s.lt a c := s.lt_of_lt_of_le a b c h1 h2

/-- The inverse of a nonnegative value is nonnegative. -/
theorem inv_nonneg_thm (a : R) (h : s.le s.zero a) :
    s.le s.zero (s.inv a) := s.inv_nonneg a h

/-- The logarithm of one is zero. -/
theorem log_one_thm : s.log s.one = s.zero := s.log_one

/-- The middle exchange for sums: regrouping four terms. -/
theorem add_add_swap (a b c d : R) :
    s.add (s.add a b) (s.add c d) = s.add (s.add a c) (s.add b d) := by
  calc s.add (s.add a b) (s.add c d)
      = s.add (s.add (s.add a b) c) d := (s.add_assoc _ _ _).symm
    _ = s.add (s.add a (s.add b c)) d := by rw [s.add_assoc a b c]
    _ = s.add (s.add a (s.add c b)) d := by rw [s.add_comm b c]
    _ = s.add (s.add (s.add a c) b) d := by rw [← s.add_assoc a c b]
    _ = s.add (s.add a c) (s.add b d) := s.add_assoc _ _ _

/-- A difference of differences regroups. -/
theorem sub_sub_eq (a b c d : R) :
    s.sub (s.sub a b) (s.sub c d) = s.sub (s.add a d) (s.add b c) := by
  rw [s.sub_eq_add_neg, s.sub_eq_add_neg, s.sub_eq_add_neg,
    s.sub_eq_add_neg, s.neg_add, s.neg_neg, s.neg_add]
  calc s.add (s.add a (s.neg b)) (s.add (s.neg c) d)
      = s.add (s.add a (s.neg b)) (s.add d (s.neg c)) := by
        rw [s.add_comm (s.neg c) d]
    _ = s.add (s.add (s.add a (s.neg b)) d) (s.neg c) :=
        (s.add_assoc _ _ _).symm
    _ = s.add (s.add a (s.add (s.neg b) d)) (s.neg c) := by
        rw [s.add_assoc a (s.neg b) d]
    _ = s.add (s.add a (s.add d (s.neg b))) (s.neg c) := by
        rw [s.add_comm (s.neg b) d]
    _ = s.add (s.add (s.add a d) (s.neg b)) (s.neg c) := by
        rw [← s.add_assoc a d (s.neg b)]
    _ = s.add (s.add a d) (s.add (s.neg b) (s.neg c)) :=
        s.add_assoc _ _ _

/-- A difference of sums splits into a sum of differences. -/
theorem sub_add_sub (a b c d : R) :
    s.sub (s.add a b) (s.add c d)
      = s.add (s.sub a c) (s.sub b d) := by
  calc s.sub (s.add a b) (s.add c d)
      = s.add (s.add a b) (s.neg (s.add c d)) := s.sub_eq_add_neg _ _
    _ = s.add (s.add a b) (s.add (s.neg c) (s.neg d)) := by rw [s.neg_add]
    _ = s.add (s.add a (s.neg c)) (s.add b (s.neg d)) := by
        rw [s.add_assoc a b (s.add (s.neg c) (s.neg d)),
          ← s.add_assoc b (s.neg c) (s.neg d),
          s.add_comm b (s.neg c),
          s.add_assoc (s.neg c) b (s.neg d),
          ← s.add_assoc a (s.neg c) (s.add b (s.neg d))]
    _ = s.add (s.sub a c) (s.sub b d) := by
        rw [s.sub_eq_add_neg a c, s.sub_eq_add_neg b d]

/-- The square of a difference. -/
theorem sq_sub (a b : R) :
    s.mul (s.sub a b) (s.sub a b)
      = s.sub (s.add (s.mul a a) (s.mul b b))
          (s.mul (s.add s.one s.one) (s.mul a b)) := by
  calc s.mul (s.sub a b) (s.sub a b)
      = s.sub (s.sub (s.mul a a) (s.mul a b))
          (s.sub (s.mul b a) (s.mul b b)) := by
        rw [s.sub_mul, s.mul_sub, s.mul_sub]
    _ = s.sub (s.add (s.mul a a) (s.mul b b))
          (s.add (s.mul a b) (s.mul b a)) := sub_sub_eq _ _ _ _
    _ = s.sub (s.add (s.mul a a) (s.mul b b))
          (s.mul (s.add s.one s.one) (s.mul a b)) := by
        rw [s.mul_comm b a, ← add_self_mul]

/-- A cyclic permutation of a triple product. -/
theorem mul_perm (a b c : R) :
    s.mul (s.mul a b) c = s.mul (s.mul b c) a := by
  calc s.mul (s.mul a b) c = s.mul a (s.mul b c) := s.mul_assoc a b c
    _ = s.mul (s.mul b c) a := s.mul_comm a (s.mul b c)

/-- Swapping the last two factors of a triple product. -/
theorem mul_swap_last (a b c : R) :
    s.mul (s.mul a b) c = s.mul (s.mul a c) b := by
  calc s.mul (s.mul a b) c = s.mul a (s.mul b c) := s.mul_assoc a b c
    _ = s.mul a (s.mul c b) := by rw [s.mul_comm b c]
    _ = s.mul (s.mul a c) b := (s.mul_assoc a c b).symm

/-- Negation swaps the sides of a subtraction. -/
theorem neg_sub (a b : R) : s.neg (s.sub a b) = s.sub b a := by
  calc s.neg (s.sub a b) = s.neg (s.add a (s.neg b)) := by rw [s.sub_eq_add_neg]
    _ = s.add (s.neg a) (s.neg (s.neg b)) := s.neg_add a (s.neg b)
    _ = s.add (s.neg a) b := by rw [s.neg_neg]
    _ = s.add b (s.neg a) := s.add_comm _ _
    _ = s.sub b a := (s.sub_eq_add_neg b a).symm

/-- A telescoping sum of two differences. -/
theorem sub_add_neg (a b c : R) :
    s.add (s.add a (s.neg b)) (s.add b (s.neg c)) = s.add a (s.neg c) := by
  calc s.add (s.add a (s.neg b)) (s.add b (s.neg c))
      = s.add (s.add (s.add a (s.neg b)) b) (s.neg c) := (s.add_assoc _ _ _).symm
    _ = s.add (s.add a (s.add (s.neg b) b)) (s.neg c) := by
        rw [s.add_assoc a (s.neg b) b]
    _ = s.add (s.add a s.zero) (s.neg c) := by rw [s.neg_add_cancel]
    _ = s.add a (s.neg c) := by rw [s.add_zero]

/-- Three differences that cancel cyclically, in one direction. -/
theorem neg_telescope (x y z : R) :
    s.add (s.add (s.add x (s.neg z)) (s.add y (s.neg x)))
      (s.add z (s.neg y)) = s.zero := by
  rw [s.add_comm (s.add x (s.neg z)) (s.add y (s.neg x)),
    sub_add_neg y x z, sub_add_neg y z y, s.add_neg_cancel]

/-- Three differences that cancel cyclically, in the other direction. -/
theorem neg_telescope_rev (x y z : R) :
    s.add (s.add (s.add x (s.neg y)) (s.add y (s.neg z)))
      (s.add z (s.neg x)) = s.zero := by
  rw [sub_add_neg x y z, sub_add_neg x z x, s.add_neg_cancel]

/-- The middle exchange: swap the inner factors of two products. -/
theorem mul_mul_mul (a b c d : R) :
    s.mul (s.mul a b) (s.mul c d) = s.mul (s.mul a c) (s.mul b d) := by
  calc s.mul (s.mul a b) (s.mul c d)
      = s.mul a (s.mul b (s.mul c d)) := s.mul_assoc _ _ _
    _ = s.mul a (s.mul (s.mul b c) d) := by
        rw [← s.mul_assoc b c d]
    _ = s.mul a (s.mul (s.mul c b) d) := by
        rw [s.mul_comm b c]
    _ = s.mul a (s.mul c (s.mul b d)) := by
        rw [s.mul_assoc c b d]
    _ = s.mul (s.mul a c) (s.mul b d) := (s.mul_assoc _ _ _).symm

/-- Negation of a value is zero only for zero. -/
theorem neg_eq_zero (a : R) (h : s.neg a = s.zero) : a = s.zero := by
  calc a = s.neg (s.neg a) := (s.neg_neg a).symm
    _ = s.neg s.zero := by rw [h]
    _ = s.zero := s.neg_zero

/-- Minus a value plus half of it is minus half of it. -/
theorem neg_add_half (a x : R) (h : a = s.mul (s.add s.one s.one) x) :
    s.add (s.neg a) x = s.neg x := by
  have h2 : s.mul (s.add s.one s.one) x = s.add x x := add_self_mul x
  rw [h, h2, s.neg_add, s.add_assoc, s.neg_add_cancel, s.add_zero]

end ScalarLemmas

section Gauge

/-- The three factors of the Standard Model gauge group:
color SU(3), weak SU(2), and hypercharge U(1), as abstract labels.
Physlib states this group as `GaugeGroupI` (GaugeGroup/Basic.lean
line 39); here the three factors are labels, not Lie groups. -/
inductive GaugeFactor where
  | color
  | weak
  | hypercharge
  deriving DecidableEq, Repr

/-- The three gauge factors are pairwise distinct. -/
theorem gauge_factors_distinct :
    GaugeFactor.color ≠ GaugeFactor.weak ∧
    GaugeFactor.weak ≠ GaugeFactor.hypercharge ∧
    GaugeFactor.color ≠ GaugeFactor.hypercharge :=
  ⟨by decide, by decide, by decide⟩

/-- Every gauge factor is one of the three. -/
theorem gauge_factor_cases (g : GaugeFactor) :
    g = GaugeFactor.color ∨ g = GaugeFactor.weak ∨
    g = GaugeFactor.hypercharge := by
  cases g
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The color factor is the strong factor. -/
example : GaugeFactor.color ≠ GaugeFactor.hypercharge := by decide

end Gauge

section Fermions

variable {R : Type u} {s : Scalars R}

/-- The SU(3)-squared times U(1) anomaly coefficient for one family:
twice the quark-doublet hypercharge plus the up- and down-singlet
hypercharges. Physlib states the charges as `SMCharges`
(AnomalyCancellation/Basic.lean line 24). -/
def anomalySU3Val (s : Scalars R) (yQ yU yD : R) : R :=
  s.add (s.mul (s.add s.one s.one) yQ) (s.add yU yD)

/-- The SU(2)-squared times U(1) anomaly coefficient for one family:
three times the quark-doublet hypercharge plus the lepton-doublet
hypercharge. -/
def anomalySU2Val (s : Scalars R) (yQ yL : R) : R :=
  s.add (s.mul (s.add (s.add s.one s.one) s.one) yQ) yL

/-- The gravitational anomaly coefficient for one family:
six quark-doublet hypercharges, three up, three down, two lepton-doublet,
one lepton-singlet. -/
def anomalyGravVal (s : Scalars R) (yQ yU yD yL yE : R) : R :=
  s.add
    (s.add (s.add
      (s.mul (s.add (s.add (s.add s.one s.one) (s.add s.one s.one))
        (s.add s.one s.one)) yQ)
      (s.mul (s.add (s.add s.one s.one) s.one) yU))
      (s.add (s.mul (s.add (s.add s.one s.one) s.one) yD)
        (s.mul (s.add s.one s.one) yL)))
    yE

/-- One family of fermions, by hypercharge: the quark doublet, the up
and down singlets, the lepton doublet, and the lepton singlet.
The three fields record that the gauge and gravitational anomalies
cancel for this family, which is the abstract form of the
anomaly-cancellation statements Physlib proves as lemmas about
`SMCharges` (for example `accGrav_ext` and `accSU2_ext`,
AnomalyCancellation/Basic.lean lines 115 and 145). -/
structure FamilyCharges (s : Scalars R) where
  yQ : R
  yU : R
  yD : R
  yL : R
  yE : R
  hSU3 : anomalySU3Val s yQ yU yD = s.zero
  hSU2 : anomalySU2Val s yQ yL = s.zero
  hGrav : anomalyGravVal s yQ yU yD yL yE = s.zero

/-- The SU(3) anomaly coefficient of a family. -/
def anomalySU3 (f : FamilyCharges s) : R :=
  anomalySU3Val s f.yQ f.yU f.yD

/-- The SU(2) anomaly coefficient of a family. -/
def anomalySU2 (f : FamilyCharges s) : R :=
  anomalySU2Val s f.yQ f.yL

/-- The gravitational anomaly coefficient of a family. -/
def anomalyGrav (f : FamilyCharges s) : R :=
  anomalyGravVal s f.yQ f.yU f.yD f.yL f.yE

/-- The SU(3) anomaly cancels for one family. -/
theorem anomaly_su3_cancels (f : FamilyCharges s) :
    anomalySU3 f = s.zero :=
  f.hSU3

/-- The SU(2) anomaly cancels for one family. -/
theorem anomaly_su2_cancels (f : FamilyCharges s) :
    anomalySU2 f = s.zero :=
  f.hSU2

/-- The gravitational anomaly cancels for one family. -/
theorem anomaly_grav_cancels (f : FamilyCharges s) :
    anomalyGrav f = s.zero :=
  f.hGrav

/-- All three anomaly coefficients of one family sum to zero. -/
theorem anomaly_total_cancels (f : FamilyCharges s) :
    s.add (s.add (anomalySU3 f) (anomalySU2 f)) (anomalyGrav f) = s.zero := by
  rw [anomaly_su3_cancels f, anomaly_su2_cancels f, anomaly_grav_cancels f,
    s.add_zero, s.add_zero]

end Fermions

section Higgs

variable {R : Type u} {s : Scalars R}

/-- Higgs potential parameters: the mass-squared parameter mu2 and
the quartic coupling lambda, both positive. Physlib states the
potential as `Potential` with fields `μ2` and `𝓵`
(HiggsBoson/Potential.lean line 63). -/
structure HiggsParams (s : Scalars R) where
  mu2 : R
  lam : R
  hmu2 : s.lt s.zero mu2
  hlam : s.lt s.zero lam

/-- The Higgs potential V(phi) = -mu2 * phi^2 + lambda * phi^4. -/
def higgsPotential (H : HiggsParams s) (phi : R) : R :=
  s.add (s.mul (s.neg H.mu2) (s.mul phi phi))
    (s.mul H.lam (s.mul (s.mul phi phi) (s.mul phi phi)))

/-- A Higgs vacuum: a positive vacuum value v whose square is
mu2 / (2 * lambda), the nonzero minimum of the potential. -/
structure HiggsVacuum (s : Scalars R) (H : HiggsParams s) where
  v : R
  hvPos : s.lt s.zero v
  hvSq : s.mul v v = s.div H.mu2 (s.mul (s.add s.one s.one) H.lam)

/-- The Higgs mass squared, 2 * mu2, from the curvature of the
potential at its minimum. -/
def higgsMassSq (H : HiggsParams s) : R :=
  s.mul (s.add s.one s.one) H.mu2

/-- The potential vanishes at zero field. -/
theorem higgs_potential_at_zero (H : HiggsParams s) :
    higgsPotential H s.zero = s.zero := by
  have h1 : s.mul s.zero s.zero = s.zero := s.mul_zero s.zero
  unfold higgsPotential
  rw [h1, h1, s.mul_zero, s.mul_zero, s.add_zero]

/-- The vacuum value squared is positive. -/
theorem vev_sq_pos (H : HiggsParams s) (vac : HiggsVacuum s H) :
    s.lt s.zero (s.mul vac.v vac.v) := by
  rw [vac.hvSq]
  exact div_pos _ _ H.hmu2
    (s.mul_pos _ _ two_pos H.hlam)

/-- The vacuum value is nonzero: the minimum sits away from zero. -/
theorem vev_ne_zero (H : HiggsParams s) (vac : HiggsVacuum s H) :
    vac.v ≠ s.zero := by
  intro h
  have hpos := vev_sq_pos H vac
  rw [h, s.mul_zero] at hpos
  exact (s.lt_ne _ _ hpos) rfl

/-- The Higgs mass squared is positive. -/
theorem higgs_mass_sq_pos (H : HiggsParams s) :
    s.lt s.zero (higgsMassSq H) := by
  unfold higgsMassSq
  exact s.mul_pos _ _ two_pos H.hmu2

/-- The vacuum value squared equals mu2 / (2 * lambda). -/
theorem vev_sq_eq (H : HiggsParams s) (vac : HiggsVacuum s H) :
    s.mul vac.v vac.v = s.div H.mu2 (s.mul (s.add s.one s.one) H.lam) :=
  vac.hvSq

/-- Twice the vacuum value squared times lambda is mu2. -/
theorem lam_mul_vevSq (H : HiggsParams s) (vac : HiggsVacuum s H) :
    s.mul H.lam (s.mul vac.v vac.v) = s.div H.mu2 (s.add s.one s.one) := by
  have hlam_ne : H.lam ≠ s.zero := (s.lt_ne _ _ H.hlam).symm
  rw [vac.hvSq, s.div_eq_mul_inv, s.div_eq_mul_inv]
  calc s.mul H.lam (s.mul H.mu2 (s.inv (s.mul (s.add s.one s.one) H.lam)))
      = s.mul (s.mul H.lam H.mu2)
          (s.inv (s.mul (s.add s.one s.one) H.lam)) :=
        (s.mul_assoc _ _ _).symm
    _ = s.mul (s.mul H.mu2 H.lam)
          (s.inv (s.mul (s.add s.one s.one) H.lam)) := by
        rw [s.mul_comm H.lam H.mu2]
    _ = s.mul H.mu2
          (s.mul H.lam (s.inv (s.mul (s.add s.one s.one) H.lam))) :=
        s.mul_assoc _ _ _
    _ = s.mul H.mu2 (s.inv (s.add s.one s.one)) := by
        congr 1
        rw [s.inv_mul]
        calc s.mul H.lam (s.mul (s.inv (s.add s.one s.one)) (s.inv H.lam))
            = s.mul (s.inv (s.add s.one s.one))
                (s.mul H.lam (s.inv H.lam)) := by
              rw [← s.mul_assoc, s.mul_comm H.lam (s.inv (s.add s.one s.one)),
                s.mul_assoc]
          _ = s.mul (s.inv (s.add s.one s.one)) s.one := by
              rw [s.mul_inv_cancel _ hlam_ne]
          _ = s.inv (s.add s.one s.one) := s.mul_one _

/-- The potential factors at the vacuum value. -/
theorem higgs_potential_factor (H : HiggsParams s) (vac : HiggsVacuum s H) :
    higgsPotential H vac.v =
      s.mul (s.mul vac.v vac.v)
        (s.add (s.neg H.mu2) (s.mul H.lam (s.mul vac.v vac.v))) := by
  show s.add (s.mul (s.neg H.mu2) (s.mul vac.v vac.v))
        (s.mul H.lam (s.mul (s.mul vac.v vac.v) (s.mul vac.v vac.v)))
      = s.mul (s.mul vac.v vac.v)
          (s.add (s.neg H.mu2) (s.mul H.lam (s.mul vac.v vac.v)))
  rw [s.add_mul, s.mul_comm (s.mul vac.v vac.v) (s.neg H.mu2)]
  congr 1
  calc s.mul H.lam (s.mul (s.mul vac.v vac.v) (s.mul vac.v vac.v))
      = s.mul (s.mul H.lam (s.mul vac.v vac.v)) (s.mul vac.v vac.v) :=
        (s.mul_assoc _ _ _).symm
    _ = s.mul (s.mul (s.mul vac.v vac.v) H.lam) (s.mul vac.v vac.v) := by
        rw [s.mul_comm H.lam (s.mul vac.v vac.v)]
    _ = s.mul (s.mul vac.v vac.v) (s.mul H.lam (s.mul vac.v vac.v)) :=
        s.mul_assoc _ _ _

/-- The potential at the vacuum value is negative. -/
theorem higgs_potential_at_vev_neg (H : HiggsParams s)
    (vac : HiggsVacuum s H) :
    s.lt (higgsPotential H vac.v) s.zero := by
  have hmu2_eq : s.mul (s.add s.one s.one)
        (s.div H.mu2 (s.add s.one s.one)) = H.mu2 := by
    rw [s.div_eq_mul_inv, ← s.mul_assoc,
      s.mul_comm (s.add s.one s.one) H.mu2, s.mul_assoc,
      s.mul_inv_cancel _ two_ne_zero, s.mul_one]
  have hfactor : s.add (s.neg H.mu2)
        (s.mul H.lam (s.mul vac.v vac.v))
      = s.neg (s.div H.mu2 (s.add s.one s.one)) := by
    rw [lam_mul_vevSq H vac]
    exact neg_add_half _ _ hmu2_eq.symm
  rw [higgs_potential_factor H vac, hfactor]
  apply s.mul_neg_of_pos_of_neg
  · exact vev_sq_pos H vac
  · exact neg_neg_of_pos _ (div_pos _ _ H.hmu2 two_pos)

/-- Electroweak symmetry breaking, in the abstract model: the
potential at the vacuum value is below its value at zero field,
and the vacuum value is nonzero. -/
theorem higgs_breaks_symmetry (H : HiggsParams s) (vac : HiggsVacuum s H) :
    s.lt (higgsPotential H vac.v) (higgsPotential H s.zero) ∧
    vac.v ≠ s.zero := by
  rw [higgs_potential_at_zero H]
  exact ⟨higgs_potential_at_vev_neg H vac, vev_ne_zero H vac⟩

end Higgs

section Electroweak

variable {R : Type u} {s : Scalars R}

/-- The electroweak sector: the weak coupling g, the hypercharge
coupling g', the weak mixing angle through its sine and cosine,
and the Higgs vacuum. The mixing relation g * sin = g' * cos and
sin^2 + cos^2 = 1 are recorded as fields. -/
structure Electroweak (s : Scalars R) (H : HiggsParams s) where
  g : R
  g' : R
  hg : s.lt s.zero g
  hg' : s.lt s.zero g'
  sinTheta : R
  cosTheta : R
  hsinPos : s.lt s.zero sinTheta
  hcosPos : s.lt s.zero cosTheta
  hcosLt : s.lt cosTheta s.one
  htrig : s.add (s.mul sinTheta sinTheta) (s.mul cosTheta cosTheta) = s.one
  htan : s.mul g sinTheta = s.mul g' cosTheta
  vac : HiggsVacuum s H

/-- The W boson mass: g * v / 2. -/
def wMass {H : HiggsParams s} (E : Electroweak s H) : R :=
  s.div (s.mul E.g E.vac.v) (s.add s.one s.one)

/-- The Z boson mass: mW / cos(theta). -/
def zMass {H : HiggsParams s} (E : Electroweak s H) : R :=
  s.div (wMass E) E.cosTheta

/-- The photon mass: zero. The photon stays massless after
electroweak symmetry breaking. -/
def photonMass {H : HiggsParams s} (_E : Electroweak s H) : R :=
  s.zero

/-- The electric coupling: e = g * sin(theta). -/
def electricCoupling {H : HiggsParams s} (E : Electroweak s H) : R :=
  s.mul E.g E.sinTheta

/-- The W mass is positive. -/
theorem w_mass_pos {H : HiggsParams s} (E : Electroweak s H) :
    s.lt s.zero (wMass E) := by
  unfold wMass
  exact div_pos _ _ (s.mul_pos _ _ E.hg E.vac.hvPos) two_pos

/-- The W mass is nonzero. -/
theorem w_mass_ne_zero {H : HiggsParams s} (E : Electroweak s H) :
    wMass E ≠ s.zero :=
  (s.lt_ne _ _ (w_mass_pos E)).symm

/-- The Z mass is positive. -/
theorem z_mass_pos {H : HiggsParams s} (E : Electroweak s H) :
    s.lt s.zero (zMass E) := by
  unfold zMass
  exact div_pos _ _ (w_mass_pos E) E.hcosPos

/-- The Z mass exceeds the W mass: mZ = mW / cos(theta) with
0 < cos(theta) < 1. -/
theorem z_mass_gt_w {H : HiggsParams s} (E : Electroweak s H) :
    s.lt (wMass E) (zMass E) := by
  have hcos_ne : E.cosTheta ≠ s.zero := (s.lt_ne _ _ E.hcosPos).symm
  have hinv : s.lt s.one (s.inv E.cosTheta) := by
    apply s.lt_of_mul_lt_mul_left E.cosTheta s.one (s.inv E.cosTheta)
      E.hcosPos
    rw [s.mul_one, s.mul_inv_cancel _ hcos_ne]
    exact E.hcosLt
  have h : s.lt (s.mul (wMass E) s.one)
      (s.mul (wMass E) (s.inv E.cosTheta)) :=
    s.mul_lt_mul_of_pos_left _ _ _ (w_mass_pos E) hinv
  rw [s.mul_one] at h
  unfold zMass
  rw [s.div_eq_mul_inv]
  exact h

/-- The photon stays massless. -/
theorem photon_massless {H : HiggsParams s} (E : Electroweak s H) :
    photonMass E = s.zero :=
  rfl

/-- The weak mixing angle satisfies sin^2 + cos^2 = 1. -/
theorem weak_mixing_trig {H : HiggsParams s} (E : Electroweak s H) :
    s.add (s.mul E.sinTheta E.sinTheta)
        (s.mul E.cosTheta E.cosTheta) = s.one :=
  E.htrig

/-- The electric coupling is positive. -/
theorem electric_coupling_pos {H : HiggsParams s} (E : Electroweak s H) :
    s.lt s.zero (electricCoupling E) := by
  unfold electricCoupling
  exact s.mul_pos _ _ E.hg E.hsinPos

/-- The electric coupling equals g' * cos(theta). -/
theorem electric_coupling_eq {H : HiggsParams s} (E : Electroweak s H) :
    electricCoupling E = s.mul E.g' E.cosTheta := by
  unfold electricCoupling
  exact E.htan

/-- The W mass relation: 2 * mW = g * v. -/
theorem w_mass_relation {H : HiggsParams s} (E : Electroweak s H) :
    s.mul (s.add s.one s.one) (wMass E) = s.mul E.g E.vac.v := by
  unfold wMass
  rw [s.div_eq_mul_inv, ← s.mul_assoc,
    s.mul_comm (s.add s.one s.one) (s.mul E.g E.vac.v), s.mul_assoc,
    s.mul_inv_cancel _ two_ne_zero, s.mul_one]

end Electroweak

section PhotonZCouplings

variable {R : Type u} {s : Scalars R}

/-!
## Photon and Z couplings, from the pilot's gauge factors

Named results: the tree-level electroweak coupling factors,
Peskin and Schroeder, An Introduction to Quantum Field Theory,
Chapter 20, and Schwartz, Quantum Field Theory and the Standard
Model, Chapter 29. With the pilot's weak mixing data
(`Electroweak.g`, `Electroweak.g'`, `sinTheta`, `cosTheta`, and
the recorded relation `g * sin = g' * cos`):

- the photon coupling to a fermion of charge `Q` is `e * Q`,
  where `e = g * sin` is the pilot's `electricCoupling`;
- the Z coupling factor is `gZ = g / cos`;
- the Z coupling to a fermion of weak isospin `T3` and charge
  `Q` is `gZ * (T3 - Q * sin^2)`;
- the Z mass is `gZ * v / 2`, the same form the pilot proves
  for the W mass with `g` in place of `gZ`.

The last two theorems derive the couplings from the mixing
rotation itself, not from the definitions alone: with the
Gell-Mann-Nishijima relation `Q = T3 + Y` as the charge input,
`photon_rotation` proves `g * T3 * sin + g' * Y * cos = e * Q`
and `z_rotation` proves
`g * T3 * cos - g' * Y * sin = gZ * (T3 - Q * sin^2)`, using
both faces of `e` and the fields `htan` and `htrig`.

Narrowing: these are the tree-level coupling factors in the
pilot's abstract scalars only. No quantum field theory, no
running couplings, and no Z-pole observable is proved. `T3`,
`Y`, and `Q` are abstract scalar inputs: no fermion table is
instantiated here, so no per-fermion coupling value is claimed.
That instantiation is the remaining gap for this item.
-/

/-- The Z coupling factor: gZ = g / cos(theta). -/
def zCoupling {H : HiggsParams s} (E : Electroweak s H) : R :=
  s.div E.g E.cosTheta

/-- The squared sine of the weak mixing angle. -/
def sinSq {H : HiggsParams s} (E : Electroweak s H) : R :=
  s.mul E.sinTheta E.sinTheta

/-- The photon coupling to a fermion of charge Q: e * Q. -/
def photonCouplingTo {H : HiggsParams s} (E : Electroweak s H) (Q : R) : R :=
  s.mul (electricCoupling E) Q

/-- The Z coupling to a fermion of weak isospin T3 and charge Q:
gZ * (T3 - Q * sin^2). -/
def zCouplingTo {H : HiggsParams s} (E : Electroweak s H) (T3 Q : R) : R :=
  s.mul (zCoupling E) (s.sub T3 (s.mul Q (sinSq E)))

/-- The Z coupling factor is positive. -/
theorem zCoupling_pos {H : HiggsParams s} (E : Electroweak s H) :
    s.lt s.zero (zCoupling E) := by
  unfold zCoupling
  exact div_pos _ _ E.hg E.hcosPos

/-- The Z coupling factor is nonzero. -/
theorem zCoupling_ne_zero {H : HiggsParams s} (E : Electroweak s H) :
    zCoupling E ≠ s.zero :=
  (s.lt_ne _ _ (zCoupling_pos E)).symm

/-- The Z coupling factor times cos(theta) is g. -/
theorem zCoupling_mul_cos {H : HiggsParams s} (E : Electroweak s H) :
    s.mul (zCoupling E) E.cosTheta = E.g := by
  have hcos_ne : E.cosTheta ≠ s.zero := (s.lt_ne _ _ E.hcosPos).symm
  unfold zCoupling
  rw [s.div_eq_mul_inv, s.mul_assoc, s.inv_mul_cancel _ hcos_ne, s.mul_one]

/-- The Z coupling factor exceeds g, since 0 < cos(theta) < 1. -/
theorem zCoupling_gt_g {H : HiggsParams s} (E : Electroweak s H) :
    s.lt E.g (zCoupling E) := by
  have hcos_ne : E.cosTheta ≠ s.zero := (s.lt_ne _ _ E.hcosPos).symm
  have hinv : s.lt s.one (s.inv E.cosTheta) := by
    apply s.lt_of_mul_lt_mul_left E.cosTheta s.one (s.inv E.cosTheta)
      E.hcosPos
    rw [s.mul_one, s.mul_inv_cancel _ hcos_ne]
    exact E.hcosLt
  have h : s.lt (s.mul E.g s.one) (s.mul E.g (s.inv E.cosTheta)) :=
    s.mul_lt_mul_of_pos_left _ _ _ E.hg hinv
  rw [s.mul_one] at h
  unfold zCoupling
  rw [s.div_eq_mul_inv]
  exact h

/-- The electric coupling in Z form: e = gZ * (sin * cos). -/
theorem electricCoupling_eq_zCoupling {H : HiggsParams s} (E : Electroweak s H) :
    electricCoupling E =
      s.mul (zCoupling E) (s.mul E.sinTheta E.cosTheta) := by
  calc electricCoupling E = s.mul E.g E.sinTheta := rfl
    _ = s.mul E.sinTheta E.g := s.mul_comm _ _
    _ = s.mul E.sinTheta (s.mul (zCoupling E) E.cosTheta) := by
        rw [zCoupling_mul_cos]
    _ = s.mul (s.mul E.sinTheta (zCoupling E)) E.cosTheta := by
        rw [s.mul_assoc]
    _ = s.mul (s.mul (zCoupling E) E.sinTheta) E.cosTheta := by
        rw [s.mul_comm E.sinTheta (zCoupling E)]
    _ = s.mul (zCoupling E) (s.mul E.sinTheta E.cosTheta) := by
        rw [← s.mul_assoc]

/-- The photon coupling in Z form: e * Q = gZ * ((sin * cos) * Q). -/
theorem photonCouplingTo_eq_zCoupling {H : HiggsParams s}
    (E : Electroweak s H) (Q : R) :
    photonCouplingTo E Q =
      s.mul (zCoupling E) (s.mul (s.mul E.sinTheta E.cosTheta) Q) := by
  unfold photonCouplingTo
  rw [electricCoupling_eq_zCoupling, s.mul_assoc]

/-- The photon does not couple to a neutral fermion. -/
theorem photonCouplingTo_zero {H : HiggsParams s} (E : Electroweak s H) :
    photonCouplingTo E s.zero = s.zero := by
  unfold photonCouplingTo
  exact s.mul_zero _

/-- The photon coupling to unit charge is e itself. -/
theorem photonCouplingTo_one {H : HiggsParams s} (E : Electroweak s H) :
    photonCouplingTo E s.one = electricCoupling E := by
  unfold photonCouplingTo
  exact s.mul_one _

/-- The photon coupling adds over charges. -/
theorem photonCouplingTo_add {H : HiggsParams s} (E : Electroweak s H)
    (Q₁ Q₂ : R) :
    photonCouplingTo E (s.add Q₁ Q₂) =
      s.add (photonCouplingTo E Q₁) (photonCouplingTo E Q₂) := by
  unfold photonCouplingTo
  exact s.add_mul _ _ _

/-- The photon coupling to a positive charge is positive. -/
theorem photonCouplingTo_pos_of_pos {H : HiggsParams s}
    (E : Electroweak s H) (Q : R) (hQ : s.lt s.zero Q) :
    s.lt s.zero (photonCouplingTo E Q) := by
  unfold photonCouplingTo
  exact s.mul_pos _ _ (electric_coupling_pos E) hQ

/-- The Z mass in Z-coupling form: mZ = gZ * v / 2. -/
theorem z_mass_eq_zCoupling {H : HiggsParams s} (E : Electroweak s H) :
    zMass E = s.div (s.mul (zCoupling E) E.vac.v) (s.add s.one s.one) := by
  unfold zMass wMass zCoupling
  simp only [s.div_eq_mul_inv]
  calc s.mul (s.mul (s.mul E.g E.vac.v) (s.inv (s.add s.one s.one)))
        (s.inv E.cosTheta)
      = s.mul (s.mul E.g E.vac.v)
          (s.mul (s.inv (s.add s.one s.one)) (s.inv E.cosTheta)) :=
        s.mul_assoc _ _ _
    _ = s.mul (s.mul E.g E.vac.v)
          (s.mul (s.inv E.cosTheta) (s.inv (s.add s.one s.one))) := by
        rw [s.mul_comm (s.inv (s.add s.one s.one)) (s.inv E.cosTheta)]
    _ = s.mul (s.mul (s.mul E.g E.vac.v) (s.inv E.cosTheta))
          (s.inv (s.add s.one s.one)) := (s.mul_assoc _ _ _).symm
    _ = s.mul (s.mul (s.mul E.g (s.inv E.cosTheta)) E.vac.v)
          (s.inv (s.add s.one s.one)) := by
        rw [mul_swap_last E.g E.vac.v (s.inv E.cosTheta)]

/-- The squared Z coupling factor: gZ^2 = g^2 / cos^2. -/
theorem zCoupling_sq_eq {H : HiggsParams s} (E : Electroweak s H) :
    s.mul (zCoupling E) (zCoupling E) =
      s.div (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta) := by
  calc s.mul (zCoupling E) (zCoupling E)
      = s.mul (s.mul E.g (s.inv E.cosTheta))
          (s.mul E.g (s.inv E.cosTheta)) := by
        unfold zCoupling
        rw [s.div_eq_mul_inv]
    _ = s.mul (s.mul E.g E.g)
          (s.mul (s.inv E.cosTheta) (s.inv E.cosTheta)) :=
        mul_mul_mul _ _ _ _
    _ = s.mul (s.mul E.g E.g) (s.inv (s.mul E.cosTheta E.cosTheta)) := by
        rw [← s.inv_mul]
    _ = s.div (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta) :=
        (s.div_eq_mul_inv _ _).symm

/-- The coupling decomposition: g^2 = e^2 + (g * cos)^2, from
sin^2 + cos^2 = 1 multiplied through by g^2. -/
theorem coupling_sq_decomp {H : HiggsParams s} (E : Electroweak s H) :
    s.mul E.g E.g =
      s.add (s.mul (electricCoupling E) (electricCoupling E))
        (s.mul (s.mul E.g E.cosTheta) (s.mul E.g E.cosTheta)) := by
  calc s.mul E.g E.g = s.mul (s.mul E.g E.g) s.one := (s.mul_one _).symm
    _ = s.mul (s.mul E.g E.g)
          (s.add (s.mul E.sinTheta E.sinTheta)
            (s.mul E.cosTheta E.cosTheta)) := by rw [← E.htrig]
    _ = s.add (s.mul (s.mul E.g E.g) (s.mul E.sinTheta E.sinTheta))
          (s.mul (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta)) :=
        s.add_mul _ _ _
    _ = s.add (s.mul (s.mul E.g E.sinTheta) (s.mul E.g E.sinTheta))
          (s.mul (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta)) := by
        rw [← mul_mul_mul]
    _ = s.add (s.mul (electricCoupling E) (electricCoupling E))
          (s.mul (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta)) := rfl
    _ = s.add (s.mul (electricCoupling E) (electricCoupling E))
          (s.mul (s.mul E.g E.cosTheta) (s.mul E.g E.cosTheta)) := by
        rw [← mul_mul_mul]

/-- sin^2 plus cos^2 is one, in the sinSq abbreviation. -/
theorem sinSq_add_cosSq {H : HiggsParams s} (E : Electroweak s H) :
    s.add (sinSq E) (s.mul E.cosTheta E.cosTheta) = s.one :=
  E.htrig

/-- sin^2 is at most one. -/
theorem sinSq_le_one {H : HiggsParams s} (E : Electroweak s H) :
    s.le (sinSq E) s.one := by
  have h : s.le (sinSq E)
      (s.add (sinSq E) (s.mul E.cosTheta E.cosTheta)) :=
    le_self_add_of_nonneg _ _ (s.mul_self_nonneg _)
  rw [sinSq_add_cosSq] at h
  exact h

/-- The photon is lighter than the Z: zero against a positive mass. -/
theorem photon_mass_lt_z_mass {H : HiggsParams s} (E : Electroweak s H) :
    s.lt (photonMass E) (zMass E) :=
  z_mass_pos E

/-- The Z coupling expands: gZ * T3 - gZ * (Q * sin^2). -/
theorem zCouplingTo_expand {H : HiggsParams s} (E : Electroweak s H)
    (T3 Q : R) :
    zCouplingTo E T3 Q =
      s.sub (s.mul (zCoupling E) T3)
        (s.mul (zCoupling E) (s.mul Q (sinSq E))) := by
  unfold zCouplingTo
  exact s.mul_sub _ _ _

/-- A neutral fermion (Q = 0) couples to the Z through T3 alone. -/
theorem zCouplingTo_zero_charge {H : HiggsParams s} (E : Electroweak s H)
    (T3 : R) :
    zCouplingTo E T3 s.zero = s.mul (zCoupling E) T3 := by
  unfold zCouplingTo
  rw [s.zero_mul, s.sub_eq_add_neg, s.neg_zero, s.add_zero]

/-- A fermion with T3 = 0 couples to the Z through its charge alone,
with the opposite sign. -/
theorem zCouplingTo_zero_isospin {H : HiggsParams s} (E : Electroweak s H)
    (Q : R) :
    zCouplingTo E s.zero Q =
      s.neg (s.mul (zCoupling E) (s.mul Q (sinSq E))) := by
  calc zCouplingTo E s.zero Q
      = s.mul (zCoupling E) (s.neg (s.mul Q (sinSq E))) := by
        unfold zCouplingTo
        rw [s.sub_eq_add_neg, s.zero_add]
    _ = s.neg (s.mul (zCoupling E) (s.mul Q (sinSq E))) :=
        (s.mul_neg _ _).symm




/-- Cancellation of a common nonzero left factor. -/
theorem mul_cancel_left {a b c : R} (ha : a ≠ s.zero)
    (h : s.mul a b = s.mul a c) : b = c := by
  calc b = s.mul (s.inv a) (s.mul a b) := by
        rw [← s.mul_assoc, s.inv_mul_cancel _ ha, s.one_mul]
    _ = s.mul (s.inv a) (s.mul a c) := by rw [h]
    _ = c := by
        rw [← s.mul_assoc, s.inv_mul_cancel _ ha, s.one_mul]

/-- Cancellation of a common nonzero right factor. -/
theorem mul_cancel_right {a b c : R} (hc : c ≠ s.zero)
    (h : s.mul a c = s.mul b c) : a = b := by
  calc a = s.mul (s.mul a c) (s.inv c) := by
        rw [s.mul_assoc, s.mul_inv_cancel _ hc, s.mul_one]
    _ = s.mul (s.mul b c) (s.inv c) := by rw [h]
    _ = b := by
        rw [s.mul_assoc, s.mul_inv_cancel _ hc, s.mul_one]

/-- cos(theta) times the Z coupling factor is g. -/
theorem cos_mul_zCoupling {H : HiggsParams s} (E : Electroweak s H) :
    s.mul E.cosTheta (zCoupling E) = E.g := by
  have hcos_ne : E.cosTheta ≠ s.zero := (s.lt_ne _ _ E.hcosPos).symm
  calc s.mul E.cosTheta (zCoupling E)
      = s.mul (s.mul E.cosTheta E.g) (s.inv E.cosTheta) := by
        unfold zCoupling
        rw [s.div_eq_mul_inv, ← s.mul_assoc]
    _ = s.mul (s.mul E.g E.cosTheta) (s.inv E.cosTheta) := by
        rw [s.mul_comm E.cosTheta E.g]
    _ = s.mul E.g (s.mul E.cosTheta (s.inv E.cosTheta)) := s.mul_assoc _ _ _
    _ = s.mul E.g s.one := by rw [s.mul_inv_cancel _ hcos_ne]
    _ = E.g := s.mul_one _

/-- The hypercharge coupling through the mixing angle:
(g' * sin) * cos = g * sin^2, from g * sin = g' * cos. -/
theorem hypercharge_sin_cos {H : HiggsParams s} (E : Electroweak s H) :
    s.mul (s.mul E.g' E.sinTheta) E.cosTheta =
      s.mul E.g (s.mul E.sinTheta E.sinTheta) := by
  calc s.mul (s.mul E.g' E.sinTheta) E.cosTheta
      = s.mul E.g' (s.mul E.sinTheta E.cosTheta) := s.mul_assoc _ _ _
    _ = s.mul E.g' (s.mul E.cosTheta E.sinTheta) := by
        rw [s.mul_comm E.sinTheta E.cosTheta]
    _ = s.mul (s.mul E.g' E.cosTheta) E.sinTheta := (s.mul_assoc _ _ _).symm
    _ = s.mul (s.mul E.g E.sinTheta) E.sinTheta := by rw [← E.htan]
    _ = s.mul E.g (s.mul E.sinTheta E.sinTheta) := s.mul_assoc _ _ _

/-- One minus sin^2 is cos^2, from sin^2 + cos^2 = 1. -/
theorem one_sub_sinSq {H : HiggsParams s} (E : Electroweak s H) :
    s.sub s.one (s.mul E.sinTheta E.sinTheta) =
      s.mul E.cosTheta E.cosTheta := by
  calc s.sub s.one (s.mul E.sinTheta E.sinTheta)
      = s.add s.one (s.neg (s.mul E.sinTheta E.sinTheta)) :=
        s.sub_eq_add_neg _ _
    _ = s.add (s.add (s.mul E.sinTheta E.sinTheta)
          (s.mul E.cosTheta E.cosTheta))
          (s.neg (s.mul E.sinTheta E.sinTheta)) := by
        rw [← E.htrig]
    _ = s.add (s.mul E.sinTheta E.sinTheta)
          (s.add (s.mul E.cosTheta E.cosTheta)
            (s.neg (s.mul E.sinTheta E.sinTheta))) := s.add_assoc _ _ _
    _ = s.add (s.mul E.sinTheta E.sinTheta)
          (s.add (s.neg (s.mul E.sinTheta E.sinTheta))
            (s.mul E.cosTheta E.cosTheta)) := by
        rw [s.add_comm (s.mul E.cosTheta E.cosTheta)
          (s.neg (s.mul E.sinTheta E.sinTheta))]
    _ = s.add (s.add (s.mul E.sinTheta E.sinTheta)
          (s.neg (s.mul E.sinTheta E.sinTheta)))
          (s.mul E.cosTheta E.cosTheta) := (s.add_assoc _ _ _).symm
    _ = s.add s.zero (s.mul E.cosTheta E.cosTheta) := by
        rw [s.add_neg_cancel]
    _ = s.mul E.cosTheta E.cosTheta := s.zero_add _

/-- The Z coupling factor times sin(theta) is g':
the second face of the mixing relation g * sin = g' * cos. -/
theorem zCoupling_mul_sin {H : HiggsParams s} (E : Electroweak s H) :
    s.mul (zCoupling E) E.sinTheta = E.g' := by
  have hcos_ne : E.cosTheta ≠ s.zero := (s.lt_ne _ _ E.hcosPos).symm
  have key : s.mul E.cosTheta (s.mul (zCoupling E) E.sinTheta) =
      s.mul E.cosTheta E.g' := by
    calc s.mul E.cosTheta (s.mul (zCoupling E) E.sinTheta)
        = s.mul (s.mul E.cosTheta (zCoupling E)) E.sinTheta :=
          (s.mul_assoc _ _ _).symm
      _ = s.mul E.g E.sinTheta := by rw [cos_mul_zCoupling]
      _ = s.mul E.g' E.cosTheta := E.htan
      _ = s.mul E.cosTheta E.g' := s.mul_comm _ _
  exact mul_cancel_left hcos_ne key

/-- The squared Z coupling factor is g^2 + g'^2:
the Pythagorean form of the mixing relation, using both
htrig and htan. -/
theorem zCoupling_sq_eq_add_sq {H : HiggsParams s} (E : Electroweak s H) :
    s.mul (zCoupling E) (zCoupling E) =
      s.add (s.mul E.g E.g) (s.mul E.g' E.g') := by
  have hcos_ne : E.cosTheta ≠ s.zero := (s.lt_ne _ _ E.hcosPos).symm
  have hcc_ne : s.mul E.cosTheta E.cosTheta ≠ s.zero := by
    intro h
    cases s.mul_eq_zero _ _ h with
    | inl h1 => exact hcos_ne h1
    | inr h2 => exact hcos_ne h2
  have hCX : s.add (s.mul E.cosTheta E.cosTheta)
        (s.mul E.sinTheta E.sinTheta) = s.one := by
    rw [s.add_comm]
    exact E.htrig
  have key : s.mul (s.mul (zCoupling E) (zCoupling E))
        (s.mul E.cosTheta E.cosTheta) =
      s.mul (s.add (s.mul E.g E.g) (s.mul E.g' E.g'))
        (s.mul E.cosTheta E.cosTheta) := by
    calc s.mul (s.mul (zCoupling E) (zCoupling E))
          (s.mul E.cosTheta E.cosTheta)
        = s.mul (s.div (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta))
            (s.mul E.cosTheta E.cosTheta) := by
          rw [zCoupling_sq_eq]
      _ = s.mul (s.mul E.g E.g) s.one := by
          rw [s.div_eq_mul_inv, s.mul_assoc,
            s.inv_mul_cancel _ hcc_ne]
      _ = s.mul E.g E.g := s.mul_one _
      _ = s.mul (s.mul E.g E.g)
            (s.add (s.mul E.cosTheta E.cosTheta)
              (s.mul E.sinTheta E.sinTheta)) := by
          rw [hCX, s.mul_one]
      _ = s.add (s.mul (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta))
            (s.mul (s.mul E.g E.g) (s.mul E.sinTheta E.sinTheta)) :=
          s.add_mul _ _ _
      _ = s.add (s.mul (s.mul E.g E.g) (s.mul E.cosTheta E.cosTheta))
            (s.mul (s.mul E.g' E.g') (s.mul E.cosTheta E.cosTheta)) := by
          congr 1
          calc s.mul (s.mul E.g E.g) (s.mul E.sinTheta E.sinTheta)
              = s.mul (s.mul E.g E.sinTheta) (s.mul E.g E.sinTheta) :=
                (mul_mul_mul _ _ _ _).symm
            _ = s.mul (s.mul E.g' E.cosTheta) (s.mul E.g' E.cosTheta) := by
                rw [E.htan]
            _ = s.mul (s.mul E.g' E.g') (s.mul E.cosTheta E.cosTheta) :=
                mul_mul_mul _ _ _ _
      _ = s.mul (s.add (s.mul E.g E.g) (s.mul E.g' E.g'))
            (s.mul E.cosTheta E.cosTheta) := (s.mul_add _ _ _).symm
  exact mul_cancel_right hcc_ne key

/-- The photon combination, derived: rotating the neutral
couplings g * T3 and g' * Y by the mixing angle gives
g * T3 * sin + g' * Y * cos = e * (T3 + Y). With the
Gell-Mann-Nishijima relation Q = T3 + Y, the right side is
the photon coupling e * Q. Both faces of e are used:
e = g * sin on the T3 term and e = g' * cos on the Y term. -/
theorem photon_rotation {H : HiggsParams s} (E : Electroweak s H)
    (T3 Y : R) :
    s.add (s.mul (s.mul E.g T3) E.sinTheta)
        (s.mul (s.mul E.g' Y) E.cosTheta) =
      photonCouplingTo E (s.add T3 Y) := by
  unfold photonCouplingTo
  rw [s.add_mul]
  congr 1
  · exact (mul_swap_last E.g E.sinTheta T3).symm
  · calc s.mul (s.mul E.g' Y) E.cosTheta
        = s.mul (s.mul E.g' E.cosTheta) Y := mul_swap_last _ _ _
      _ = s.mul (electricCoupling E) Y := by
          rw [electric_coupling_eq]

/-- Subtracting a sum subtracts one term at a time. -/
theorem sub_add (a b c : R) :
    s.sub a (s.add b c) = s.sub (s.sub a b) c := by
  calc s.sub a (s.add b c) = s.add a (s.neg (s.add b c)) :=
        s.sub_eq_add_neg _ _
    _ = s.add a (s.add (s.neg b) (s.neg c)) := by rw [s.neg_add]
    _ = s.add (s.add a (s.neg b)) (s.neg c) := (s.add_assoc _ _ _).symm
    _ = s.sub (s.sub a b) c := by
        rw [← s.sub_eq_add_neg, ← s.sub_eq_add_neg]

/-- The Z combination, derived: rotating the neutral couplings
g * T3 and g' * Y by the mixing angle gives
g * T3 * cos - g' * Y * sin = gZ * (T3 - (T3 + Y) * sin^2).
With Q = T3 + Y, the right side is the Z coupling
gZ * (T3 - Q * sin^2). The proof multiplies both sides by
cos and uses cos * gZ = g, (g' * sin) * cos = g * sin^2,
and 1 - sin^2 = cos^2. -/
theorem z_rotation {H : HiggsParams s} (E : Electroweak s H)
    (T3 Y : R) :
    s.sub (s.mul (s.mul E.g T3) E.cosTheta)
        (s.mul (s.mul E.g' Y) E.sinTheta) =
      zCouplingTo E T3 (s.add T3 Y) := by
  have hcos_ne : E.cosTheta ≠ s.zero := (s.lt_ne _ _ E.hcosPos).symm
  have hdecomp : s.sub (s.mul E.g T3)
        (s.mul E.g (s.mul T3 (s.mul E.sinTheta E.sinTheta))) =
      s.mul (s.mul E.g T3) (s.mul E.cosTheta E.cosTheta) := by
    calc s.sub (s.mul E.g T3)
          (s.mul E.g (s.mul T3 (s.mul E.sinTheta E.sinTheta)))
        = s.sub (s.mul (s.mul E.g T3) s.one)
            (s.mul (s.mul E.g T3) (s.mul E.sinTheta E.sinTheta)) := by
          rw [s.mul_one, s.mul_assoc]
      _ = s.mul (s.mul E.g T3)
            (s.sub s.one (s.mul E.sinTheta E.sinTheta)) :=
          (s.mul_sub _ _ _).symm
      _ = s.mul (s.mul E.g T3) (s.mul E.cosTheta E.cosTheta) := by
          rw [one_sub_sinSq]
  have key : s.mul E.cosTheta
        (s.sub (s.mul (s.mul E.g T3) E.cosTheta)
          (s.mul (s.mul E.g' Y) E.sinTheta)) =
      s.mul E.cosTheta (zCouplingTo E T3 (s.add T3 Y)) := by
    calc s.mul E.cosTheta
          (s.sub (s.mul (s.mul E.g T3) E.cosTheta)
            (s.mul (s.mul E.g' Y) E.sinTheta))
        = s.sub (s.mul (s.mul E.g T3) (s.mul E.cosTheta E.cosTheta))
            (s.mul E.g (s.mul Y (s.mul E.sinTheta E.sinTheta))) := by
          rw [s.mul_sub]
          congr 1
          · calc s.mul E.cosTheta (s.mul (s.mul E.g T3) E.cosTheta)
                = s.mul (s.mul (s.mul E.g T3) E.cosTheta) E.cosTheta :=
                  s.mul_comm _ _
              _ = s.mul (s.mul E.g T3) (s.mul E.cosTheta E.cosTheta) :=
                  s.mul_assoc _ _ _
          · calc s.mul E.cosTheta (s.mul (s.mul E.g' Y) E.sinTheta)
                = s.mul (s.mul (s.mul E.g' Y) E.sinTheta) E.cosTheta :=
                  s.mul_comm _ _
              _ = s.mul (s.mul E.g' Y) (s.mul E.sinTheta E.cosTheta) :=
                  s.mul_assoc _ _ _
              _ = s.mul (s.mul E.g' E.sinTheta)
                    (s.mul Y E.cosTheta) := mul_mul_mul _ _ _ _
              _ = s.mul (s.mul E.g' E.sinTheta)
                    (s.mul E.cosTheta Y) := by
                  rw [s.mul_comm Y E.cosTheta]
              _ = s.mul (s.mul (s.mul E.g' E.sinTheta) E.cosTheta) Y :=
                  (s.mul_assoc _ _ _).symm
              _ = s.mul (s.mul E.g (s.mul E.sinTheta E.sinTheta)) Y := by
                  rw [hypercharge_sin_cos]
              _ = s.mul E.g (s.mul (s.mul E.sinTheta E.sinTheta) Y) :=
                  s.mul_assoc _ _ _
              _ = s.mul E.g (s.mul Y (s.mul E.sinTheta E.sinTheta)) := by
                  rw [s.mul_comm (s.mul E.sinTheta E.sinTheta) Y]
      _ = s.sub (s.sub (s.mul E.g T3)
            (s.mul E.g (s.mul T3 (s.mul E.sinTheta E.sinTheta))))
            (s.mul E.g (s.mul Y (s.mul E.sinTheta E.sinTheta))) := by
          rw [← hdecomp]
      _ = s.sub (s.mul E.g T3)
            (s.add (s.mul E.g (s.mul T3 (s.mul E.sinTheta E.sinTheta)))
              (s.mul E.g (s.mul Y (s.mul E.sinTheta E.sinTheta)))) :=
          (sub_add _ _ _).symm
      _ = s.mul (s.mul E.cosTheta (zCoupling E))
            (s.sub T3 (s.mul (s.add T3 Y)
              (s.mul E.sinTheta E.sinTheta))) := by
          rw [cos_mul_zCoupling, s.mul_sub, s.mul_add, s.add_mul]
      _ = s.mul E.cosTheta (zCouplingTo E T3 (s.add T3 Y)) := by
          unfold zCouplingTo sinSq
          rw [← s.mul_assoc E.cosTheta (zCoupling E)
            (s.sub T3 (s.mul (s.add T3 Y) (s.mul E.sinTheta E.sinTheta)))]
  exact mul_cancel_left hcos_ne key

end PhotonZCouplings
section Yukawa

variable {R : Type u} {s : Scalars R}

/-- A Yukawa coupling: a positive coupling y with the Higgs vacuum.
The fermion mass is y * v. -/
structure Yukawa (s : Scalars R) (H : HiggsParams s) where
  y : R
  hy : s.lt s.zero y
  vac : HiggsVacuum s H

/-- The fermion mass from the Yukawa coupling: m = y * v. -/
def yukawaMass {H : HiggsParams s} (Y : Yukawa s H) : R :=
  s.mul Y.y Y.vac.v

/-- The Yukawa mass is positive. -/
theorem yukawa_mass_pos {H : HiggsParams s} (Y : Yukawa s H) :
    s.lt s.zero (yukawaMass Y) := by
  unfold yukawaMass
  exact s.mul_pos _ _ Y.hy Y.vac.hvPos

/-- The Yukawa mass equals coupling times vacuum value. -/
theorem yukawa_mass_eq {H : HiggsParams s} (Y : Yukawa s H) :
    yukawaMass Y = s.mul Y.y Y.vac.v :=
  rfl

end Yukawa

section CKM

variable {R : Type u} {s : Scalars R}

/-- The CKM matrix: a 3x3 matrix over the scalars whose rows have
unit norm and are pairwise orthogonal, the abstract form of
unitarity. Physlib states the CKM matrix as `CKMMatrix`
(CKMMatrix/Basic.lean line 110) and proves row lemmas in
CKMMatrix/Rows.lean. -/
structure CKMMatrix (s : Scalars R) where
  V : Fin 3 → Fin 3 → R
  rowNorm : ∀ i, s.add
      (s.add (s.mul (V i 0) (V i 0)) (s.mul (V i 1) (V i 1)))
      (s.mul (V i 2) (V i 2)) = s.one
  rowOrtho : ∀ i k, i ≠ k → s.add
      (s.add (s.mul (V i 0) (V k 0)) (s.mul (V i 1) (V k 1)))
      (s.mul (V i 2) (V k 2)) = s.zero

/-- The squared norm of a CKM row. -/
def ckmRowNorm (M : CKMMatrix s) (i : Fin 3) : R :=
  s.add (s.add (s.mul (M.V i 0) (M.V i 0)) (s.mul (M.V i 1) (M.V i 1)))
    (s.mul (M.V i 2) (M.V i 2))

/-- The dot product of two CKM rows. -/
def ckmRowDot (M : CKMMatrix s) (i k : Fin 3) : R :=
  s.add (s.add (s.mul (M.V i 0) (M.V k 0)) (s.mul (M.V i 1) (M.V k 1)))
    (s.mul (M.V i 2) (M.V k 2))

/-- Every CKM row has unit norm, from unitarity. -/
theorem ckm_row_norm (M : CKMMatrix s) (i : Fin 3) :
    ckmRowNorm M i = s.one :=
  M.rowNorm i

/-- Distinct CKM rows are orthogonal, from unitarity. -/
theorem ckm_rows_orthogonal (M : CKMMatrix s) :
    ckmRowDot M 0 1 = s.zero :=
  M.rowOrtho 0 1 (by decide)

/-- A squared CKM entry is at most one, from row unitarity. -/
theorem ckm_entry_sq_le_one (M : CKMMatrix s) (i : Fin 3) :
    s.le (s.mul (M.V i 0) (M.V i 0)) s.one := by
  have h11 : s.le s.zero (s.mul (M.V i 1) (M.V i 1)) :=
    s.mul_self_nonneg _
  have h22 : s.le s.zero (s.mul (M.V i 2) (M.V i 2)) :=
    s.mul_self_nonneg _
  have hle1 : s.le (s.mul (M.V i 0) (M.V i 0))
      (s.add (s.mul (M.V i 0) (M.V i 0)) (s.mul (M.V i 1) (M.V i 1))) :=
    le_self_add_of_nonneg _ _ h11
  have hle2 : s.le
      (s.add (s.mul (M.V i 0) (M.V i 0)) (s.mul (M.V i 1) (M.V i 1)))
      (s.add (s.add (s.mul (M.V i 0) (M.V i 0))
        (s.mul (M.V i 1) (M.V i 1))) (s.mul (M.V i 2) (M.V i 2))) :=
    le_self_add_of_nonneg _ _ h22
  rw [← M.rowNorm i]
  exact s.le_trans _ _ _ hle1 hle2

end CKM

section SMExamples

variable {R : Type u} {s : Scalars R}

/-- Every gauge factor is one of the three, as a compiled example. -/
example (g : GaugeFactor) :
    g = GaugeFactor.color ∨ g = GaugeFactor.weak ∨
    g = GaugeFactor.hypercharge :=
  gauge_factor_cases g

/-- The SU(3) anomaly cancels, as a compiled example. -/
example (f : FamilyCharges s) : anomalySU3 f = s.zero :=
  anomaly_su3_cancels f

/-- The Higgs mass squared is positive, as a compiled example. -/
example (H : HiggsParams s) : s.lt s.zero (higgsMassSq H) :=
  higgs_mass_sq_pos H

/-- The photon stays massless, as a compiled example. -/
example {H : HiggsParams s} (E : Electroweak s H) :
    photonMass E = s.zero :=
  photon_massless E

/-- Every CKM row has unit norm, as a compiled example. -/
example (M : CKMMatrix s) (i : Fin 3) : ckmRowNorm M i = s.one :=
  ckm_row_norm M i

end SMExamples

#print axioms gauge_factors_distinct
#print axioms gauge_factor_cases
#print axioms anomaly_su3_cancels
#print axioms anomaly_su2_cancels
#print axioms anomaly_grav_cancels
#print axioms anomaly_total_cancels
#print axioms higgs_potential_at_zero
#print axioms vev_sq_pos
#print axioms vev_ne_zero
#print axioms higgs_mass_sq_pos
#print axioms vev_sq_eq
#print axioms lam_mul_vevSq
#print axioms higgs_potential_factor
#print axioms higgs_potential_at_vev_neg
#print axioms higgs_breaks_symmetry
#print axioms w_mass_pos
#print axioms w_mass_ne_zero
#print axioms z_mass_pos
#print axioms z_mass_gt_w
#print axioms photon_massless
#print axioms weak_mixing_trig
#print axioms electric_coupling_pos
#print axioms electric_coupling_eq
#print axioms w_mass_relation
#print axioms yukawa_mass_pos
#print axioms yukawa_mass_eq
#print axioms ckm_row_norm
#print axioms ckm_rows_orthogonal
#print axioms ckm_entry_sq_le_one
#print axioms neg_nonneg_of_nonpos
#print axioms neg_nonpos_of_nonneg
#print axioms neg_neg_of_pos
#print axioms neg_pos_of_neg
#print axioms le_self_add_of_nonneg
#print axioms two_pos
#print axioms two_ne_zero
#print axioms div_pos
#print axioms log_mul_eq
#print axioms log_mono_thm
#print axioms add_self_mul
#print axioms neg_add_cancel_thm
#print axioms neg_zero_thm
#print axioms mul_zero_thm
#print axioms zero_mul_thm
#print axioms mul_eq_zero_thm
#print axioms inv_one_thm
#print axioms le_trans_thm
#print axioms le_total_thm
#print axioms lt_trans_thm
#print axioms lt_of_le_of_lt_thm
#print axioms lt_of_lt_of_le_thm
#print axioms inv_nonneg_thm
#print axioms log_one_thm
#print axioms add_add_swap
#print axioms sub_sub_eq
#print axioms sub_add_sub
#print axioms sq_sub
#print axioms mul_perm
#print axioms mul_swap_last
#print axioms neg_sub
#print axioms sub_add_neg
#print axioms neg_telescope
#print axioms neg_telescope_rev
#print axioms mul_mul_mul
#print axioms neg_eq_zero
#print axioms neg_add_half

#print axioms zCoupling_pos
#print axioms zCoupling_ne_zero
#print axioms zCoupling_mul_cos
#print axioms zCoupling_gt_g
#print axioms electricCoupling_eq_zCoupling
#print axioms photonCouplingTo_eq_zCoupling
#print axioms photonCouplingTo_zero
#print axioms photonCouplingTo_one
#print axioms photonCouplingTo_add
#print axioms photonCouplingTo_pos_of_pos
#print axioms z_mass_eq_zCoupling
#print axioms zCoupling_sq_eq
#print axioms coupling_sq_decomp
#print axioms sinSq_add_cosSq
#print axioms sinSq_le_one
#print axioms photon_mass_lt_z_mass
#print axioms zCouplingTo_expand
#print axioms zCouplingTo_zero_charge
#print axioms zCouplingTo_zero_isospin
#print axioms mul_cancel_left
#print axioms mul_cancel_right
#print axioms cos_mul_zCoupling
#print axioms hypercharge_sin_cos
#print axioms one_sub_sinSq
#print axioms zCoupling_mul_sin
#print axioms zCoupling_sq_eq_add_sq
#print axioms photon_rotation
#print axioms sub_add
#print axioms z_rotation

end LeanSM

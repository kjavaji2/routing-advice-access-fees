import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite candidate access fees. I = job signals, G = gated choices, J = retained choices.
w is joint mass assigned to a recommendation for a gated choice. No gated
recommendation is required on the residual mass. No normalization by zero. -/
open Finset
noncomputable section
namespace Access
variable {I G J : Type} [Fintype I] [Fintype G] [Fintype J]
def revenue (z : G → ℝ) := ∑ g, z g
def covered (w : I → G → ℝ) (p : I → ℝ) :=
  (∀ i g, 0 ≤ w i g) ∧ (∀ i, (∑ g, w i g) ≤ p i)
def feasible (w : I → G → ℝ) (u : I → G → ℝ) (v : I → J → ℝ) (z : G → ℝ) :=
  ∀ g j, z g ≤ ∑ i, w i g * (u i g - v i j)

variable (p : I → ℝ) (w : I → G → ℝ) (u : I → G → ℝ) (v : I → J → ℝ)
variable (z : G → ℝ)
theorem shared_bound (a : I → G → ℝ) (d : I → ℝ) (cov : covered w p)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i g, a i g ≤ d i) :
    (∑ g, ∑ i, w i g * a i g) ≤ ∑ i, p i * d i := by
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ g, w i g * d i := sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (ha i g) (cov.1 i g)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (cov.2 i) (hd i)

-- The first ceiling uses just one fixed independent alternative.
theorem blind_bound (h : I → ℝ) (j : J) (cov : covered w p) (fe : feasible w u v z)
    (hu : ∀ i g, u i g ≤ h i) (hv : ∀ i, v i j ≤ h i) :
    revenue z ≤ (∑ i, p i * h i) - ∑ i, p i * v i j := by
  unfold revenue
  apply le_trans (sum_le_sum fun g _ => fe g j)
  have t := shared_bound p w (fun i g => u i g - v i j) (fun i => h i - v i j)
    cov (fun i => sub_nonneg.mpr (hv i)) (fun i g => sub_le_sub_right (hu i g) _)
  simpa only [mul_sub, sum_sub_distrib] using t

theorem gross_bound (c : ℝ) (cov : covered w p)
    (hu : ∀ i g, 0 ≤ u i g) (hc : ∀ g, (∑ i, p i * u i g) ≤ c) :
    (∑ g, ∑ i, w i g * u i g) ≤ (Fintype.card G : ℝ) * c := by
  have h : ∀ i g, w i g ≤ p i := fun i g =>
    le_trans (single_le_sum (f := w i) (fun k _ => cov.1 i k) (mem_univ g)) (cov.2 i)
  calc
    _ ≤ ∑ _g : G, c := sum_le_sum fun g _ => le_trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i g) (hu i g)) (hc g)
    _ = _ := by simp

-- Summing all the fallback constraints charges each informed gain only once.
theorem menu_bound (d : I → ℝ) (c : ℝ) (cov : covered w p)
    (fe : feasible w u v z) (hm : 1 ≤ (Fintype.card J : ℝ))
    (hu : ∀ i g, 0 ≤ u i g) (hc : ∀ g, (∑ i, p i * u i g) ≤ c)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i g, u i g - (∑ j, v i j) ≤ d i) :
    (Fintype.card J : ℝ) * revenue z ≤
    ((Fintype.card J : ℝ) - 1) * ((Fintype.card G : ℝ) * c) + ∑ i, p i * d i := by
  let m := (Fintype.card J : ℝ)
  have hs (g : G) : m * z g ≤ (m - 1) * (∑ i, w i g * u i g)
      + ∑ i, w i g * (u i g - ∑ j, v i j) := by
    calc
      m * z g = ∑ _j : J, z g := by simp [m]
      _ ≤ ∑ j : J, ∑ i, w i g * (u i g - v i j) := sum_le_sum fun j _ => fe g j
      _ = _ := by
        rw [sum_comm, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, sum_sub_distrib]
        simp only [sum_const, card_univ, nsmul_eq_mul, m]
        ring
  unfold revenue
  rw [mul_sum]
  apply le_trans (sum_le_sum fun g _ => hs g)
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (gross_bound p w u c cov hu hc) (sub_nonneg.mpr hm))
    (shared_bound p w (fun i g => u i g - ∑ j, v i j) d cov hd he)

-- A lottery over fallback actions for each recommendation is a certificate.
theorem dual_bound (q : G → J → ℝ) (d : I → ℝ) (cov : covered w p)
    (fe : feasible w u v z) (hq : ∀ g j, 0 ≤ q g j) (ht : ∀ g, ∑ j, q g j = 1)
    (hd : ∀ i, 0 ≤ d i) (hs : ∀ i g, u i g - (∑ j, q g j * v i j) ≤ d i) :
    revenue z ≤ ∑ i, p i * d i := by
  unfold revenue
  refine le_trans ?_ (shared_bound p w (fun i g => u i g - ∑ j, q g j * v i j) d cov hd hs)
  refine sum_le_sum fun g _ => ?_
  calc
    z g = ∑ j, q g j * z g := by rw [← sum_mul, ht, one_mul]
    _ ≤ ∑ j, q g j * ∑ i, w i g * (u i g - v i j) := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (fe g j) (hq g j)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ j, w i g * (q g j * u i g - q g j * v i j) := sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, ht, one_mul]

-- Participation is evaluated before learning the message. At equality the buyer accepts.
def receipts (gross outside fee : ℝ) := if outside ≤ gross - fee then fee else 0
theorem pricing (top base gross outside fee : ℝ) (h : base ≤ top)
    (best : gross - outside ≤ top - base) :
    receipts gross outside fee ≤ receipts top base (top - base) := by
  unfold receipts
  rw [if_pos (show base ≤ top - (top - base) by linarith)]
  split <;> linarith

theorem portable (h o full fallback eps : ℝ) (h1 : full ≤ h)
    (h2 : o - fallback ≤ eps) : full - fallback ≤ h - o + eps := by linarith


-- The upper-end construction assigns s of the active mass to each outside action.
-- A = f + m*s. Remaining winner mass H-A fits m bins of capacity b-s,
-- the first of which must be filled. The two inequalities on revenue
-- certify equality with the smaller ceiling, without division.
theorem high_witness (m cap b o f s : ℝ) (hm : 1 ≤ m)
    (hs : 0 ≤ s) (ho : o ≤ m*b) (hc : cap ≤ o+f) (hs1 : (m-1)*s ≤ o-b) (hs2 : m*s ≤ cap-f)
    (he : (m-1)*s = o-b ∨ m*s = cap-f) :
    let a := f+m*s
    f ≤ a ∧ a ≤ cap ∧ 0 ≤ b-s ∧ b-s ≤ o+f-a ∧ o+f-a ≤ m*(b-s) ∧
    a-s ≤ o+f-b ∧ m*(a-s) ≤ (m-1)*cap+f ∧
    (a-s = o+f-b ∨ m*(a-s) = (m-1)*cap+f) := by
  dsimp
  have hm0 : 0 < m := by linarith
  have hsb : s ≤ b := by
    apply le_of_mul_le_mul_left _ hm0
    linarith
  have h1 := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ m-1 by linarith)
  refine ⟨by nlinarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, ?_⟩
  rcases he with h | h
  · left; linarith
  · right; linarith [congrArg (fun x : ℝ => m*x) h]

-- Conditional on the blank and fully informed premiums both being zero,
-- the two ceilings imply the sharp universal bound without optimizing b numerically.
theorem zero_ceiling (m k b R : ℝ) (hm : 1 ≤ m) (hk : 0 ≤ k)
    (first : R ≤ 1-b) (second : m*R ≤ (m-1)*(k*b)) :
    (m+k*(m-1))*R ≤ k*(m-1) := by
  have h := mul_le_mul_of_nonneg_left first
    (mul_nonneg hk (show 0 ≤ m-1 by linarith))
  linarith


-- Competitive information offered on either menu before the dispatch decision.
theorem advice (x y h o cost U : ℝ) (hx : x ≤ h)
    (hxy : x-y ≤ U) (hfull : h-o ≤ U) (hc : 0 ≤ cost) :
    max x (h-cost) - max y (o-cost) ≤ min U (h-o+cost) := by
  have hy := le_max_left y (o-cost)
  have ho := le_max_right y (o-cost)
  rcases le_total (h-cost) x with hp | hp
  · rw [max_eq_left hp]
    exact le_min (by linarith) (by linarith)
  · rw [max_eq_right hp]
    exact le_min (by linarith) (by linarith)

theorem advice_attained (h o y cost : ℝ) (hc : 0 ≤ cost) :
    max h (h-cost) - max y (o-cost) = min (h-y) (h-o+cost) := by
  rw [max_eq_left (show h-cost ≤ h by linarith)]
  rcases le_total y (o-cost) with ha | ha
  · rw [max_eq_right ha, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left ha, min_eq_left (by linarith)]


-- Any original signal has joint masses M, and d is its per-message
-- (probability-weighted) gain. None marks a message with no gain.
section Reduction
variable {S : Type} [Fintype S] [DecidableEq G]
variable (M : I → S → ℝ) (a : S → Option G) (d : S → ℝ)
def groupMass (i : I) (g : G) := ∑ s, if a s = some g then M i s else 0
def groupValue (g : G) := ∑ s, if a s = some g then d s else 0

theorem merge_mass (hM : ∀ i s, 0 ≤ M i s) (hp : ∀ i, ∑ s, M i s = p i) :
    covered (groupMass M a) p := by
  constructor
  · intro i g
    exact sum_nonneg fun s _ => by split <;> simp [hM]
  · intro i
    unfold groupMass
    rw [sum_comm, ← hp i]
    apply sum_le_sum
    intro s _
    cases a s with
    | none => simp [hM]
    | some g => simp

theorem merge_value (h0 : ∀ s, a s = none → d s = 0) :
    revenue (groupValue a d) = ∑ s, d s := by
  unfold revenue groupValue
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  cases hs : a s with
  | none => simp [h0 s hs]
  | some g => simp

theorem merge_constraints (hbest : ∀ s g, a s = some g → ∀ j,
    d s ≤ ∑ i, M i s * (u i g - v i j)) :
    feasible (groupMass M a) u v (groupValue a d) := by
  intro g j
  unfold groupValue groupMass
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : a s = some g
  · simpa only [hs, if_true] using hbest s g hs j
  · simp [hs]

-- On the converse construction, each named message can use its designated
-- action or a better one. The residual message is an extra nonnegative gain.
theorem realize (fe : feasible w u v z) (choice : G → J)
    (gain : G → ℝ) (extra : ℝ) (he : 0 ≤ extra)
    (hx : ∀ g, (∑ i, w i g * (u i g - v i (choice g))) ≤ gain g) :
    revenue z ≤ (∑ g, gain g) + extra := by
  exact le_trans (sum_le_sum fun g _ => le_trans (fe g (choice g)) (hx g))
    (le_add_of_nonneg_right he)
end Reduction

#print axioms blind_bound
#print axioms gross_bound
#print axioms menu_bound
#print axioms dual_bound
#print axioms pricing
#print axioms portable
#print axioms high_witness
#print axioms zero_ceiling
#print axioms advice
#print axioms advice_attained
#print axioms merge_mass
#print axioms merge_value
#print axioms merge_constraints
#print axioms realize
end Access

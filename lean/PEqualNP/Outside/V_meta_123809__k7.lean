import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/- The exact circuit size of the specified five-by-five table is seven.
The lower bound extracts the live truth tables of a hypothetical six-gate circuit.
A constant-zero input accounts for NOT operations. Every remaining merge in the
only possible seven-input support consumes its two operands. The kernel checks all
such merges, rejecting a state when it cannot separate two required outputs. -/

namespace PEqualNP.Outside.V_meta_123809__k7

namespace BuildSymmetry

section Build

variable {α : Type*} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : Nat → Finset α → Prop
  | 0, available => goal ∈ available
  | n + 1, available => build ops goal n available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
        ∃ z ∈ ops a b, build ops goal n (insert z available)
end Build
end BuildSymmetry

namespace CircuitSupport

open BuildSymmetry

variable {α : Type*} [DecidableEq α]

def predecessor (after : Finset α) (a b z : α) : Finset α :=
  insert a (insert b (after.erase z))

def Used (ops : α → α → Finset α) (goal : α) : Nat → Finset α → Prop
  | 0, before => before = {goal}
  | n + 1, before => ∃ (after : Finset α) (a b z : α),
      a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ ops a b ∧ z ∈ after ∧
      Used ops goal n after ∧ before = predecessor after a b z

theorem Used.done {ops : α → α → Finset α} {goal : α} : Used ops goal 0 {goal} := rfl

theorem Used.merge {ops : α → α → Finset α} {goal : α}
    {after : Finset α} {a b z : α} {n : Nat}
    (different : a ≠ b) (newA : z ≠ a) (newB : z ≠ b) (valid : z ∈ ops a b)
    (consumed : z ∈ after) (rest : Used ops goal n after) :
    Used ops goal (n + 1) (predecessor after a b z) :=
  ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩

theorem build_more_inputs (ops : α → α → Finset α) (goal : α) (fuel : Nat)
    {t s : Finset α} (within : t ⊆ s) (h : build ops goal fuel t) :
    build ops goal fuel s := by
  induction fuel generalizing t s with
  | zero => exact within h
  | succ fuel ih =>
      rcases h with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
      · exact Or.inl (ih within fewer)
      · refine Or.inr ⟨a, within a_mem, b, within b_mem, different, z, valid, ?_⟩
        exact ih (Finset.insert_subset_insert _ within) next

theorem Used.to_build {ops : α → α → Finset α} {goal : α} {n : Nat} {s : Finset α}
    (used : Used ops goal n s) : build ops goal n s := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      exact Finset.mem_singleton_self goal
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      refine Or.inr ⟨a, by simp [predecessor], b, by simp [predecessor],
        different, z, valid, ?_⟩
      apply build_more_inputs ops goal n _ (ih rest)
      intro w hw
      by_cases new : w = z
      · subst w
        exact Finset.mem_insert_self _ _
      · simp [predecessor, Finset.mem_insert, Finset.mem_erase, new, hw]

theorem Used.card_le {ops : α → α → Finset α} {goal : α} {n : Nat} {s : Finset α}
    (used : Used ops goal n s) : s.card ≤ n + 1 := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      simp
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      have bound := ih rest
      have first := Finset.card_insert_le (s := insert b (after.erase z)) (a := a)
      have second := Finset.card_insert_le (s := after.erase z) (a := b)
      have erased := Finset.card_erase_add_one consumed
      change (insert a (insert b (after.erase z))).card ≤ n + 1 + 1
      omega

theorem extract_used (ops : α → α → Finset α) (goal : α) (fuel : Nat)
    (available : Finset α) (derived : build ops goal fuel available) :
    ∃ n ≤ fuel, ∃ inputs ⊆ available, Used ops goal n inputs := by
  induction fuel generalizing available with
  | zero =>
      exact ⟨0, Nat.le_refl _, {goal}, Finset.singleton_subset_iff.mpr derived, .done⟩
  | succ fuel ih =>
      rcases derived with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
      · obtain ⟨n, hn, inputs, included, used⟩ := ih available fewer
        exact ⟨n, by omega, inputs, included, used⟩
      · obtain ⟨n, hn, inputs, included, used⟩ := ih (insert z available) next
        by_cases needsZ : z ∈ inputs ∧ z ∉ available
        · rcases needsZ with ⟨consumed, fresh⟩
          refine ⟨n + 1, by omega, predecessor inputs a b z, ?_,
            .merge different (fun h => fresh (h.symm ▸ a_mem))
              (fun h => fresh (h.symm ▸ b_mem)) valid consumed used⟩
          intro w hw
          simp only [predecessor, Finset.mem_insert, Finset.mem_erase] at hw
          rcases hw with rfl | rfl | ⟨neq, mem⟩
          · exact a_mem
          · exact b_mem
          · exact (Finset.mem_insert.mp (included mem)).resolve_left neq
        · refine ⟨n, by omega, inputs, ?_, used⟩
          intro w hw
          rcases Finset.mem_insert.mp (included hw) with rfl | old
          · exact Classical.byContradiction fun fresh => needsZ ⟨hw, fresh⟩
          · exact old

theorem reconstitute_successor {α : Type*} [DecidableEq α]
    (after : Finset α) (a b z : α) (mem : z ∈ after) :
    after = insert z ((predecessor after a b z).erase a |>.erase b) ∪
      (({a, b} : Finset α) ∩ after) := by
  ext w
  simp only [predecessor, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_erase, Finset.mem_singleton]
  constructor
  · intro h
    by_cases hz : w = z
    · exact Or.inl (Or.inl hz)
    by_cases ha : w = a
    · exact Or.inr ⟨Or.inl ha, h⟩
    by_cases hb : w = b
    · exact Or.inr ⟨Or.inr hb, h⟩
    exact Or.inl (Or.inr ⟨hb, ha, Or.inr (Or.inr ⟨hz, h⟩)⟩)
  · intro h
    rcases h with (rfl | ⟨hb, ha, retained⟩) | ⟨_, hlive⟩
    · exact mem
    · exact ((retained.resolve_left ha).resolve_left hb).2
    · exact hlive



theorem predecessor_excludes_new (after : Finset α) (a b z : α)
    (newA : z ≠ a) (newB : z ≠ b) : z ∉ predecessor after a b z := by
  simp [predecessor, newA, newB]

end CircuitSupport

namespace NormalizeCircuits
open PEqualNP.CircuitLowerBounds

def Supported (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def gateValue {ι : Type*} (g : Gate) (wires : ι → List Bool) : ι → Bool := fun i =>
  g.op.eval (g.inputs.map fun j => (wires i).getD j false)

def advance {ι : Type*} (g : Gate) (wires : ι → List Bool) (i : ι) : List Bool :=
  wires i ++ [gateValue g wires i]

end NormalizeCircuits

namespace Anchor123809

abbrev Wire := BitVec 25

def goal : Wire := 15830081

def input (k : Fin 10) : Wire :=
  [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416].getD k.val 0

def initial : Finset Wire := insert 0 (Finset.univ.image input)

def ops (a b : Wire) : Finset Wire :=
  ((if a = 0 then {~~~b} else if b = 0 then {~~~a}
      else {a &&& b, a ||| b}) : Finset Wire).filter
    (fun z => z ≠ 0 ∧ z ≠ 33554431)

def seven : Finset Wire := {0, 31, 992, 32505856, 1082401, 2164802, 17318416}

end Anchor123809

namespace Witness

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (i j : Fin 5) : Bool := Nat.testBit 15830081 (5 * i.val + j.val)

def witnessCircuit : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper :
    ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 7 ∧
      PEqualNP.Represents.Represents target C := by
  refine ⟨witnessCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witnessCircuit, FanInTwo]
  · unfold NestedCover.ReadsBack
    decide +kernel

end Witness

namespace Anchor123809

open CircuitSupport

def rowIndex (i j : Fin 5) : Nat := 5 * i.val + j.val
def rowWire (i : Fin 5) : Wire := input ⟨i.val, by omega⟩
def colWire (j : Fin 5) : Wire := input ⟨5 + j.val, by omega⟩

theorem ops_ne_zero {a b z : Wire} (h : z ∈ ops a b) : z ≠ 0 :=
  (Finset.mem_filter.mp h).2.1

theorem apply_ops_eq {a b z : Wire} {p q : Nat} (h : z ∈ ops a b)
    (ha : a.getLsbD p = a.getLsbD q) (hb : b.getLsbD p = b.getLsbD q)
    (hp : p < 25) (hq : q < 25) : z.getLsbD p = z.getLsbD q := by
  have hz := (Finset.mem_filter.mp h).1
  by_cases az : a = 0
  · have eq : z = ~~~b := by simpa only [az, ite_true, Finset.mem_singleton] using hz
    subst z
    simp only [BitVec.getLsbD_not, hp, hq, decide_true, Bool.true_and, hb]
  · by_cases bz : b = 0
    · have eq : z = ~~~a := by simpa only [az, bz, ite_true, ite_false, Finset.mem_singleton] using hz
      subst z
      simp only [BitVec.getLsbD_not, hp, hq, decide_true, Bool.true_and, ha]
    · have eq : z = a &&& b ∨ z = a ||| b := by
        simpa only [az, bz, ite_false, Finset.mem_insert, Finset.mem_singleton] using hz
      rcases eq with rfl | rfl
      · simp only [BitVec.getLsbD_and, ha, hb]
      · simp only [BitVec.getLsbD_or, ha, hb]

theorem used_eq {p q : Nat} (hp : p < 25) (hq : q < 25) {n : Nat} {s : Finset Wire}
    (used : Used ops goal n s) (same : ∀ w ∈ s, w.getLsbD p = w.getLsbD q) :
    goal.getLsbD p = goal.getLsbD q := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      exact same goal (by simp)
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      apply ih rest
      intro w hw
      by_cases hwz : w = z
      · subst w
        exact apply_ops_eq valid (same a (by simp [predecessor]))
          (same b (by simp [predecessor])) hp hq
      · exact same w (by simp [predecessor, hwz, hw])

theorem apply_ops_le {a b z : Wire} {p q : Nat} (h : z ∈ ops a b)
    (az : a ≠ 0) (bz : b ≠ 0)
    (ha : a.getLsbD p ≤ a.getLsbD q) (hb : b.getLsbD p ≤ b.getLsbD q) :
    z.getLsbD p ≤ z.getLsbD q := by
  have eq : z = a &&& b ∨ z = a ||| b := by
    simpa only [az, bz, ite_false, Finset.mem_insert, Finset.mem_singleton] using
      (Finset.mem_filter.mp h).1
  have both : ∀ a b c d : Bool, a ≤ c → b ≤ d →
      (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide +kernel
  rcases eq with rfl | rfl
  · simp only [BitVec.getLsbD_and]
    exact (both _ _ _ _ ha hb).1
  · simp only [BitVec.getLsbD_or]
    exact (both _ _ _ _ ha hb).2

theorem used_le {p q : Nat} {n : Nat} {s : Finset Wire}
    (used : Used ops goal n s) (noAnchor : 0 ∉ s)
    (ordered : ∀ w ∈ s, w.getLsbD p ≤ w.getLsbD q) :
    goal.getLsbD p ≤ goal.getLsbD q := by
  induction n generalizing s with
  | zero =>
      change s = {goal} at used
      subst s
      exact ordered goal (by simp)
  | succ n ih =>
      obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
      have ha : a ∈ predecessor after a b z := by simp [predecessor]
      have hb : b ∈ predecessor after a b z := by simp [predecessor]
      have hz := ops_ne_zero valid
      apply ih rest
      · intro zeroAfter
        exact noAnchor (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hz, zeroAfter⟩)))
      · intro w hw
        by_cases hwz : w = z
        · subst w
          exact apply_ops_le valid (fun eq => noAnchor (eq ▸ ha))
            (fun eq => noAnchor (eq ▸ hb)) (ordered a ha) (ordered b hb)
        · exact ordered w (by simp [predecessor, hwz, hw])

theorem rowIndex_lt (i j : Fin 5) : rowIndex i j < 25 := by
  unfold rowIndex
  omega

theorem distinct_row_data : ∀ i k : Fin 5, i ≠ 2 → i ≠ 3 → i ≠ k →
    ∃ j : Fin 5, goal.getLsbD (rowIndex i j) ≠ goal.getLsbD (rowIndex k j) := by
  decide +kernel

theorem distinct_col_data : ∀ j k : Fin 5, j ≠ 2 → j ≠ 3 → j ≠ k →
    ∃ i : Fin 5, goal.getLsbD (rowIndex i j) ≠ goal.getLsbD (rowIndex i k) := by
  decide +kernel

theorem same_rows_data : ∀ i k j : Fin 5, ∀ h : Fin 10, input h ≠ rowWire i →
    input h ≠ rowWire k →
    (input h).getLsbD (rowIndex i j) = (input h).getLsbD (rowIndex k j) := by
  decide +kernel

theorem same_cols_data : ∀ j k i : Fin 5, ∀ h : Fin 10, input h ≠ colWire j →
    input h ≠ colWire k →
    (input h).getLsbD (rowIndex i j) = (input h).getLsbD (rowIndex i k) := by
  decide +kernel

theorem row_or {n : Nat} {s : Finset Wire} (subset : s ⊆ initial)
    (used : Used ops goal n s) (i k : Fin 5) (i2 : i ≠ 2) (i3 : i ≠ 3) (ik : i ≠ k) :
    rowWire i ∈ s ∨ rowWire k ∈ s := by
  by_contra absent
  have absentI : rowWire i ∉ s := fun hi => absent (Or.inl hi)
  have absentK : rowWire k ∉ s := fun hk => absent (Or.inr hk)
  obtain ⟨j, different⟩ := distinct_row_data i k i2 i3 ik
  apply different
  apply used_eq (rowIndex_lt i j) (rowIndex_lt k j) used
  intro w hw
  rcases Finset.mem_insert.mp (subset hw) with rfl | hin
  · simp
  · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hin
    exact same_rows_data i k j h (fun eq => absentI (eq ▸ hw))
      (fun eq => absentK (eq ▸ hw))

theorem col_or {n : Nat} {s : Finset Wire} (subset : s ⊆ initial)
    (used : Used ops goal n s) (j k : Fin 5) (j2 : j ≠ 2) (j3 : j ≠ 3) (jk : j ≠ k) :
    colWire j ∈ s ∨ colWire k ∈ s := by
  by_contra absent
  have absentJ : colWire j ∉ s := fun hj => absent (Or.inl hj)
  have absentK : colWire k ∉ s := fun hk => absent (Or.inr hk)
  obtain ⟨i, different⟩ := distinct_col_data j k j2 j3 jk
  apply different
  apply used_eq (rowIndex_lt i j) (rowIndex_lt i k) used
  intro w hw
  rcases Finset.mem_insert.mp (subset hw) with rfl | hin
  · simp
  · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hin
    exact same_cols_data j k i h (fun eq => absentJ (eq ▸ hw))
      (fun eq => absentK (eq ▸ hw))

def criteria : Finset (Fin 5) := {0, 1, 4}

theorem criteria_card : criteria.card = 3 := by decide +kernel

theorem criteria_mem_sound : ∀ i ∈ criteria, i ≠ 2 ∧ i ≠ 3 := by
  decide +kernel

theorem criteria_or_four (s : Finset (Fin 5))
    (pairs : ∀ i k : Fin 5, i ≠ 2 → i ≠ 3 → i ≠ k → i ∈ s ∨ k ∈ s) :
    criteria ⊆ s ∨ 4 ≤ s.card := by
  by_cases included : criteria ⊆ s
  · exact Or.inl included
  · right
    have missingIndex : ∃ i ∈ criteria, i ∉ s := by
      by_contra noMissing
      apply included
      intro i hi
      by_contra notIn
      exact noMissing ⟨i, hi, notIn⟩
    obtain ⟨i, critical, missing⟩ := missingIndex
    obtain ⟨h2, h3⟩ := criteria_mem_sound i critical
    have includes : (Finset.univ : Finset (Fin 5)).erase i ⊆ s := by
      intro k hk
      have neq := (Finset.mem_erase.mp hk).1
      exact (pairs i k h2 h3 (Ne.symm neq)).resolve_left missing
    have count : ((Finset.univ : Finset (Fin 5)).erase i).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    rw [← count]
    exact Finset.card_le_card includes

theorem criteria_three {s : Finset (Fin 5)}
    (h : criteria ⊆ s ∨ 4 ≤ s.card) : 3 ≤ s.card := by
  rcases h with included | four
  · rw [← criteria_card]
    exact Finset.card_le_card included
  · omega

def picked (wire : Fin 5 → Wire) (s : Finset Wire) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => wire i ∈ s)

theorem mem_picked {wire : Fin 5 → Wire} {s : Finset Wire} {i : Fin 5} :
    i ∈ picked wire s ↔ wire i ∈ s := by simp [picked]

theorem rowWire_inj : Function.Injective rowWire := by
  show ∀ a b : Fin 5, rowWire a = rowWire b → a = b
  decide +kernel

theorem colWire_inj : Function.Injective colWire := by
  show ∀ a b : Fin 5, colWire a = colWire b → a = b
  decide +kernel

theorem row_ne_col : ∀ i j : Fin 5, rowWire i ≠ colWire j := by decide +kernel
theorem row_ne_zero : ∀ i : Fin 5, rowWire i ≠ 0 := by decide +kernel
theorem col_ne_zero : ∀ j : Fin 5, colWire j ≠ 0 := by decide +kernel

theorem picked_card {s : Finset Wire} (hzero : 0 ∈ s) :
    (picked rowWire s).card + (picked colWire s).card + 1 ≤ s.card := by
  let rows := (picked rowWire s).image rowWire
  let cols := (picked colWire s).image colWire
  have disjoint : Disjoint rows cols := by
    apply Finset.disjoint_left.mpr
    intro w hr hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hc
    exact row_ne_col i j eq.symm
  have zeroNot : (0 : Wire) ∉ rows ∪ cols := by
    intro mem
    rcases Finset.mem_union.mp mem with hr | hc
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp hr
      exact row_ne_zero i eq
    · obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hc
      exact col_ne_zero j eq
  have included : insert 0 (rows ∪ cols) ⊆ s := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | raw
    · exact hzero
    · rcases Finset.mem_union.mp raw with hr | hc
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        exact mem_picked.mp hi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        exact mem_picked.mp hj
  have bound := Finset.card_le_card included
  rw [Finset.card_insert_of_notMem zeroNot, Finset.card_union_of_disjoint disjoint] at bound
  dsimp [rows, cols] at bound
  rwa [Finset.card_image_of_injective _ rowWire_inj,
    Finset.card_image_of_injective _ colWire_inj] at bound

theorem row_critical {s : Finset Wire} {n : Nat} (subset : s ⊆ initial)
    (used : Used ops goal n s) : criteria ⊆ picked rowWire s ∨ 4 ≤ (picked rowWire s).card := by
  apply criteria_or_four
  intro i k a b c
  simpa only [mem_picked] using row_or subset used i k a b c

theorem col_critical {s : Finset Wire} {n : Nat} (subset : s ⊆ initial)
    (used : Used ops goal n s) : criteria ⊆ picked colWire s ∨ 4 ≤ (picked colWire s).card := by
  apply criteria_or_four
  intro i k a b c
  simpa only [mem_picked] using col_or subset used i k a b c

theorem seven_eq : seven = insert 0 ((criteria.image rowWire) ∪ (criteria.image colWire)) := by
  decide +kernel

theorem seven_card : seven.card = 7 := by decide +kernel

theorem anchored_support {s : Finset Wire} {n : Nat} (small : n ≤ 6)
    (subset : s ⊆ initial) (use : Used ops goal n s) (anchor : 0 ∈ s) : s = seven ∧ n = 6 := by
  have size := use.card_le
  have physical := picked_card anchor
  have rowBound := row_critical subset use
  have colBound := col_critical subset use
  have threeRows := criteria_three rowBound
  have threeCols := criteria_three colBound
  have nEq : n = 6 := by omega
  have rs : criteria ⊆ picked rowWire s := rowBound.resolve_right (by omega)
  have cs : criteria ⊆ picked colWire s := colBound.resolve_right (by omega)
  have included : seven ⊆ s := by
    rw [seven_eq]
    intro w mem
    rcases Finset.mem_insert.mp mem with rfl | inRaw
    · exact anchor
    · rcases Finset.mem_union.mp inRaw with hr | hc
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        exact mem_picked.mp (rs hi)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        exact mem_picked.mp (cs hj)
  refine ⟨(Finset.eq_of_subset_of_card_le included ?_).symm, nEq⟩
  rw [seven_card]
  omega

theorem row_monotone_data : ∀ i : Fin 5, ∃ k j : Fin 5,
    (¬ goal.getLsbD (rowIndex i j) ≤ goal.getLsbD (rowIndex k j)) ∧
    ∀ h : Fin 10, input h ≠ rowWire i →
      (input h).getLsbD (rowIndex i j) ≤ (input h).getLsbD (rowIndex k j) := by
  decide +kernel

theorem col_monotone_data : ∀ j : Fin 5, j ≠ 4 → ∃ k i : Fin 5,
    (¬ goal.getLsbD (rowIndex i j) ≤ goal.getLsbD (rowIndex i k)) ∧
    ∀ h : Fin 10, input h ≠ colWire j →
      (input h).getLsbD (rowIndex i j) ≤ (input h).getLsbD (rowIndex i k) := by
  decide +kernel

theorem monotone_row {n : Nat} {s : Finset Wire} (subset : s ⊆ initial)
    (used : Used ops goal n s) (noAnchor : 0 ∉ s) (i : Fin 5) : rowWire i ∈ s := by
  by_contra absent
  obtain ⟨k, j, gt, good⟩ := row_monotone_data i
  apply gt
  apply used_le used noAnchor
  intro w hw
  rcases Finset.mem_insert.mp (subset hw) with rfl | hin
  · exact (noAnchor hw).elim
  · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hin
    exact good h (fun eq => absent (eq ▸ hw))

theorem monotone_col {n : Nat} {s : Finset Wire} (subset : s ⊆ initial)
    (used : Used ops goal n s) (noAnchor : 0 ∉ s) (j : Fin 5) (j4 : j ≠ 4) :
    colWire j ∈ s := by
  by_contra absent
  obtain ⟨k, i, gt, good⟩ := col_monotone_data j j4
  apply gt
  apply used_le used noAnchor
  intro w hw
  rcases Finset.mem_insert.mp (subset hw) with rfl | hin
  · exact (noAnchor hw).elim
  · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hin
    exact good h (fun eq => absent (eq ▸ hw))

def nine : Finset Wire :=
  (Finset.univ.image rowWire) ∪ ((Finset.univ.erase 4).image colWire)

theorem nine_card : nine.card = 9 := by decide +kernel

theorem anchor_required {n : Nat} {s : Finset Wire} (small : n ≤ 6)
    (subset : s ⊆ initial) (use : Used ops goal n s) : 0 ∈ s := by
  by_contra absent
  have bound := use.card_le
  have nine_in : nine ⊆ s := by
    intro w hw
    rcases Finset.mem_union.mp hw with hr | hc
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact monotone_row subset use absent i
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact monotone_col subset use absent j (Finset.mem_erase.mp hj).1
  have nine_le := Finset.card_le_card nine_in
  rw [nine_card] at nine_le
  omega

theorem support_exact {n : Nat} {s : Finset Wire} (small : n ≤ 6)
    (subset : s ⊆ initial) (use : Used ops goal n s) : s = seven ∧ n = 6 :=
  anchored_support small subset use (anchor_required small subset use)

end Anchor123809

namespace Physical123809

open Anchor123809 BuildSymmetry
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Witness (target)
open NormalizeCircuits (Supported gateValue advance)

private abbrev full : Anchor123809.Wire := BitVec.allOnes 25

-- The physical constants are granted without charge. The zero mask also anchors NOT.
private def Available (wires : Finset Anchor123809.Wire) (word : Anchor123809.Wire) : Prop :=
  word = full ∨ word ∈ wires

private def Covers (available : Finset Anchor123809.Wire) (wires : Fin 25 → List Bool) : Prop :=
  ∀ j, ∃ word, Available available word ∧
    ∀ r : Fin 25, word.getLsbD r.val = (wires r).getD j false

private def Step (before after : Finset Anchor123809.Wire) : Prop :=
  after = before ∨ ∃ a ∈ before, ∃ b ∈ before, a ≠ b ∧
    ∃ z ∈ Anchor123809.ops a b, after = insert z before

private theorem step_subset {before after : Finset Anchor123809.Wire} (step : Step before after) :
    before ⊆ after := by
  rcases step with rfl | ⟨_, _, _, _, _, z, _, rfl⟩
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert z before

private theorem step_build {before after : Finset Anchor123809.Wire} (step : Step before after)
    (g : Anchor123809.Wire) (n : Nat) (w : build Anchor123809.ops g n after) :
    build Anchor123809.ops g (n + 1) before := by
  rcases step with rfl | ⟨a, aMem, b, bMem, distinct, z, hz, rfl⟩
  · exact Or.inl w
  · exact Or.inr ⟨a, aMem, b, bMem, distinct, z, hz, w⟩

private theorem emit_same {available : Finset Anchor123809.Wire} {z : Anchor123809.Wire}
    (h : Available available z) : ∃ after, Step available after ∧ Available after z :=
  ⟨available, Or.inl rfl, h⟩

private theorem emit_zero {available : Finset Anchor123809.Wire} (anchor : 0 ∈ available) :
    ∃ after, Step available after ∧ Available after 0 := emit_same (Or.inr anchor)

private theorem emit_full (available : Finset Anchor123809.Wire) :
    ∃ after, Step available after ∧ Available after full := emit_same (Or.inl rfl)

private theorem emit_regular {available : Finset Anchor123809.Wire} (anchor : 0 ∈ available)
    {a b z : Anchor123809.Wire} (ha : a ∈ available) (hb : b ∈ available) (distinct : a ≠ b)
    (generated : z ≠ 0 → z ≠ full → z ∈ Anchor123809.ops a b) :
    ∃ after, Step available after ∧ Available after z := by
  by_cases zero : z = 0
  · subst z
    exact emit_zero anchor
  by_cases one : z = full
  · subst z
    exact emit_full available
  by_cases already : z ∈ available
  · exact emit_same (Or.inr already)
  exact ⟨insert z available, Or.inr ⟨a, ha, b, hb, distinct, z, generated zero one, rfl⟩,
    Or.inr (Finset.mem_insert_self _ _)⟩

private theorem emit_and {available : Finset Anchor123809.Wire} (anchor : 0 ∈ available)
    {a b : Anchor123809.Wire} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a &&& b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_and] using emit_same hb
  rcases hb with rfl | hb
  · simpa only [BitVec.and_allOnes] using emit_same (Or.inr ha)
  by_cases equal : a = b
  · subst b
    simpa only [BitVec.and_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a
    rw [show (0 : Anchor123809.Wire) &&& b = 0 from BitVec.zero_and]
    exact emit_zero anchor
  by_cases bz : b = 0
  · subst b
    rw [show a &&& (0 : Anchor123809.Wire) = 0 from BitVec.and_zero]
    exact emit_zero anchor
  apply emit_regular anchor ha hb equal
  intro nonzero nonfull
  unfold Anchor123809.ops
  refine Finset.mem_filter.mpr ⟨?_, nonzero, nonfull⟩
  rw [ite_eq_right az, ite_eq_right bz]
  simp

private theorem emit_or {available : Finset Anchor123809.Wire} (anchor : 0 ∈ available)
    {a b : Anchor123809.Wire} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a ||| b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_or] using emit_full available
  rcases hb with rfl | hb
  · simpa only [BitVec.or_allOnes] using emit_full available
  by_cases equal : a = b
  · subst b
    simpa only [BitVec.or_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a
    rw [show (0 : Anchor123809.Wire) ||| b = b from BitVec.zero_or]
    exact emit_same (Or.inr hb)
  by_cases bz : b = 0
  · subst b
    rw [show a ||| (0 : Anchor123809.Wire) = a from BitVec.or_zero]
    exact emit_same (Or.inr ha)
  apply emit_regular anchor ha hb equal
  intro nonzero nonfull
  unfold Anchor123809.ops
  refine Finset.mem_filter.mpr ⟨?_, nonzero, nonfull⟩
  rw [ite_eq_right az, ite_eq_right bz]
  simp

private theorem emit_not {available : Finset Anchor123809.Wire} (anchor : 0 ∈ available)
    {a : Anchor123809.Wire} (ha : Available available a) :
    ∃ after, Step available after ∧ Available after (~~~a) := by
  rcases ha with rfl | ha
  · rw [show ~~~full = (0 : Anchor123809.Wire) from BitVec.not_allOnes]
    exact emit_zero anchor
  by_cases az : a = 0
  · subst a
    rw [show ~~~(0 : Anchor123809.Wire) = full from BitVec.not_zero]
    exact emit_full available
  apply emit_regular anchor anchor ha (Ne.symm az)
  intro nonzero nonfull
  unfold Anchor123809.ops
  refine Finset.mem_filter.mpr ⟨?_, nonzero, nonfull⟩
  rw [ite_eq_left rfl]
  exact Finset.mem_singleton_self _

private theorem emit_gate (g : Gate) (supported : Supported g)
    (available : Finset Anchor123809.Wire) (anchor : 0 ∈ available)
    (wires : Fin 25 → List Bool) (covers : Covers available wires) :
    ∃ after word, Step available after ∧ Available after word ∧
      ∀ r : Fin 25, word.getLsbD r.val = gateValue g wires r := by
  rcases g with ⟨op, inputs⟩
  rcases supported with ⟨ops, arity⟩
  change inputs.length ≤ 2 at arity
  have falseWord : ∀ r : Fin 25, (0 : Anchor123809.Wire).getLsbD r.val = false := by simp
  have trueWord : ∀ r : Fin 25, full.getLsbD r.val = true := by intro r; simp [r.isLt]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
  rcases ops with rfl | rfl | rfl
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, full, Or.inl rfl, Or.inl rfl, trueWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_and anchor hu hv
      exact ⟨after, u &&& v, step, adm, by
        intro r
        rw [BitVec.getLsbD_and, vu r, vv r]
        simp [gateValue, GateOp.eval]⟩
    · simp at arity
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, 0, Or.inl rfl, Or.inr anchor, falseWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_or anchor hu hv
      exact ⟨after, u ||| v, step, adm, by
        intro r
        rw [BitVec.getLsbD_or, vu r, vv r]
        simp [gateValue, GateOp.eval]⟩
    · simp at arity
  · rcases inputs with _ | ⟨a, rest⟩
    · exact ⟨available, full, Or.inl rfl, Or.inl rfl, trueWord⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨after, step, adm⟩ := emit_not anchor hu
      exact ⟨after, ~~~u, step, adm, by
        intro r
        rw [BitVec.getLsbD_not, vu r]
        simp [gateValue, GateOp.eval, r.isLt]⟩

private theorem advance_covers (g : Gate) (available after : Finset Anchor123809.Wire)
    (wires : Fin 25 → List Bool) (size : Nat) (lengths : ∀ i, (wires i).length = size)
    (covers : Covers available wires) (sub : available ⊆ after) (anchor : 0 ∈ after)
    (word : Anchor123809.Wire) (adm : Available after word)
    (value : ∀ r : Fin 25, word.getLsbD r.val = gateValue g wires r) :
    Covers after (advance g wires) := by
  intro j
  by_cases earlier : j < size
  · obtain ⟨w, hw, vw⟩ := covers j
    refine ⟨w, hw.imp_right (fun member => sub member), ?_⟩
    intro r
    rw [vw r]
    simp [advance, List.getD_eq_getElem?_getD, List.getElem?_append, lengths, earlier]
  · by_cases current : j = size
    · subst j
      refine ⟨word, adm, ?_⟩
      intro r
      rw [value r]
      simp [advance, List.getD_eq_getElem?_getD, lengths]
    · refine ⟨0, Or.inr anchor, ?_⟩
      intro r
      have out : (advance g wires r).length ≤ j := by
        simp [advance, lengths]
        omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none out]

private theorem fold (gates : List Gate) (supported : ∀ g ∈ gates, Supported g)
    (available : Finset Anchor123809.Wire) (anchor : 0 ∈ available) (wires : Fin 25 → List Bool)
    (size : Nat) (lengths : ∀ r, (wires r).length = size) (covers : Covers available wires)
    (output : Nat) (wanted : Anchor123809.Wire) (nonfull : wanted ≠ full)
    (matchRows : ∀ r : Fin 25, wanted.getLsbD r.val = (gates.foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
      (wires r)).getD output false) :
    build Anchor123809.ops wanted gates.length available := by
  induction gates generalizing available wires size with
  | nil =>
      obtain ⟨word, adm, val⟩ := covers output
      have eq : word = wanted := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        exact (val ⟨i, hi⟩).trans (matchRows ⟨i, hi⟩).symm
      subst word
      exact adm.resolve_left nonfull
  | cons g gates ih =>
      obtain ⟨after, word, step, adm, val⟩ := emit_gate g (supported g (by simp)) available anchor wires covers
      have sub := step_subset step
      have nextAnchor := sub anchor
      have next := ih (fun g hg => supported g (by simp [hg])) after nextAnchor (advance g wires)
        (size + 1) (fun r => by simp [advance, lengths])
        (advance_covers g available after wires size lengths covers sub nextAnchor word adm val)
        (by simpa only [List.foldl_cons, advance, gateValue] using matchRows)
      exact step_build step wanted gates.length next

private def left (r : Fin 25) : Fin 5 := ⟨r.val / 5, by have := r.isLt; omega⟩
private def right (r : Fin 25) : Fin 5 := ⟨r.val % 5, by omega⟩
private def row (r : Fin 25) : List Bool := oneEach (left r) (right r)

private theorem rows_cover : Covers Anchor123809.initial row := by
  intro j
  by_cases inside : j < 10
  · let k : Fin 10 := ⟨j, inside⟩
    refine ⟨Anchor123809.input k, Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
    change ∀ r : Fin 25, (Anchor123809.input k).getLsbD r.val = (row r).getD k.val false
    clear_value k
    clear inside j
    fin_cases k <;> decide +kernel
  · refine ⟨0, Or.inr (Finset.mem_insert_self _ _), ?_⟩
    intro r
    have hl : (row r).length = 10 := by simp [row, oneEach]
    have late : (row r).length ≤ j := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none late]

theorem build_of_representation (C : Circuit) (basis : FanInTwo C) (fits : Represents target C) :
    build Anchor123809.ops Anchor123809.goal C.size Anchor123809.initial := by
  apply fold C.gates basis Anchor123809.initial (Finset.mem_insert_self _ _) row 10
    (fun r => by simp [row, oneEach]) rows_cover C.output Anchor123809.goal (by decide)
  intro r
  change Anchor123809.goal.getLsbD r.val = C.eval (row r)
  unfold row
  rw [fits]
  have index : 5 * (left r).val + (right r).val = r.val := by
    change 5 * (r.val / 5) + r.val % 5 = r.val
    omega
  change (15830081 : Anchor123809.Wire).getLsbD r.val =
    Nat.testBit 15830081 (5 * (left r).val + (right r).val)
  rw [index]
  rfl

end Physical123809

namespace AnchorTight123809

open Anchor123809 BuildSymmetry CircuitSupport

def mergeKeep (xs : List Wire) (a b z : Wire) : List Wire :=
  z :: xs.filter (fun w => w != a && w != b)

theorem mergeKeep_toFinset (xs : List Wire) (a b z : Wire) :
    (mergeKeep xs a b z).toFinset = insert z ((xs.toFinset.erase a).erase b) := by
  ext w
  simp only [mergeKeep, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
    Finset.mem_erase, Bool.and_eq_true, bne_iff_ne]
  tauto

theorem take_tight_step (before : Finset Wire) (n : Nat) (tight : before.card = n + 2)
    (used : Used ops goal (n + 1) before) :
    ∃ a ∈ before, ∃ b ∈ before, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ before ∧
      Used ops goal n (insert z ((before.erase a).erase b)) := by
  obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
  have erased := Finset.card_erase_add_one consumed
  have bound := rest.card_le
  have notA : a ∉ after := by
    intro retained
    have old : a ∈ after.erase z := Finset.mem_erase.mpr ⟨Ne.symm newA, retained⟩
    have small := Finset.card_insert_le (s := after.erase z) (a := b)
    unfold predecessor at tight
    rw [Finset.insert_comm, Finset.insert_eq_of_mem old] at tight
    omega
  have notB : b ∉ after := by
    intro retained
    have old : b ∈ after.erase z := Finset.mem_erase.mpr ⟨Ne.symm newB, retained⟩
    have small := Finset.card_insert_le (s := after.erase z) (a := a)
    unfold predecessor at tight
    rw [Finset.insert_eq_of_mem old] at tight
    omega
  have gone : ({a,b} : Finset Wire) ∩ after = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hit
    obtain ⟨h, kept⟩ := Finset.mem_inter.mp hit
    rcases Finset.mem_insert.mp h with rfl | hb
    · exact notA kept
    · have eq := Finset.mem_singleton.mp hb
      subst w
      exact notB kept
  have next := reconstitute_successor after a b z consumed
  rw [gone, Finset.union_empty] at next
  exact ⟨a, by simp [predecessor], b, by simp [predecessor], different, z, valid,
    predecessor_excludes_new after a b z newA newB, next ▸ rest⟩

def choices (a b : Wire) : List Wire :=
  if a = 0 then [~~~b] else if b = 0 then [~~~a] else [a &&& b, a ||| b]

theorem mem_choices {a b z : Wire} (h : z ∈ ops a b) : z ∈ choices a b := by
  have option := (Finset.mem_filter.mp h).1
  by_cases ha : a = (0 : Wire)
  · simpa only [ops, choices, ite_eq_left ha, Finset.mem_singleton, List.mem_singleton] using option
  · by_cases hb : b = (0 : Wire)
    · simpa only [ops, choices, ite_eq_right ha, ite_eq_left hb, Finset.mem_singleton,
        List.mem_singleton] using option
    · simpa only [ops, choices, ite_eq_right ha, ite_eq_right hb, Finset.mem_insert,
        Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using option

theorem choices_swap (a b : Wire) : choices a b = choices b a := by
  by_cases ha : a = (0 : Wire)
  · by_cases hb : b = (0 : Wire)
    · rw [ha, hb]
    · simp only [choices, ite_eq_left ha, ite_eq_right hb]
  · by_cases hb : b = (0 : Wire)
    · simp only [choices, ite_eq_left hb, ite_eq_right ha]
    · simp only [choices, ite_eq_right ha, ite_eq_right hb, BitVec.and_comm, BitVec.or_comm]

theorem choices_preserve_eq {a b z : Wire} (hz : z ∈ choices a b) (u v : Fin 25)
    (ha : a.getLsbD u.val = a.getLsbD v.val) (hb : b.getLsbD u.val = b.getLsbD v.val) :
    z.getLsbD u.val = z.getLsbD v.val := by
  by_cases az : a = (0 : Wire)
  · simp only [choices, ite_eq_left az, List.mem_singleton] at hz
    subst z
    simp only [BitVec.getLsbD_not, u.isLt, v.isLt, decide_true, Bool.true_and, hb]
  · by_cases bz : b = (0 : Wire)
    · simp only [choices, ite_eq_right az, ite_eq_left bz, List.mem_singleton] at hz
      subst z
      simp only [BitVec.getLsbD_not, u.isLt, v.isLt, decide_true, Bool.true_and, ha]
    · simp only [choices, ite_eq_right az, ite_eq_right bz, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, ha, hb]

theorem build_preserves_eq (u v : Fin 25) (n : Nat) (A : Finset Wire)
    (same : ∀ w ∈ A, w.getLsbD u.val = w.getLsbD v.val) (h : build ops goal n A) :
    goal.getLsbD u.val = goal.getLsbD v.val := by
  induction n generalizing A with
  | zero => exact same goal h
  | succ n ih =>
      rcases h with smaller | ⟨a, a_mem, b, b_mem, _, z, valid, next⟩
      · exact ih A same smaller
      apply ih (insert z A) _ next
      intro w member
      rcases Finset.mem_insert.mp member with rfl | old
      · exact choices_preserve_eq (mem_choices valid) u v (same a a_mem) (same b b_mem)
      · exact same w old

def stress : List (Fin 25 × Fin 25) :=
  [(12,22),(22,24),(0,2),(6,7),(1,11),(5,10),(0,1),(0,5),(6,24),
   (0,12),(6,12),(0,4),(6,9),(0,24),(1,21),(5,20),(5,6)]

theorem stress_opposite : ∀ p ∈ stress, goal.getLsbD p.1.val ≠ goal.getLsbD p.2.val := by
  intro p h
  have checked : stress.all (fun p => goal.getLsbD p.1.val != goal.getLsbD p.2.val) = true := by
    decide +kernel
  exact bne_iff_ne.mp (List.all_eq_true.mp checked _ h)

def coversRows (pairs : List (Fin 25 × Fin 25)) (xs : List Wire) : Bool :=
  pairs.all fun (u, v) => xs.any fun w => w.getLsbD u.val != w.getLsbD v.val

theorem covers_of_used (xs : List Wire) (n : Nat) (h : Used ops goal n xs.toFinset) :
    coversRows stress xs = true := by
  apply List.all_eq_true.mpr
  intro p hmem
  rcases p with ⟨u, v⟩
  apply List.any_eq_true.mpr
  by_contra noWitness
  have same : ∀ w ∈ xs.toFinset, w.getLsbD u.val = w.getLsbD v.val := by
    intro w member
    by_contra different
    exact noWitness ⟨w, List.mem_toFinset.mp member, bne_iff_ne.mpr different⟩
  exact stress_opposite (u,v) hmem (build_preserves_eq u v n _ same h.to_build)

def oneStep (xs : List Wire) (test : List Wire → Bool) : Bool :=
  xs.any fun a => xs.any fun b => decide (a.toNat < b.toNat) &&
    (choices a b).any fun z =>
      z != 0 && z != 33554431 && !xs.contains z && test (mergeKeep xs a b z)

theorem step_ordered (xs : List Wire) (test : List Wire → Bool) {a b z : Wire}
    (ha : a ∈ xs) (hb : b ∈ xs) (ordered : a.toNat < b.toNat) (hz : z ∈ choices a b)
    (notZero : z ≠ 0) (notOne : z ≠ 33554431) (fresh : z ∉ xs)
    (passes : test (mergeKeep xs a b z) = true) : oneStep xs test = true := by
  refine List.any_eq_true.mpr ⟨a, ha, List.any_eq_true.mpr ⟨b, hb, ?_⟩⟩
  simp only [ordered, decide_true, Bool.true_and]
  refine List.any_eq_true.mpr ⟨z, hz, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact ⟨⟨⟨notZero, notOne⟩, fresh⟩, passes⟩

theorem oneStep_of_tight (xs : List Wire) (test : List Wire → Bool) (n : Nat)
    (tight : xs.toFinset.card = n + 2) (used : Used ops goal (n + 1) xs.toFinset)
    (accepts : ∀ ys, ys.toFinset.card = n + 1 → Used ops goal n ys.toFinset → test ys = true) :
    oneStep xs test = true := by
  obtain ⟨a, ha, b, hb, different, z, legal, fresh, tail⟩ := take_tight_step xs.toFinset n tight used
  obtain ⟨_, notZero, notOne⟩ := Finset.mem_filter.mp legal
  have size : (mergeKeep xs a b z).toFinset.card = n + 1 := by
    have hb' : b ∈ xs.toFinset.erase a := Finset.mem_erase.mpr ⟨Ne.symm different, hb⟩
    have ca := Finset.card_erase_add_one ha
    have cb := Finset.card_erase_add_one hb'
    have notInRest : z ∉ (xs.toFinset.erase a).erase b := fun h =>
      fresh (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    rw [mergeKeep_toFinset, Finset.card_insert_of_notMem notInRest]
    omega
  have passes := accepts _ size (by rwa [mergeKeep_toFinset])
  have freshList : z ∉ xs := fun h => fresh (List.mem_toFinset.mpr h)
  rcases lt_or_gt_of_ne (fun eq => different (BitVec.toNat_inj.mp eq)) with ordered | swapped
  · exact step_ordered xs test (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      ordered (mem_choices legal) notZero notOne freshList passes
  · have eq : mergeKeep xs b a z = mergeKeep xs a b z := by
      simp only [mergeKeep, Bool.and_comm]
    exact step_ordered xs test (List.mem_toFinset.mp hb) (List.mem_toFinset.mp ha)
      swapped (choices_swap a b ▸ mem_choices legal) notZero notOne freshList (eq ▸ passes)

def tightSearch : Nat → List Wire → Bool
  | 0, xs => xs.contains goal
  | n + 1, xs => oneStep xs fun ys => coversRows stress ys && tightSearch n ys

theorem tightSearch_of_used (n : Nat) (xs : List Wire) (tight : xs.toFinset.card = n + 1)
    (used : Used ops goal n xs.toFinset) : tightSearch n xs = true := by
  induction n generalizing xs with
  | zero =>
      have member : goal ∈ xs.toFinset := used.to_build
      simpa only [tightSearch, List.contains_eq_mem, decide_eq_true_eq] using List.mem_toFinset.mp member
  | succ n ih =>
      apply oneStep_of_tight xs _ n tight used
      intro ys card tail
      rw [Bool.and_eq_true]
      exact ⟨covers_of_used ys n tail, ih ys card tail⟩

def sevenList : List Wire := [0,31,992,32505856,1082401,2164802,17318416]

theorem sevenList_eq : sevenList.toFinset = seven := by decide +kernel

theorem sevenList_card : sevenList.toFinset.card = 7 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem failed_search : tightSearch 6 sevenList = false := by decide +kernel

theorem seven_excluded : ¬ Used ops goal 6 seven := by
  intro h
  rw [← sevenList_eq] at h
  have passes := tightSearch_of_used 6 sevenList sevenList_card h
  rw [failed_search] at passes
  contradiction

end AnchorTight123809

end PEqualNP.Outside.V_meta_123809__k7

open PEqualNP.Outside.V_meta_123809__k7

theorem PEqualNP.Outside.V_meta_123809__k7 :
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15830081 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15830081 (5 * i.val + j.val)) C →
  7 ≤ C.size) := by
  refine ⟨Witness.upper, ?_⟩
  intro C basis _ represents
  by_contra tooSmall
  have bound : C.size ≤ 6 := by omega
  have build := Physical123809.build_of_representation C basis represents
  obtain ⟨n, hn, s, inputs, used⟩ := CircuitSupport.extract_used _ _ _ _ build
  obtain ⟨rfl, rfl⟩ := Anchor123809.support_exact (hn.trans bound) inputs used
  exact AnchorTight123809.seven_excluded used

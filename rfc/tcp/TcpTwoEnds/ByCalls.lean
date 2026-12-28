import TcpTwoEnds.Delivered

/-! # Two logs that grow call by call

`pair_by_calls`: the logs of the two ends before each call are given, and each segment that an end processes was put on the log of
the other end by an earlier call. The joint log is the entries in the order of the calls that put them there; where one call puts
entries on both logs, the order of the two ends does not matter, since the source of a segment is of an earlier call. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open TcpProtoSpec.SendStream
open Machines.Streams (Side)

variable {M : Type} {log : Side → Nat → List (Entry M)} {n : Nat}

/-- The entries of both ends before the call `i`, in the order of the calls. -/
def byCalls (log : Side → Nat → List (Entry M)) : Nat → List (Side × Entry M)
  | 0 => []
  | i + 1 => byCalls log i ++ [Side.a, .b].flatMap fun e => ((log e (i + 1)).drop (log e i).length).map (e, ·)

theorem byCalls_le {i j : Nat} (le : i ≤ j) : byCalls log i <+: byCalls log j := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- What one end has of it is its log. -/
theorem part_byCalls (start : ∀ e, log e 0 = []) (grows : ∀ e, ∀ i < n, log e i <+: log e (i + 1)) (e : Side) :
    ∀ i ≤ n, part e (byCalls log i) = log e i
  | 0, _ => (start e).symm
  | i + 1, within => by
    obtain ⟨more, is⟩ := grows e i within
    have mine (d : Side) (l : List (Entry M)) : part e (l.map (d, ·)) = if d = e then l else [] := by
      by_cases same : d = e <;> simp [part, List.filterMap_map, same]
    have new : part e ([Side.a, .b].flatMap fun d => ((log d (i + 1)).drop (log d i).length).map (d, ·)) = more := by
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, part_append, mine, mine]
      cases e <;> simp [← is]
    rw [byCalls, part_append, part_byCalls start grows e i (Nat.le_of_succ_le within), new, is]

/-- **Each segment that an end processes was put on the log of the other end by an earlier call, and from that call to the end of this
one no end sent more than `mostOnWire` new octets. Then the entries before each call, in the order of the calls, are one pair.** -/
theorem pair_by_calls {net : Side → Network} {cfg : Side → LocalConfig} {a : Side → Agreed} (start : ∀ e, log e 0 = [])
    (grows : ∀ e, ∀ i < n, log e i <+: log e (i + 1))
    (ends : ∀ e, EndOk (net e) (cfg e) (a e) (log e n))
    (came : ∀ e, ∀ i < n, ∀ before x m, (log e i).length ≤ before.length ∧ (∃ after, log e (i + 1) = before ++ .received x m :: after) →
      x.d.action = .process → ∃ j < i, (∃ before y m, ((log e.other j).length ≤ before.length ∧
        ∃ after, log e.other (j + 1) = before ++ .sent y m :: after) ∧ y.seg = x.seg) ∧
          ∀ d, sentNew (a d) (log d (i + 1)) ≤ sentNew (a d) (log d j) + mostOnWire)
    {i : Nat} (within : i ≤ n) :
    ∃ iss joint, Pair net cfg a iss (fun _ => True) False joint ∧ ∀ e, part e joint = log e i := by
  have parts := part_byCalls start grows
  have sources : ∀ i ≤ n, ∀ before e x m after, byCalls log i = before ++ (e, .received x m) :: after → x.d.action = .process →
      ∃ old y m' new, before = old ++ (e.other, .sent y m') :: new ∧ y.seg = x.seg ∧
        ∀ d, sentNew (a d) (part d before) ≤ sentNew (a d) (part d old) + mostOnWire := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ _ _ split => by simp [byCalls] at split
    | succ i ih =>
      intro within before e x m after split process
      -- The segment came with the call `i`.
      have here (front : List (Side × Entry M)) (is : before = byCalls log i ++ front) :
          ∃ old y m' new, before = old ++ (e.other, .sent y m') :: new ∧ y.seg = x.seg ∧
            ∀ d, sentNew (a d) (part d before) ≤ sentNew (a d) (part d old) + mostOnWire := by
        have whole (d : Side) : log d (i + 1) = part d before ++ part d ((e, .received x m) :: after) := by
          rw [← parts d (i + 1) within, split, part_append]
        have long : (log e i).length ≤ (part e before).length := by
          rw [← parts e i (Nat.le_of_succ_le within), is, part_append, List.length_append]
          exact Nat.le_add_right _ _
        obtain ⟨j, earlier, ⟨_, y, m', ⟨short, _, sent⟩, same⟩, age⟩ :=
          came e i within (part e before) x m ⟨long, part e after, by rw [whole e]; simp [part]⟩ process
        have upTo := Nat.le_of_succ_le (earlier.trans_le (Nat.le_of_succ_le within))
        obtain ⟨old, rest, there, rfl⟩ := part_split ((parts e.other (j + 1) (earlier.trans_le (Nat.le_of_succ_le within))).trans sent)
        obtain ⟨later, all⟩ := byCalls_le (log := log) earlier
        -- The log before the call `j` is a part of what stood before the segment went out.
        obtain ⟨more, rfl⟩ : byCalls log j <+: old := by
          obtain behind | ⟨more, ahead⟩ := List.prefix_or_prefix_of_prefix (byCalls_le (Nat.le_succ j)) ⟨_, there.symm⟩
          · exact behind
          cases more with
          | nil => exact ⟨[], by simpa using ahead.symm⟩
          | cons z more =>
            obtain ⟨tail, grown⟩ := byCalls_le (log := log) (Nat.le_succ j)
            rw [← ahead, List.append_assoc, there] at grown
            obtain rfl := (List.cons.inj (List.append_cancel_left grown)).1
            have := congrArg List.length (parts e.other j upTo)
            rw [← ahead, part_at, List.length_append, List.length_cons] at this
            omega
        refine ⟨byCalls log j ++ more, y, m', rest ++ later ++ front, by rw [is, ← all, there]; simp, same, fun d => ?_⟩
        calc sentNew (a d) (part d before)
            ≤ sentNew (a d) (log d (i + 1)) := by rw [whole d]; exact sentNew_mono ..
          _ ≤ sentNew (a d) (log d j) + mostOnWire := age d
          _ ≤ _ := Nat.add_le_add_right (by rw [← parts d j upTo, part_append]; exact sentNew_mono ..) _
      rw [byCalls] at split
      rcases List.append_eq_append_iff.mp split with ⟨front, is, -⟩ | ⟨back, earlier, rest⟩
      · exact here front is
      · cases back with
        | nil => exact here [] (by simpa using earlier.symm)
        | cons z back =>
          obtain rfl := (List.cons.inj rest).1
          exact ih (Nat.le_of_succ_le within) before e x m back earlier process
  have pair : Pair net cfg a (fun e => ((sndState (a e) (proj (log e n))).iss).getD 0) (fun _ => True) False (byCalls log n) :=
    ⟨fun e => parts e n le_rfl ▸ ends e, fun e s is => by rw [parts e n le_rfl] at is; rw [is]; rfl,
      fun before e x m after split process =>
        let ⟨old, y, m', new, is, same, age⟩ := sources n le_rfl before e x m after split process
        .inl ⟨old, y, m', new, is, trivial, same, fun d => .inr (age d)⟩, nofun⟩
  obtain ⟨rest, whole⟩ := byCalls_le (log := log) within
  exact ⟨_, _, Pair.prefix (whole ▸ pair), fun e => parts e i within⟩

section
variable {net : Side → Network} {cfg : Side → LocalConfig} {a : Side → Agreed} (start : ∀ e, log e 0 = [])
  (grows : ∀ e, ∀ i < n, log e i <+: log e (i + 1)) (ends : ∀ e, EndOk (net e) (cfg e) (a e) (log e n))
  (came : ∀ e, ∀ i < n, ∀ before x m, (log e i).length ≤ before.length ∧ (∃ after, log e (i + 1) = before ++ .received x m :: after) →
    x.d.action = .process → ∃ j < i, (∃ before y m, ((log e.other j).length ≤ before.length ∧
      ∃ after, log e.other (j + 1) = before ++ .sent y m :: after) ∧ y.seg = x.seg) ∧
        ∀ d, sentNew (a d) (log d (i + 1)) ≤ sentNew (a d) (log d j) + mostOnWire)
  {i : Nat} (within : i ≤ n) (e : Side)
include start grows ends came within

/-- Before each call, what one program read is the start of what the other wrote. -/
theorem received_by_calls : receivedStream (log e i) <+: sendStream (log e.other i) := by
  obtain ⟨_, _, pair, parts⟩ := pair_by_calls start grows ends came within
  exact parts e ▸ parts e.other ▸ pair.received e

/-- Before each call, the octets that came in order at one end are the start of what the other program wrote. -/
theorem octets_by_calls : peerOctets (a e) (proj (log e i)) <+: (sendStream (log e.other i)).map some := by
  obtain ⟨_, _, pair, parts⟩ := pair_by_calls start grows ends came within
  exact parts e ▸ parts e.other ▸ pair.octets e

end

end TcpProtoSpec.TwoEnds

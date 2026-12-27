import TcpProtoSpec.Endpoint
import TcpLayer.Lemmas.LossRec7OfRound

/-! # TcpLayerTopRoundSpecLog: the recovery round of `RecoveryRoundOk`, read per send

`recoveryRoundBound a tr i rto` (RFC 5681 section 4.3) counts the stream sends with octets of
the loss episode of the send `tr[i]`, from `i` up to the round's end: the first received entry
after `i` that acknowledges a segment sent from `i` on, or, with SACK, comes one smoothed round
trip after the send. This module names the parts (`roundEndAt`, `roundSendAt`, `roundEnd`,
`specCount`, `SpecOpen`) and proves how they move when the log grows:

* entries appended after the log change no end and no count below the old length;
* a `.sent` entry appended keeps a round that has ended, and adds at most one to an open one;
* `recoveryRoundOk_snoc_sent`: `RecoveryRoundOk` after one more send, from the bound on the
  rounds still open that count the send. -/

namespace TcpLayerTopRoundSpec

open TcpProtoSpec
open TcpLayerTopLossRec7OfRound (find_getD_le_length)

set_option autoImplicit false

variable {Message : Type}

/-- With SACK, the received segment `y` comes one smoothed round trip (at least 1 ms) after
the send `tr[i]`, by the estimate at that send. -/
def roundElapsed (a : Agreed) (tr : List (Entry Message)) (rto : RtoProfile) (i : Nat)
    (y : Rx) : Bool :=
  match tr[i]? with
  | some (.sent x _) =>
      sackAgreed (proj (tr.take i)) &&
        decide ((x.t : Rat) +
          max 1 (((rtoAfter rto a (tr.take i)).estimate.map Prod.fst).getD rto.initial) ≤
            (y.t : Rat))
  | _ => false

/-- The entry `tr[j]` ends the round from `i`. -/
def roundEndAt (a : Agreed) (tr : List (Entry Message)) (rto : RtoProfile) (i j : Nat) : Bool :=
  decide (i < j) &&
    match tr[j]? with
    | some (.received y _) => recoveryRoundAck a tr i j y || roundElapsed a tr rto i y
    | _ => false

/-- The entry `tr[k]` is a send the round from `i` counts. -/
def roundSendAt (a : Agreed) (tr : List (Entry Message)) (i k : Nat) : Bool :=
  decide (i ≤ k) &&
    match tr[k]? with
    | some (.sent y _) => streamSend a (proj (tr.take k)) y.seg && decide (0 < y.seg.segLen) &&
        (lossEpisodeStart a (tr.take k) == lossEpisodeStart a (tr.take i))
    | _ => false

/-- The index of the entry that ends the round from `i`, or the log's length. -/
def roundEnd (a : Agreed) (tr : List (Entry Message)) (rto : RtoProfile) (i : Nat) : Nat :=
  ((List.range tr.length).find? (roundEndAt a tr rto i)).getD tr.length

/-- The sends the round from `i` counts below `stop`. -/
def roundCountTo (a : Agreed) (tr : List (Entry Message)) (i stop : Nat) : Nat :=
  ((List.range stop).filter (roundSendAt a tr i)).length

/-- The sends the round from `i` counts in the whole log. -/
def specCount (a : Agreed) (tr : List (Entry Message)) (i : Nat) : Nat :=
  roundCountTo a tr i tr.length

/-- No entry of the log ends the round from `i`. -/
def SpecOpen (a : Agreed) (tr : List (Entry Message)) (rto : RtoProfile) (i : Nat) : Prop :=
  ∀ j, j < tr.length → roundEndAt a tr rto i j = false

variable {a : Agreed} {tr es : List (Entry Message)} {rto : RtoProfile}

/-- `recoveryRoundBound` at a stream send with octets inside a loss episode, in the named
parts. -/
theorem recoveryRoundBound_eq {i : Nat} {x : Tx} {n : SendMore} {ep : LossEpisode}
    (hi : tr[i]? = some (.sent x n)) (hep : (lossEpisode a (tr.take i)).1 = some ep)
    (hs : streamSend a (proj (tr.take i)) x.seg = true) (hl : 0 < x.seg.segLen) :
    recoveryRoundBound a tr i rto =
      decide (roundCountTo a tr i (roundEnd a tr rto i) ≤ max (ep.segments / 2) 1) := by
  unfold recoveryRoundBound
  rw [hi, hep]
  dsimp only
  simp only [hs, decide_eq_true hl, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  unfold roundCountTo roundEnd roundSendAt roundEndAt roundElapsed
  simp only [hi]
  rfl

/-- `recoveryRoundBound` holds outright except at a stream send with octets inside a loss
episode. -/
theorem recoveryRoundBound_cases (a : Agreed) (tr : List (Entry Message)) (i : Nat)
    (rto : RtoProfile) :
    recoveryRoundBound a tr i rto = true ∨
      ∃ x n ep, tr[i]? = some (.sent x n) ∧ (lossEpisode a (tr.take i)).1 = some ep ∧
        streamSend a (proj (tr.take i)) x.seg = true ∧ 0 < x.seg.segLen := by
  cases h1 : tr[i]? with
  | none => left; unfold recoveryRoundBound; rw [h1]
  | some e =>
    cases e with
    | sent x n =>
      cases h2 : (lossEpisode a (tr.take i)).1 with
      | none => left; unfold recoveryRoundBound; rw [h1, h2]
      | some ep =>
        by_cases hs : streamSend a (proj (tr.take i)) x.seg = true
        · by_cases hl : 0 < x.seg.segLen
          · exact Or.inr ⟨x, n, ep, rfl, rfl, hs, hl⟩
          · left; unfold recoveryRoundBound; rw [h1, h2]; simp [hl]
        · left; unfold recoveryRoundBound; rw [h1, h2]; simp [hs]
    | _ => left; unfold recoveryRoundBound; rw [h1]

/-! ## Entries appended after the log -/

theorem recoveryRoundAck_append {start stop : Nat} {x : Rx} (hstop : stop ≤ tr.length) :
    recoveryRoundAck a (tr ++ es) start stop x = recoveryRoundAck a tr start stop x := by
  unfold recoveryRoundAck
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, ?_⟩
  all_goals
    have hlt := List.mem_range.mp hk
    have hktr : k < tr.length := Nat.lt_of_lt_of_le hlt hstop
    simp only [List.getElem?_append_left hktr, List.take_append_of_le_length (Nat.le_of_lt hktr),
      List.take_append_of_le_length hstop] at *
    exact h

theorem roundElapsed_append {i : Nat} {y : Rx} (hi : i < tr.length) :
    roundElapsed a (tr ++ es) rto i y = roundElapsed a tr rto i y := by
  unfold roundElapsed
  rw [List.getElem?_append_left hi, List.take_append_of_le_length (Nat.le_of_lt hi)]

theorem roundEndAt_append {i j : Nat} (hi : i < tr.length) (hj : j < tr.length) :
    roundEndAt a (tr ++ es) rto i j = roundEndAt a tr rto i j := by
  simp only [roundEndAt, List.getElem?_append_left hj, recoveryRoundAck_append (Nat.le_of_lt hj),
    roundElapsed_append hi]

theorem roundSendAt_append {i k : Nat} (hi : i ≤ tr.length) (hk : k < tr.length) :
    roundSendAt a (tr ++ es) i k = roundSendAt a tr i k := by
  simp only [roundSendAt, List.getElem?_append_left hk,
    List.take_append_of_le_length (Nat.le_of_lt hk), List.take_append_of_le_length hi]

theorem roundCountTo_append {i stop : Nat} (hi : i ≤ tr.length) (hstop : stop ≤ tr.length) :
    roundCountTo a (tr ++ es) i stop = roundCountTo a tr i stop := by
  unfold roundCountTo
  congr 1
  apply List.filter_congr
  intro k hk
  exact roundSendAt_append hi (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hstop)

theorem roundCountTo_succ (a : Agreed) (tr : List (Entry Message)) (i stop : Nat) :
    roundCountTo a tr i (stop + 1) =
      roundCountTo a tr i stop + (if roundSendAt a tr i stop = true then 1 else 0) := by
  unfold roundCountTo
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- A round counts no more sends than the entries from its start. -/
theorem roundCountTo_le (a : Agreed) (tr : List (Entry Message)) (i stop : Nat) :
    roundCountTo a tr i stop ≤ stop - i := by
  induction stop with
  | zero => simp [roundCountTo]
  | succ s ih =>
    rw [roundCountTo_succ]
    split
    · rename_i h
      have hle : i ≤ s := by
        unfold roundSendAt at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      omega
    · omega

theorem roundEnd_le (a : Agreed) (tr : List (Entry Message)) (rto : RtoProfile) (i : Nat) :
    roundEnd a tr rto i ≤ tr.length := find_getD_le_length

theorem roundEnd_of_open {i : Nat} (h : SpecOpen a tr rto i) : roundEnd a tr rto i = tr.length := by
  unfold roundEnd
  have hn : (List.range tr.length).find? (roundEndAt a tr rto i) = none := by
    rw [List.find?_eq_none]
    intro j hj
    rw [h j (List.mem_range.mp hj)]
    simp
  rw [hn]; rfl

theorem open_of_roundEnd {i : Nat} (h : roundEnd a tr rto i = tr.length) : SpecOpen a tr rto i := by
  intro j hj
  unfold roundEnd at h
  cases hf : (List.range tr.length).find? (roundEndAt a tr rto i) with
  | none =>
    have := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simpa using this
  | some j' =>
    rw [hf] at h
    obtain ⟨-, hj', -⟩ := List.find?_range_eq_some.mp hf
    have := List.mem_range.mp hj'
    simp only [Option.getD_some] at h
    omega

/-- An open round of a longer log was open in the log. -/
theorem SpecOpen.of_append {i : Nat} (hi : i < tr.length) (h : SpecOpen a (tr ++ es) rto i) :
    SpecOpen a tr rto i := by
  intro j hj
  rw [← roundEndAt_append (es := es) hi hj]
  exact h j (by rw [List.length_append]; omega)

/-- The round's end after one more entry that is not a received segment. -/
theorem roundEnd_snoc_notReceived {i : Nat} {e : Entry Message} (hi : i < tr.length)
    (he : ∀ y m, e ≠ .received y m) :
    roundEnd a (tr ++ [e]) rto i =
      if roundEnd a tr rto i = tr.length then tr.length + 1 else roundEnd a tr rto i := by
  unfold roundEnd
  rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append]
  have hc : (List.range tr.length).find? (roundEndAt a (tr ++ [e]) rto i) =
      (List.range tr.length).find? (roundEndAt a tr rto i) := by
    apply List.find?_congr
    intro j hj
    exact roundEndAt_append hi (List.mem_range.mp hj)
  rw [hc]
  cases hf : (List.range tr.length).find? (roundEndAt a tr rto i) with
  | some j =>
    obtain ⟨-, hj, -⟩ := List.find?_range_eq_some.mp hf
    have := List.mem_range.mp hj
    simp only [Option.some_or, Option.getD_some]
    split
    · omega
    · rfl
  | none =>
    have hlast : roundEndAt a (tr ++ [e]) rto i tr.length = false := by
      unfold roundEndAt
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      cases e with
      | received y m => exact absurd rfl (he y m)
      | _ => simp
    simp [hlast]

/-! ## The count across appended entries -/

/-- Entries with no send keep every round's count. -/
theorem specCount_append_quiet {i : Nat} (hi : i ≤ tr.length)
    (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) :
    specCount a (tr ++ es) i = specCount a tr i := by
  unfold specCount roundCountTo
  rw [List.length_append, List.range_add, List.filter_append, List.length_append]
  have hz : ((List.range es.length).map (tr.length + ·)).filter (roundSendAt a (tr ++ es) i) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hk
    unfold roundSendAt
    cases h : (tr ++ es)[tr.length + j]? with
    | none => simp
    | some e =>
      rw [List.getElem?_append_right (Nat.le_add_right _ _)] at h
      cases e with
      | sent z n => exact absurd rfl (hes _ (List.mem_of_getElem? h) z n)
      | _ => simp
  rw [hz, List.length_nil, Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro k hk
  exact roundSendAt_append hi (List.mem_range.mp hk)

/-- One more entry adds one to the count of the rounds that count it. -/
theorem specCount_snoc {i : Nat} (e : Entry Message) (hi : i ≤ tr.length) :
    specCount a (tr ++ [e]) i =
      specCount a tr i + (if roundSendAt a (tr ++ [e]) i tr.length = true then 1 else 0) := by
  unfold specCount
  rw [List.length_append, List.length_singleton, roundCountTo_succ,
    roundCountTo_append hi (Nat.le_refl _)]

/-- Whether a round counts the send appended after the log. -/
theorem roundSendAt_snoc_sent {i : Nat} (x : Tx) (m : SendMore) (hi : i ≤ tr.length) :
    roundSendAt a (tr ++ [.sent x m]) i tr.length =
      (streamSend a (proj tr) x.seg && decide (0 < x.seg.segLen) &&
        (lossEpisodeStart a tr == lossEpisodeStart a (tr.take i))) := by
  unfold roundSendAt
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.take_left' rfl, List.take_append_of_le_length hi]
  simp [hi]

/-! ## `RecoveryRoundOk` after one more send -/

/-- **`RecoveryRoundOk` after one more send**: the rounds that have ended keep their count, and
each round still open that counts the new send must have room for it. -/
theorem recoveryRoundOk_snoc_sent {x : Tx} {m : SendMore} (h : RecoveryRoundOk a tr rto)
    (hopen : ∀ i s n ep, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → 0 < s.seg.segLen →
      (lossEpisode a (tr.take i)).1 = some ep → SpecOpen a tr rto i →
      roundSendAt a (tr ++ [.sent x m]) i tr.length = true →
      specCount a tr i + 1 ≤ max (ep.segments / 2) 1) :
    RecoveryRoundOk a (tr ++ [.sent x m]) rto := by
  unfold RecoveryRoundOk at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have hle : i ≤ tr.length := by
    have := List.mem_range.mp hi
    simp only [List.length_append, List.length_singleton] at this
    omega
  rcases recoveryRoundBound_cases a (tr ++ [.sent x m]) i rto with hb | ⟨s, n, ep, hget, hep, hs, hl⟩
  · exact hb
  rw [recoveryRoundBound_eq hget hep hs hl]
  apply decide_eq_true
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · rw [List.getElem?_append_left hlt] at hget
    rw [List.take_append_of_le_length hle] at hep hs
    have hold := h i (List.mem_range.mpr hlt)
    rw [recoveryRoundBound_eq hget hep hs hl] at hold
    have hold' := of_decide_eq_true hold
    rw [roundEnd_snoc_notReceived hlt (fun y m' he => by cases he)]
    split
    · rename_i hend
      rw [roundCountTo_succ, roundCountTo_append hle (Nat.le_refl _)]
      rw [hend] at hold'
      split
      · rename_i hcounts
        exact hopen i s n ep hget hs hl hep (open_of_roundEnd hend) hcounts
      · exact hold'
    · rw [roundCountTo_append hle (roundEnd_le a tr rto i)]
      exact hold'
  · have h1 := roundCountTo_le a (tr ++ [.sent x m]) tr.length
      (roundEnd a (tr ++ [.sent x m]) rto tr.length)
    have h2 := roundEnd_le a (tr ++ [.sent x m]) rto tr.length
    simp only [List.length_append, List.length_singleton] at h2
    have h3 : 1 ≤ max (ep.segments / 2) 1 := le_max_right _ _
    omega

/-! ## Rounds that end at a received segment -/

/-- A received segment that acknowledges a segment sent from `i` on, or comes one smoothed
round trip after the send `i` with SACK, ends the round from `i`. -/
theorem not_open_of_received {i : Nat} {y : Rx} {m : RecvMore} {rest : List (Entry Message)}
    (hi : i < tr.length)
    (hend : recoveryRoundAck a tr i tr.length y = true ∨ roundElapsed a tr rto i y = true) :
    ¬ SpecOpen a (tr ++ Entry.received y m :: rest) rto i := by
  intro hopen
  have h := hopen tr.length (by rw [List.length_append, List.length_cons]; omega)
  unfold roundEndAt at h
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h
  simp only [decide_eq_true hi, Bool.true_and, Bool.or_eq_false_iff] at h
  rw [recoveryRoundAck_append (Nat.le_refl _), roundElapsed_append hi] at h
  rcases hend with he | he
  · rw [he] at h; exact absurd h.1 (by simp)
  · rw [he] at h; exact absurd h.2 (by simp)

/-- A received segment that acknowledges the start of a stream send with octets at or after
`i` acknowledges the round from `i`. -/
theorem recoveryRoundAck_of_send {i k : Nat} {y : Rx} {z : Tx} {n : SendMore}
    (hik : i ≤ k) (hget : tr[k]? = some (.sent z n))
    (hs : streamSend a (proj (tr.take k)) z.seg = true) (hl : 0 < z.seg.segLen)
    (hc : recoveryAckCovers a tr y z.seg.header.seq = true) :
    recoveryRoundAck a tr i tr.length y = true := by
  unfold recoveryRoundAck
  rw [List.any_eq_true]
  have hk : k < tr.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨k, List.mem_range.mpr hk, ?_⟩
  rw [hget, List.take_length]
  simp [hik, hs, hl, hc]

end TcpLayerTopRoundSpec

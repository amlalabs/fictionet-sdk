import TcpLayer.Lemmas.Late.LastSend
import TcpLayer.Lemmas.Late.RtoGrows
import TcpLayer.Lemmas.Late.SampleTime
import TcpLayer.Top.Calls.AnswerSends
import TcpLayer.Top.Calls.FirstText

/-! # The timer of the first text after an answered SYN

`Answers.last_text_starts`: while the answer to our SYN is the one segment that came, and text went, the timer of the first
octet runs from the last segment that took it. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream TcpLayerTopInv
open TcpLayerTimerStart TcpLayerRtoWhole TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {tr : List (Entry Msg)} {iss : UInt32} {window : Nat}

/-- An entry of a segment that came, in a log without one. -/
private theorem silent {es : List (Entry Msg)} (quiet : rxs (proj es) = []) {y : Rx} {m : RecvMore}
    (there : .received y m ∈ es) : False := by
  have : y ∈ rxs (proj es) := List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, there, rfl⟩, rfl⟩
  rw [quiet] at this; cases this

/-- The answer is the entry `i` of the log and no other segment came. Its ACK is new, and it is the answer in every part of
the log that has it. -/
private theorem Answers.entry (shape : ShapeOk tr) (answers : Answers a (proj tr) iss window) : ∃ i y n,
    tr[i]? = some (.received y n) ∧ rxs (proj (tr.take i)) = [] ∧ acksNew a (proj (tr.take i)) y = true ∧
      (∀ k z l, tr[k]? = some (.received z l) → k = i) ∧ ∀ m, i < m → Answers a (proj (tr.take m)) iss window := by
  obtain ⟨before, x, later, split, unheard, quiet, selected, una, came⟩ := answers
  obtain ⟨front, tail, rfl, before_, tail_⟩ := List.filterMap_eq_append_iff.mp split
  obtain ⟨skipped, e, rest, rfl, none_, is, rest_⟩ := List.filterMap_eq_cons_iff.mp tail_
  have front_ : proj (front ++ skipped) = before := by
    rw [proj_append, show proj front = before from before_, proj, List.filterMap_eq_nil_iff.mpr none_, List.append_nil]
  rw [← show proj rest = later from rest_] at quiet
  rw [← front_] at unheard selected una came
  rw [← List.append_assoc] at shape ⊢
  generalize front ++ skipped = front at *
  obtain ⟨n, rfl⟩ : ∃ n, e = .received x n := by
    cases e with
    | received y n => exact ⟨n, by simpa [Entry.event?] using is⟩
    | wire e =>
      obtain rfl : e = .received x := by simpa [Entry.event?] using is
      exact (shape (.wire (.received x)) (by simp)).elim
    | user t c => cases c <;> simp [Entry.event?] at is
    | _ => simp [Entry.event?] at is
  have one : Answers a (proj front ++ [.received x]) iss window :=
    ⟨proj front, x, [], rfl, unheard, rfl, selected, una, came⟩
  refine ⟨front.length, x, n, by simp, by rwa [List.take_left], ?_, fun k z l at_ => ?_, fun m past => ?_⟩
  · rw [List.take_left, acksNew, una, one.reads.2.1, SendStream.lt32_toNat,
      TcpLayerTopHandshakeSynSentEstKept.sub_succ_toNat]
    rfl
  · rcases Nat.lt_trichotomy k front.length with less | same | past
    · rw [List.getElem?_append_left less] at at_
      exact (silent unheard (List.mem_of_getElem? at_)).elim
    · exact same
    · rw [List.getElem?_append_right past.le, List.getElem?_cons, ite_eq_right (by omega)] at at_
      exact (silent quiet (List.mem_of_getElem? at_)).elim
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt past
    rw [Nat.add_assoc, List.take_length_add_append, List.take_succ_cons, proj_append]
    change Answers a (proj front ++ .received x :: proj (rest.take i)) iss window
    rw [List.append_cons]
    refine one.still ?_
    rw [← List.take_append_drop i rest, proj_append, rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    exact quiet.1

/-- No text goes before the answer. -/
private theorem unheard_sends {before : List (Entry Msg)} {x : Tx} (unheard : rxs (proj before) = [])
    (event : EventOk net cfg a (proj before, .sent x)) (rst : x.seg.header.flags.rst = false) :
    x.seg.header.flags.syn = true := by
  by_contra syn
  obtain ⟨-, -, -, -, -, -, past, -⟩ := event.sent_rules
  have open_ := (past (Bool.eq_false_iff.mpr syn) rst).1
  simp only [synced, phase, established, (received_of_unheard (a := a) unheard).2, Option.isSome_none, Bool.false_and] at open_
  by_cases none_ : ourSyns (proj before) = [] <;> simp [none_] at open_

/-- **The timer of the first text** runs from the last segment that took the octet after our SYN. No timeout came since, and
the timeout did not shrink. -/
theorem Answers.last_text_starts (shape : ShapeOk tr) (times : EntryTimesOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) (data : SendDataOk a tr) (samples : RttSamplesOk a tr)
    (answered : RetransmittedOnExpiry a tr) (live : ended (proj tr) = false) (bare : ∀ s ∈ ourSyns (proj tr), s.data = [])
    (answers : Answers a (proj tr) iss window) (some_ : sentNew a tr ≠ 0) :
    ∃ before x more after, tr = before ++ .sent x more :: after ∧
      (x.seg.header.seq = iss + 1 ∧ x.seg.header.flags.ack = true ∧ x.seg.header.flags.rst = false ∧ x.seg.data ≠ [] ∧
        x.seg.data <+: sendStream tr) ∧ (∀ t, .timerExpired t ∉ after) ∧
      ∀ k e, tr[k]? = some e → startsTimer a (tr.take k) (iss + 1) e → StillRuns a tr k e →
        e.time ≤ x.t ∧ wholeRto tcpEndpointConfig.rto a (tr.take (reactionEnd tr k)) ≤ wholeRto tcpEndpointConfig.rto a tr := by
  obtain ⟨selected, -⟩ := answers.reads
  obtain ⟨i, y, n, came, unheard, news, one, still⟩ := answers.entry shape
  have shape_at (m : Nat) : ShapeOk (tr.take m) := fun e there => shape e (List.mem_of_mem_take there)
  have events_at (m : Nat) : ∀ pe ∈ withPrefix (proj (tr.take m)), EventOk net cfg a pe := fun pe there => by
    rw [← List.take_append_drop m tr, proj_append] at events
    exact events pe (withPrefix_append_mem there)
  have event_at {j : Nat} {z : Tx} {l : SendMore} (at_ : tr[j]? = some (.sent z l)) :
      EventOk net cfg a (proj (tr.take j), .sent z) := events_at (j + 1) _ (by
    rw [List.take_add_one, at_, proj_append]; exact TcpLayerTopRowRecoveryKarnOnce.mem_withPrefix_mid _ [] _)
  obtain ⟨start, x₁, more₁, later, split₁, sends, seq, syn, ack, rst, text, -⟩ :=
    first_text shape events data bare selected some_
  have here₁ : tr[start.length]? = some (.sent x₁ more₁) := by simp [split₁]
  have heard : i < start.length := by
    by_contra early
    have none_ : rxs (proj (tr.take start.length)) = [] := by
      rw [← List.take_append_drop start.length (tr.take i), List.take_take, Nat.min_eq_left (Nat.not_lt.mp early),
        proj_append, rxs, List.filterMap_append, List.append_eq_nil_iff] at unheard
      exact unheard.1
    exact Bool.false_ne_true (syn.symm.trans (unheard_sends none_ (event_at here₁) rst))
  let kind : Entry Msg → Bool := fun | .sent z _ => !z.seg.header.flags.rst && occupies z.seg (iss + 1) | _ => false
  have first_kind : kind (.sent x₁ more₁) = true := by
    simp only [kind, rst, Bool.not_false, Bool.true_and, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, seq, UInt32.sub_self]
    have := List.length_pos_of_ne_nil text
    simp only [Segment.segLen, UInt32.toNat_zero]; omega
  obtain ⟨before, e, after, split₂, is, last⟩ := last_where kind ⟨_, List.mem_of_getElem? here₁, first_kind⟩
  obtain ⟨x, more, rfl⟩ : ∃ x more, e = .sent x more := by cases e <;> first | exact ⟨_, _, rfl⟩ | cases is
  obtain ⟨rst₂, takes⟩ : x.seg.header.flags.rst = false ∧ occupies x.seg (iss + 1) = true := by simpa [kind] using is
  have here : tr[before.length]? = some (.sent x more) := by simp [split₂]
  have past_last {j : Nat} {e : Entry Msg} (past : before.length < j) (at_ : tr[j]? = some e) : kind e = false := by
    rw [split₂, List.getElem?_append_right past.le, List.getElem?_cons, ite_eq_right (by omega)] at at_
    exact last _ (List.mem_of_getElem? at_)
  have order : start.length ≤ before.length := Nat.le_of_not_lt fun past =>
    Bool.false_ne_true ((past_last past here₁).symm.trans first_kind)
  have sent_at (m : Nat) (past : start.length < m) : sentNew a (tr.take m) ≠ 0 := by
    have cut : tr.take m = (start ++ [.sent x₁ more₁]) ++ (tr.take m).drop (start.length + 1) := by
      conv_lhs => rw [← List.take_append_drop (start.length + 1) (tr.take m)]
      rw [List.take_take, Nat.min_eq_left past, List.take_add_one, here₁]
      simp [split₁]
    have := TcpLayerEcnEcho.sentNew_append_le a (start ++ [.sent x₁ more₁]) ((tr.take m).drop (start.length + 1))
    rw [← cut] at this
    omega
  have starts_ : x.seg.header.seq = iss + 1 ∧ x.seg.header.flags.ack = true ∧ x.seg.data ≠ [] ∧
      x.seg.data <+: sendStream tr := by
    have sent : x ∈ txs (proj tr) :=
      List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? here, rfl⟩, rfl⟩
    have whole : tr.take before.length ++ [.sent x more] = tr.take (before.length + 1) := by
      rw [List.take_add_one, here]; rfl
    obtain ⟨seq₂, -, ack₂, first, fin⟩ := (still _ (heard.trans_le order)).sends_first (more := more) (shape_at _) (events_at _)
      (whole ▸ fun pe there => data pe (by
        rw [← List.take_append_drop (before.length + 1) tr]; exact prefixes_append _ _ there))
      (event_at here) (fun syn => ⟨Option.some.inj ((syn_seq_iss _ events x sent syn).symm.trans selected),
        bare x.seg (List.mem_filter.mpr ⟨List.mem_map_of_mem sent, by simpa [Segment.isSyn] using syn⟩)⟩) rst₂ takes
    refine ⟨seq₂, ack₂, fun none_ => ?_, first.trans ?_⟩
    · rcases Nat.lt_or_eq_of_le order with past | same
      · exact sent_at _ past (fin none_).1
      · rw [← same, here₁] at here
        cases here
        exact text none_
    · conv_rhs => rw [← List.take_append_drop before.length tr, sendStream_append]
      exact List.prefix_append _ _
  obtain ⟨quiet, runs⟩ := last_send_starts (y := iss + 1) (split₂ ▸ times) (split₂ ▸ answered) (split₂ ▸ live)
    (fun j z l past at_ rst => by
      have other := past_last past (split₂ ▸ at_)
      simp only [kind, rst, Bool.not_false, Bool.true_and] at other
      exact other)
    (fun m past => split₂ ▸ (still m (by omega)).text_waits (shape_at m) (events_at m) (sent_at m (by omega)))
    fun k z l past at_ => absurd (one k z l (split₂ ▸ at_)) (by omega)
  refine ⟨before, x, more, after, split₂, ⟨starts_.1, starts_.2.1, rst₂, starts_.2.2⟩, quiet, fun k e at_ from_ on => ?_⟩
  refine ⟨runs k e (split₂ ▸ at_) (split₂ ▸ from_), ?_⟩
  have own : e.isReaction = false := by cases e <;> first | rfl | exact from_.elim
  have late : i ≤ k := by
    by_contra early
    obtain ⟨j, is_⟩ := Nat.exists_eq_add_of_lt (Nat.not_le.mp early)
    rcases on with ⟨z, l, rfl⟩ | none_
    · exact absurd (one k z l at_) (by omega)
    · have old := none_ j y n (by rw [List.getElem?_drop, ← came]; congr 1; omega)
      rw [← List.take_add, show k + 1 + j = i by omega] at old
      exact Bool.false_ne_true (old.symm.trans news)
  have after_ : k < reactionEnd tr k := by dsimp only [reactionEnd]; omega
  refine wholeRto_grows (cap := 60000) rfl (by decide) (by decide) (by decide) (by decide) (fun m t r past at_ => ?_)
    fun m past => (still (m + 1) (by omega)).reads.2.2.1.trans (still m (by omega)).reads.2.2.1.symm
  obtain ⟨j, z, l, less, there, -, within⟩ := sample_within samples at_
  obtain rfl := one j z l there
  rcases Nat.lt_or_eq_of_le late with past_ | rfl
  · exact Bool.false_ne_true (own.symm.trans (reaction_within ‹_› past_ (by omega)))
  · omega

end TcpTop

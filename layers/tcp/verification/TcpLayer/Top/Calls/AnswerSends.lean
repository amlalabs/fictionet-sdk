import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Top.Calls.AnswerWindow

/-! # Every segment that takes the first octet after an answered SYN

`Answers.sends_first`: while the answer to our SYN is the one segment that came, a segment that takes the octet after the SYN
starts there, and its text is the start of what the application gave SEND, resent or not. -/

open TcpProtoSpec TcpProtoSpec.SendStream TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopDataSend TcpLayerTopRowRecoveryKarnOnce
open TcpLayerTopHandshakeSynSentEstKept (ackedStreamOffset_zero_of_noProc sub_succ_toNat)

set_option autoImplicit false

namespace TcpTop

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p q : List Event} {before : List (Entry Msg)} {iss : UInt32}
  {window : Nat}

/-- Events that bring no segment acknowledge no octet. -/
private theorem acked_still (selected : (sndState a p).iss = some iss) (quiet : rxs q = []) :
    ackedStreamOffset a (p ++ q) = ackedStreamOffset a p := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    have still := una_still (a := a) (q := q) selected rfl quiet.1
    have next := una_still (a := a) (q := [e]) still.1 still.2 quiet.2
    rw [← ih quiet.1, ← List.append_assoc]
    unfold ackedStreamOffset at *
    rw [withPrefix_snoc_inv, List.foldl_append, List.foldl_cons, List.foldl_nil, ite_eq_right]
    rw [← ZeroWindow.sndState_append, still.2, next.2]
    simp [SendStream.lt32_toNat]

/-- The answer acknowledges our SYN and no octet of the stream. -/
theorem Answers.acks_no_octet (answers : Answers a p iss window) : ackedStreamOffset a p = 0 := by
  obtain ⟨-, una', opened, -⟩ := answers.reads
  obtain ⟨before, x, later, rfl, unheard, quiet, selected, una, -⟩ := answers
  have none_ := (window_of_unheard (a := a) unheard).2.2.1
  have start : (sndState a (before ++ [.received x])).iss = some iss := iss_stays _ _ selected
  have moved : (sndState a (before ++ [.received x])).una = iss + 1 :=
    ((una_still start rfl quiet).2.symm.trans (by rw [← List.append_cons])).trans una'
  have acked : (sndState a (before ++ [.received x])).synAcked = true := by
    by_contra not_
    have := (sndState_una_of_syn_unacked a _ _ start (Bool.eq_false_iff.mpr not_)).symm.trans moved
    simp at this
  have unheard : TcpLayerTopHandshakeSynSentAgreedBase.NoProc before := by
    intro r there; rw [unheard] at there; cases there
  rw [List.append_cons, acked_still start quiet,
    TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received,
    ackedStreamOffset_zero_of_noProc a unheard]
  simp [moved, una, none_, acked, sub_succ_toNat]

/-- What went since the answer is no more than a window, and SND.NXT is behind it and our FIN. -/
private theorem Answers.sent_few (answers : Answers a (proj before) iss window) (shape : ShapeOk before)
    (events : ∀ pe ∈ withPrefix (proj before), EventOk net cfg a pe) : sentNew a before ≤ 2 ^ 30 + 2 ^ 16 ∧
      (sndState a (proj before)).nxt =
        iss + UInt32.ofNat (1 + sentNew a before + (ourFinSeq (proj before)).isSome.toNat) := by
  have selected := answers.reads.1
  rcases seqState_ackedStreamOffset before shape events with ⟨none_, -⟩ | ⟨s, U, same, state, is⟩
  · rw [selected] at none_; cases none_
  obtain rfl := Option.some.inj (selected.symm.trans same)
  have span := state.span
  rw [is, answers.acks_no_octet] at span
  exact ⟨by split at span <;> omega, state.nxt⟩

/-- Text that went after the answer waits, and the octet after our SYN is the first. -/
theorem Answers.text_waits (answers : Answers a (proj before) iss window) (shape : ShapeOk before)
    (events : ∀ pe ∈ withPrefix (proj before), EventOk net cfg a pe) (some_ : sentNew a before ≠ 0) :
    earliestOutstanding a (proj before) = some (iss + 1) := by
  obtain ⟨selected, una, -⟩ := answers.reads
  obtain ⟨few, nxt⟩ := answers.sent_few shape events
  have size : (ourFinSeq (proj before)).isSome.toNat ≤ 1 := Bool.toNat_le _
  have moved : iss + 1 ≠ (sndState a (proj before)).nxt := fun same => by
    have := pos_inj iss (a := 1) (same.trans nxt) (by omega) (by omega)
    omega
  simp [earliestOutstanding, selected, una, moved]

/-- A segment that takes the octet after our SYN, while the answer is the one segment that came, starts there. Its text is
the start of what the application gave SEND; without text it is the FIN. -/
theorem Answers.sends_first {x : Tx} {more : SendMore} (answers : Answers a (proj before) iss window)
    (shape : ShapeOk before) (events : ∀ pe ∈ withPrefix (proj before), EventOk net cfg a pe)
    (data : SendDataOk a (before ++ [.sent x more])) (ok : EventOk net cfg a (proj before, .sent x))
    (bare : x.seg.header.flags.syn = true → x.seg.header.seq = iss ∧ x.seg.data = [])
    (rst : x.seg.header.flags.rst = false) (takes : occupies x.seg (iss + 1) = true) :
    x.seg.header.seq = iss + 1 ∧ x.seg.header.flags.syn = false ∧ x.seg.header.flags.ack = true ∧
      x.seg.data <+: sendStream before ∧ (x.seg.data = [] → sentNew a before = 0 ∧ x.seg.header.flags.fin = true) := by
  obtain ⟨selected, una, -⟩ := answers.reads
  obtain ⟨sequence, -, -, -, -, -, past, -⟩ := ok.sent_rules
  have short := data_le ok.sent_ok
  rw [occupies_iff] at takes
  have alive : keepAliveForm (sndState a (proj before)) x.seg = false := by
    by_contra is
    simp only [keepAliveForm, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at is
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, same⟩, -⟩, syn⟩, fin⟩, -⟩, -⟩, seq⟩, few⟩ := is
    rw [seq, ← same, una, UInt32.add_sub_cancel, sub_succ_toNat] at takes
    simp [Segment.segLen, syn, fin] at takes
    omega
  rw [SendSequenceOk, alive, ite_eq_right Bool.false_ne_true] at sequence
  obtain ⟨single, each, fin⟩ := sequence rst
  have syn : x.seg.header.flags.syn = false := by
    by_contra is
    have is := Bool.not_eq_false _ ▸ is
    obtain ⟨seq, none_⟩ := bare is
    simp [Segment.segLen, seq, none_, is, single is, sub_succ_toNat] at takes
  obtain ⟨-, ack, -⟩ := past syn rst
  have small := (answers.sent_few shape events).1
  obtain ⟨U, state⟩ : ∃ U, HasIss (fun m v => (sendStream before)[m]? = some v) a (proj before) iss (sentNew a before) U := by
    rcases seqState (fun m v => (sendStream before)[m]? = some v) before shape events (fun pe there => by
        obtain ⟨rest, split⟩ := prefixes_split there
        have octets := data pe (prefixes_append _ _ there)
        cases e : pe.2 with
        | sent z more =>
          rw [e] at octets split
          intro stream i low was
          have octet := octets stream i low was
          rw [split, sendStream_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp octet).1]
          exact octet
        | _ => trivial) with ⟨none_, -⟩ | ⟨s, U, is, state⟩
    · rw [selected] at none_; cases none_
    · obtain rfl := Option.some.inj (selected.symm.trans is)
      exact ⟨U, state⟩
  have fresh := data _ (EndpointSatisfiable.mem_prefixes_last _ _)
  have starts : x.seg.firstDataSeq = x.seg.header.seq := by simp [Segment.firstDataSeq, syn]
  simp only [starts] at each fresh
  have size : (ourFinSeq (proj before)).isSome.toNat ≤ 1 := Bool.toNat_le _
  -- where an octet of the segment is
  have place (i : Nat) (low : i < x.seg.data.length) :
      (∃ m < sentNew a before, x.seg.header.seq + UInt32.ofNat i = iss + UInt32.ofNat (1 + m) ∧
        sentBefore a (proj before) (x.seg.header.seq + UInt32.ofNat i) = true ∧
        (sendStream before)[m]? = some (x.seg.data.getD i 0)) ∨
      sentBefore a (proj before) (x.seg.header.seq + UInt32.ofNat i) = false ∧ ∃ m, sentNew a before ≤ m ∧
        m < sentNew a before + 2 ^ 17 ∧ x.seg.header.seq + UInt32.ofNat i = iss + UInt32.ofNat (1 + m) := by
    have octet := (each i low).1
    cases found : (sentOctets a (proj before)).find? (fun h => h.seq == x.seg.header.seq + UInt32.ofNat i) with
    | some h =>
      rw [found] at octet
      obtain ⟨m, _, at_, less, -, -, -, -, -, value⟩ := state.octets h (List.mem_of_find?_eq_some found)
      have same : h.seq = x.seg.header.seq + UInt32.ofNat i := by simpa using List.find?_some found
      exact .inl ⟨m, less, same.symm.trans at_, find_some_any found, octet ▸ value⟩
    | none =>
      rw [found] at octet
      simp only [selected, reduceCtorEq, false_or, inRange32_iff] at octet
      refine .inr ⟨by simpa [sentBefore] using List.find?_eq_none.mp found, sentNew a before + (ourFinSeq (proj before)).isSome.toNat +
        (x.seg.header.seq + UInt32.ofNat i - (sndState a (proj before)).nxt).toNat, by omega, by omega, ?_⟩
      rw [← Nat.add_assoc, ← Nat.add_assoc, ← pos_add, ← state.nxt, UInt32.ofNat_toNat, UInt32.add_comm (sndState _ _).nxt,
        UInt32.sub_add_cancel]
  have none_first (last : x.seg.data = []) : x.seg.header.flags.fin = true ∧ x.seg.header.seq = iss + 1 := by
    cases ends : x.seg.header.flags.fin <;> simp [Segment.segLen, syn, last, ends] at takes
    have none_ : iss + 1 - x.seg.header.seq = 0 := UInt32.toNat_inj.mp takes
    exact ⟨rfl, by rw [← UInt32.sub_add_cancel (iss + 1) x.seg.header.seq, none_, UInt32.zero_add]⟩
  have first : x.seg.header.seq = iss + 1 := by
    by_cases some_ : x.seg.data = []
    · exact (none_first some_).2
    obtain ⟨m, less, at_⟩ : ∃ m < 2 ^ 31, x.seg.header.seq = iss + UInt32.ofNat (1 + m) := by
      rcases place 0 (List.length_pos_of_ne_nil some_) with ⟨m, less, at_, -⟩ | ⟨-, m, -, less, at_⟩ <;>
        exact ⟨m, by omega, by simpa using at_⟩
    have near : x.seg.segLen ≤ 65536 := by
      cases ends : x.seg.header.flags.fin <;> simp [Segment.segLen, syn, ends] <;> omega
    have back := sub_pos iss (1 + m) 1
    rw [← at_] at back
    change (iss + 1 - x.seg.header.seq).toNat = _ at back
    obtain rfl : m = 0 := by omega
    exact at_
  have index {i m : Nat} (low : i < x.seg.data.length) (less : m < sentNew a before + 2 ^ 17)
      (at_ : x.seg.header.seq + UInt32.ofNat i = iss + UInt32.ofNat (1 + m)) : m = i := by
    rw [first, pos_one] at at_
    rcases Nat.le_total i m with le | le
    · have := pos_inj iss at_ (by omega) (by omega); omega
    · have := pos_inj iss at_.symm (by omega) (by omega); omega
  have new (i : Nat) (low : i < x.seg.data.length) :
      (!sentBefore a (proj before) (x.seg.header.seq + UInt32.ofNat i)) = decide (sentNew a before ≤ i) := by
    rcases place i low with ⟨m, less, at_, was, -⟩ | ⟨was, m, past, less, at_⟩ <;>
      obtain rfl := index low (by omega) at_ <;> simp [was] <;> omega
  refine ⟨first, syn, ack, List.prefix_iff_getElem?.mpr fun i low => ?_, fun last => ?_⟩
  · have value : x.seg.data[i] = x.seg.data.getD i 0 := by simp [low]
    rw [value]
    rcases place i low with ⟨m, less, at_, -, is⟩ | ⟨was, m, past, less, at_⟩
    · obtain rfl := index low (by omega) at_
      exact is
    · obtain rfl := index low less at_
      have octet := fresh (by simp [streamSend, rst, alive]) m low was
      rwa [newIndex, starts, count_new new m low.le, Nat.add_sub_cancel' past] at octet
  · obtain ⟨ends, -⟩ := none_first last
    have fin := fin ends
    have at_ : finSeqOf x.seg = iss + 1 := by simp [finSeqOf, Segment.segLen, syn, last, ends, first]
    rw [at_] at fin
    refine ⟨?_, ends⟩
    cases sent : ourFinSeq (proj before) with
    | some f =>
      rw [sent] at fin
      have := pos_inj iss (a := 1) (fin.trans (state.fin f sent)) (Nat.le_add_right _ _) (by omega)
      omega
    | none =>
      rw [sent] at fin
      have back := sub_pos iss (1 + sentNew a before) 1
      dsimp only at fin
      rw [SendStream.le32_iff, state.nxt, sent] at fin
      change (iss + 1 - (iss + UInt32.ofNat (1 + sentNew a before))).toNat = _ at back
      simp only [Option.isSome_none, Bool.toNat_false, Nat.add_zero, back] at fin
      omega

end TcpTop

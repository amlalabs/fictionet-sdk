import TcpLayer.Lemmas.Late.LastSend
import TcpLayer.Lemmas.Late.RtoGrows
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Top.Wake.EchoHold

/-! # Until our SYN is acknowledged, the retransmission timer is that of the last SYN sent

"When the segment is put on the retransmission queue, a timer is started" (RFC 9293 3.4). Before our SYN is acknowledged the
first segment of the queue is the SYN: a segment that takes the initial sequence number is one (`syn_of_first`), no sample
moves the timeout (`timeout_grows`), and nothing but a SYN starts the timer after the last one (`last_syn_starts`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.SendStream
open TcpLayerTopRowRecoveryKarnOnce TcpLayerTimerStart TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {net : Network} {cfg : LocalConfig} {a : Agreed} {tr : List (Entry Message)} {iss : UInt32}

/-- A segment, not a reset, that takes the initial sequence number before our SYN is acknowledged is a SYN. -/
theorem syn_of_first {x : Tx} (shape : ShapeOk tr) (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (young : (sndState a (proj tr)).synAcked = false) (selected : (sndState a (proj tr)).iss = some iss)
    (ok : SendOk net cfg a (proj tr) x) (rst : x.seg.header.flags.rst = false) (first : occupies x.seg iss = true) :
    x.seg.header.flags.syn = true := by
  by_contra syn
  have syn := Bool.eq_false_iff.mpr syn
  obtain ⟨sequence, -⟩ := ok.2.1
  rw [SendSequenceOk, ite_eq_right (by simp [keepAliveForm, young])] at sequence
  obtain ⟨-, text, fin⟩ := sequence rst
  rcases seqState (fun _ _ => True) tr shape events (fun pe _ => by cases pe.2 <;> simp) with ⟨none_, -⟩ | ⟨_, U, is_, state⟩
  · rw [selected] at none_; cases none_
  obtain rfl := Option.some.inj (selected.symm.trans is_)
  have span := state.span
  rw [state.uZero young] at span
  have short := data_le ok
  have low := iss.toNat_lt
  have ahead (n : Nat) (positive : 0 < n) (small : n < 2 ^ 31) : (iss + UInt32.ofNat n - iss).toNat = n ∧
      (iss - (iss + UInt32.ofNat n)).toNat = 2 ^ 32 - n := by
    simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
    omega
  have size : (ourFinSeq (proj tr)).isSome.toNat ≤ 1 := Bool.toNat_le _
  obtain ⟨-, behind⟩ := ahead (1 + sentNew a tr + (ourFinSeq (proj tr)).isSome.toNat) (by omega) (by omega)
  rw [occupies_iff] at first
  have place : x.seg.header.seq + UInt32.ofNat (iss - x.seg.header.seq).toNat = iss := by
    rw [UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel]
  by_cases inside : (iss - x.seg.header.seq).toNat < x.seg.data.length
  · have fits := (text _ inside).1
    rw [Segment.firstDataSeq, syn, ite_eq_right Bool.false_ne_true, place] at fits
    rw [List.find?_eq_none.mpr fun h there => ?_] at fits
    · simp only [is_, reduceCtorEq, false_or, inRange32_iff, state.nxt, behind] at fits
      omega
    · obtain ⟨m, _, at_, less, -⟩ := state.octets h there
      have := (ahead (1 + m) (by omega) (by omega)).1
      rw [at_, beq_iff_eq]
      intro same
      rw [same, UInt32.sub_self, UInt32.toNat_zero] at this
      omega
  · cases ends : x.seg.header.flags.fin with
    | false => simp [Segment.segLen, syn, ends] at first; omega
    | true =>
      have length : x.seg.segLen - 1 = (iss - x.seg.header.seq).toNat := by
        simp [Segment.segLen, syn, ends] at first ⊢; omega
      have fin := fin ends
      rw [finSeqOf, length, place] at fin
      cases sent : ourFinSeq (proj tr) with
      | some f =>
        rw [sent] at fin
        have := (ahead (1 + sentNew a tr) (by omega) (by omega)).1
        rw [← state.fin f sent, ← fin, UInt32.sub_self, UInt32.toNat_zero] at this
        omega
      | none =>
        rw [sent] at fin
        dsimp only at fin
        rw [TcpLayerTopRowRecoveryKarnOnce.le32_iff, state.nxt, behind] at fin
        omega

/-- Before our SYN is acknowledged nothing new is. -/
theorem nothing_new {p : List Event} {x : Rx} (young : (sndState a (p ++ [.received x])).synAcked = false) :
    acksNew a p x = false := by
  have before : (sndState a p).synAcked = false := Bool.eq_false_iff.mpr fun acked =>
    Bool.false_ne_true (young.symm.trans (sndState_synAcked_append a p _ acked))
  have una := una_iss a p before
  have same (u : UInt32) : lt32 u u = false := Bool.eq_false_iff.mpr fun less => by
    simp [TcpLayerTopRowRecoveryKarnOnce.lt32_iff] at less
  unfold acksNew
  rw [sndState_snoc] at young ⊢
  generalize sndState a p = st at *
  simp only [sndStep] at young ⊢
  split at young
  · rename_i known
    rw [ite_eq_left known]
    obtain ⟨i, known⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp known).2
    have still : (lt32 st.una x.seg.header.ack && le32 x.seg.header.ack st.nxt) = false := by
      simpa [known, una i known, before] using young
    simp only [still, Bool.false_eq_true, ↓reduceIte, same]
  · rename_i known
    rw [ite_eq_right known]
    split <;> exact same _

/-- An unacknowledged SYN has no RTT sample on its record. -/
theorem no_rtt_before_syn_ack (samples : RttSamplesOk a tr)
    (young : (sndState a (proj tr)).synAcked = false) {e : Entry Message} (inside : e ∈ tr) :
    e.isRtt = false := by
  obtain ⟨n, at_⟩ := List.getElem?_of_mem inside
  cases e with
  | rtt t r =>
    obtain ⟨j, x, m, less, last, -, new, -⟩ := samples n t r at_
    have trigger := lastTrigger_getElem? last
    rw [List.getElem?_take_of_lt less] at trigger
    rw [nothing_new] at new
    · cases new
    · have before := sndState_syn_unacked_take a tr young (j + 1)
      rw [List.take_add_one, trigger] at before
      simpa [proj, Entry.event?, List.filterMap_append] using before
  | _ => rfl

/-- Before our SYN is acknowledged the timeout only grows. -/
theorem timeout_grows {p : RtoProfile} {cap : Rat} (is_ : p.cap = some cap) (start : 0 ≤ p.initial)
    (capped : p.initial ≤ cap) (floor : 0 ≤ p.floor) (data : 3000 ≤ cap) (samples : RttSamplesOk a tr)
    (young : (sndState a (proj tr)).synAcked = false) (n : Nat) : wholeRto p a (tr.take n) ≤ wholeRto p a tr := by
  have unopened (m : Nat) : established a (proj (tr.take m)) = false := by
    simp [established, sndState_syn_unacked_take a tr young m]
  exact wholeRto_grows is_ start capped floor data
    (fun _ _ _ _ at_ => Bool.noConfusion (no_rtt_before_syn_ack samples young (List.mem_of_getElem? at_)))
    fun m _ => (unopened (m + 1)).trans (unopened m).symm

/-- A SYN sent and not acknowledged is the first segment of the queue. -/
theorem syn_waits {x : Tx} (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (young : (sndState a (proj tr)).synAcked = false) (sent : x ∈ txs (proj tr)) (syn : x.seg.isSyn = true) :
    (sndState a (proj tr)).iss = some x.seg.header.seq ∧ earliestOutstanding a (proj tr) = some x.seg.header.seq ∧
      earliestRtoPosition a tr = some x.seg.header.seq := by
  have iss := syn_seq_iss _ events x sent (by simpa [Segment.isSyn] using syn)
  obtain ⟨una, flight⟩ := ((PrivateHelpers.sndOctetsInv_of_eventOk events).2.1 _ iss).1 young
  suffices first : earliestOutstanding a (proj tr) = some x.seg.header.seq from
    ⟨iss, first, by rw [earliestRtoPosition, first]; rfl⟩
  unfold earliestOutstanding
  dsimp only
  rw [iss, una, ite_eq_left]
  simp only [Option.isSome_some, Bool.true_and, bne_iff_ne]
  rintro same
  rw [← same, una, UInt32.sub_self] at flight
  exact Nat.lt_irrefl _ flight

/-- The last SYN sent. -/
private theorem last_syn (shape : ShapeOk tr) (sent : ourSyns (proj tr) ≠ []) : ∃ before x more after,
    tr = before ++ .sent x more :: after ∧ x.seg.isSyn = true ∧ ∀ z m, .sent z m ∈ after → z.seg.isSyn = false := by
  let isSyn : Entry Message → Bool := fun | .sent x _ => x.seg.isSyn | _ => false
  obtain ⟨seg, there⟩ := List.exists_mem_of_ne_nil _ sent
  obtain ⟨among, syn⟩ := List.mem_filter.mp there
  obtain ⟨x, sent, rfl⟩ := List.mem_map.mp among
  obtain ⟨before, more, split⟩ := txs_entry shape sent
  obtain ⟨after, split⟩ := prefixes_split split
  obtain ⟨before, e, after, split, is, last⟩ := last_where (tr := tr) isSyn ⟨.sent x more, by simp [split], syn⟩
  cases e with
  | sent x more => exact ⟨before, x, more, after, split, is, fun z m there => last _ there⟩
  | _ => cases is

/-- What starts the timer of the initial sequence number before our SYN is acknowledged is no later than the last SYN
sent, whose timeout nothing has met since. -/
theorem last_syn_starts {p : RtoProfile} (shape : ShapeOk tr) (times : EntryTimesOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) (congestion : CongestionRecordsOk cfg p net a tr)
    (answered : RetransmittedOnExpiry a tr) (live : ended (proj tr) = false)
    (young : (sndState a (proj tr)).synAcked = false) (sent : ourSyns (proj tr) ≠ []) :
    ∃ before x more after, tr = before ++ .sent x more :: after ∧ x.seg.isSyn = true ∧
      (∀ z m, .sent z m ∈ after → z.seg.isSyn = false) ∧ (∀ t, .timerExpired t ∉ after) ∧
      earliestRtoPosition a tr = some x.seg.header.seq ∧
      ∀ (k : Nat) e, tr[k]? = some e → startsTimer a (tr.take k) x.seg.header.seq e → e.time ≤ x.t := by
  obtain ⟨before, x, more, after, rfl, syn, last⟩ := last_syn shape sent
  have here : (before ++ .sent x more :: after)[before.length]? = some (.sent x more) := by simp
  have events_at (m : Nat) : ∀ pe ∈ withPrefix (proj ((before ++ .sent x more :: after).take m)), EventOk net cfg a pe := by
    intro pe there
    rw [← List.take_append_drop m (before ++ .sent x more :: after), proj_append] at events
    exact events pe (withPrefix_append_mem there)
  have young_at := sndState_syn_unacked_take a _ young
  have first (m : Nat) (past : before.length < m) := syn_waits (events_at m) (young_at m)
    (List.mem_filterMap.mpr ⟨.sent x, List.mem_filterMap.mpr ⟨.sent x more,
      List.mem_of_getElem? ((List.getElem?_take_of_lt past).trans here), rfl⟩, rfl⟩) syn
  have again (j : Nat) (z : Tx) (m : SendMore) (past : before.length < j)
      (at_ : (before ++ .sent x more :: after)[j]? = some (.sent z m)) (rst : z.seg.header.flags.rst = false) :
      occupies z.seg x.seg.header.seq = false := by
    by_contra takes
    have ok : EventOk net cfg a (proj ((before ++ .sent x more :: after).take j), .sent z) := by
      refine events_at (j + 1) _ ?_
      rw [List.take_add_one, at_, proj_append]
      exact mem_withPrefix_mid _ [] _
    have again := syn_of_first (fun e there => shape e (List.mem_of_mem_take there)) (events_at j) (young_at j)
      (first j past).1 ok.sent_ok rst (Bool.not_eq_false _ ▸ takes)
    rw [List.getElem?_append_right past.le, List.getElem?_cons, ite_eq_right (by omega)] at at_
    exact Bool.false_ne_true ((last z m (List.mem_of_getElem? at_)).symm.trans (by simpa [Segment.isSyn] using again))
  have waits := (first _ (List.getElem?_eq_some_iff.mp here).1).2.2
  rw [List.take_length] at waits
  have quiet (k : Nat) (z : Rx) (m : RecvMore) (past : before.length < k)
      (at_ : (before ++ .sent x more :: after)[k]? = some (.received z m)) :
      ¬ startsTimer a ((before ++ .sent x more :: after).take k) x.seg.header.seq (.received z m) := by
    rintro (new | ⟨⟨-, -, -, -, w, window, -⟩, -⟩ | ⟨-, -, -, none_⟩)
    · have next := young_at (k + 1)
      rw [List.take_add_one, at_, proj_append] at next
      exact Bool.false_ne_true ((nothing_new next).symm.trans new)
    · rw [TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established congestion
        (by simp [established, young])] at window
      cases window
    · rw [(first k past).2.1] at none_; cases none_
  obtain ⟨none_, starts⟩ := last_send_starts times answered live again (fun m past => (first m past).2.1) quiet
  exact ⟨before, x, more, after, rfl, syn, last, none_, waits, starts⟩

end TcpLayerLate

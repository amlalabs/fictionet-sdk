import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Arrive.AckCheckUna
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Observers
import TcpLayer.Lemmas.Timers.Tick.Bridges.TimerExpiryLogKept

/-! # An old SYN,ACK joins the peer's SYN segments

In SYN-RECEIVED no segment with an ACK was processed: the ACK that is processed acknowledges our SYN
and leaves SYN-RECEIVED (`no_ack_processed`, RFC 9293 section 3.10.7.4, fifth check). On a passive
open we sent no initial SYN either, so no SYN,ACK crossed. An old SYN with a good ACK is therefore
the peer's first SYN,ACK, and `peerSyns` takes it (`peerSyns_snoc_first`). -/

open TcpProtoSpec
open TcpLayerTopDataRfcRx (withPrefix_snoc)

set_option autoImplicit false

namespace TcpLayerOldSyn

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}

/-- A pair of `withPrefix` splits the log at its event. -/
theorem split_of_withPrefix {q : List Event} {e : Event} (member : (q, e) ∈ withPrefix p) :
    ∃ rest, p = (q ++ [e]) ++ rest := by
  induction p using List.reverseRecOn with
  | nil => simp [withPrefix, withPrefixAux] at member
  | append_singleton l last ih =>
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | now
    · obtain ⟨rest, rfl⟩ := ih earlier
      exact ⟨rest ++ [last], by simp⟩
    · cases now; exact ⟨[], by simp⟩

/-- Before our ISS is chosen, SND.UNA is SND.NXT. -/
theorem una_nxt_of_no_iss (none : (sndState a p).iss = none) :
    (sndState a p).una = (sndState a p).nxt := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton q e ih =>
    have before := SendStream.iss_none_before none
    have old := ih before
    rw [ZeroWindow.sndState_append] at none ⊢
    unfold sndStep at none ⊢
    cases e with
    | sent t =>
      simp only [before] at none ⊢
      split
      · exact old
      · split
        · rename_i skip syn
          simp [skip, syn] at none
        · exact old
    | received r => simp only [before, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Bool.false_and]; exact old
    | _ => exact old

/-- A segment processed after the handshake checks passed the ACK check. -/
theorem synced_ack (ok : SyncedActionOk cfg a p x .process) :
    ackAction cfg.rfc5961Ack (phase a p == .synReceived) (ackCheckUna cfg a p) (sndState a p).nxt
      (ackReach cfg a p) x.seg.header.ack = .process := by
  dsimp only [SyncedActionOk] at ok
  split at ok
  · split at ok
    · split at ok
      · rcases ok with bad | ⟨-, -, bad⟩ <;> cases bad
      · cases ok
    · split at ok <;> cases ok
  split at ok
  · rcases ok with bad | ⟨-, -, bad⟩ <;> cases bad
  split at ok
  · split at ok <;> cases ok
  split at ok
  · split at ok <;> cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  · exact ok.symm

/-- The segments processed in SYN-RECEIVED's log carry no ACK. -/
theorem no_ack_processed (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived) {q : List Event} {r : Rx}
    (member : (q, .received r) ∈ withPrefix p) (taken : r.d.action = .process) :
    r.seg.header.flags.ack = false := by
  cases hasAck : r.seg.header.flags.ack
  · rfl
  exfalso
  obtain ⟨rest, split⟩ := split_of_withPrefix member
  have known : (peerSyn p).isSome = true := by
    cases h : (peerSyn p).isSome
    · unfold phase established at waiting; simp [h] at waiting; split at waiting <;> cases waiting
    · rfl
  have open' : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = false := by
    cases h : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome))
    · rfl
    · unfold phase at waiting; rw [h] at waiting; cases waiting
  rw [known, Bool.true_and, Bool.or_eq_false_iff] at open'
  obtain ⟨notEst, noFin⟩ := open'
  have unacked : (sndState a p).synAcked = false := by
    unfold established at notEst; simpa [known] using notEst
  have unackedAfter : (sndState a (q ++ [.received r])).synAcked = false := by
    cases h : (sndState a (q ++ [.received r])).synAcked
    · rfl
    · have := SendStream.sndState_synAcked_append a _ rest h
      rw [← split, unacked] at this; cases this
  have unackedBefore : (sndState a q).synAcked = false := by
    cases h : (sndState a q).synAcked
    · rfl
    · have := SendStream.sndState_synAcked_append a q [.received r] h
      rw [unackedAfter] at this; cases this
  have noFinBefore : ourFinSeq q = none := by
    cases h : ourFinSeq q with
    | none => rfl
    | some f =>
      unfold ourFinSeq at h noFin
      rw [split] at noFin
      obtain ⟨t, found, -⟩ := Option.map_eq_some_iff.mp h
      simp [txs, List.filterMap_append, List.find?_append,
        show (q.filterMap Event.tx?).find? (fun t => t.seg.header.flags.fin &&
          !t.seg.header.flags.rst) = some t from found] at noFin
  -- An ACK past SND.UNA and not past SND.NXT would have acknowledged our SYN.
  have notGood : ¬ (lt32 (sndState a q).una r.seg.header.ack = true ∧
      le32 r.seg.header.ack (sndState a q).nxt = true) := by
    rintro ⟨above, below⟩
    cases iss : (sndState a q).iss with
    | none =>
      rw [una_nxt_of_no_iss iss] at above
      rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at above
      rw [TcpLayerArrive.le32_nat, decide_eq_true_eq] at below
      have := (sndState a q).nxt.toNat_lt
      have := r.seg.header.ack.toNat_lt
      omega
    | some i =>
      have start := TcpLayerTopTimersTickBridges.sndState_synAcked_una_iss a q (by rw [iss]; rfl)
        unackedBefore
      rw [ZeroWindow.sndState_append] at unackedAfter
      unfold sndStep at unackedAfter
      simp [taken, hasAck, start, above, below] at unackedAfter
  have event := valid _ member
  have recv := event.recv_ok.action
  split at recv
  · rw [taken] at recv; cases recv
  · have notTw : timeWait a q = false := by simp [timeWait, ourFinAcked, noFinBefore]
    have notSync : phase a q ≠ .synchronized := by
      unfold phase established
      rw [unackedBefore, noFinBefore]
      simp only [Bool.and_false, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split
      · nofun
      · split <;> nofun
    unfold ActionOk at recv
    rw [taken] at recv
    dsimp only at recv
    split at recv
    · cases recv
    cases ph : phase a q with
    | start =>
      rw [ph] at recv
      dsimp only at recv
      split at recv <;> cases recv
    | synSent =>
      rw [ph] at recv
      dsimp only at recv
      split at recv
      · split at recv <;> cases recv
      · rename_i inside
        -- Our SYN is out, so ISS is below SND.NXT and an ACK between them acknowledges it.
        obtain ⟨i, iss, una, lower, upper⟩ := SendStream.synSentFlight_of_eventOk (fun pe before =>
          valid pe (by
            rw [split, List.append_assoc]
            exact SendStream.withPrefix_append_mem before)) ph
        rw [iss] at inside
        simp only [Option.getD_some, hasAck, true_and, not_or, Bool.not_eq_true] at inside
        obtain ⟨past, within⟩ := inside
        rw [TcpLayerArrive.le32_nat, decide_eq_false_iff_not] at past
        rw [TcpLayerArrive.lt32_nat, decide_eq_false_iff_not] at within
        rw [UInt32.toNat_sub] at lower upper
        have := i.toNat_lt
        have := (sndState a q).nxt.toNat_lt
        have := r.seg.header.ack.toNat_lt
        refine notGood ⟨?_, ?_⟩
        · rw [una, TcpLayerArrive.lt32_nat, decide_eq_true_eq]; omega
        · rw [TcpLayerArrive.le32_nat, decide_eq_true_eq]; omega
    | synReceived =>
      rw [ph] at recv
      dsimp only at recv
      have synced : SyncedActionOk cfg a q r .process := by
        rcases recv with ⟨tw, -⟩ | recv
        · rw [notTw] at tw; cases tw
        split at recv
        · split at recv <;> cases recv
        split at recv
        · cases recv
        split at recv
        · exact recv
        split at recv
        · exact recv
        split at recv
        · exact recv
        · rcases recv with bad | ⟨-, -, -, -, bad⟩ | ⟨-, -, -, good, -⟩
          · split at bad
            · cases bad
            · split at bad <;> cases bad
          · rcases bad with bad | ⟨-, -, bad⟩ <;> cases bad
          · exact good
      have acked := synced_ack synced
      rw [ackCheckUna_of_synReceived cfg a q ph, ph] at acked
      unfold ackAction at acked
      split at acked
      · cases acked
      · simp only [beq_self_eq_true, ↓reduceIte] at acked
        cases acked
    | synchronized => exact notSync ph

/-- A passive open's SYN-RECEIVED has counted no SYN,ACK of the peer. -/
theorem no_synAck_counted (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived) (noOwn : ∀ s ∈ ourSyns p, s.isInitialSyn = false) :
    firstSynAck p = none := by
  unfold firstSynAck
  rw [List.findSome?_eq_none_iff]
  rintro ⟨q, e⟩ member
  cases e with
  | received r =>
    simp only
    split
    · rename_i counted
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at counted
      obtain ⟨isSynAck, processed | crossed⟩ := counted
      · have noAck := no_ack_processed valid waiting member processed
        simp [Segment.isSynAck, noAck] at isSynAck
      · have tests := crossingSynAckTests_of crossed
        unfold crossingSynAckTests at tests
        cases found : (txs q).find? (·.seg.isInitialSyn) with
        | none => rw [found] at tests; cases tests
        | some t =>
          obtain ⟨rest, split⟩ := split_of_withPrefix member
          have own := List.mem_of_find?_eq_some found
          have isInitial : t.seg.isInitialSyn = true := by simpa using List.find?_some found
          have inLog : t.seg ∈ ourSyns p := by
            rw [split]
            simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append,
              List.mem_append]
            refine .inl (.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, own, rfl⟩, ?_⟩))
            simp only [Segment.isInitialSyn, Bool.and_eq_true] at isInitial
            simp only [Segment.isSyn]; exact isInitial.1
          rw [noOwn _ inLog] at isInitial; cases isInitial
    · rfl
  | _ => rfl

theorem peerSyns_no_synAck (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived) (noOwn : ∀ s ∈ ourSyns p, s.isInitialSyn = false) :
    (peerSyns p).any (·.isSynAck) = false := by
  rw [peerSyns_eq, no_synAck_counted valid waiting noOwn]
  cases first : peerInitialSyn p with
  | none => rfl
  | some s =>
    unfold peerInitialSyn at first
    obtain ⟨r, found, rfl⟩ := Option.map_eq_some_iff.mp first
    have initial := List.find?_some found
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_true'] at initial
    simp [Segment.isSynAck, initial.1.2]

/-- A SYN,ACK processed there is the peer's first. -/
theorem peerSyns_snoc_first (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived) (noOwn : ∀ s ∈ ourSyns p, s.isInitialSyn = false)
    (taken : x.d.action = .process) (synAck : x.seg.isSynAck = true) :
    peerSyns (p ++ [.received x]) = peerSyns p ++ [x.seg] := by
  have hasAck : x.seg.header.flags.ack = true := by
    simp only [Segment.isSynAck, Bool.and_eq_true] at synAck; exact synAck.2
  rw [peerSyns_eq, peerSyns_eq, (syns_snoc_ack hasAck).2.2, firstSynAck_snoc,
    no_synAck_counted valid waiting noOwn]
  cases peerInitialSyn p <;> simp [synAck, taken]

end TcpLayerOldSyn

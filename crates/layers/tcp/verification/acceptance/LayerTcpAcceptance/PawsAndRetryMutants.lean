import LayerTcpAcceptance.PawsAndRetry
import TcpProtoSpec.TcpSpecFinalWitnesses

/-! # Wrong logs for `PawsAndRetry`

A connection with Timestamps whose TS.Recent is 100 gets one octet with the TSval 99, and one without
Timestamps sends octets again after its path got smaller. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.TcpAuditR3Witnesses
open TcpProtoSpec.TcpSpecFinalWitnesses.Ptb

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## PAWS -/

private def stamp (value echo : UInt32) : List TcpOption := [.timestamps value echo]

/-- The handshake with Timestamps; the peer's SYN,ACK leaves TS.Recent at 100. -/
private def stamped : List Event :=
  [.sent (mkTx 1 1000 0 fSyn (opts := stamp 1 0)),
    .received (mkRx 2 5000 1001 fSynAck 0 (opts := stamp 100 1) (tsVal := some 100)),
    .sent (mkTx 3 1001 5001 fAck (opts := stamp 3 100))]

/-- One octet, a millisecond older than the peer's SYN,ACK. -/
private def oldOctet (action : RxAction) (verdict : PawsVerdict) : Rx :=
  mkRx 10 5001 1001 fAck 5001 (data := [7]) (opts := stamp 99 3) (tsVal := some 99)
    (action := action) (verdict := verdict)

private theorem state_stamped : ∃ c, tsState agreedTs stamped = some c ∧ c.st.tsRecentValid = true ∧
    c.st.tsRecent = 100 ∧ c.lastRecordMs = 2 :=
  Option.any_eq_true_iff_get _ _ |>.mp (show (tsState agreedTs stamped).any (fun c =>
    c.st.tsRecentValid && c.st.tsRecent == 100 && c.lastRecordMs == 2) = true by decide +kernel) |>
    fun ⟨some_, holds⟩ => by
      simp only [Bool.and_eq_true, beq_iff_eq] at holds
      exact ⟨_, (Option.some_get some_).symm, holds.1.1, holds.1.2, holds.2⟩

/-- With PAWS unused by the reading, the form's verdict on the old octet is to take it. -/
theorem unused_paws_takes_it :
    let a := { agreedTs with pawsEnabled := false }
    (rxEffect a (tsState a stamped) stamped (oldOctet .process .accept)).1 = .accept := by
  decide +kernel

private theorem old_octet (action : RxAction) (verdict : PawsVerdict) {c : TsConn}
    (state : tsState agreedTs stamped = some c) (valid : c.st.tsRecentValid = true)
    (recent : c.st.tsRecent = 100) : OldStamp agreedTs stamped (oldOctet action verdict) c :=
  ⟨by decide +kernel, by decide +kernel, state, valid, rfl, 99, rfl, by rw [recent]; decide +kernel⟩

/-- A TCP that takes the old octet is refused. -/
theorem old_octet_taken_refused :
    ¬ PawsExact agreedTs (stamped ++ [.received (oldOctet .process .accept)]) := by
  intro exact_
  obtain ⟨c, state, valid, recent, recorded⟩ := state_stamped
  have refused := (exact_ 3 (oldOctet .process .accept) rfl).1 c
    (old_octet _ _ state valid recent) (by rw [recorded]; decide)
  cases refused.1

/-- One that refuses an octet with the TSval of TS.Recent is refused too. -/
theorem equal_stamp_refused :
    ¬ PawsExact agreedTs (stamped ++ [.received { oldOctet .replyAck .rejectSendAck with
      d := { (oldOctet .replyAck .rejectSendAck).d with tsVal := some 100 } }]) := by
  intro exact_
  obtain ⟨c, ⟨-, -, state, -, -, v, same, older⟩, -⟩ := (exact_ 3 _ rfl).2 rfl
  obtain ⟨c', state', -, recent, -⟩ := state_stamped
  obtain rfl : c = c' := Option.some.inj (state.symm.trans state')
  obtain rfl : (100 : UInt32) = v := Option.some.inj same
  rw [recent] at older
  exact absurd older (by decide +kernel)

/-- The old octet refused is what the rule asks for. -/
theorem old_octet_refused_accepted :
    PawsExact agreedTs (stamped ++ [.received (oldOctet .replyAck .rejectSendAck)]) := by
  obtain ⟨c, state, valid, recent, recorded⟩ := state_stamped
  intro i x found
  match i with
  | 0 | 2 => cases found
  | 1 =>
    cases found
    refine ⟨fun c' ⟨before, _⟩ => absurd before (by decide +kernel), fun no => by cases no⟩
  | 3 =>
    cases found
    refine ⟨fun _ _ _ => ⟨rfl, nofun⟩, fun _ => ⟨c, old_octet _ _ state valid recent, ?_⟩⟩
    have seen : (tsState agreedTs stamped).map (·.lastSegmentMs) = some 3 := by decide +kernel
    rw [state] at seen
    have seen : c.lastSegmentMs = 3 := Option.some.inj seen
    rw [seen]; decide
  | i + 4 => cases found

/-- The ACK that answers the refused octet, at `t`. -/
private def answerAt (t : Nat) : Event := .sent (mkTx t 1001 5001 fAck (opts := stamp 10 100))

private def answered (cfg : LocalConfig) (rest : List Event) : Prop :=
  RefusalAnswered (Message := Unit) cfg [] 1 agreedTs (stamped ++ .received (oldOctet .replyAck .rejectSendAck) :: rest)

/-- No answer, and one 500 ms after the octet, are refused; one 499 ms after it is not. -/
theorem late_answer_refused (cfg : LocalConfig) :
    ¬ answered cfg [] ∧ ¬ answered cfg [answerAt 510] ∧ answered cfg [answerAt 509] := by
  have never : ∀ x, ¬ AckDeferredBelow ([] : List (CallsEv Unit)) 1 x := fun _ ⟨_, inside, _⟩ => nomatch inside
  have runs : ended (stamped ++ [.received (oldOctet .replyAck .rejectSendAck)]) = false := by
    decide +kernel
  refine ⟨fun ok => ?_, fun ok => ?_, ?_⟩
  · rcases ok 3 _ rfl rfl with ⟨no, -⟩ | ⟨k, t, past, found, -⟩ | ⟨k, e, past, found, -, over⟩
    · cases no
    all_goals
      have few := (List.getElem?_eq_some_iff.mp found).1
      simp [stamped] at few
    · omega
    · obtain rfl : k = 3 := by omega
      exact absurd over (by simp [stamped] at runs ⊢; exact runs)
  · rcases ok 3 _ rfl rfl with ⟨no, -⟩ | ⟨k, t, past, found, soon, -⟩ | ⟨k, e, past, found, soon, over⟩
    · cases no
    all_goals
      have few := (List.getElem?_eq_some_iff.mp found).1
      simp [stamped] at few
    · obtain rfl : k = 4 := by omega
      cases found
      rcases soon with soon | below
      · exact absurd soon (by decide)
      · exact never _ below
    · obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
      · exact absurd over (by simp [stamped] at runs ⊢; exact runs)
      · cases found
        rcases soon with soon | below
        · exact absurd soon (by decide)
        · exact never _ below
  · intro i x found refused
    match i with
    | 0 | 2 | 4 => cases found
    | 1 => cases found; cases refused
    | 3 => cases found; exact .inr (.inl ⟨4, _, by decide, rfl, .inl (by decide), rfl, rfl, by decide +kernel⟩)
    | i + 5 => cases found

/-- An old octet dropped without a word, when no such ACK went before: neither the pace nor RFC 6191 excuses
it. -/
theorem silent_drop_refused :
    let cfg := { exWireConfig with invalidAckPaceMs := some 500 }
    ¬ RefusalAnswered (Message := Unit) cfg [] 1 agreedTs
      (stamped ++ [.received (oldOctet .dropSilent .rejectSendAck)]) := by
  intro cfg ok
  have fresh : invalidAckPaced cfg agreedTs stamped 10 = false := by decide +kernel
  rcases ok 3 _ rfl rfl with ⟨-, ⟨-, paced⟩ | ⟨-, syn, -⟩⟩ | ⟨k, t, past, found, -⟩ | ⟨k, e, past, found, -, over⟩
  · rw [show List.take 3 _ = stamped from rfl] at paced
    exact Bool.false_ne_true (fresh.symm.trans paced)
  · exact absurd syn (by decide +kernel)
  · have few := (List.getElem?_eq_some_iff.mp found).1
    simp [stamped] at few
    omega
  · have few := (List.getElem?_eq_some_iff.mp found).1
    simp [stamped] at few
    obtain rfl : k = 3 := by omega
    exact absurd over (by decide +kernel)

/-- An old segment without text, answered, a millisecond before an old octet dropped without a word. -/
private def paced : List Event :=
  stamped ++ [.received (mkRx 9 5001 1001 fAck 5001 (opts := stamp 99 3) (tsVal := some 99)
    (action := .replyAck) (verdict := .rejectSendAck)), answerAt 9]

/-- The pace is no excuse for an old octet: only answers to segments without text count for it. -/
theorem octet_dropped_by_the_pace_refused :
    let cfg := { exWireConfig with invalidAckPaceMs := some 500 }
    invalidAckPaced cfg agreedTs paced 10 = true ∧ ¬ RefusalAnswered (Message := Unit) cfg [] 1 agreedTs
      (paced ++ [.received (oldOctet .dropSilent .rejectSendAck)]) := by
  intro cfg
  refine ⟨by decide +kernel, fun ok => ?_⟩
  rcases ok 5 _ rfl rfl with ⟨-, ⟨counts, -⟩ | ⟨-, syn, -⟩⟩ | ⟨k, t, past, found, -⟩ | ⟨k, e, past, found, -, over⟩
  · exact absurd counts (by unfold Paceable; decide +kernel)
  · exact absurd syn (by decide +kernel)
  · have few := (List.getElem?_eq_some_iff.mp found).1
    simp [paced, stamped] at few
    omega
  · have few := (List.getElem?_eq_some_iff.mp found).1
    simp [paced, stamped] at few
    obtain rfl : k = 5 := by omega
    exact absurd over (by decide +kernel)

/-! ## Octets that go again

The rule is the form's, `RetransmitTimingOkFor`, with the late retry for a smaller path. -/

/-- What a last segment owes. -/
private theorem last_send {p : List (Entry Unit)} {x : Tx} {m : SendMore}
    (ok : RetransmitTimingOkFor rtoStd agreed (p ++ [.sent x m]) true) :
    RetransmitTimingAtSend rtoStd agreed p x true :=
  ok (p, .sent x m) (PrivateHelpers.mem_prefixes_last _ _)

private theorem no_timer {p : List (Entry Unit)} {k t : Nat} (at_ : p[k]? = some (.timerExpired t))
    (still : p.all (fun e => match e with | .timerExpired _ => false | _ => true) = true) : False := by
  have := List.all_eq_true.mp still _ (List.mem_of_getElem? at_); cases this

/-- The octets of `small` go again at 15 after `p`, outside loss recovery, with no cause but the path. -/
private theorem only_the_path {p : List (Entry Unit)} {at_ : Nat}
    (ok : RetransmitTimingOkFor rtoStd agreed (p ++ [.sent (small 15) sMore]) true)
    (plain : fastRetransmit agreed p (small 15) = false)
    (again : retransmits agreed (proj p) (small 15).seg 1001 = true)
    (calm : (lossEpisode agreed p).1.isSome = false)
    (went : lastSend rtoStd agreed p 1001 = some (at_, 1000)) (early : 15 < at_ + 1000)
    (still : p.all (fun e => match e with | .timerExpired _ => false | _ => true) = true) :
    ∃ j t n, p[j]? = some (.wire (.pathMtuReduced t n)) ∧
      ∀ k z m, j < k → k < p.length → p[k]? = some (.sent z m) →
        streamSend agreed (proj (p.take k)) z.seg = true → occupies z.seg 1001 = false := by
  rcases last_send ok plain 1001 again with
    loss | ⟨t, r, sent, over, -⟩ | ⟨j, t, n, cut, -, -, once⟩ | ⟨synAck, -⟩ | ⟨synAck, -⟩ | ⟨k, t, -, timer, -⟩
  · exact absurd loss.1 (by rw [calm]; decide)
  · rw [went] at sent
    cases sent
    have : ((at_ + 1000 : Nat) : Rat) ≤ (15 : Nat) := by push_cast; exact over
    exact absurd (Rat.natCast_le_natCast.mp this) (Nat.not_le.mpr early)
  · exact ⟨j, t, n, cut, once⟩
  · exact absurd synAck (by decide +kernel)
  · exact absurd synAck (by decide +kernel)
  · exact (no_timer timer still).elim

/-- A host that sends octets again when their RTO is over, though its timer did not expire, is refused. -/
theorem resend_without_expiry_refused :
    lastSend rtoStd agreed ptbBase 1001 = some (12, 1000) ∧
      ¬ RetransmitTimingOkFor rtoStd agreed (ptbBase ++ [.sent (small 1012) sMore]) true := by
  have still : ptbBase.all (fun e => match e with | .timerExpired _ => false | _ => true) = true := by decide +kernel
  refine ⟨by decide +kernel, fun ok => ?_⟩
  rcases last_send ok (by decide +kernel) 1001 (by decide +kernel) with
    loss | ⟨t, r, -, -, expiry⟩ | ⟨j, t, n, cut, -⟩ | ⟨synAck, -⟩ | ⟨synAck, -⟩ | ⟨k, t, -, timer, -⟩
  · exact absurd loss.1 (by decide +kernel)
  · obtain ⟨k, e, -, at_, -, is, -⟩ := expiry (by decide +kernel)
    cases e with
    | timerExpired t => exact no_timer at_ still
    | _ => exact is
  · have few : j < 4 := (List.getElem?_eq_some_iff.mp cut).1
    match j with
    | 0 | 1 | 2 | 3 => cases cut
  · exact absurd synAck (by decide +kernel)
  · exact absurd synAck (by decide +kernel)
  · exact no_timer timer still

/-- The same segment after the timer expired is allowed. -/
theorem resend_after_expiry_accepted :
    RetransmitTimingAtSend rtoStd agreed (ptbBase ++ [.timerExpired 1012]) (small 1012) true := by
  intro _ y again
  obtain ⟨_, inside, _⟩ := (retransmits_eq_true_iff _ _ _ _).mp again
  have out := PrivateHelpers.forall_occupies (small 1012).seg
    (fun y => outstanding (sndState agreed (proj ptbBase)) y = true) (by decide +kernel) y inside
  refine .inr (.inr (.inr (.inr (.inr ⟨4, 1012, by decide, rfl, by decide +kernel, out, ?_⟩))))
  intro j past few
  have : j < 5 := few
  omega

/-- Octets sent again a second time for one notice are refused (RFC 1191 6.4: "One MUST not retransmit
in response to every Datagram Too Big message"). -/
theorem second_retry_refused : ¬ RetransmitTimingOkFor rtoStd agreed (onPtb ++ [.sent (small 15) sMore]) true := by
  intro ok
  obtain ⟨j, t, n, cut, once⟩ := only_the_path (at_ := 13) ok (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have few : j < 6 := (List.getElem?_eq_some_iff.mp cut).1
  match j with
  | 0 | 1 | 2 | 3 | 5 => cases cut
  | 4 =>
    have := once 5 (small 13) sMore (by decide) (by decide) rfl (by decide +kernel)
    exact absurd this (by decide +kernel)

/-- Octets sent again in loss recovery that nothing shows to be lost are refused. -/
theorem resend_without_loss_refused :
    let p := ptbBase ++ [.lossDetected 13 1001]
    (lossEpisode agreed p).1.isSome = true ∧
      ¬ RetransmitTimingOkFor rtoStd agreed (p ++ [.sent (small 15) sMore]) true := by
  intro p
  have still : p.all (fun e => match e with | .timerExpired _ => false | _ => true) = true := by decide +kernel
  refine ⟨by decide +kernel, fun ok => ?_⟩
  rcases last_send ok (by decide +kernel) 1001 (by decide +kernel) with
    ⟨-, ⟨-, sack | ⟨-, few | few | ⟨k, t, z, inside, at_, -, -, sack, -⟩⟩⟩ | ⟨-, j, r, m, inside, at_, opened, -⟩⟩ |
    ⟨t, r, sent, over, -⟩ | ⟨j, t, n, cut, -⟩ | ⟨synAck, -⟩ | ⟨synAck, -⟩ | ⟨k, t, -, timer, -⟩
  · exact absurd sack (by decide +kernel)
  · exact absurd few (by decide +kernel)
  · exact absurd few (by decide +kernel)
  · match k with
    | 0 | 1 | 2 | 3 => cases at_
    | 4 => exact absurd sack (by decide +kernel)
    | k + 5 => simp [p, ptbBase] at inside
  · match j with
    | 1 => exact absurd opened (by decide +kernel)
    | 0 | 2 | 3 | 4 => cases at_
    | j + 5 => simp [p, ptbBase] at inside
  · rw [show lastSend rtoStd agreed p 1001 = some (12, 1000) by decide +kernel] at sent
    cases sent
    exact absurd over (by decide +kernel)
  · have few : j < 5 := (List.getElem?_eq_some_iff.mp cut).1
    match j with
    | 0 | 1 | 2 | 3 | 4 => cases cut
  · exact absurd synAck (by decide +kernel)
  · exact absurd synAck (by decide +kernel)
  · exact no_timer timer still

/-- A <SYN,ACK> sent again a millisecond later, with no <SYN> that came again and no timer, is refused. -/
theorem syn_ack_again_refused :
    let synAck (t : Nat) : Entry Unit := .sent (mkTx t 1000 5001 fSynAck) sMore
    ¬ RetransmitTimingOkFor rtoStd agreed [.received (mkRx 1 5000 0 fSyn 0) rMore, synAck 2, synAck 3] true := by
  intro synAck ok
  let p : List (Entry Unit) := [.received (mkRx 1 5000 0 fSyn 0) rMore, synAck 2]
  rcases last_send (p := p) (x := mkTx 3 1000 5001 fSynAck) (m := sMore) ok (by decide +kernel) 1000
      (by decide +kernel) with
    loss | ⟨t, r, sent, over, -⟩ | ⟨j, t, n, cut, -⟩ | ⟨-, -, first⟩ | ⟨-, -, owed⟩ | ⟨k, t, -, timer, -⟩
  · exact absurd loss.1 (by decide +kernel)
  · rw [show lastSend rtoStd agreed p 1000 = some (2, 1000) by decide +kernel] at sent
    cases sent
    exact absurd over (by decide +kernel)
  · match j with
    | 0 | 1 => cases cut
    | j + 2 => cases cut
  · exact absurd first (by decide +kernel)
  · exact absurd owed (by decide +kernel)
  · match k with
    | 0 | 1 => cases timer
    | k + 2 => cases timer

/-- Octets sent again with no notice at all are refused. -/
theorem retry_without_cause_refused :
    ¬ RetransmitTimingOkFor rtoStd agreed (ptbBase ++ [.sent (small 15) sMore]) true := by
  intro ok
  obtain ⟨j, t, n, cut, -⟩ := only_the_path (at_ := 12) ok (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have few : j < 4 := (List.getElem?_eq_some_iff.mp cut).1
  match j with
  | 0 | 1 | 2 | 3 => cases cut

/-- One time after the notice is allowed, also after another arrival. -/
theorem late_retry_accepted :
    RetransmitTimingAtSend rtoStd agreed
      (ptbBase ++ [ptbAt 13, .received (mkRx 14 5001 1001 fAck 5001) rMore]) (small 15) true := by
  intro _ y again
  obtain ⟨_, inside, _⟩ := (retransmits_eq_true_iff _ _ _ _).mp again
  have cut := PrivateHelpers.forall_occupies (small 15).seg
    (fun y => outstanding (sndState agreed (proj ptbBase)) y = true ∧
      (lastTxOf agreed ptbBase y).map (fun s => s.bytes.length + s.loc.ipOptionSize) = some 120)
    (by decide +kernel) y inside
  obtain ⟨s, sent, size⟩ := Option.map_eq_some_iff.mp cut.2
  refine .inr (.inr (.inl ⟨4, 13, 80, rfl, ⟨cut.1, s, sent, by omega⟩, .inr ⟨by decide, ?_⟩, ?_⟩))
  · intro k _ _ past few found
    have few : k < 6 := few
    obtain rfl : k = 5 := by omega
    cases found
  · intro k _ _ past few found
    have few : k < 6 := few
    obtain rfl : k = 5 := by omega
    cases found

end TcpLayerAcceptance

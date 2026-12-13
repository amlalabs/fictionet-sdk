import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.LogClauses

/-!
# The other row reads of the seated row

Every other `RowReads` clause the seated row meets: all but `synack_ack`
and `rto_armed`, which it does not meet (`FalseClauses`).
`c` = `cookieSynAckSent seatedRow sent` (the seated row before the confirming
<ACK> is taken), `incB` = `seatInc inc p a r rm s sm` (the record's log with
the rebuilt <SYN> and <SYN,ACK>). Each `seated_<field>` is typed as the
`TcpLayerTopRowReads.RowReads` field of that name for `c` and `incB`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopRowReads

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- `tw_probes_zero` of the seated row. -/
theorem seated_tw_probes_zero
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    (TcpEffect.cookieSynAckSent seatedRow sent).state = .TimeWait → (TcpEffect.cookieSynAckSent seatedRow sent).probes_unanswered = 0#u8 :=
  SeatedFacts.tw_probes_zero (run.seatedFacts op)

/-- `ecn_off_quiet` of the seated row. -/
theorem seated_ecn_off_quiet
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent).state → (TcpEffect.cookieSynAckSent seatedRow sent).agreed.ecn = conn.Ecn.Off → (TcpEffect.cookieSynAckSent seatedRow sent).ecn.ece_owed = false :=
  SeatedFacts.ecn_off_quiet (run.seatedFacts op)

/-- `ecn_may_mark` of the seated row. -/
theorem seated_ecn_may_mark
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent).state → (TcpEffect.cookieSynAckSent seatedRow sent).state ≠ .SynSent → EcnMayMarkReady (TcpEffect.cookieSynAckSent seatedRow sent) → (TcpEffect.cookieSynAckSent seatedRow sent).agreed.ecn = conn.Ecn.On →
                       TcpProtoSpec.ecnMayMark (seatInc inc p a r rm s sm).proto = true :=
  SeatedFacts.ecn_may_mark (run.seatedFacts op) _

/-- `tw_no_handoff` of the seated row. -/
theorem seated_tw_no_handoff
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    (TcpEffect.cookieSynAckSent seatedRow sent).state = .TimeWait → (TcpEffect.cookieSynAckSent seatedRow sent).retrans.first_handoff = conn.FirstHandoff.None :=
  SeatedFacts.tw_no_handoff (run.seatedFacts op)

/-- `challenge_sync` of the seated row. -/
theorem seated_challenge_sync
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent).state → (TcpEffect.cookieSynAckSent seatedRow sent).challenge.window_ms.val ≤ (TcpEffect.cookieSynAckSent seatedRow sent).now.val ∧
                       ∀ (rb : Usize) (key : Std.Array U8 32#usize), (TcpEffect.cookieSynAckSent seatedRow sent).challenge.count.val ≤
                         TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) (seatInc inc p a r rm s sm).agreed
                           (entries (seatInc inc p a r rm s sm).log) (TcpEffect.cookieSynAckSent seatedRow sent).challenge.window_ms.val :=
  SeatedFacts.challenge_sync (run.seatedFacts op) _

/-- `syn_sent` of the seated row. -/
theorem seated_syn_sent
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    (TcpEffect.cookieSynAckSent seatedRow sent).state = .SynSent → SynSentFresh (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.syn_sent (run.seatedFacts op) _

/-- `crossing_taken` of the seated row. -/
theorem seated_crossing_taken
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    CrossingTaken (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.crossing_taken op.shape op.proto

/-- `crossing_awaited` of the seated row. -/
theorem seated_crossing_awaited
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    CrossingAwaited (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.crossing_awaited (run.seatedFacts op) _

/-- `unsent_wnd` of the seated row. -/
theorem seated_unsent_wnd
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    UnsentWnd (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.unsent_wnd (run.seatedFacts op)

/-- `unsent_crossing` of the seated row. -/
theorem seated_unsent_crossing
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    UnsentCrossing (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.unsent_crossing (run.seatedFacts op)

/-- `awaited_syns` of the seated row. -/
theorem seated_awaited_syns
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    AwaitedSyns (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.awaited_syns (run.seatedFacts op) _

/-- `reopened_settled` of the seated row. -/
theorem seated_reopened_settled
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    ReopenedSettled (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.reopened_settled (run.seatedFacts op)

/-- `fin_ack_owed` of the seated row. -/
theorem seated_fin_ack_owed
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    FinAckOwed (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.fin_ack_owed (run.seatedFacts op)

/-- `awaited_fresh` of the seated row. -/
theorem seated_awaited_fresh
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    AwaitedFresh (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.awaited_fresh (run.seatedFacts op) _

/-- `awaited_open` of the seated row. -/
theorem seated_awaited_open
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    AwaitedOpen (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.awaited_open (run.seatedFacts op) _

/-- `awaited_quiet` of the seated row. -/
theorem seated_awaited_quiet
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    AwaitedQuiet (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.awaited_quiet (run.seatedFacts op) _

/-- `syn_unseen` of the seated row. -/
theorem seated_syn_unseen
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    (TcpEffect.cookieSynAckSent seatedRow sent).state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.syn_unseen (run.seatedFacts op)

/-- `synack_head` of the seated row. -/
theorem seated_synack_head
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent).state → (TcpEffect.cookieSynAckSent seatedRow sent).state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead (seatInc inc p a r rm s sm) :=
  SeatedFacts.synack_head op.shape op.proto

/-- `shift_off` of the seated row. -/
theorem seated_shift_off
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    ShiftOff (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.shift_off (run.seatedFacts op)

/-- `closing_no_text` of the seated row. -/
theorem seated_closing_no_text
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    ClosingNoText (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.closing_no_text (run.seatedFacts op)

/-- `seat_reads` of the seated row. -/
theorem seated_seat_reads
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    SeatReads (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.seat_reads (run.seatedFacts op) _

/-- `syn_recv_fresh` of the seated row. -/
theorem seated_syn_recv_fresh
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    SynRecvFresh (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.syn_recv_fresh (run.seatedFacts op)

/-- `syn_recv_lost` of the seated row. -/
theorem seated_syn_recv_lost
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    SynRecvLost (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.syn_recv_lost (run.seatedFacts op) op.shape op.proto

/-- `fw1_syn_cong` of the seated row. -/
theorem seated_fw1_syn_cong
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    Fw1SynCong (TcpEffect.cookieSynAckSent seatedRow sent) (seatInc inc p a r rm s sm) :=
  SeatedFacts.fw1_syn_cong (run.seatedFacts op) _

/-- `recv_fin_state` of the seated row. -/
theorem seated_recv_fin_state
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    RecvFinState (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.recv_fin_state (run.seatedFacts op)

/-- `fin_past_iss` of the seated row. -/
theorem seated_fin_past_iss
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    FinPastIss (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.fin_past_iss (run.seatedFacts op)

/-- `fast_una_le` of the seated row. -/
theorem seated_fast_una_le
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    FastUnaLe (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.fast_una_le (run.seatedFacts op)

/-- `cwnd_le_largest` of the seated row. -/
theorem seated_cwnd_le_largest
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    CwndLeLargest (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.cwnd_le_largest (run.seatedFacts op)

/-- `iss_guard` of the seated row. -/
theorem seated_iss_guard
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    IssGuard (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.iss_guard (run.seatedFacts op)

/-- `isn_due_passive` of the seated row. -/
theorem seated_isn_due_passive
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    IsnDuePassive (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.isn_due_passive (run.seatedFacts op)

/-- `syn_sent_timeout` of the seated row. -/
theorem seated_syn_sent_timeout
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    SynSentTimeoutCwnd (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.syn_sent_timeout (run.seatedFacts op)

/-- `mss_pos` of the seated row. -/
theorem seated_mss_pos
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    MssPos (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.mss_pos (run.seatedFacts op)

/-- `fast_recover_lt_ru` of the seated row. -/
theorem seated_fast_recover_lt_ru
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    FastRecoverLtRu (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.fast_recover_lt_ru (run.seatedFacts op)

/-- `syn_recv_unheld` of the seated row. -/
theorem seated_syn_recv_unheld
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    SynRecvUnheld (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.syn_recv_unheld (run.seatedFacts op)

/-- `syn_timers_quiet` of the seated row. -/
theorem seated_syn_timers_quiet
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    SynTimersQuiet (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.syn_timers_quiet (run.seatedFacts op)

/-- `timer_resend_cursor` of the seated row. -/
theorem seated_timer_resend_cursor
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    TimeoutResendCursor (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.timer_resend_cursor (run.seatedFacts op)

/-- `cwnd_floor` of the seated row. -/
theorem seated_cwnd_floor
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    CwndFloor (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.cwnd_floor (run.seatedFacts op)

/-- `closing_tw_early` of the seated row. -/
theorem seated_closing_tw_early
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    ClosingTwEarly (TcpEffect.cookieSynAckSent seatedRow sent) :=
  SeatedFacts.closing_tw_early (run.seatedFacts op)


end TcpLayerCookieSeatedPremises

#print axioms TcpLayerCookieSeatedPremises.seated_tw_probes_zero
#print axioms TcpLayerCookieSeatedPremises.seated_ecn_off_quiet
#print axioms TcpLayerCookieSeatedPremises.seated_ecn_may_mark
#print axioms TcpLayerCookieSeatedPremises.seated_tw_no_handoff
#print axioms TcpLayerCookieSeatedPremises.seated_challenge_sync
#print axioms TcpLayerCookieSeatedPremises.seated_syn_sent
#print axioms TcpLayerCookieSeatedPremises.seated_crossing_taken
#print axioms TcpLayerCookieSeatedPremises.seated_crossing_awaited
#print axioms TcpLayerCookieSeatedPremises.seated_unsent_wnd
#print axioms TcpLayerCookieSeatedPremises.seated_unsent_crossing
#print axioms TcpLayerCookieSeatedPremises.seated_awaited_syns
#print axioms TcpLayerCookieSeatedPremises.seated_reopened_settled
#print axioms TcpLayerCookieSeatedPremises.seated_fin_ack_owed
#print axioms TcpLayerCookieSeatedPremises.seated_awaited_fresh
#print axioms TcpLayerCookieSeatedPremises.seated_awaited_open
#print axioms TcpLayerCookieSeatedPremises.seated_awaited_quiet
#print axioms TcpLayerCookieSeatedPremises.seated_syn_unseen
#print axioms TcpLayerCookieSeatedPremises.seated_synack_head
#print axioms TcpLayerCookieSeatedPremises.seated_shift_off
#print axioms TcpLayerCookieSeatedPremises.seated_closing_no_text
#print axioms TcpLayerCookieSeatedPremises.seated_seat_reads
#print axioms TcpLayerCookieSeatedPremises.seated_syn_recv_fresh
#print axioms TcpLayerCookieSeatedPremises.seated_syn_recv_lost
#print axioms TcpLayerCookieSeatedPremises.seated_fw1_syn_cong
#print axioms TcpLayerCookieSeatedPremises.seated_recv_fin_state
#print axioms TcpLayerCookieSeatedPremises.seated_fin_past_iss
#print axioms TcpLayerCookieSeatedPremises.seated_fast_una_le
#print axioms TcpLayerCookieSeatedPremises.seated_cwnd_le_largest
#print axioms TcpLayerCookieSeatedPremises.seated_iss_guard
#print axioms TcpLayerCookieSeatedPremises.seated_isn_due_passive
#print axioms TcpLayerCookieSeatedPremises.seated_syn_sent_timeout
#print axioms TcpLayerCookieSeatedPremises.seated_mss_pos
#print axioms TcpLayerCookieSeatedPremises.seated_fast_recover_lt_ru
#print axioms TcpLayerCookieSeatedPremises.seated_syn_recv_unheld
#print axioms TcpLayerCookieSeatedPremises.seated_syn_timers_quiet
#print axioms TcpLayerCookieSeatedPremises.seated_timer_resend_cursor
#print axioms TcpLayerCookieSeatedPremises.seated_cwnd_floor
#print axioms TcpLayerCookieSeatedPremises.seated_closing_tw_early

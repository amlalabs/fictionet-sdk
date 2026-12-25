import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.HoldInLog
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.NothingLeft.LastFin
import TcpLayer.Lemmas.NothingLeft.PutOff
import TcpLayer.Lemmas.NothingLeft.SameScale
import TcpLayer.Lemmas.NothingLeft.Text

/-! # Once the host has no segment left, a FIN that may go was put off

RFC 9293 3.10.4: CLOSE is queued "until all preceding SENDs have been segmentized, then form a FIN segment
and send it". After a `prepare` with no segment, a connection with nothing in flight and nothing queued
before its FIN is one the layer below put off at this very time.

* SND.WND (`peerAckWindow`) is open and the highest edge the peer offered lies past SND.UNA. Of a Window Scale
  that the peer's SYN has twice the reading takes the first value, as the host does (`took`).
* The other arm is RFC 3168 6.1.2: after an ECN-Echo at a congestion window of one segment "the sending TCP
  will then be able to send a new packet only when the retransmit timer expires" (`plan_ecn_hold`, output.rs). The
  log has the echo, and the timeout after it ends later than now. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle}

theorem nothing_left_fin (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (open_ : established inc.agreed inc.proto = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (noText : queued inc.agreed (entries inc.log) = 0)
    (asked : (entries inc.log).any Entry.closeCall = true) (noFin : ourFinSeq inc.proto = none)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns inc.proto = syn :: rest → syn.wsValues ≠ [] →
      inc.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (inc.agreed.sndShift = 0 ∧ (ourSyns inc.proto).any (·.wsValues.isEmpty) = true))
    {base : UInt32} {window : Nat} (offered : peerAckWindow inc.agreed inc.proto = some (base, window))
    (room : 0 < window)
    (ahead : (maxOfferedEdge inc.agreed inc.proto).all (lt32 (sndState inc.agreed inc.proto).una) = true) :
    (Tcp.waits_below mem s' = ok true ∧
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l now) nm ∈ project (l ++ es)) ∨
    EchoHoldsUntil tcpEndpointConfig.rto inc.agreed (entries inc.log)
      (((tcpForm config key cookieKey deviceMtu).clock l now + 1 : Nat) : Rat) := by
  rw [TcpTop.clock_of_rel rel]
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨own, reads₀, plus, notBefore, due⟩ := inv'.witness
  have rows := plus.rows
  have past : phase inc.agreed inc.proto ≠ .start := by
    rw [phase_synchronized_of_established open_]; exact nofun
  have tcb := holds_tcb live (.inl past)
  obtain ⟨i, row, inc₀, active, rfl, four, tcb₀, same, scale, sends, closes⟩ :=
    TcpLayerLate.row_same_events inv'.toRel reads₀ rows reads named member live tcb first took
  have state := sndState_same_shift scale
  have edge := maxOfferedEdge_same_shift scale
  have acked : (sndState inc.agreed inc.proto).synAcked = true := ((Bool.and_eq_true _ _).mp open_).2
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? active.2.2.1)
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc member
  have text := (queued_same trace₀.1 trace.1 trace₀.events_ok trace.events_ok same scale sends acked idle).trans noText
  rw [← same] at idle noFin offered ahead acked
  rw [← state] at idle ahead acked
  rw [← edge] at ahead
  unfold peerAckWindow at offered
  rw [← state] at offered
  cases hold : row.ecn.timer_hold with
  | true =>
    exact TcpLayerLate.put_off_or_held inv.toRel none_ inv'.toRel reads₀ plus notBefore reads active named member live
      tcb tcb₀ same scale four (not_timeWait_of_no_fin active four noFin)
      (all_acked rows active four acked idle).2.1 hold
  | false =>
    exact .inl (owing_row_put_off inv.toRel none_ inv'.toRel.host_queue active.1 active.2.1
      (fin_owed rows due active four acked idle text (closes.trans asked) noFin offered room ahead hold))

end TcpTop

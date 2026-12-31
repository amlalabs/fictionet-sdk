import TcpLayer.Lemmas.Late.HoldInLog
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.NothingLeft.LastFin
import TcpLayer.Lemmas.NothingLeft.Plans
import TcpLayer.Lemmas.NothingLeft.PutOff
import TcpLayer.Lemmas.NothingLeft.SameScale
import TcpLayer.Lemmas.NothingLeft.Text
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation

/-! # Before the host wakes, a FIN that may go was put off

RFC 9293 3.10.4: CLOSE is queued "until all preceding SENDs have been segmentized, then form a FIN segment
and send it". At a time `t` before the wake, a connection with nothing in flight and nothing queued
before its FIN is one the layer below put off at the host's clock.

* SND.WND (`peerAckWindow`) is open and the highest edge the peer offered lies past SND.UNA. Of a Window Scale
  that the peer's SYN has twice the reading takes the first value, as the host does (`took`).
* The other arm is RFC 3168 6.1.2: after an ECN-Echo at a congestion window of one segment "the sending TCP
  will then be able to send a new packet only when the retransmit timer expires" (`plan_ecn_hold`, output.rs). The
  log has the echo, and the timeout after it ends later than `t`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNothingLeft TcpLayerEcnEcho TcpLayerTopTimersTickSlot

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64} {t : Nat}

theorem nothing_left_fin (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (later : t < w.val) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) (open_ : established c.agreed (proj (entries log)) = true)
    (idle : (sndState c.agreed (proj (entries log))).una = (sndState c.agreed (proj (entries log))).nxt)
    (noText : queued c.agreed (entries log) = 0)
    (asked : (entries log).any Entry.closeCall = true) (noFin : ourFinSeq (proj (entries log)) = none)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true))
    {base : UInt32} {window : Nat} (offered : peerAckWindow c.agreed (proj (entries log)) = some (base, window))
    (room : 0 < window)
    (ahead : (maxOfferedEdge c.agreed (proj (entries log))).all
      (lt32 (sndState c.agreed (proj (entries log))).una) = true) :
    PutOff mem s nm ∨
      EchoHoldsUntil tcpEndpointConfig.rto c.agreed (entries log) ((t + 1 : Nat) : Rat) := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  rw [show proj (entries c.log) = c.proto from rfl] at live open_ idle noFin took offered ahead
  obtain ⟨own, reads₀, plus, notBefore, due⟩ := inv.witness
  have rows := plus.rows
  have past : phase c.agreed c.proto ≠ .start := by
    rw [phase_synchronized_of_established open_]; exact nofun
  have tcb := holds_tcb live (.inl past)
  obtain ⟨i, row, inc₀, active, rfl, four, tcb₀, same, scale, sends, closes⟩ :=
    TcpLayerLate.row_same_events inv.toRel reads₀ rows reads named member live tcb first took
  have state := sndState_same_shift scale
  have edge := maxOfferedEdge_same_shift scale
  have acked : (sndState c.agreed c.proto).synAcked = true := ((Bool.and_eq_true _ _).mp open_).2
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? active.2.2.1)
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 c member
  have text := (queued_same trace₀.1 trace.1 trace₀.events_ok trace.events_ok (.inl same) sends acked idle).trans noText
  rw [← same] at idle noFin offered ahead acked
  rw [← state] at idle ahead acked
  rw [← edge] at ahead
  unfold peerAckWindow at offered
  rw [← state] at offered
  cases hold : row.ecn.timer_hold with
  | true =>
    exact TcpLayerLate.put_off_or_held inv.toRel run later reads₀ plus notBefore reads active named member live tcb
      tcb₀ same scale sends four (not_timeWait_of_no_fin active four noFin)
      (all_acked rows active four acked idle).2.1 hold
  | false =>
    obtain ⟨owes, fin, all⟩ :=
      fin_owed rows due active four acked idle text (closes.trans asked) noFin offered room ahead hold
    exact .inl (owing_put_off rows inv.toRel.host_queue run later active.1 active.2.1 owes
      (plans_fin (slotInv_of_invs inv.toRel.clock_inv inv.toRel.host_queue rows notBefore due active.1) active.2
        fin all))

end TcpTop

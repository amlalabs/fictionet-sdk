import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.LogFacts
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn

/-!
# The seated row's match: calls, settings, binding and the passive open

The fields of `RowMatchesInc` the seated row (`seatRow`) meets against the
seated log because the listener's log in LISTEN met them: the settings in
force and their reads, the passive binding, RELEASE, the state functions of
a log with no FIN, and the passive open the rebuilt <SYN> carries (RFC 4987
§3.6: the connection opens from the record in LISTEN, RFC 9293 §3.10.7.2).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

theorem seat_proto (h : SEAT) : (seatInc inc p a r rm s sm).proto = [.received r, .sent s] :=
  h.op.proto

theorem seat_state_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .state_sync := by
  intro _
  show timeWait a (seatInc inc p a r rm s sm).proto = _ ∧ closing a (seatInc inc p a r rm s sm).proto = _ ∧
    lastAck a (seatInc inc p a r rm s sm).proto = _ ∧ ourFinAcked a (seatInc inc p a r rm s sm).proto = _
  rw [seat_proto h, h.state]
  have fin := TcpLayerCookieTrace.ourFinSeq_rs h.op.shape
  refine ⟨TcpLayerCookieTrace.timeWait_rs a h.op.shape, ?_, ?_, ?_⟩
  · have hac : activeClose a [Event.received r, .sent s] = false := by
      simp [activeClose, TcpLayerCookieTrace.withPrefix_rs, h.op.shape.s_flags, Cookie.synAckOnly]
    simp [closing, hac]
  · simp [lastAck, ourFinAcked, fin]
  · simp [ourFinAcked, fin]

theorem seat_fin_called_iff (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .fin_called_iff := by
  intro _
  show accepted.send.fin ≠ conn.Fin.None ↔
    List.any (entries (seatInc inc p a r rm s sm).log) Entry.closeCall = true
  rw [h.acc.fin, seatInc_entries, List.any_append,
    TcpLayerTopHandshakeArriveListenSyn.closeCall_false_of_listenClean h.op.clean.2.2.1]
  simp [Entry.closeCall]

theorem seat_fin_sent_iff (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .fin_sent_iff := by
  intro _
  refine ⟨fun at' hf => ?_, fun _ => ?_⟩
  · change accepted.send.fin = _ at hf
    rw [h.acc.fin] at hf; cases hf
  · show ourFinSeq (seatInc inc p a r rm s sm).proto = none
    rw [seat_proto h]; exact TcpLayerCookieTrace.ourFinSeq_rs h.op.shape

theorem seat_settings_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .settings_sync := by
  obtain ⟨oldNagle, oldCubic, oldR2, oldTimeout, oldKeepOn, oldKeepMs, oldReports, oldClass,
    oldHop, oldOpened⟩ := h.op.matched.settings_sync
  obtain ⟨newNagle, newCubic, newR2, newTimeout, newKeep, newReports, newClass, newHop, newOpened⟩ :=
    settings_append_rs tcpEndpointConfig (entries inc.log) r rm s sm
  show nagleOn tcpEndpointConfig (entries (seatInc inc p a r rm s sm).log) = _ ∧ _
  rw [seatInc_entries]
  refine ⟨by rw [newNagle]; exact oldNagle.trans (by rw [← h.acc.nagle]; rfl),
    by rw [newCubic]; exact oldCubic.trans (by rw [← h.acc.algorithm]; rfl),
    by rw [newR2]; exact oldR2.trans (by rw [← h.acc.r2Ms]; rfl),
    by rw [newTimeout]; exact oldTimeout.trans (by rw [← h.acc.userTimeoutMs]; rfl),
    by rw [newKeep]; exact oldKeepOn.trans (by rw [← h.acc.keepAliveMs]; rfl),
    fun hk => by
      rw [newKeep]
      exact (oldKeepMs (by rwa [← h.acc.keepAliveMs])).trans (by rw [← h.acc.keepAliveMs]; rfl),
    by rw [newReports]; exact oldReports.trans (by rw [← h.acc.settings]; rfl),
    by rw [newClass]; exact oldClass.trans (by rw [← h.acc.tos]; rfl),
    by rw [newHop]; exact oldHop.trans (by rw [← h.acc.hop]; rfl),
    by rw [newOpened]; exact oldOpened.trans (by rw [← h.acc.facts.opened_eq]; rfl)⟩

theorem seat_settings_reads (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .settings_reads := by
  show RowSettingsRead (seatRow accepted ackOwed start sent eff) (entries (seatInc inc p a r rm s sm).log)
  rw [seatInc_entries]
  exact settingsReads_of_append (by simp [Entry.setting]) h.acc.settings h.op.matched.settings_reads

theorem seat_passive_binding_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .passive_binding_sync := by
  show (listens (seatInc inc p a r rm s sm).log = true → ∃ q, accepted.listener_port = some q ∧
      awaitsAt nm (toHostLog (seatCalls l nm p r rm s sm)) =
        some ⟨boundToAddr accepted.bound, UInt16.ofNat q.val, none⟩) ∧
    (listens (seatInc inc p a r rm s sm).log = false → accepted.listener_port = none)
  have hlog : (seatInc inc p a r rm s sm).log =
      inc.log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)] := by
    show inc.carried ++ (inc.own ++ _) = _
    rw [← List.append_assoc]; rfl
  rw [hlog, listens_rebuilt_rs, seatCalls, awaitsAt_seatCalls, h.acc.listenerPort, h.acc.bound]
  exact h.op.matched.passive_binding_sync

theorem seat_release_orphaned (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .release_orphaned := by
  obtain ⟨released, quiet⟩ := h.op.matched.release_orphaned
  obtain ⟨end_, owner⟩ := h.acc.unended quiet
  have hlog : (seatInc inc p a r rm s sm).log =
      inc.log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)] := by
    show inc.carried ++ (inc.own ++ _) = _
    rw [← List.append_assoc]; rfl
  refine ⟨?_, end_⟩
  rw [hlog, releasedIn_rebuilt_rs]
  exact fun given => owner.trans (released given)

/-- The listener row was opened passively. -/
theorem Seat.rowPassive (h : SEAT) : row.opened = conn.Opened.Passive := by
  have h0 := h.op.matched.settings_sync.2.2.2.2.2.2.2.2.2
  rw [openedPassively_of_listening (h.op.matched.listen_sync h.listening).2.1] at h0
  cases ho : row.opened with
  | Passive => rfl
  | Active => rw [ho] at h0; cases h0

theorem seat_syn_recv_passive (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_recv_passive := by
  intro _
  show passiveOpen (seatInc inc p a r rm s sm).proto = true ↔ accepted.opened = conn.Opened.Passive
  rw [seat_proto h, passiveOpen_rs h.op.shape h.op.synPassive, h.acc.facts.opened_eq, h.rowPassive]
  simp

theorem seat_syn_recv_reopened (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_recv_reopened := by
  intro _ hre
  change inc.start = .reopened at hre
  rcases h.op.start with e | e <;> rw [e] at hre <;> cases hre

theorem seat_syn_recv_reopen_log (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_recv_reopen_log := by
  intro _
  show reopenedLog (seatInc inc p a r rm s sm).proto = false
  rw [seat_proto h]; exact reopenedLog_rs h.op.shape h.op.synFresh

theorem seat_syn_recv_not_resumed (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_recv_not_resumed := by
  intro _
  show inc.start.isResumed = false
  rcases h.op.start with e | e <;> rw [e] <;> rfl

theorem seat_path_room (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .path_room := by
  intro e he t n kind
  change e ∈ (seatInc inc p a r rm s sm).proto at he
  rw [seat_proto h] at he
  rcases List.mem_cons.mp he with rfl | he
  · rcases kind with k | k <;> cases k
  · rcases List.mem_singleton.mp he with rfl
    rcases kind with k | k <;> cases k

end TcpLayerCookieSeatedPremises

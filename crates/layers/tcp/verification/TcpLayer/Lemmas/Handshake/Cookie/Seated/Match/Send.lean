import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.LogFacts
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Log
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen

/-!
# The seated row's match: the send side

The seated row's send side is the rebuilt <SYN,ACK> outstanding (RFC 4987
§3.6): ISS = SND.UNA = SEG.SEQ of it, SND.MAX = ISS+1, no text queued or
sent, SND.WND and SND.MAX.WND the confirmation's window (RFC 9293
§3.10.7.4), the window not yet adopted from an ACK. These are the fields of
`RowMatchesInc` that read the send side and the log's sends, against the
seated log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

theorem Seat.textStart_eq (h : SEAT) : textStart (seatRow accepted ackOwed start sent eff) = sent.val := by
  unfold textStart
  show max start.val (start.val + 1) = sent.val
  have := h.sentVal; omega

theorem Seat.sendStream_nil (h : SEAT) : sendStream (entries (seatInc inc p a r rm s sm).log) = [] := by
  rw [seatInc_entries]
  simp only [sendStream, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    List.flatten_append, List.flatten_nil, List.append_nil]
  exact TcpLayerTopHandshakeArriveListenSyn.sendStream_nil_of_listenClean h.op.clean.2.2.1

theorem Seat.sentNew_zero (h : SEAT) : sentNew a (entries (seatInc inc p a r rm s sm).log) = 0 := by
  rw [seatInc_entries, show entries inc.log ++ [Entry.received r rm, Entry.sent s sm] =
    (entries inc.log ++ [Entry.received r rm]) ++ [Entry.sent s sm] by simp]
  unfold sentNew
  rw [TcpLayerCookieTrace.prefixes_snoc', List.map_append, List.sum_append]
  have h0 := TcpLayerTopHandshakeArriveListenSyn.sentNew_zero_of_listenClean a h.op.clean.2.2.1 r rm
  unfold sentNew at h0
  rw [h0]
  simp [TcpLayerCookieTrace.newOctets_noData _ _ h.op.shape.s_data]

theorem seat_sent_before (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .sent_before := by
  intro _ y h1 h2
  rw [h.textStart_eq] at h1 h2
  change y < min (sent.val + accepted.send_buffer.len.val) _ at h2
  rw [h.acc.sendLen] at h2
  simp at h2; omega

theorem seat_written_eq (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .written_eq := by
  intro _
  show TcpProtoSpec.written (entries (seatInc inc p a r rm s sm).log) =
    TcpProtoSpec.sentNew a (entries (seatInc inc p a r rm s sm).log) +
      (textStart (seatRow accepted ackOwed start sent eff) + accepted.send_buffer.len.val -
        max sent.val (textStart (seatRow accepted ackOwed start sent eff)))
  unfold TcpProtoSpec.written
  rw [h.sendStream_nil, h.sentNew_zero, h.textStart_eq, h.acc.sendLen]
  simp

theorem seat_send_buf_bytes (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .send_buf_bytes := by
  intro _
  refine ⟨?_, fun k hk => ?_⟩
  · show (sendStream (entries (seatInc inc p a r rm s sm).log)).length =
      textStart (seatRow accepted ackOwed start sent eff) - (start.val + 1) -
        (match accepted.send.fin with | .Sent at' => if at'.val < start.val then 1 else 0 | _ => 0) +
        accepted.send_buffer.len.val
    rw [h.sendStream_nil, h.textStart_eq, h.acc.fin, h.acc.sendLen, h.sentVal]
    simp
  · change k < accepted.send_buffer.len.val at hk
    rw [h.acc.sendLen] at hk
    exact absurd hk (Nat.not_lt_zero _)

theorem urgentEndOffset_snoc_sent (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    urgentEndOffset (tr ++ [.sent x m]) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [TcpLayerCookieTrace.prefixes_snoc', List.foldl_append]
  rfl

theorem seat_urgent_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .urgent_sync := by
  intro _
  show match urgentEndOffset (entries (seatInc inc p a r rm s sm).log) with
    | none => accepted.send_cold.urgent_active = false
    | some off => _
  rw [seatInc_entries, show entries inc.log ++ [Entry.received r rm, Entry.sent s sm] =
    (entries inc.log ++ [Entry.received r rm]) ++ [Entry.sent s sm] by simp,
    urgentEndOffset_snoc_sent,
    TcpLayerTopHandshakeArriveListenSyn.urgentEndOffset_listen_syn h.op.clean.2.2.1 r rm]
  exact h.acc.urgentActive

theorem seat_stream_closed (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .stream_closed := by
  show StreamClosed deviceMtu (network p) a (entries (seatInc inc p a r rm s sm).log)
  have hok := h.op.clean.2.2.1
  exact StreamClosed.of_noCongEntries (by
      rw [seatInc_entries]
      intro e he
      rcases List.mem_append.1 he with hm | hm
      · have hok1 := hok e hm
        cases e <;> first
          | exact (show False from hok1).elim
          | exact ⟨(by intro _ _ h; cases h), (by intro _ _ h; cases h)⟩
      · simp at hm; rcases hm with rfl | rfl <;> simp) (by
      rw [seatInc_entries]
      intro e he t heq
      subst heq
      rcases List.mem_append.1 he with hm | hm
      · exact (show False from hok _ hm).elim
      · simp at hm)

theorem seat_syn_recv_listen_carried (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_recv_listen_carried := by
  intro _ _
  have hlog : (seatInc inc p a r rm s sm).log =
      inc.log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)] := by
    show inc.carried ++ (inc.own ++ _) = _
    rw [← List.append_assoc]; rfl
  have hcar : listenCarried a (seatInc inc p a r rm s sm).log = inc.log := by
    rw [hlog]
    exact listenCarried_rebuilt_rs a inc.log r rm s sm h.op.clean.1
      (by rw [TcpLayerCookieTrace.phase_r a h.op.shape]; nofun)
      (by rw [TcpLayerCookieTrace.phase_rs a h.op.shape]; nofun)
  show (seatInc inc p a r rm s sm).start ≠ .reopened ∧ _
  rw [show listenCarried (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).log = inc.log
    from hcar]
  have listened := h.op.matched.listen_sync h.listening
  obtain ⟨net_old, -, -, htr_old⟩ := h.op.checked.choose_spec.choose_spec
  have hreop : inc.start.isReopened = false := by rcases h.op.start with e | e <;> rw [e] <;> rfl
  rw [hreop] at htr_old
  refine ⟨(fun hre => by
      change inc.start = .reopened at hre
      rcases h.op.start with e | e <;> rw [e] at hre <;> cases hre),
    listened.1, listened.2.1, h.op.clean.1, ?_, ?_, ?_⟩
  · show awaitsAt nm (toHostLog (seatCalls l nm p r rm s sm)) =
      some ⟨boundToAddr accepted.bound, UInt16.ofNat accepted.ends.local_port.val, none⟩
    rw [seatCalls, awaitsAt_seatCalls, h.acc.bound, h.acc.facts.ends_eq, h.localPort]
    exact listened.2.2.2.1
  · intro entry member
    have hb : (seatRow accepted ackOwed start sent eff).bound = row.bound := h.acc.bound
    rw [hb]
    exact listened.2.2.2.2.1 entry member
  · intro Secret cfgOf secret network agreed timestamps valid localBound
    exact TcpLayerTopHandshakeListenSynTrace.endpointTraceUntimed_and_noPending_of_listen_prefix
      (tcpLocalConfigOf config.receive_bytes deviceMtu) key cfgOf secret net_old network
      inc.agreed agreed tcpEndpointConfig row.bound (entries inc.log)
      htr_old h.op.clean.1 h.op.clean.2.2.1 valid timestamps
      (fun address bound => localBound address (by
        have hb : (seatRow accepted ackOwed start sent eff).bound = row.bound := h.acc.bound
        rwa [hb]))

end TcpLayerCookieSeatedPremises

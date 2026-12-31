import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Base

/-!
# The seated row's row clauses

`seated_rowClauses`: the row a cookie confirmation seats (RFC 4987 §3.6,
`open_cookie_listener`) meets `RowClauses`. It frames the listener's clauses
(`RowsInv.rows`) as the ordinary LISTEN <SYN> receipt does
(`accepted_syn_row_frame`): the accepted row's facts give the clauses that
read a part the accept changes, and the seat (ISS = SND.UNA at SEG.ACK-1,
SND.MAX = ISS + 1, window edge at RCV.NXT) keeps SND.UNA = ISS in
SYN-RECEIVED and SND.MAX within the queued text (ISS + 1, nothing queued).
`TsOffsetSync` holds vacuously: the row agreed no Timestamps and is not in
SYN-SENT.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (TcpHostConfig)
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

/-- The seated row meets the row clauses. -/
theorem seated_rowClauses
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    RowClauses laws (config.places (slotRecordId at_ row)) key (TcpEffect.cookieSynAckSent seatedRow sent eff) := by
  obtain ⟨start, hstart, hsent, heq⟩ := run.closed
  rw [heq]
  have acc := run.acceptedFacts
  have stOff : (seatRow accepted ackOwed start sent eff).agreed.stamps = .Off := run.stampsOff
  have st : (seatRow accepted ackOwed start sent eff).state = .SynReceived := acc.facts.state
  have sameNextRtt : (seatRow accepted ackOwed start sent eff).next_rtt_config = row.next_rtt_config :=
    acc.nextRtt
  exact
    (run.rows.rows at_ row run.slot).frame [.coldMask, .coldTx, .coldRx, .state, .reset,
        .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin,
        .recvNext, .recvEdge, .recvStorage, .recvLen, .r2Syn, .ends, .tsOffset,
        .receiveShift, .scaling, .earlyLen, .offerTimestamps, .activeTsOffer, .stamps]
      (by row_same)
      (by
        row_rest
        case coldMaskSound =>
          exact acc.facts.coldMask
        case liveNoReset =>
          exact fun _ => acc.facts.reset
        case liveNoCloseReport =>
          exact fun _ => acc.facts.closeReport
        case estFinNone =>
          intro h; rw [st] at h; cases h
        case closedFinNone =>
          intro h; rw [st] at h; cases h
        case issLt =>
          rw [seatRow_send_iss, hstart]; have := seq.CYCLE_val; omega
        case estRecvFin =>
          intro h; rw [st] at h; cases h
        case rxShiftEq =>
          exact acc.facts.receiveStorageShift
        case retransLimitsWf =>
          exact acc.facts.synR2
        case synUnaIssSync =>
          exact fun _ => ⟨fun _ => rfl, fun _ => Or.inr (Or.inl st)⟩
        case tsOffsetSync =>
          apply TsOffsetSync.of_not_may
          rintro (h | ⟨h, -⟩)
          · rw [stOff] at h; cases h
          · rw [st] at h; cases h
        case receiveShiftSync =>
          intro _
          rw [st, show (seatRow accepted ackOwed start sent eff).agreed.scaling = .Off from acc.scaling]
          exact acc.receiveShift
        case preSyncClean =>
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [st] at h <;> cases h
        case sendMaxLeBuf =>
          intro _
          rw [seatRow_send_max, seatRow_textStart, seatRow_send_buffer, seatRow_send_fin, acc.fin]
          dsimp only
          omega)

#print axioms seated_rowClauses

end TcpLayerCookieSeatedPremises

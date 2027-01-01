import LayerTcpAcceptance.RowSays
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.RowAsLog.PeerOctets

/-! # Facts of an open row against its connection log

* `queued_and_acked`: the octets queued and those acknowledged are those given to SEND.
* `synchronized_cases`: which side closed, whose FIN was taken and whose is acknowledged, from the state.
* `unread_octets`: the octets unread are the rest of the peer's stream after those RECEIVE gave. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance
open TcpLayerTopDataRing (ringBytes)

set_option autoImplicit false

namespace TcpLayerRowAsLog

/-- What the FINs say of a synchronized connection in each state (RFC 9293 3.3.2). -/
theorem synchronized_cases {Message : Type} {a : Agreed} {tr : List (Entry Message)} (sync : phase a (proj tr) = .synchronized) :
    match connState a tr with
    | .Established => activeClose a (proj tr) = false ∧ (peerFinSeq a (proj tr)).isSome = false
    | .FinWait1 => activeClose a (proj tr) = true ∧ ourFinAcked a (proj tr) = false ∧
        (peerFinSeq a (proj tr)).isSome = false
    | .FinWait2 => activeClose a (proj tr) = true ∧ ourFinAcked a (proj tr) = true ∧
        (peerFinSeq a (proj tr)).isSome = false
    | .Closing => activeClose a (proj tr) = true ∧ ourFinAcked a (proj tr) = false ∧
        (peerFinSeq a (proj tr)).isSome = true
    | .TimeWait => activeClose a (proj tr) = true ∧ ourFinAcked a (proj tr) = true ∧
        (peerFinSeq a (proj tr)).isSome = true
    | .CloseWait => activeClose a (proj tr) = false ∧ (peerFinSeq a (proj tr)).isSome = true ∧
        (ourFinSeq (proj tr)).isSome = false
    | .LastAck => activeClose a (proj tr) = false ∧ (peerFinSeq a (proj tr)).isSome = true ∧
        (ourFinSeq (proj tr)).isSome = true
    | _ => False := by
  unfold connState timeWait closing lastAck finWait2
  dsimp only
  rw [sync]
  cases activeClose a (proj tr) <;> cases ourFinAcked a (proj tr) <;> cases peerFinSeq a (proj tr) <;>
    cases ourFinSeq (proj tr) <;> simp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A ring that holds, at each place, the octet of the peer's stream there, holds all the rest of it. -/
theorem unread_octets_of {a : Agreed} {p : List Event} {row : conn.Conn Bf Rn} {given : Nat}
    (ring : RingWf (bufLaw laws) row.recv_buffer) (count : rcvdData a p = given + row.recv_buffer.len.val)
    (octets : ∀ k, k < row.recv_buffer.len.val →
      (peerOctets a p)[given + k]? = some (some (ringByteAt (bufLaw laws) row.recv_buffer k))) :
    (peerOctets a p).drop given = (tcpOcts (ringBytes (bufLaw laws) row.recv_buffer)).map some := by
  have length := TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData a p
  have ringLength := TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer ring
  have octs : (tcpOcts (ringBytes (bufLaw laws) row.recv_buffer)).length = row.recv_buffer.len.val := by
    unfold tcpOcts
    rw [List.length_map, ringLength]
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_drop]
  by_cases inside : k < row.recv_buffer.len.val
  · rw [octets k inside, List.getElem?_map,
      ← (TcpLayerTopDataUserHelpers.ringByteAt_eq_of_ringBytes_getElem? _ _ ring inside).2,
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_map]; omega)]

/-- An acknowledged FIN of ours is past our SYN and the text: SND.UNA is two or more past ISS. -/
private theorem fin_past_syn
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state)
    (last : row.send.una = row.send.max) (empty : row.send_buffer.len = 0#usize) {at_ : U64}
    (sent : row.send.fin = .Sent at_) (past : row.send.iss.val < row.send.una.val) :
    row.send.iss.val + 2 ≤ row.send.una.val := by
  have matched := active.2.2.2
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? active.2.2.1)
  have fin : ourFinSeq inc.proto = some (UInt32.ofNat at_.val) := (matched.fin_sent_iff four).1 at_ sent
  have wrote := matched.written_eq four
  have wrote' : written (entries inc.log) = _ := (matched.send_buf_bytes four).1
  have top : row.send.max.val = row.send.una.val := by rw [last]
  have none_ : row.send_buffer.len.val = 0 := by rw [empty]; rfl
  obtain ⟨iss, -, nxt, -⟩ := matched.snd_sync four (by omega)
  by_contra near
  have one : row.send.una.val = row.send.iss.val + 1 := by omega
  rcases TcpProtoSpec.SendStream.seqState (fun _ _ => True) (entries inc.log) trace.1 trace.events_ok
      (fun pe _ => by split <;> intros <;> trivial) with ⟨_, noSyn, _⟩ | ⟨first, _, isFirst, seq⟩
  · exact nomatch fin.symm.trans noSyn.fin
  have same : first = UInt32.ofNat row.send.iss.val := Option.some.inj (isFirst.symm.trans iss)
  have next := seq.nxt
  have one_ : (ourFinSeq (proj (entries inc.log))).isSome.toNat = 1 := by
    change (ourFinSeq inc.proto).isSome.toNat = 1
    rw [fin]; rfl
  have start : textStart row = row.send.una.val := by unfold textStart; omega
  have nothing : sentNew inc.agreed (entries inc.log) = 0 := by
    rw [wrote'] at wrote
    omega
  change (sndState inc.agreed inc.proto).nxt = _ at next
  rw [one_, nothing, nxt, top, one, same] at next
  have := congrArg UInt32.toNat next
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at this
  omega

/-- The octets given to SEND, against those queued and those acknowledged. `ackedStreamOffset` counts our FIN
once it is acknowledged, in FIN-WAIT-2 and TIME-WAIT; `written` does not. -/
theorem queued_and_acked
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state) :
    row.send_buffer.len.val + ackedStreamOffset inc.agreed inc.proto =
      written (entries inc.log) + (ourFinAcked inc.agreed inc.proto).toNat := by
  have matched := active.2.2.2
  have member := List.mem_of_getLast? active.2.2.1
  have history := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc member
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc member
  have slot := rows.slot_wf i row active.1
  have wf := slot.connected four
  have bound := rows.send_max_le_buf i row active.1 four
  have wrote : written (entries inc.log) = _ := (matched.send_buf_bytes four).1
  have first := wf.iss_le_una
  have below := Nat.le_trans wf.una_le_next wf.next_le_max
  have finAcked := (matched.state_sync four).2.2.2
  by_cases past : row.send.iss.val < row.send.una.val
  · have start : textStart row = row.send.una.val := by unfold textStart; omega
    have acked := TcpLayerTopDataGeneralEnvTrace.acked_of_match (bufLaw laws) (runsLaw laws) trace matched four
      (by omega) first below wf.send_room.1 bound wf.fin_sent
    rw [start] at wrote
    cases over : ourFinAcked inc.agreed inc.proto with
    | true =>
      rw [over] at finAcked
      have ends : row.state = .FinWait2 ∨ row.state = .TimeWait := by
        cases state : row.state <;> rw [state] at finAcked <;>
          first | exact .inl rfl | exact .inr rfl | cases finAcked
      obtain ⟨last, empty, at_, sent, gone⟩ :=
        TcpLayerTopDataGeneralGoTakesText.finAcked_una_eq_max_of_wf history slot (rows.rows i row active.1) matched ends
      have room := fin_past_syn reads active four last empty sent past
      have none_ : row.send_buffer.len.val = 0 := by rw [empty]; rfl
      rw [sent] at wrote
      simp only [gone, ite_true] at wrote
      rw [acked, wrote, none_]
      simp only [Bool.toNat_true]
      omega
    | false =>
      simp only [Bool.toNat_false]
      rw [acked, wrote]
      cases fin : row.send.fin with
      | None | Queued => dsimp only; omega
      | Sent at_ =>
        have ahead := (TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position_of_log matched four over at_ fin trace first
          below wf.fin_sent bound).1
        dsimp only
        rw [ite_eq_right (by omega)]
        omega
  · have acked : ackedStreamOffset inc.agreed inc.proto = 0 := by
      by_cases sent : row.send.iss.val < row.send.max.val
      · refine TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false _ trace.1 trace.events_ok ?_
        exact (matched.snd_sync four sent).2.2.2.1.trans (decide_eq_false past)
      · exact TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil _ _
          (matched.unsent_syn_no_syns four (by omega)).1
    have none_ : ourFinAcked inc.agreed inc.proto = false := by
      rw [finAcked]
      rcases (rows.syn_una_iss_sync i row active.1 four).2 (UScalar.eq_of_val_eq (by omega)) with state | state |
        state | state <;> rw [state]
    have start : textStart row = row.send.iss.val + 1 := by unfold textStart; omega
    rw [acked, none_, wrote, start]
    simp only [Bool.toNat_false]
    omega

/-- The octets an open row holds unread are the peer's stream after the octets RECEIVE gave. -/
theorem unread_octets
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (held : ¬ LetGo row) :
    (peerOctets inc.agreed inc.proto).drop (receivedStream (entries inc.log)).length =
      (tcpOcts (ringBytes (bufLaw laws) row.recv_buffer)).map some := by
  obtain ⟨count, octets, -⟩ := TcpLayerTopCloseRowEnd.unread_of_slot reads rows active.1 active.2.1
    (List.mem_of_getLast? active.2.2.1) active.2.2.2
  exact unread_octets_of ((rows.slot_wf i row active.1).recv_wf held) count fun k inside => (octets held k inside).1

end TcpLayerRowAsLog

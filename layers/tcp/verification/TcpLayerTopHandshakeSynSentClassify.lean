import TcpLayerTopHandshakeSynSentRecv
import TcpLayerSynSent

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: which RFC 9293 §3.10.7.3 branch the row takes

`classify_synSent`: for a row in SYN-SENT whose SYN was sent
(`row.send.iss < row.send.max`) and its incarnation (`RowMatchesInc`), the
result of `arrive.Conn.arrive_syn_sent` is one of the §3.10.7.3 actions that
`ActionOk` allows for the log (`TcpLayerSynSent.arrive_syn_sent_rfc`, under
the layer's `LocalConfig`): the unacceptable-ACK drop or reset, the reset that
closes the connection, the reset reply when an admitted SYN leaves no send
room, or the processing of a SYN (ESTABLISHED, or SYN-RECEIVED with the
<SYN,ACK> owed).

The row facts come from the invariant: the phase and the send variables from
`RowMatchesInc` (`phase_eq`, `snd_sync`), `SND.UNA = ISS` from
`syn_una_iss_sync`, the bounds from `slot_wf`, and `SND.NXT = ISS + 1` and the
empty out-of-order queue (`hearly`) from `pre_sync_clean`
(`TcpLayerTopInv.synSent_early_empty_of_rowsInv`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentClassify

theorem classify_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row c' : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8) (shift : U8)
    (rep : arrive.Reply) (x : Rx)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hmax_le : row.send.max.val ≤ row.send.iss.val + 1)
    (hiss_ge : seq.CYCLE.val ≤ row.send.iss.val)
    (hmax_lt : row.send.max.val < seq.LIMIT.val)
    (huna : row.send.una = row.send.iss)
    (hfin0 : row.recv.fin = false)
    (hearly : row.recv.early.len = 0#usize)
    (hseq : x.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hack : x.seg.header.ack = UInt32.ofNat sg.ack.val)
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (htext : sg.text.val = x.seg.data.length)
    (hlt : sg.text.val < 4294967296)
    (len : Usize)
    (hoptions : TcpSegmentRfc.Rep d.options x.seg.options)
    (hseg : arrive.seg_of d len = ok sg)
    (hpath : 12 < row.send_cold.path_mss.val)
    (htimestamps : TcpLayerUser.connSynTimestampOffer row = true → ourTsOffered inc.proto = true)
    (h : arrive.Conn.arrive_syn_sent bR bM eR eM row d.options.mss d.options.window_scale
      d.options.sack_permitted sg bytes shift = ok (rep, c')) :
    ∃ act : RxAction,
      ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto
        { x with d := { x.d with action := act } } ∧
      (act = .dropSilent → rep = .None ∧ c' = { row with owes := true }) ∧
      (act = .replyRst → arrive.reset_for sg = ok rep ∧
        (c' = { row with owes := true } ∨
          (c'.state = .Closed ∧
            synSentNoRoomAbort inc.agreed inc.proto { x with d := { x.d with action := .replyRst } }))) ∧
      (act = .reset → rep = .None ∧ c'.state = .Closed) ∧
      (act = .process →
        rep = .None ∧
        c'.ack_owed = true ∧
        c'.send.window.val = sg.window.val ∧
        (x.seg.header.flags.ack = true →
          c'.state = .Established ∨ (x.seg.header.flags.fin = true ∧ c'.state = .CloseWait)) ∧
        (x.seg.header.flags.ack = false →
          c'.state = .SynReceived ∧
          c'.send.next = row.send.iss ∧
          demandedReply inc.agreed inc.proto { x with d := { x.d with action := act } } =
            some .synAck)) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hphase : phase inc.agreed inc.proto = .synSent := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hst]; simp only [hsent, ↓reduceIte]
  obtain ⟨hiss_w, -, hnxt_w, -⟩ := hm.snd_sync hft hsent
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  exact TcpLayerSynSent.arrive_syn_sent_rfc bR bM eR eM row c' d sg bytes shift rep
    (tcpLocalConfigOf rb key) inc.agreed inc.proto x hphase
    (TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp rb key _ _ _) hst hearly hfin0
    (by omega) (by omega) huna (by omega) hiss_w hnxt_w hseq hack hf htext hlt
    len hoptions hseg hpath htimestamps h

#print axioms classify_synSent

end TcpLayerTopHandshakeSynSentClassify

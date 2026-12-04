import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Step
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynTextFin
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckUnackedRxLe
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed
  synAckInc_entries)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields
open TcpLayerTopHandshakeSynSentEstTextRecv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRow

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `recv_buf_bytes` as `synAck_text_recv_buf_bytes`, with the urgent signal
and consumed mark given by `hcons`. -/
theorem synAck_text_recv_buf_bytes' {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {k : Nat} {bytes : Slice U8} {at_ : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfinx : x.seg.header.flags.fin = false)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hrs : receivedStream (entries inc.log) = [])
    (hdata : ∀ j, j < k → x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hlen : row.recv_buffer.len.val = k)
    (hbytes : ∀ j, j < k →
      ringByteAt lwB row.recv_buffer j = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hfin : row.recv.fin = false)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + k)
    (hcons : row.recv_cold.urgent_signaled = true →
      row.recv_cold.consumed.val = row.recv.irs.val + 1) :
    Fld.recv_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText hnp htaken hfinx hpos hk hest, hlen, hfin]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h _ => by simp [hcons h], fun j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synText hnp htaken hsyn hfinx hpos hk hkd hd hest j hj,
    acceptedBytes_synText hnp htaken hsyn hfinx hpos hk hkd hest j hj⟩

end

theorem finChanged_sub : ∀ p ∈ finChanged,
    p ∈ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged := by decide

end TcpLayerTopHandshakeSynSentEstTextRow

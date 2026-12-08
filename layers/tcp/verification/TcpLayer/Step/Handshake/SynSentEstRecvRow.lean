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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Recv
import TcpLayer.Lemmas.Scoreboard

/-! # SYN-SENT: the `<SYN,ACK>` decision from the row's send variables

`recvOk_synAck_snd`: `TcpLayerTopHandshakeSynSentEstRecv.recvOk_synAck` under
the `Agreed` `a'` the `<SYN,ACK>` fixes, with its sequence inputs (SND.UNA =
ISS, SND.NXT = ISS + 1, SEG.ACK = ISS + 1) read from the SYN-SENT row
(`SynSentSnd`, from the old row's match by `synSentSnd_of_match`) and the
native ACK (RFC 9293 section 3.10.7.3, first check).
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc sndState_agreed_noProc)
open TcpLayerTopHandshakeSynSentEstFields (SynSentSnd ofNat_succ)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstRecvRow

theorem recvOk_synAck_snd {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (net : Network) (cfg : LocalConfig) (a' : Agreed) (x : Rx) {ack : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hack : ack.val = c.send.iss.val + 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hact : x.d.action = .process) (hver : x.d.verdict = .accept)
    (hinv : x.d.invalidate = false) (hq : x.d.queued = [])
    (hrtt : x.d.rttSampleTicks = none) (hre : x.d.rstEcho = none)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = true)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hackf : x.seg.header.flags.ack = true)
    (hrec : Received net x.bytes (.accept x.seg))
    (hadmit : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hts : OptionChoice (x.seg.tsValues.map Prod.fst) x.d.tsVal)
    (hnoUnsent : cfg.checkSynSentTsEcho = true → synSentUnsentEcho cfg inc.proto x = false) :
    RecvOk net cfg a' inc.proto x := by
  have hsnd := sndState_agreed_noProc inc.agreed a' inc.proto hnp
  refine TcpLayerTopHandshakeSynSentEstRecv.recvOk_synAck net cfg a' inc.proto x hnp
    (by rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' hnp]; exact hph)
    ?_ ?_ ?_ hact hver hinv hq hrtt hre hce hiw hsyn hrst hackf hrec hadmit hts hnoUnsent
  · rw [← hsnd, hs.iss, hs.una]
  · rw [← hsnd, hs.nxt, hs.una]
  · rw [← hsnd, hs.una, hackw, hack, ofNat_succ]

#print axioms recvOk_synAck_snd

end TcpLayerTopHandshakeSynSentEstRecvRow

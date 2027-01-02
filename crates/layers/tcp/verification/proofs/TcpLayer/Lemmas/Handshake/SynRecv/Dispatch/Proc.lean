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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Data.Rfc.HandshakeKept
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The decision on a processed segment in SYN-RECEIVED

`recvOk_go_sr`: an <ACK> without SYN and RST that a SYN-RECEIVED row processes
(RFC 9293 §3.10.7.4, fifth check on) meets the receive rules, with the row's own
guard on the CE mark.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvDispatchProc

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The processed SYN-RECEIVED decision uses the native receive-window CE guard. -/
theorem recvOk_go_sr {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrecv : Received net bts (.accept arv.segment)) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (ce ceHon : Bool) (ce_read : arv.ce = ce)
    (ce_guard : ceHon = (ce && rxInWin c arv.segment &&
      (match c.agreed.ecn with | .On => true | .Off => false)))
    (hreq : ecnRequired p = true → c.agreed.ecn = .On)
    (q : List UInt32) (samp : Option UInt32)
    (hact : ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (openRx c t bts arv .process ceHon q samp))
    (hrq : ReceiveQueueOk a p (openRx c t bts arv .process ceHon q samp))
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow a p = true ∧
      acksNew a p (openRx c t bts arv .process ceHon q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort t - v.2) :
    RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .process ceHon q samp) := by
  set x := openRx c t bts arv .process ceHon q samp
  have hseg : x.seg = arv.segment := rfl
  have hhs : isHandshakeSyn p x = false := by
    unfold isHandshakeSyn Segment.isInitialSyn Segment.isSynAck
    rw [hseg]
    simp [hsyn]
  have hrttm : RttmOk net (tcpLocalConfigOf rb deviceMtu key) a p x := by
    apply TcpLayerTopDataProcRecvOk.rttmOk_open net _ a p x
      (HandshakeKept.of_no_syn (by rw [hseg]; exact hsyn)).stamps
    intro sample hs
    obtain ⟨hts, han, v, hv, htv, hsv⟩ := hsamp sample hs
    exact ⟨rfl, hack, hrst, hts, han, v, hv, htv, hsv⟩
  refine recvOk_sr net rb key a p c t bts arv .process ceHon q samp
    (rxReplyPaced c arv.segment .process) rs hrecv
    (synced_of_sr a p env.phase) (peerSyn_of_sr a p env.phase) env.paws env.ts_now env.ts_some
    env.ts_sync env.lr_le ht env.rcv env.rcv_next (env.in_window _) (env.offered.wider (Nat.zero_le _))
    hhs hdisc hact hrq hrttm ?_ ?_
  · intro h
    rw [ce_guard] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨ce_read.trans h.1.1, hrst⟩
  · intro hc verdict _ _ hr
    have window : rxInWin c arv.segment = true := rxInWin_of_accept verdict
    rw [ce_guard, ← ce_read, hc, window, hreq hr]
    rfl

end TcpLayerTopHandshakeSynRecvDispatchProc

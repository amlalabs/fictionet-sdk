import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

section Slice

open TcpLayerTopFrame (Fld)

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerTopDataGeneralGoSameAckReact (QuietReact QuietEntry)

open TcpLayerSackInv (RunsInv)

open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowMatchesInc.ecn_sync` of the processed row on the same-ACK slice, for
the record's new log `inc.log ++ .received x m :: rs` with a quiet reaction
`rs` that records `cwndReduced` last exactly when the run owes CWR anew: on a
`handle_ece` cut (`eceCut`) or a fast retransmit with ECN on. The row facts
come from `same_ack_ecn_row`. `hoff`: a row with ECN off owes no ECN-Echo.
The pacing bound is capped at `seq.FAR`. -/
theorem same_ack_ecn_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hes : ∀ e ∈ es, QuietEntry e)
    (hshape : (proj es = [] ∧ ¬ eceCut c sg ∧ ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
        c.agreed.ecn = .Off) ∧
        (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
          c2.congestion.recovery = c.congestion.recovery ∨ c.agreed.ecn = .Off)) ∨
      (∃ es0 t, es = es0 ++ [.wire (.cwndReduced t)] ∧
        (eceCut c sg ∨ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg ∧
          c.agreed.ecn = .On) ∨
          (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) ∧
            c2.congestion.recovery ≠ c.congestion.recovery ∧ c.agreed.ecn = .On)) ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: es0) = true))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hquietRed : proj es = [] → c.agreed.ecn = .On →
      (∀ t y, Entry.lossDetected t y ∉ es) ∧
      ∀ i t cv pc, es[i]? = some (Entry.congestion t cv) →
        congestionNow (entries inc.log ++ Entry.received x m :: es.take i) = some pc →
        cv.cwnd < pc.cwnd →
        (∀ k < i, ∀ t' cv', es[k]? ≠ some (Entry.congestion t' cv')) ∧
        (inRecovery inc.agreed (entries inc.log) = true ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
        sackAgreed inc.proto = true) :
    Fld.ecn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have est2 : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state lwB lwE env hest hgo posLift).trans
      (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  exact same_ack_ecn_sync_slice_tail (hsyn' := by rw [vstate, est2]; exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest) (hsfin := hsfin) lwB lwE env hm hseg hsyn hgo hest hkf1 hnoadv vsend tagr tecn
    sameTimer est2 hiu hact hceh hxt hestL1 hes hshape hoff hquietRed

#print axioms same_ack_ecn_sync_slice

end Slice
end TcpLayerTopDataGeneralGoSameAckFields

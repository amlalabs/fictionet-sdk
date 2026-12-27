import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncSliceCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceEntry
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvCongSyncSliceFast
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

section HostCongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack`, in fast recovery or not, with or
without a previous loss window, for either controller and either ECN
agreement, with the segment's ECN-Echo taken or not, the SACK entry taken or
not (`advEntered`, RFC 6675 section 5): without the entry the record's
reaction is the congestion record of the row's values
(`adv_cong_sync_slice_cc`, `adv_cong_sync_slice_ece`,
`adv_cong_sync_slice_fast`), with it `entryReaction`
(`adv_cong_sync_slice_entry`). In fast recovery the saved loss flight's bound
is read from the record's valid log (`valid`, `saved_flight_from_log`); the
round's send count after a partial ACK is the native one, kept or ended.
Named input: on the entry `hbudget`. -/
theorem adv_cong_sync_slice_any {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig staleOffer handedOff)
    (hwf : RingWf (bufLaw laws) c.recv_buffer)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length -
          c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hbudget : advEntered c c2 ack → c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1) :
    (¬ advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          entryReaction c' t reduced)))) := by
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 := by
    intro hF
    have hft : HasFourTuple c.state := hest.hasFourTuple
    have hestL : established inc.agreed inc.proto = true := by
      have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
        have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
        rw [hss.2.2.2.1]; exact decide_eq_true hiu
      unfold established; rw [env.peer_syn, hsynA]; rfl
    exact TcpLayerTopTimersTickRtoOk.saved_flight_from_log hm valid hft hestL hF
  refine ⟨fun hno => ?_, fun hent => adv_cong_sync_slice_entry (bufLaw laws) (runsLaw laws) env hm
    hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu
    hact hlift hadv huna' hent hsaved (hbudget hent)⟩
  have quiet : c2.congestion.recovery = .Fast →
      c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val := by
    intro h2
    by_contra hn
    exact hno ⟨h2, hn⟩
  by_cases hF : c.congestion.recovery = .Fast
  · exact adv_cong_sync_slice_fast (bufLaw laws) (runsLaw laws) env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv huna'
      hF (fun h => (quiet h).2) (hsaved hF)
  have quiet' : c2.congestion.recovery ≠ .Fast := fun h => hF (quiet h).1
  by_cases hE : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
  · exact adv_cong_sync_slice_ece (bufLaw laws) (runsLaw laws) env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv huna'
      hF hE.1 hE.2 quiet'
  · refine adv_cong_sync_slice_cc (bufLaw laws) (runsLaw laws) env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv huna'
      hF ?_ quiet'
    cases hk : c.agreed.ecn
    · exact Or.inl rfl
    · right
      cases h2 : x.seg.header.flags.ece
      · rfl
      · exact absurd ⟨hk, h2⟩ hE

#print axioms adv_cong_sync_slice_any

end HostCongSlice
end TcpLayerTopDataGeneralGoAdvCongCc

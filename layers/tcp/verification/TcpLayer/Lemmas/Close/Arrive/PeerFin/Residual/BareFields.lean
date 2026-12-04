import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs
import TcpLayer.Lemmas.Close.Arrive.PeerFin.AckDataKept
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Queue
import TcpLayer.Lemmas.Data.General.Go.Adv.SackStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RecvFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
/-! # TcpLayerTopCloseArrivePeerFinResidual: owed ACK, Timestamps, probes and outstanding data on a bare in-order FIN -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section PerSlice
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`owed_sync` on any bare in-order `<FIN>`** (`c'.ack_owed = true`, `c'.recv.next.val = c.recv.next.val + 1`,
and `c.send.iss < c.send.una` or `c'.send.next = c.send.next`): an owed ACK stays at or below the
new RCV.NXT and keeps its serial window, since RCV.NXT moves up to at most the kept offered edge
(`owedWindow_after_receive`); an owed `.ackData` keeps its send facts through the ACK check
and the tail (`peerFin_ackData_kept`). -/
theorem peerFin_bare_owed_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hnext_ok : c.send.next = c.send.iss → c'.send.next = c'.send.iss)
    (hact : x.d.action = .process) (hverd : x.d.verdict = .accept)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hack_owed' : c'.ack_owed = true)
    (hmono : c.recv.next.val ≤ c'.recv.next.val) (hcap : c'.recv.next.val ≤ c.recv.edge.val)
    (hedge' : c'.recv.edge = c.recv.edge) :
    Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  intro _ r hr
  have hws := cwndOnly_proj hes
  obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
    inc.proto x hact hverd env.phase hmatch0.not_ended
  change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
  rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed] at hr
  rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _, hsendA⟩ | ⟨rfl, hsyn⟩
  · refine Or.inl ⟨n, rfl, hack_owed', (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).1, ?_⟩
    rw [hedge']
    exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).2
  · exact Or.inr (Or.inl ⟨rfl, hack_owed',
      TcpLayerTopCloseArrivePeerFinAckDataKept.peerFin_ackData_kept (bufLaw laws) (runsLaw laws)
        env hgo htk hsendA⟩)
  · exact Or.inr (Or.inr ⟨rfl, hnext_ok hsyn⟩)

end PerSlice

#print axioms peerFin_bare_owed_sync

end TcpLayerTopCloseArrivePeerFinResidual

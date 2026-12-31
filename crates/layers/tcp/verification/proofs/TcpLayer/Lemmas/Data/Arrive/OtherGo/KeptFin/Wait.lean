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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.KeptJoin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.EstAdvKeptJoinReactionOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # Text that reaches a retained FIN on a FIN-WAIT-1 or FIN-WAIT-2 row: the receive
(`TcpLayerTopDataArriveOtherGoKeptFinWait`)

RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 and FIN-WAIT-2 STATE. The FIN-WAIT analog of
`TcpLayerTopDataArriveOtherGoKeptFin.kept_join_step` (ESTABLISHED to CLOSE-WAIT): the row the
whole receive leaves when the in-order text reaches a retained FIN's backing run, its state moved
as `TcpLayerTopDataGeneralGoKeptJoinFw.KeptFinWaitMove` says from the state the ACK check left
(FIN-WAIT-1, or FIN-WAIT-2 when the ACK covers our FIN).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove)
open TcpLayerTopDataArriveOtherGoKeptFin (sat_unack_bounds)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The FIN-WAIT-1 / FIN-WAIT-2 step whose in-order text reaches a retained FIN, without its ACK
class and its URG bit: a retained FIN (`KeptFin`), an acceptable segment whose in-order text reaches
the FIN's backing run (the geometry of `TcpLayerTopDataArriveOtherGoKeptFin.KeptJoinText`). -/
abbrev KeptJoinTextFw (laws : TcpStorageLaws mem) (c : conn.Conn Bf Rn) (arv : Arrival)
    (sg : arrive.Seg) : Prop :=
  (c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ TcpLayerArrive.KeptFin c ∧
    rxVerd c arv.segment = .accept ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

/-- On a `KeptJoinTextFw` step, a segment whose FIN the run leaves untaken carries no FIN: its text
is in order at RCV.NXT (`FinUntaken.false_of_join`). -/
theorem KeptJoinTextFw.fin_false {c c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    (htext : KeptJoinTextFw laws c arv sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hseg : SegRel sg arv.segment) (hB2 : c.recv.next.val < 2 ^ 62)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) :
    arv.segment.header.flags.fin = false := by
  obtain ⟨-, k0, -, p0', t0', l0', tl0', i0', n0', -⟩ := htext
  exact hfin.false_of_join k0 hseg hB2 hsyn0 l0' tl0' i0' n0'

/-- **The row a FIN-WAIT-1 / FIN-WAIT-2 receive leaves when its in-order text reaches a retained
FIN** (`KeptJoinTextFw`): the send side and the congestion state the ACK check left
(`FinTailKeep`), the state moved from the ACK check's (`KeptFinWaitMove`: CLOSING, or TIME-WAIT
with the time-wait timer started), the FIN taken, RCV.NXT one past the FIN, the early runs
cleared, the window edge, IRS and clock kept, the ACK owed, the unacknowledged count stepped by
the text (`text_taken`, saturating), the reports as on ESTABLISHED, and the ring holding the
octets through the FIN (`BackedFinReceiveBytes`). -/
theorem kept_join_step_fw
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hrfin : c.recv.fin = false)
    (hslice : KeptJoinTextFw laws c arv sg) :
    FinTailKeep c2 c' ∧ KeptFinWaitMove c2 c' ∧
    c'.ack_owed = true ∧ c'.recv.fin = true ∧
    c'.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ c'.early.len = 0#usize ∧
    c'.recv.edge = c.recv.edge ∧ c'.recv.irs = c.recv.irs ∧
    ((TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
      c'.reports =
        { c.reports with
            urgent := true
            urgent_remaining := c'.reports.urgent_remaining
            pending := true } ∧
      c'.reports.urgent_remaining.val =
        max c.recv.urgent.val
          (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
          (c.recv.next.val - c.recv_buffer.len.val)) ∧
    (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false → c'.reports = c.reports)) ∧
    c'.now = c.now ∧
    c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 ∧
    ∃ (position textPosition : U64) (beforeFin : conn.Conn Bf Rn),
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes (bufLaw laws) (runsLaw laws) c
        beforeFin sg bytes textPosition ∧
      c'.recv_buffer = beforeFin.recv_buffer ∧
      ((runsLaw laws).view c'.early.rows).length = ((runsLaw laws).view c.early.rows).length := by
  obtain ⟨hfw, hkept, hverd, position, textPosition, lifted, textLifted,
    inOrder, newText, reaches⟩ := hslice
  have hopen : IsOpenDataState c.state := by
    rcases hfw with h | h <;> simp [IsOpenDataState, h]
  have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := by
    rcases hfw with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hedge := (hwf.connected hft).edge_lt_limit
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin0 :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.native_seg _ _ (bufLaw laws) hfin hkept hseg hsyn
      env.next_lim lifted textLifted inOrder newText (by
        have hroomK := (hwf.connected hft).window_storage
        exact hroomK)
        (Nat.lt_of_le_of_lt hseg.text_le (by omega))
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sack_len ce _ c' c2
      hrun hr' hpass hsyn' hack' hgo
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hin : rxInWin c arv.segment = true := by
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment
      · rfl
      · simp [rxVerd, h0] at hverd
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hrej, h0] at hverd
    · rfl
  have hA : isAcc = true := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv
      hacc]
    exact hin
  obtain ⟨ackL, hliftL, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage :=
    open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hliftL hgo
  have hrecv2 := ackStage.recv_kept
  have hnow2 := ackStage.clock_kept
  obtain ⟨hc5shape, hc5rc, -, hrt5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
  obtain ⟨hkeep, -, -, -, h5c2⟩ := TcpLayerTopDataGeneralGo.go_stage_rx (bufLaw laws) (runsLaw laws)
    env ht hgo hkf1 hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, stageSig, -, h5st, -, -, -, -, stageRep, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, -⟩ := hkeep
  have h5fw : c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rcases h5st with e | ⟨-, e⟩
    · rw [e]; exact hfw
    · exact Or.inr e
  obtain ⟨move6, consumed, next6, empty6, edge6, irs6, owed6, now6, -, unack6, send6, -, frame6,
      -, ⟨_u, uRun, uShape, -, rep6⟩, beforeFin, received, ring6, rows6, bfRows⟩ :=
    TcpLayerTopDataGeneralGoKeptJoinFw.go_text_stage_joins_retained_fin_fw (bufLaw laws)
      (runsLaw laws) h5recv h5fw stageRing stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask (bufLaw laws) (runsLaw laws) env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf.recv_ring hwf.early_runs hedge' hrfin hkept lifted textLifted inOrder newText hfin0
      hbytes reaches hc6
  obtain ⟨-, -, hncl⟩ := htail hA
  have hnc : c6.state ≠ .Closed := by
    rcases move6 with ⟨-, -, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> intro h <;> cases h
  obtain ⟨_w, -, hc'eq⟩ := hncl hnc
  have keep : FinTailKeep c2 c' := by
    have hia2' : c'.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at := by
      have hns5 : c5.incarnation.state ≠ .SynReceived := by
        change c5.state ≠ .SynReceived
        rcases h5fw with e | e <;> intro h <;> rw [e] at h <;> cases h
      have h65 := TcpEffect.arrive_text_invalid_ack_at _ _ _ _ hns5 hc6
      have h52 : c5.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at :=
        congrArg (fun rc => rc.invalid_ack_at) hc5rc
      rw [hc'eq]
      exact h65.trans h52
    constructor <;> first | exact hia2' | (rw [hc'eq, frame6, hc5shape])
  have send5 : c5.send = c2.send := by rw [hc5shape]
  have now5 : c5.now = c2.now := by rw [hc5shape]
  have moveC : KeptFinWaitMove c2 c' :=
    TcpLayerTopDataGeneralGoKeptJoinFw.KeptFinWaitMove.congr move6 h5c2.symm send5.symm
      now5.symm hrt5.symm (by rw [hc'eq]) (by rw [hc'eq]) (by rw [hc'eq]) (by rw [hc'eq])
      (by rw [hc'eq])
  have reportsU : (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
        c'.reports =
          { c.reports with
              urgent := true
              urgent_remaining := c'.reports.urgent_remaining
              pending := true } ∧
        c'.reports.urgent_remaining.val =
          max c.recv.urgent.val
            (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
            (c.recv.next.val - c.recv_buffer.len.val)) ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false → c'.reports = c.reports) := by
    have reports' : c'.reports = _u.reports := by rw [hc'eq]; exact rep6
    rw [reports']
    by_cases hu : ((sg.flags &&& arrive.URG) != 0#u8) = true
    · simp only [hu, ↓reduceIte] at uRun
      have hcap : c5.recv_buffer.len.val ≤ Usize.max / 2 := by
        rw [stageRing]; have := hwf.recv_ring.1; have := hwf.recv_ring.2.1; omega
      have hbase : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      obtain ⟨u1, hu1, -, -, -, -, hN1, hN2⟩ :=
        TcpLayerTopDataRunsMem.arrive_note_urgent_exact_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 sg c5.recv.next hcap hbase
      rw [hu1] at uRun
      obtain rfl := TcpLayerArrive.ok_inj uRun
      have hn : (decide (c5.recv.next.val - (c5.recv_buffer.len.val + (if c5.recv.fin then 1 else 0)) <
              TcpLayerAcceptable.lifted c5.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) &&
            ((!c5.recv_cold.urgent_signaled) ||
              decide (c5.recv.urgent.val <
                TcpLayerAcceptable.lifted c5.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)))) =
          TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
        simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, hu, h5recv, stageRing, stageSig,
          hrfin, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨fun ht' => ?_, fun hf => ?_⟩
      · obtain ⟨e1, e2⟩ := hN1 (hn.trans ht')
        refine ⟨by rw [e1, stageRep], ?_⟩
        rw [e2, h5recv, stageRing, hrfin]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · rw [hN2 (hn.trans hf), stageRep]
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte] at uRun
      obtain rfl := TcpLayerArrive.ok_inj uRun
      have hu' : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr hu
      have hf : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = false := by
        simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, hu', Bool.false_and]
      exact ⟨fun ht' => (by rw [hf] at ht'; cases ht'), fun _ => stageRep⟩
  have unack' : c'.recv.unacknowledged = core.num.U8.saturating_add c2.recv.unacknowledged 1#u8 := by
    rw [hc'eq]
    exact unack6.trans (by rw [hc5shape])
  refine ⟨keep, moveC, by rw [hc'eq]; exact owed6, by rw [hc'eq]; exact consumed,
    by rw [hc'eq]; exact next6, by rw [hc'eq]; exact empty6, by rw [hc'eq]; exact edge6,
    by rw [hc'eq]; exact irs6, reportsU,
    (by rw [hc'eq]; exact now6.trans (now5.trans hnow2)),
    by rw [unack', hrecv2]; exact (sat_unack_bounds _).1,
    by rw [unack', hrecv2]; exact (sat_unack_bounds _).2,
    position, textPosition, beforeFin, lifted, textLifted, received,
    by rw [hc'eq]; exact ring6, ?_⟩
  rw [show c'.early.rows = beforeFin.early.rows by rw [hc'eq]; exact rows6, bfRows]

end TcpLayerTopDataArriveOtherGoKeptFinWait

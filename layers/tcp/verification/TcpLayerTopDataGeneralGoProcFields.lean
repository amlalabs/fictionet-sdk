import TcpLayerTopDataGeneralGoSameAckFields
import TcpLayerTopDataGeneralGoAdvRow

/-! # Fields of the advancing ACK's processed row (`TcpLayerTopDataGeneralGoProcFields`)

Two of the `RowMatchesInc` fields `TcpLayerTopDataGeneralGoAdvReact.goStep_adv`
leaves to its caller, for the ESTABLISHED row the run leaves, whatever the
congestion state, the ECN agreement and the reaction entries:

* `adv_kept_fin_backed`: `kept_fin_backed`. The segment carries no FIN and
  the text stage keeps the right edge of the receive window while RCV.NXT
  only moves up, so no FIN is kept after the run when none was kept before
  (`TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame`);
  the field is then vacuous.
* `adv_owed_sync`: `owed_sync`. The processed receive owes nothing new
  (RFC 9293 section 3.10.7.4, `ended_and_owed_snoc_process_open`), its
  reaction entries add only `cwndReduced` events, which owe nothing
  (`owedReplies_cwnd`), and the run keeps `ack_owed` (`go_slice_arm`) and,
  without text, RCV.NXT (`go_slice_ecn_tail`). With text, RCV.NXT moves forward
  inside the offered window, whose edge the run keeps, so each owed ACK stays at
  or below it in 32-bit serial order (`owedWindow_after_receive`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoProcFields

/-! ## `kept_fin_backed` -/

section Kept

open TcpLayerTopDataGeneralGo (goStep_slice_recv)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

/-- **`RowMatchesInc.kept_fin_backed` after the text stage**: `arrive_text` on
a row `c5` in a state that takes text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2)
before the peer's FIN, with a segment without SYN or FIN and no FIN kept,
keeps no FIN (`TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame`),
so the field holds of any row that differs from its result only in `owes`,
against any log. -/
theorem text_kept_fin_backed_open {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c5 c6 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {b : Bool}
    (hstate : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2)
    (hrfin : c5.recv.fin = false)
    (noSyn : (sg.flags &&& arrive.SYN) = 0#u8) (noFin : (sg.flags &&& arrive.FIN) = 0#u8)
    (hwf : RingWf lwB c5.recv_buffer)
    (hruns : RunsInv lwE c5.early c5.recv.next.val c5.recv.edge.val)
    (hroom : c5.recv.edge.val - c5.recv.next.val ≤
      (lwB.view c5.recv_buffer.storage).length - c5.recv_buffer.len.val)
    (hle : c5.recv.next.val ≤ c5.recv.edge.val) (hedge : c5.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c5.early.rows) c5.early.len) c5.recv.next.val)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (absent : ¬ TcpLayerArrive.KeptFin c5)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6)
    (rowEq : c' = { c6 with owes := b })
    (l' : List (CallsEv Msg)) (nm' : Nat) (inc' : Inc Msg) :
    Fld.kept_fin_backed.holds lwB lwE l' nm' c' inc' := by
  have finalNoKept : ¬ TcpLayerArrive.KeptFin c' := by
    obtain ⟨_, run, _, stayed⟩ := TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame
      lwB lwE c5 sg bytes hstate hrfin noSyn noFin hwf hruns hroom hle hedge hnot hbytes absent
    rw [hrun] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    rw [rowEq]
    exact stayed
  intro _ present
  have none' : keptPeerFin c' = none := (keptPeerFin_none_iff c').mpr
    (fun facts => finalNoKept ⟨facts.2.1, facts.2.2⟩)
  rw [none'] at present
  cases present

#print axioms text_kept_fin_backed_open

/-- **`RowMatchesInc.kept_fin_backed` of the advancing ACK's row**: the run of
`GoStep`'s ESTABLISHED slice before the peer's FIN keeps no FIN when the row
kept none, so the field holds of the row it leaves against any log. -/
theorem adv_kept_fin_backed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (l' : List (CallsEv Msg)) (nm' : Nat) (inc' : Inc Msg) :
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  obtain ⟨preText, text, textRun, stage, _, textFacts, _, tail⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
      hest hrfin hnoKept hfin hverd hce_back hbytes hdata samp hsamp
  obtain ⟨_, _, _, _, _, post⟩ := textFacts
  have stateText : text.state = .Established := by
    rw [post.1]
    exact stage.2.2.2.1
  obtain ⟨unsent, _, rowEq⟩ := tail (by rw [stateText]; intro impossible; cases impossible)
  obtain ⟨recv, _, _, state, _, _, _, _, _, _, _, _, _, _, _, _, _, ring, runs, marker, _⟩ := stage
  have wf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, le, -, -, edge, -, -, -, -, -, -, -, -, -, -,
    -, room, -⟩ := wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have absent : ¬ TcpLayerArrive.KeptFin preText := by
    change ¬ (preText.recv.next.val ≤ preText.recv_cold.early_fin.val ∧
      preText.recv_cold.early_fin.val < preText.recv.edge.val)
    rw [recv, marker]
    exact hnoKept
  have noSyn := TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
    (by rw [← hseg.flags]; exact hsyn)
  have noFin := TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
    (by rw [← hseg.flags]; exact hfin)
  have cap : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  exact text_kept_fin_backed_open (bufLaw laws) (runsLaw laws) (Or.inl state)
    (by rw [recv]; exact hrfin) noSyn noFin (by rw [ring]; exact wf.1)
    (by rw [runs, recv, ← cap]; exact wf.2.2.2.2.2.2.2.1)
    (by rw [recv, ring]; exact room) (by rw [recv]; exact le) (by rw [recv]; omega)
    (by rw [runs, recv]; exact TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft))
    hbytes absent textRun rowEq l' nm' inc'

#print axioms adv_kept_fin_backed

end Kept

/-! ## `owed_sync` -/

section Owed

open TcpLayerSackInv (RunsInv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`RowMatchesInc.owed_sync` of the advancing ACK's row**, for the record's
new log `inc.log ++ .received x m :: es` with any reaction entries `es`
(RTT samples, urgent reports, congestion steps, `cwndReduced`, loss
detections): the processed receive and its reaction owe nothing new, the run
keeps `ack_owed`, and without text it keeps RCV.NXT. An ESTABLISHED row with
SND.UNA past ISS owes no SYN-ACK (SND.NXT is at least SND.UNA, `hun_nx`).
With text, RCV.NXT moves up to at most the offered edge, which the run keeps. -/
theorem adv_owed_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val) (hun_nx : c.send.una.val ≤ c.send.next.val)
    (hact : x.d.action = .process) (haccept : x.d.verdict = .accept)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.owed_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hest]
  obtain ⟨-, -, -, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hm.not_ended
  obtain ⟨-, -, -, ⟨hmono, hcap, hedge'⟩, keptOwed⟩ := TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm
    hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes
  have harm : c.ack_owed = true → c'.ack_owed = true := by
    rcases hgeometry with hnoKept | ⟨kept, -, _, _, -, -, -, hasText, -⟩ | third
    · exact (TcpLayerTopDataGeneralGo.go_slice_arm lwB lwE env hm hwf hruns hroom
        hle hedge hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes).2.2.1
    · exact fun _ => keptOwed kept (by
        show (0#usize).val < sg.text.val
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) hasText)
    · exact (TcpLayerTopDataGeneralGo.go_slice_arm lwB lwE env hm hwf hruns hroom
        hle hedge hseg hrst hsyn hack hgo hrun hest hrfin (Or.inr third) hfin hverd hbytes).2.2.1
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hagrI, TcpLayerTopDataGeneralGoAckObs.proto_procInc,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed] at hr
  rcases hm.owed_sync hft r hr with ⟨n, rfl, ha, -, hedge32⟩ | ⟨rfl, ha⟩ | ⟨rfl, hn⟩
  · refine Or.inl ⟨n, rfl, harm ha, ?_⟩
    rw [hedge']
    exact TcpLayerTopInv.owedWindow_after_receive n hedge32 hmono hcap
  · exact Or.inr (Or.inl ⟨rfl, harm ha⟩)
  · exfalso
    have := congrArg UScalar.val hn
    omega

#print axioms adv_owed_sync

end Owed

end TcpLayerTopDataGeneralGoProcFields

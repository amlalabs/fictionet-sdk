import TcpLayerTopDataArriveOtherGoKeptFinWait

/-! # Text that reaches a retained FIN on a FIN-WAIT-1 or FIN-WAIT-2 row: the state flags and the
receive (`TcpLayerTopDataArriveOtherGoKeptFinWaitSync`)

RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 and FIN-WAIT-2 STATE. The row
`kept_join_step_fw` leaves is CLOSING (FIN-WAIT-1, our FIN not acknowledged) or TIME-WAIT (our FIN
acknowledged, by this segment's ACK or before). This file proves the parts of `RowMatchesInc` of
that row that read the move:

* `kept_join_recv_fw`: the receive fields (`rcv_sync`, the ring and early-run bytes, the processed
  decision's queue), from `retained_fin_receive_of_open_row`, the receive refinement of
  `TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row` for any row with a 4-tuple out of
  SYN-SENT;
* `kept_join_state_sync_fw`: `state_sync` (`StateSyncAt`: TIME-WAIT, CLOSING, LAST-ACK and
  our-FIN-acknowledged flags of the log) and `fin_in_closing` of the moved row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_go_acks_new)
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitSync

section receive

/-- `TcpLayerTopDataGeneralGoTextOpen.retained_fin_receive_of_row` for any row with a 4-tuple out of
SYN-SENT (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2) whose log is synchronized: established, or the peer's
SYN taken and our FIN sent (FIN-WAIT-1 at SND.UNA = ISS, RFC 9293 section 3.10.4). -/
theorem retained_fin_receive_of_open_row_sync {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    {c final beforeFin : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (connected : HasFourTuple c.state) (notSynSent : c.state ≠ .SynSent)
    (synced : (established inc.agreed inc.proto ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false)
    (finPast : arv.segment.header.flags.fin = false ∨
      (lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val < lifted c.recv.next.val sg.seq.val + sg.text.val))
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (consumed : final.recv.fin = true) (next : final.recv.next.val = c.recv_cold.early_fin.val + 1)
    (received : TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition)
    (ring : final.recv_buffer = beforeFin.recv_buffer) (empty : final.early.len = 0#usize)
    (edge : final.recv.edge = c.recv.edge) (irs : final.recv.irs = c.recv.irs)
    (ceHonored : Bool) (sample : Option UInt32) :
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    TcpLayerTopDataGeneralGoTextSpec.RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt lwB lwE final inc.agreed
      (inc.proto ++ [.received x]) := by
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
  obtain ⟨old, before, oldNext, oldDone, oldMarker, _, acks, remainder, queued⟩ :=
    rowMatch.rcv_sync connected notSynSent
  rw [env.rcv] at before
  obtain rfl := Option.some.inj before
  have pending : rs.finDone = false := oldDone.trans fresh
  have marker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [oldMarker fresh, keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
  have early := rowMatch.recv_early_bytes connected notSynSent
  have inQueue (y : UInt32) : y ∈ rs.queued ↔
      y ∈ TcpLayerTopDataRunsMem.boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ∨
        y = UInt32.ofNat c.recv_cold.early_fin.val := by
    have h := TcpLayerTopDataGeneralGoTextSpec.queued_iff_board_or_fin lwB lwE c inc.agreed
      inc.proto rs env.rcv pending queued early y
    rw [h, marker, Option.some.injEq]
    exact or_congr Iff.rfl eq_comm
  have outputQueue : x.d.queued =
      TcpLayerTopDataRunsMem.boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) := by
    have zero : final.early.len.val = 0 := by rw [empty]; rfl
    simp [x, TcpLayerTopDataGeneralRx.openRx, boardOf, TcpLayerTopDataRunsMem.boardSeqs,
      zero]
  exact TcpLayerTopDataGeneralGoTextOpen.receive_from_completed_retained_fin lwB lwE (x := x)
    segment data noSyn (show arv.segment.header.flags.fin = false ∨
      (lifted c.recv.next.val arv.segment.header.seq.toNat ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val <
          lifted c.recv.next.val arv.segment.header.seq.toNat + arv.segment.data.length) by
      rw [segment.seq_toNat, ← segment.text]; exact finPast) verdict rfl
    rfl rfl env.peer_syn (TcpLayerTopDataGeneralGoTextOpen.synchronized_after inc.agreed inc.proto x env.peer_syn synced) env.rcv oldNext pending marker fresh kept env.next_lo
    env.wnd_le position inQueue acks remainder (rowMatch.recv_buf_bytes connected notSynSent)
    early runs outputQueue consumed next received ring empty edge irs


/-- `retained_fin_receive_of_open_row_sync` on an established log. -/
theorem retained_fin_receive_of_open_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    {c final beforeFin : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (connected : HasFourTuple c.state) (notSynSent : c.state ≠ .SynSent)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false)
    (finPast : arv.segment.header.flags.fin = false ∨
      (lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val < lifted c.recv.next.val sg.seq.val + sg.text.val))
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (consumed : final.recv.fin = true) (next : final.recv.next.val = c.recv_cold.early_fin.val + 1)
    (received : TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition)
    (ring : final.recv_buffer = beforeFin.recv_buffer) (empty : final.early.len = 0#usize)
    (edge : final.recv.edge = c.recv.edge) (irs : final.recv.irs = c.recv.irs)
    (ceHonored : Bool) (sample : Option UInt32) :
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    TcpLayerTopDataGeneralGoTextSpec.RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    TcpLayerTopDataGeneralGoTextSpec.RecvEarlyAt lwB lwE final inc.agreed
      (inc.proto ++ [.received x]) :=
  retained_fin_receive_of_open_row_sync lwB lwE env rowMatch connected notSynSent
    (Bool.or_eq_true_iff.mpr (Or.inl establishedHistory)) segment data noSyn finPast verdict fresh
    kept position runs consumed next received ring empty edge irs ceHonored sample

end receive

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The ACK check on a row that takes text keeps our FIN's state, sets SND.UNA to the lifted ACK
when it advances, and leaves `ackedState` (from `arrive_ack_with_sync_total_detail_spec`). -/
theorem ack_go_fin_una
    {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs) (hest : TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack) :
    c2.send.fin = c.send.fin ∧
    c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
    c2.state = ackedState c ack := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hrun', hlift', hout', hin', -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws)
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun'
  obtain ⟨hs1, hc2'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun')
  subst hs1 hc2'
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    cases (hout' (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una, -⟩ := hin' hrange
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, afterFin⟩ :=
    hin' hrange
  obtain ⟨-, st, -, -, -, fin, -⟩ :=
    TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack) hest afterFin
  exact ⟨fin, una, st⟩

/-- **The receive fields of the CLOSING or TIME-WAIT row** a FIN-WAIT-1 / FIN-WAIT-2 receive leaves
when its in-order text reaches a retained FIN (`KeptJoinTextFw`), on an established log or at SND.UNA = ISS (`sync_of_takesText`): the processed decision's queue
(none left), `rcv_sync`, the ring and early-run bytes, `early_above_next` and `kept_fin_backed` (no
early runs, the FIN taken). -/
theorem kept_join_recv_fw_open
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment.header.flags.fin)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hkf1 : TextAckKept c sg)
    (hrfin : c.recv.fin = false)
    (ceHonored : Bool) (samp : Option UInt32) (es : List (Entry Msg)) (rest : List (CallsEv Msg))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hslice : KeptJoinTextFw laws c arv sg) :
    let x := openRx c c.now.val bts arv .process ceHonored [] samp
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let inc' := procInc inc (Entry.received x m :: es)
    ReceiveQueueOk inc.agreed inc.proto x ∧
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' := by
  intro x _ inc'
  have hfw : c.state = .FinWait1 ∨ c.state = .FinWait2 := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hne : c.state ≠ .Established := by rcases hfw with h | h <;> rw [h] <;> intro e <;> cases e
  have hft : HasFourTuple c.state := by rcases hfw with h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hfw with h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨-, -, -, hrfin', hnext', hearly0, hedge', hirs', -, -, -, -, position, textPosition,
    beforeFin, lifted, textLifted, hb, hring, -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin hslice
  have htt : TakesText c.state := by
    rcases hfw with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hsync := TcpLayerTopDataGeneralGoTextOpen.sync_of_takesText hmatch0 htt
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have noSynBit : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
      (by rw [← hfl]; exact hsyn)
  obtain ⟨p0, run0, value0⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [lifted] at run0
  rw [← TcpLayerArrive.ok_inj run0] at value0
  have hpos : textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val := by
    rw [noSynBit] at textLifted
    change position + 0#u64 = ok textPosition at textLifted
    obtain ⟨sum, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := position) (y := 0#u64) (by
        have zero : (0#u64).val = 0 := rfl
        rw [zero, Nat.add_zero]
        scalar_tac))
    rw [textLifted] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    have zero : (0#u64).val = 0 := rfl
    rw [value, zero, Nat.add_zero]
    exact value0
  have hruns := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.1
  obtain ⟨hq, h1, h2, h3⟩ := retained_fin_receive_of_open_row_sync
    (bufLaw laws) (runsLaw laws) (bts := bts) env hmatch0 hft hnss hsync hseg hdata hsyn (TcpLayerTopCloseArrivePeerFinKeptJoin.KeptFinOk.spec hfin hslice.2.1 (by
      obtain ⟨-, -, -, p', tp', hl', htl', hin', -⟩ := hslice
      rw [← TcpLayerTopCloseArrivePeerFinKeptJoin.textPosition_val_of_lift hB2 hl' htl' noSynBit]
      exact hin')) hverd
    hrfin hkept hpos hruns hrfin' hnext' hb hring hearly0 hedge' hirs' ceHonored samp
  have hnr : ∀ e ∈ es, ∀ y m', e ≠ .received y m' := by
    intro e he y m' heq
    rcases hes e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] at heq <;> cases heq
  obtain ⟨r1, r2, r3⟩ := TcpLayerTopDataGeneralGoTextRecv.rx_payload_procInc (c6 := c') (c' := c')
    (m := m) (fun e he => TcpLayerTopDataGeneralGoAckObs.burstEntry_of_react (hes e he)) hnr rfl rfl
    rfl rfl h1 h2 h3
  refine ⟨hq, fun _ _ => r1, fun _ _ => r2, fun _ _ => r3, ?_, ?_⟩
  · intro _ k hk
    rw [hearly0] at hk; simp at hk
  · intro _ h
    unfold keptPeerFin at h; rw [hrfin'] at h; simp at h

/-- `kept_join_recv_fw_open` (which does not read `TextIss`). -/
theorem kept_join_recv_fw
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment.header.flags.fin)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hkf1 : TextAckKept c sg) (_hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c)
    (hrfin : c.recv.fin = false)
    (ceHonored : Bool) (samp : Option UInt32) (es : List (Entry Msg)) (rest : List (CallsEv Msg))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hslice : KeptJoinTextFw laws c arv sg) :
    let x := openRx c c.now.val bts arv .process ceHonored [] samp
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    let inc' := procInc inc (Entry.received x m :: es)
    ReceiveQueueOk inc.agreed inc.proto x ∧
    Fld.rcv_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_buf_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.recv_early_bytes.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.early_above_next.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' ∧
    Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc' :=
  kept_join_recv_fw_open hRows hslot hmatch0 env hseg hbytes hdata hrst hsyn hack hfin hgo hrun hkf1
    hrfin ceHonored samp es rest hes hslice

/-- **The state flags of the moved row** (RFC 9293 section 3.10.7.4, eighth check): after the
receive of a FIN-WAIT-1 / FIN-WAIT-2 segment whose in-order text reaches a retained FIN
(`KeptJoinTextFw`), the log is CLOSING when the row is (FIN-WAIT-1, our FIN not acknowledged after
the ACK check) and TIME-WAIT with our FIN acknowledged when the row is; never LAST-ACK
(`StateSyncAt`). Our FIN is still queued or sent on the moved row (`fin_in_closing`). The peer's FIN
in the log after the receive (`hpeer`) is `kept_join_recv_fw`'s `rcv_sync`. -/
theorem kept_join_state_sync_fw_open
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment.header.flags.fin)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hkf1 : TextAckKept c sg)
    (hrfin : c.recv.fin = false)
    (hslice : KeptJoinTextFw laws c arv sg)
    (ceHonored : Bool) (samp : Option UInt32)
    (hpeer : (peerFinSeq inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHonored [] samp)])).isSome =
        true) :
    let x := openRx c c.now.val bts arv .process ceHonored [] samp
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    c'.send.fin ≠ conn.Fin.None := by
  intro x
  have hpeer' : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = true := hpeer
  have hfw : c.state = .FinWait1 ∨ c.state = .FinWait2 := hslice.1
  have hne : c.state ≠ .Established := by rcases hfw with h | h <;> rw [h] <;> intro e <;> cases e
  have hft : HasFourTuple c.state := by rcases hfw with h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hfw with h | h <;> rw [h] <;> intro e <;> cases e
  have htt : TakesText c.state := by
    rcases hfw with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨keep, move, -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin hslice
  obtain ⟨fin2, una2, st2⟩ := ack_go_fin_una (laws := laws) env htt hgo hlift
  have hkfa := hkf1 hne
  have hkfa' := hkfa ack hlift
  -- our FIN as `close` left it: queued or sent (`fin_in_closing`)
  have hfinc : c.send.fin ≠ .None := by
    apply hmatch0.fin_in_closing
    rcases hfw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have finC' : c'.send.fin ≠ .None := by rw [keep.send, fin2]; exact hfinc
  -- the log: closed first (`activeClose`), the peer's FIN not taken before the receive
  have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft hnss
    exact hpf.trans hrfin
  have hac : activeClose inc.agreed inc.proto = true := by
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true :=
      (hmatch0.fin_called_iff hft).mp hfinc
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  have hac' : activeClose inc.agreed (inc.proto ++ [.received x]) = true := by
    rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received]; exact hac
  -- SND.UNA of the log after the receive is the ACK check's
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
      (by rcases hfw with h | h <;> simp [h]) (by rw [hcs_nm]; simp) hmatch0
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c2.send.una.val := by
    have huna1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
      hiss_some).1
    have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack
      hgo hlift ceHonored [] samp
    rw [huna1, una2]
    by_cases hadv : c.send.una.val < ack.val
    · have h0 : acksNew inc.agreed inc.proto x = true := by rw [hnew]; exact decide_eq_true hadv
      unfold acksNew at h0; rw [huna1] at h0
      cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
          le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
      | false =>
        rw [hc] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h0; omega
      | true =>
        simp only [↓reduceIte, hadv]
        have hlif : ack.val % 4294967296 = sg.ack.val := by
          have hb2 : c.send.una.val < 2 ^ 62 := by
            have := env.una_le_max; have := env.max_lim
            rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; omega
          have hl := TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hb2
          rw [hlift] at hl; simp only [Aeneas.Std.WP.spec_ok] at hl
          have hlt := sg.ack.hBounds; simp only [UScalarTy.U32_numBits_eq] at hlt
          have hlo0 : 4294967296 ≤ c.send.una.val := by
            have h1 := env.iss_lo; have h2 := env.iss_le_una
            rw [show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; decide] at h1; omega
          rw [hl]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
          split <;> omega
        change x.seg.header.ack = UInt32.ofNat ack.val
        have hxack : x.seg.header.ack = arv.segment.header.ack := rfl
        rw [hxack, hseg.ack]
        exact UInt32.ext (by simp; exact hlif.symm)
    · have h0 : acksNew inc.agreed inc.proto x = false := by rw [hnew]; exact decide_eq_false hadv
      unfold acksNew at h0; rw [huna1] at h0
      cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
          le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, hadv]; exact env.snd_una
      | true =>
        rw [hc] at h0; simp only [↓reduceIte] at h0
        rw [(Bool.and_eq_true_iff.mp hc).1] at h0; cases h0
  have hof_rx : ourFinSeq (inc.proto ++ [.received x]) = ourFinSeq inc.proto :=
    (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).2.2.2.2.1
  -- the flags of a moved row, from the row's state and whether our FIN is acknowledged
  have flags : ∀ (ofa : Bool), ourFinAcked inc.agreed (inc.proto ++ [.received x]) = ofa →
      (ofa = true → c'.state = .TimeWait) → (ofa = false → c'.state = .Closing) →
      (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧ c'.send.fin ≠ .None := by
    intro ofa hofa htw hcl
    cases ofa with
    | true =>
      have e := htw rfl
      refine ⟨Or.inr e, ?_, finC'⟩
      rw [e]
      unfold StateSyncAt timeWait closing lastAck
      simp [hac', hofa, hpeer']
    | false =>
      have e := hcl rfl
      refine ⟨Or.inl e, ?_, finC'⟩
      rw [e]
      unfold StateSyncAt timeWait closing lastAck
      simp [hac', hofa, hpeer']
  rcases hfw with h1 | h2
  · -- FIN-WAIT-1: our FIN is acknowledged after the receive exactly when the ACK check's SND.UNA
    -- passes it (`finAckedBy`); the row is then TIME-WAIT, else CLOSING
    have hflight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
      (Or.inr (Or.inr h1))
    have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = finAckedBy c ack := by
      unfold ourFinAcked finAckedBy
      rw [hof_rx]
      cases hsf : c.send.fin with
      | None =>
        have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inl hsf); rw [h0]
      | Queued =>
        have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inr hsf); rw [h0]
      | Sent at' =>
        have h0 := (hmatch0.fin_sent_iff hft).1 at' hsf; rw [h0]; dsimp only
        rw [huna_rx, una2]
        obtain ⟨hat_ge_una, hat_max⟩ := hflight at' hsf
        have hdiff_lt : c.send.max.val - c.send.una.val ≤ 1073741826 := env.flight_le
        have hackmax : ack.val ≤ c.send.max.val := by
          obtain ⟨a, ha, -, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
          rw [hlift] at ha; rw [TcpLayerArrive.ok_inj ha]; exact hhi
        have hu2 : (if c.send.una.val < ack.val then ack else c.send.una).val =
            (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
          split <;> rfl
        have hlo2 : c.send.una.val ≤
            (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
          split <;> omega
        have hhi2 : (if c.send.una.val < ack.val then ack.val else c.send.una.val) ≤
            c.send.max.val := by
          split <;> omega
        rw [hu2]
        generalize (if c.send.una.val < ack.val then ack.val else c.send.una.val) = u2 at hlo2 hhi2 ⊢
        simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32]
        by_cases hgt : u2 > at'.val
        · simp only [hgt, decide_true, decide_eq_true_eq]; omega
        · simp only [hgt, decide_false, decide_eq_false_iff_not]; omega
    have hOur : OurFinAcked c2 ↔ finAckedBy c ack = true := by
      unfold OurFinAcked finAckedBy
      rw [fin2, una2]
      cases hsf : c.send.fin with
      | None => simp
      | Queued => simp
      | Sent at' =>
        simp only [conn.Fin.Sent.injEq, exists_eq_left', decide_eq_true_eq, gt_iff_lt]
        split <;> rfl
    refine flags _ hofa (fun ht => ?_) (fun hf => ?_)
    · have s2 : c2.state = .FinWait2 := by
        rw [st2]; unfold ackedState; rw [h1, ht]
      rcases move with ⟨e, -⟩ | ⟨-, e, -⟩
      · rw [s2] at e; cases e
      · exact e
    · have s2 : c2.state = .FinWait1 := by
        rw [st2]; unfold ackedState; rw [h1, hf]
      have nacked : ¬ OurFinAcked c2 := fun h => by rw [hOur.mp h] at hf; cases hf
      rcases move with ⟨-, -, e, -⟩ | ⟨src, -⟩
      · exact e
      · rcases src with ⟨-, a⟩ | e
        · exact absurd a nacked
        · rw [s2] at e; cases e
  · -- FIN-WAIT-2: the ACK does not advance (`TextAckKept`), so our FIN stays acknowledged and the
    -- row is TIME-WAIT
    have hnadv : ¬ c.send.una.val < ack.val := hkfa'.2 h2
    have hofa0 : ourFinAcked inc.agreed inc.proto = true := by
      have hss := (hmatch0.state_sync hft).2.2.2
      rw [h2] at hss
      exact hss
    have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true := by
      rw [← hofa0]
      unfold ourFinAcked
      rw [hof_rx, huna_rx, una2, env.snd_una]
      simp only [hnadv, ↓reduceIte]
    have s2 : c2.state = .FinWait2 := by
      rw [st2]; unfold ackedState; rw [h2]
    refine flags true hofa (fun _ => ?_) (fun h => by cases h)
    rcases move with ⟨e, -⟩ | ⟨-, e, -⟩
    · rw [s2] at e; cases e
    · exact e

/-- `kept_join_state_sync_fw_open` (which does not read `TextIss`). -/
theorem kept_join_state_sync_fw
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment.header.flags.fin)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hkf1 : TextAckKept c sg) (_hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c)
    (hrfin : c.recv.fin = false)
    (hslice : KeptJoinTextFw laws c arv sg)
    (ceHonored : Bool) (samp : Option UInt32)
    (hpeer : (peerFinSeq inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHonored [] samp)])).isSome =
        true) :
    let x := openRx c c.now.val bts arv .process ceHonored [] samp
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    c'.send.fin ≠ conn.Fin.None :=
  kept_join_state_sync_fw_open hR hRows hslot hcs_nm hmatch0 env hseg hbytes hrst hsyn hack hfin hgo
    hrun hlift hkf1 hrfin hslice ceHonored samp hpeer

end TcpLayerTopDataArriveOtherGoKeptFinWaitSync

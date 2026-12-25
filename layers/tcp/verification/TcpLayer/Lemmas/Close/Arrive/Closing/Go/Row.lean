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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row clauses of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoRow`)

RFC 9293 section 3.10.7.4. On a CLOSING or LAST-ACK row whose ACK check
answered `Go` (the ACK left CLOSING or LAST-ACK in place, or acknowledged our
FIN in CLOSING: "enter the TIME-WAIT state"), and any segment the ACK check takes (acceptable,
or outside the window with the zero-window allowance, with or without a FIN), the
processed row `c'` is read from the ACK check
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec`, any of
the six open states) and the receive tail
(`TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any`).

`close_go_row_clauses`: the clauses of `ProcRowOk` for `c'` that need neither
the log nor the ACK check's timers, each stated as `ProcRowOk` states it:

* from the old row's `RowsInv` / `NotBeforeInv` clauses and the fields the ACK
  check and the tail keep: `cold_mask_sound`, `live_no_reset`,
  `live_no_close_report`, `est_fin_none` (the state is CLOSING, LAST-ACK or
  TIME-WAIT), `rx_shift_eq`, `retrans_limits_wf`, `ts_offset_sync`,
  `receive_shift_sync`, `pre_sync_clean`, `rtt_min_floor`, and
  `syn_una_iss_sync` for a row still in CLOSING or LAST-ACK;
* from `owes`: our FIN is queued or sent in these states
  (`RowMatchesInc.fin_in_closing`), so the tail raises `owes`, and the row is
  ready to send: `owed_conn_replies`, `active_open_syn_due`, `zwp_armed`,
  `fin_queued_progress`, `fin_queued_ready`, `unsent_progress`,
  `pending_reset_tracked`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

variable {M Bf Rn Rw Ow : Type}

/-- Named clauses of `close_go_row_clauses` for the processed CLOSING, LAST-ACK or CLOSE-WAIT row. -/
structure CloseGoRowClauses {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' : Tcp M Bf Rn Rw Ow) (c c' : conn.Conn Bf Rn) (inc' : Inc Msg) : Prop where
  state_ok : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait
  owes_of_ne_closeWait : c.state ≠ .CloseWait → c'.owes = true
  cold_mask_sound : ColdMaskSound c'
  live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None
  live_no_close_report : c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None
  est_fin_none : c'.state = .Established → c'.send.fin = .None
  closed_fin_none : c'.state = .Closed → c'.send.fin = .None
  iss_lt : c'.send.iss.val < 2 * seq.CYCLE.val
  rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
    tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : c'.retrans.r2_syn_ms = conn.r2SynMs
  next_rtt_default : c'.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  syn_una_iss_sync : c'.state ≠ .TimeWait → HasFourTuple c'.state →
    ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
    (c'.send.una = c'.send.iss →
      c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨
        c'.state = .Closing)
  ts_offset_sync : TsOffsetSync key c'
  receive_shift_sync : HasFourTuple c'.state →
    c'.agreed.receive_shift.val =
      (match c'.state, c'.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean :
    (c'.state = .Closed →
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .Listen →
      c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .SynSent →
      c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
      c'.send.max.val ≤ c'.send.iss.val + 1 ∧
      c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      c'.early.len = 0#usize)
  rtt_min_floor : 1000 ≤ c'.rtt_config.minimum.val ∧
    c'.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  owed_conn_replies : c.state ≠ .CloseWait →
    TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] → RowReadyOrDeferred c'
  active_open_syn_due : c'.state = .SynSent → c'.send.next = c'.send.iss → RowReadyOrDeferred c'
  zwp_armed : c.state ≠ .CloseWait → ∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
    0 < c'.send_buffer.len.val →
    (c'.send.una = c'.send.next →
      RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
    (c'.send.una.val < c'.send.next.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
  fin_queued_progress : c'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred c' ∨
    c'.send.una.val < c'.send.max.val ∨
    TcpLayerTopInv.QueuedOutputTimer c' s'.clock
  fin_queued_ready : c'.send.fin = conn.Fin.Queued →
    c'.send.una = c'.send.max → c'.send_buffer.len = 0#usize →
    RowReadyOrDeferred c'
  unsent_progress : c.state ≠ .CloseWait → HasFourTuple c'.state →
    c'.state ≠ .SynSent →
    0 < c'.send_buffer.len.val →
    c'.send.una = c'.send.max →
    RowReadyOrDeferred c' ∨
    TcpLayerTopInv.QueuedOutputTimer c' s'.clock
  pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true

/-- **The row clauses of the processed CLOSING or LAST-ACK row** (see the
module comment). -/
theorem close_go_row_clauses {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : rxVerd c seg = .accept ∨
      (rxVerd c seg = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((seg.header.seq = rxRcvNxt c ∧
            (seg.header.flags.ack = true ∨ seg.header.flags.urg = true)) ∨
         (seg.header.seq = rxRcvNxt c + 1 ∧ seg.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c')) :
    CloseGoRowClauses laws config key s' c c' inc' := by
  obtain ⟨-, hst2, k_st, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -, -, -, hsound', -, -,
    howes', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have hcfg2 := inRangeFacts.rtt_config_kept
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hends2 := inRangeFacts.ends_kept
  have hagr2 := inRangeFacts.agreed_kept
  have hreset2 := inRangeFacts.reset_kept
  have hr2s2 := inRangeFacts.r2_syn_ms_kept
  have htso2 := inRangeFacts.ts_bytes_offset_kept
  have hfa := inRangeFacts.fin_transition
  have hfa2 : (c2.state = c.state ∨ c2.state = .TimeWait) ∧ c2.reports = c.reports ∧
      c2.send.fin = c.send.fin := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -, hrep, hfin, -⟩ := hfa.1 h
      exact ⟨Or.inl hs, hrep, hfin⟩
    · rcases hst with h' | h' | h'
      · obtain ⟨-, hs, -, hrep, hfin, -⟩ := (hfa.2 h).2.2.2 (by rw [h']; intro h0; cases h0)
          (by rw [h']; intro h0; cases h0) (by rw [h']; intro h0; cases h0)
        exact ⟨Or.inl hs, hrep, hfin⟩
      · obtain ⟨-, hs, -, -, hrep, hfin, -⟩ := (hfa.2 h).2.1 h'
        exact ⟨Or.inr hs, hrep, hfin⟩
      · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
        cases hdrop
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sack_len hgo
  -- What the processed row keeps.
  have k : c'.state = c2.state ∧ c'.reset = c2.reset ∧ c'.reports = c2.reports ∧
      c'.send = c2.send ∧ c'.recv_buffer = c2.recv_buffer ∧ c'.retrans = c2.retrans ∧
      c'.send_cold = c2.send_cold ∧ c'.ends = c2.ends ∧ c'.agreed = c2.agreed ∧
      c'.rtt_config = c2.rtt_config ∧ c'.recv = c2.recv ∧ c'.early = c2.early := by
    refine ⟨k_st, ?_⟩
    rw [hshape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hst' : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait := by
    rw [k.1]; exact hst2
  have hnc' : c'.state ≠ .Closed := by
    rcases hst' with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hncl : c.state ≠ .Closed := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hft' : HasFourTuple c'.state := by rcases hst' with h | h | h | h <;> rw [h] <;> trivial
  -- In CLOSING and LAST-ACK our FIN is queued or sent, so the tail raised `owes`.
  have hfinc : c.state ≠ .CloseWait → c.send.fin ≠ .None := fun hne =>
    hmatch0.fin_in_closing (by
      rcases hst with h | h | h
      · exact absurd h hne
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
  have howes : c.state ≠ .CloseWait → c'.owes = true := fun hne =>
    howes' (by rw [hfa2.2.2]; exact hfinc hne)
  have hready : c.state ≠ .CloseWait → RowReadyOrDeferred c' := fun hne => Or.inl (howes hne)
  -- A queued FIN raises `owes` in every state.
  have hfinq : c'.send.fin = conn.Fin.Queued → c'.owes = true := fun hq =>
    howes' (by rw [← k.2.2.2.1, hq]; intro h0; cases h0)
  have hreset' : c'.reset = conn.Reset.None := by
    rw [k.2.1, hreset2]; exact hRows.live_no_reset at_ c hslot hncl
  refine ⟨hst', howes, hsound', fun _ => hreset', fun _ => ?_, fun h => ?_,
    fun h => absurd h hnc', by rw [k.2.2.2.1, hiss2]; exact hRows.iss_lt at_ c hslot, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, fun hne _ => hready hne, fun h => ?_,
    fun hne _ _ _ => ⟨fun _ => Or.inl (hready hne), fun _ => Or.inl (hready hne)⟩,
    fun hq => Or.inl (Or.inl (hfinq hq)), fun hq _ _ => Or.inl (hfinq hq),
    fun hne _ _ _ _ => Or.inl (hready hne), fun h => absurd hreset' h⟩
  · -- live_no_close_report
    rw [k.2.2.1, hfa2.2.1]; exact hRows.live_no_close_report at_ c hslot hncl
  · -- est_fin_none: the row is not ESTABLISHED
    exfalso
    rcases hst' with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
  · -- rx_shift_eq
    rw [k.2.2.2.2.1, storage.1]; exact hRows.rx_shift_eq at_ c hslot
  · -- retrans_limits_wf
    rw [k.2.2.2.2.2.1, hr2s2]; exact hRows.retrans_limits_wf at_ c hslot
  · -- next_rtt_default
    have hnr : c'.next_rtt_config = c2.next_rtt_config := by rw [hshape]
    rw [hnr, inRangeFacts.next_rtt_config_kept]; exact hRows.next_rtt_default at_ c hslot
  · -- syn_una_iss_sync, the row still in CLOSING or LAST-ACK
    intro hntw _
    have hkept : c2.state = c.state := by
      rcases hfa2.1 with h | h
      · exact h
      · exact absurd (k.1.trans h) hntw
    have hsame : c'.state = c.state := k.1.trans hkept
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exfalso
      rw [hsame] at h
      rcases hst with h' | h' | h' <;> rw [h'] at h <;> rcases h with h | h <;> cases h
    · rcases hst with h' | h' | h'
      · exfalso
        have old := (hRows.syn_una_iss_sync at_ c hslot hft).2
        have hne : c.send.una ≠ c.send.iss := by
          intro he
          rcases old he with h0 | h0 | h0 | h0 <;> rw [h'] at h0 <;> cases h0
        have hlt : c.send.iss.val < c.send.una.val := by
          have := env.iss_le_una
          have hne' : c.send.una.val ≠ c.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
          omega
        have hsend : c'.send = c2.send := k.2.2.2.1
        have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack else c.send.una).val := by
          rw [hsend, huna2]
        have hi : c'.send.iss.val = c.send.iss.val := by rw [hsend, hiss2]
        have hval := congrArg UScalar.val h
        rw [hu, hi] at hval
        split at hval <;> omega
      · exact Or.inr (Or.inr (Or.inr (by rw [hsame, h'])))
      · exfalso
        have old := (hRows.syn_una_iss_sync at_ c hslot hft).2
        have hne : c.send.una ≠ c.send.iss := by
          intro he
          rcases old he with h0 | h0 | h0 | h0 <;> rw [h'] at h0 <;> cases h0
        have hlt : c.send.iss.val < c.send.una.val := by
          have := env.iss_le_una
          have hne' : c.send.una.val ≠ c.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
          omega
        have hsend : c'.send = c2.send := k.2.2.2.1
        have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack else c.send.una).val := by
          rw [hsend, huna2]
        have hi : c'.send.iss.val = c.send.iss.val := by rw [hsend, hiss2]
        have hval := congrArg UScalar.val h
        rw [hu, hi] at hval
        split at hval <;> omega
  · -- ts_offset_sync
    have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by
      rw [k.2.2.2.2.2.2.1]; exact htso2
    have eends : c'.ends = c.ends := k.2.2.2.2.2.2.2.1.trans hends2
    have eagr : c'.agreed = c.agreed := k.2.2.2.2.2.2.2.2.1.trans hagr2
    exact (hRows.ts_offset_sync at_ c hslot).of_stamps (fun _ => hft)
      (by rcases hst' with h | h | h | h <;> rw [h] <;> nofun) eends ets (by rw [eagr])
  · -- receive_shift_sync
    intro _
    have old := hRows.receive_shift_sync at_ c hslot hft
    have eagr : c'.agreed = c.agreed := k.2.2.2.2.2.2.2.2.1.trans hagr2
    rw [eagr]
    revert old
    rcases hst' with h | h | h | h <;> rw [h] <;> rcases hst with h' | h' | h' <;> rw [h'] <;>
      cases c.agreed.scaling <;> exact id
  · -- pre_sync_clean: none of CLOSED, LISTEN, SYN-SENT
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exfalso <;>
      rcases hst' with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
  · -- rtt_min_floor
    rw [k.2.2.2.2.2.2.2.2.2.1, hcfg2]; exact hNB.rtt_min_floor at_ c hslot
  · -- active_open_syn_due: the row is not SYN-SENT
    exfalso
    rcases hst' with h' | h' | h' | h' <;> rw [h'] at h <;> cases h

section CloseWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **What raises `owes` on the processed CLOSE-WAIT row.** In CLOSE-WAIT our FIN
is not queued, so the receive tail need not raise `owes`; it does when the row
was ready before (the ACK check keeps the state and the deferred bit
outside FIN-WAIT-1, CLOSING and LAST-ACK and never clears `owes` on a row it leaves open,
`arrive_ack_with_sync_total_spec`,
and the tail keeps a raised `owes` and the deferred bit, `close_tail_any`),
when text is not yet sent (SND.NXT - SND.UNA below the octets buffered), and
on a segment outside the window, whose ACK the tail owes unless the pacing
withholds it (RFC 9293 section 3.10.7.4, first check). The row stays in CLOSE-WAIT and keeps its reports. -/
theorem closeWait_go_ready (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c'.state = .CloseWait ∧ c2.state = .CloseWait ∧
    (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
    (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
    (rxInWin c s = false → TcpLayerGoReply.goReplyPaced c s = false → c'.owes = true) ∧
    c'.reports = c.reports := by
  have hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inl hcw
  obtain ⟨-, -, k_st, -, -, -, -, -, k_send, -, -, -, -, -, -, -, -, hshape, -, -, -, -, hdef, -,
    -, -, -, howes, hunsent, hout⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout2, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout2 (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have hdef2 := inRangeFacts.deferred_mask
  have hfa := inRangeFacts.fin_transition
  -- Outside FIN-WAIT-1, CLOSING and LAST-ACK the ACK check keeps the state and the reports,
  -- and it never clears `owes` on a row it leaves open.
  have hfa2 : c2.state = c.state ∧ c2.reports = c.reports := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -, hr, -⟩ := hfa.1 h
      exact ⟨hs, hr⟩
    · obtain ⟨-, hs, -, hr, -⟩ := (hfa.2 h).2.2.2 (by rw [hcw]; intro h0; cases h0)
        (by rw [hcw]; intro h0; cases h0) (by rw [hcw]; intro h0; cases h0)
      exact ⟨hs, hr⟩
  have h2st : c2.state = .CloseWait := hfa2.1.trans hcw
  have h2owes : c.owes = true → c2.owes = true :=
    inRangeFacts.owes_kept (by rw [h2st]; intro h0; cases h0)
  have hdef' : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef, hdef2, h2st]
  have hsb : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have hrep : c'.reports = c2.reports := by rw [hshape]
  refine ⟨k_st.trans h2st, h2st, ?_, fun hu => hunsent (by rw [← k_send, ← hsb]; exact hu), hout,
    hrep.trans hfa2.2⟩
  rintro (ho | hd)
  · exact Or.inl (howes (h2owes ho))
  · exact Or.inr (by rw [hdef']; exact hd)

#print axioms closeWait_go_ready

end CloseWait

end TcpLayerTopCloseArriveClosingGoRow

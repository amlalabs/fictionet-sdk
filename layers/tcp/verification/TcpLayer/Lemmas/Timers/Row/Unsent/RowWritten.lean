import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.SentTotalAndCore
import TcpLayer.Lemmas.Timers.Row.Unsent.Ifs
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Row.Unsent.PlanSource
import TcpLayer.Lemmas.Timers.Row.Unsent.PrepareOrigin
import TcpLayer.Lemmas.Timers.Row.Unsent.WriteTotal
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersRowUnsent: the unsent row is written -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

variable {cookieKey : Option TcpCookieKey}

section Section4B_UnsentRel

variable {cookieKey : Option TcpCookieKey}
open TcpLayerTopFrame
open TcpLayerTopFrameHost
open TcpLayerTopFrameHostRows
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

variable {M Bf Rn Rw Ow : Type}

theorem unsent_row_written {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (f : Nr) :
    ∃ (row after row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8)
      (out' : Slice U8) (seg : TcpProtoSpec.Segment) (endSeq : U64) (s'' : Tcp M Bf Rn Rw Ow),
      SlotSome mem s' at_ row ∧
      TcpLayerTopTimersBurstHost.PreparedRowReady
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len ∧
      tx_ip_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan = ok (tos, hop) ∧
      send_of_with row.ends.network hd.len tos hop = ok hd.requested ∧
      (let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
          (by rw [List.length_replicate]; scalar_tac)
       output.Conn.write
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out0 = ok (true, out')) ∧
      out'.length = hd.len.val ∧
      TcpProtoSpec.Encodes net⟦row.ends.network⟧ seg ⟪out'.val⟫ ∧
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.recv.next.val) ∧
      seg.data.length = s'.built.plan.text.val ∧
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 ∧
      (tcpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
      output.Conn.sent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after ∧
      TcpLayerTopTimersRowEmit.SentCorePreserved row after ∧
      SlotSome mem s'' at_ row' ∧
      TcpLayerTopTimersBurstSent.SentCursor row s'.built.plan after endSeq ∧
      row' = unsentAfterSent (planOccupies s'.built.plan) after ∧
      s''.clock = TcpLayerStepClock.effNow s' now ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows ∧
      s''.owed = s'.owed ∧ s''.owed_start = s'.owed_start ∧ s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧ s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧ s''.advice_owed = s'.advice_owed ∧
      s''.prepared = Prepared.Nothing ∧
      (∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n → 0 < n.val → s''.turn.val < n.val) ∧
      s''.key = s'.key ∧ s''.generation = s'.generation ∧ s''.cookies = s'.cookies ∧
      s''.cookie_ack_mtu = s'.cookie_ack_mtu := by
  obtain ⟨row, tos, hop, hslot, hready, htx_ip, hrq, -⟩ :=
    prepare_row_origin now hd at_ hRel hprep hsel hRel'
  obtain ⟨_, _, hRows', _, _⟩ := hRel'.witness
  have hft := hready.live
  have hring := (hRows'.slot_wf at_ row hslot).send_ring
  have hbuf_bound := prepare_row_buf_bound now hd at_ hprep hsel hRel' hslot
  obtain ⟨out', hwrite, hout'_len⟩ :=
    write_total_of_built hready hft hring hbuf_bound
  have hcast_text : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val = s'.built.plan.text.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    rcases hbuf_bound with h0 | ⟨_, hsp⟩
    · rw [h0]; rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    · have h1 := row.send_buffer.len.hBounds
      have h2 : UScalar.max UScalarTy.Usize < UScalar.size UScalarTy.Usize := by
        simp only [UScalar.max, UScalar.size]
        rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
      have h3 : row.send_buffer.len.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
      omega
  have hpayload_le := TcpLayerTopTimersBurstHost.prepare_row_payload_bound hRel hprep hsel
  have htxt_le : s'.built.plan.text.val ≤ 65535 := by
    have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
      hready.cold_tx_sound hready.tx_ok hready.built_ok
    have htot := hbh.2.1
    have hmax := hbh.2.2.1
    omega
  obtain ⟨n_slot, hn_cnt, hn_lt, hn_row⟩ := hslot
  have hslot_keep : SlotSome mem s' at_ row := ⟨n_slot, hn_cnt, hn_lt, hn_row⟩
  obtain ⟨preparedRow, ⟨_, _, _, hprep_row⟩, _, _, htext, _, effective, rowClock, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ hRel hprep hsel hRel'
  have preparedEq : preparedRow = row :=
    Option.some.inj (ok_inj (hprep_row.symm.trans hn_row))
  subst preparedRow
  have sentClock : row.now = effNow s' now := rowClock.trans effective.symm
  have hwf := hRows'.slot_wf at_ row hslot_keep
  have hsack := hwf.sack_board
  have hfour_wf := hwf.connected
  obtain ⟨_, _, _, _, _, hspan, _, _, _, hrsh, _, _, hle_edge, _, _, hedge_lt,
    _, _, _, _, _, _, _, _, _, hcong, _, _, _, _, _, _, _⟩ := hfour_wf hft
  obtain ⟨after, hsent, hcore, _⟩ := TcpLayerTopTimersRowEmit.sent_total_and_core
    _ _ _ _ (runsLaw laws) row s'.built hd.len
    (TcpLayerStepClock.effNow s' now) hready
    (hRows'.cold_mask_sound at_ row hslot_keep) hsack
    (span_of_room hspan) htext hrsh hedge_lt hle_edge hcong.1 hwf.flight.planning.bounds
    (by obtain ⟨_, bound⟩ := hspan; unfold sendEnd at bound; omega) (hfour_wf hft).iss_min
  obtain ⟨t_ref, ht_row, ht_cnt, heq_unsent⟩ : ∃ t : Rw,
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows ∧
      Tcp.unsent_chosen mem s' now = Tcp.unsent_chosen mem { s' with rows := t } now :=
    ⟨s'.rows, fun _ => rfl, rfl, rfl⟩
  let s_ref : Tcp M Bf Rn Rw Ow := { s' with rows := t_ref }
  have hclk_ref : s_ref.clock = s'.clock := rfl
  have hsel_ref : s_ref.prepared = Prepared.Row at_ := hsel
  have hcnt_ref : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_ref.rows = ok n_slot := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t_ref = ok n_slot
    rw [ht_cnt]; exact hn_cnt
  have hn_row_ref : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_ref.rows at_ = ok (some row) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t_ref at_ = ok (some row)
    rw [ht_row]; exact hn_row
  have hslot_ref : SlotSome mem s_ref at_ row := ⟨n_slot, hcnt_ref, hn_lt, hn_row_ref⟩
  let s1 := TcpLayerStepClock.stepped s_ref now
  have hclk_s1 : s1.clock = TcpLayerStepClock.effNow s' now := TcpLayerStepClock.stepped_clock s_ref now
  have hprep_s1 : s1.prepared = Prepared.Row at_ := by
    unfold s1 TcpLayerStepClock.stepped; split <;> exact hsel_ref
  have hrows_s1 : s1.rows = t_ref := by
    unfold s1 TcpLayerStepClock.stepped; split <;> rfl
  have hbuilt_s1 : s1.built = s'.built := by
    unfold s1 TcpLayerStepClock.stepped; split <;> rfl
  obtain ⟨o_mut, back, hread_mut, hmut⟩ := laws.rows.1 s1.rows at_
  rw [hrows_s1, ht_row, hn_row] at hread_mut
  obtain rfl := ok_inj hread_mut
  let row' := unsentAfterSent (planOccupies s'.built.plan) after
  let t_back := back (some row')
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 s1.rows at_ row back hmut row'
  have hcnt_ok : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n_slot := hn_cnt
  have hlt_cnt : at_.val < n_slot.val := hn_lt
  have hnext_le : at_.val + 1 ≤ UScalar.max UScalarTy.Usize := by
    have h1 := n_slot.hBounds
    simp only [UScalar.max] at *
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] at * <;> omega
  obtain ⟨next, hnext_ok, hnext_v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) hnext_le)
  have hcnt_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t_back = ok n_slot := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some row')) = ok n_slot
    rw [hcnt_back, hrows_s1, ht_cnt, hcnt_ok]
  let s'' : Tcp M Bf Rn Rw Ow :=
    if next < n_slot then { s1 with rows := t_back, turn := next, prepared := Prepared.Nothing }
    else { s1 with rows := t_back, turn := 0#usize, prepared := Prepared.Nothing }
  have hunsent_chosen : Tcp.unsent_chosen mem s_ref now = ok s'' := by
    simp only [TcpEffect.Tcp.unsent_chosen_eq]
    rw [TcpLayerStepClock.step_clock_eq mem s_ref now, bind_ok]
    simp only [uncurry_apply_pair]
    rw [show TcpLayerStepClock.stepped s_ref now = s1 from rfl]
    change (match s1.prepared with | _ => _) = _
    rw [hprep_s1]
    have heff_ref : TcpLayerStepClock.effNow s_ref now = TcpLayerStepClock.effNow s' now := rfl
    simp only [hmut, bind_ok, uncurry_apply_pair, hbuilt_s1, hclk_s1, heff_ref,
      rowAtClock_result_same sentClock, hsent, hnext_ok]
    have hrow'_eta : unsentAfterSent (planOccupies s'.built.plan) after = row' := rfl
    have hcnt_back_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some row')) =
        ok n_slot := hcnt_t
    simp only [refused_after_sent_eq, hrow'_eta, hcnt_back_eq, bind_ok]
    dsimp only [s'', t_back]
    rw [hclk_s1]
    split <;> simp only [hbuilt_s1]
  have hunsent_layer : (tcpTakes mem).LayerInst.unsent s' now f = ok s'' := by
    change Tcp.unsent_chosen mem s' now = ok s''
    rw [heq_unsent]
    exact hunsent_chosen
  have hclk'' : s''.clock = TcpLayerStepClock.effNow s' now := by
    dsimp only [s'']; split <;> exact hclk_s1
  obtain ⟨after3, row3, endSeq, hsent3, hslot', hcursor, hrow3_eq, -⟩ :=
    TcpLayerTopTimersBurstSent.unsent_chosen_row_initial_count mem laws.rows hslot_ref hsel_ref hready.rto_ge hunsent_chosen
  have sameRefClock : row.now = effNow s_ref now := sentClock
  rw [rowAtClock_same sameRefClock] at hsent3
  have hafter3 : after3 = after := ok_inj (hsent3.symm.trans hsent)
  subst after3
  have ⟨_, _, _, hrow3_s'⟩ := hslot'
  have hrow'_s'' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows at_ = ok (some row') := by
    have hs''_rows : s''.rows = t_back := by dsimp [s'']; split <;> rfl
    rw [hs''_rows]
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row')) at_ = ok (some row')
    rw [hread_back at_]; simp
  rw [hrow3_s'] at hrow'_s''
  have hrow_eq_3 : row3 = row' := Option.some.inj (ok_inj hrow'_s'')
  rw [hrow_eq_3] at hslot' hrow3_eq
  have hsz_mod : s'.built.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max := by
    have h1 : s'.built.plan.text.val < 2 ^ System.Platform.numBits := by
      have : 2 ^ 16 ≤ 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
      omega
    rw [Nat.mod_eq_of_lt h1]
    have h_u16 : 65543 ≤ Usize.max := by
      rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
    omega
  have hst_ex : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok st :=
    ⟨(bufLaw laws).view row.send_buffer.storage, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨_, s_w, _, _, hencs, hseq, hack, hfl_ack, hsyn, hfin, hdl, _⟩ :=
    TcpLayerSegmentOut.write_facts _ _ _ _ row s'.built
      (Slice.from (List.replicate hd.len.val 0#u8) (by rw [List.length_replicate]; scalar_tac))
      out' hsz_mod hready.tx_ok.1 hready.tx_ok.2 hst_ex hwrite
  have hdl' : (TcpProtoSpec.WireRoundTrip.sent net⟦row.ends.network⟧ s_w).data.length = s'.built.plan.text.val := by
    simp only [TcpProtoSpec.WireRoundTrip.sent]
    rw [hdl, Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  have hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j := by
    intro j hj
    have hs''_rows : s''.rows = t_back := by dsimp [s'']; split <;> rfl
    rw [hs''_rows]
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row')) j = _
    rw [hread_back j, if_false' hj, hrows_s1]
    exact ht_row j
  have hs_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows := by
    have hs''_rows : s''.rows = t_back := by dsimp [s'']; split <;> rfl
    rw [hs''_rows, hcnt_t, ← hcnt_ok]
  have hrow_s'' : s''.owed = s'.owed ∧ s''.owed_start = s'.owed_start ∧ s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧ s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧ s''.advice_owed = s'.advice_owed ∧
      s''.prepared = Prepared.Nothing ∧
      (∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n → 0 < n.val → s''.turn.val < n.val) ∧
      s''.key = s'.key := by
    have h1 : s1.owed = s'.owed ∧ s1.owed_start = s'.owed_start ∧ s1.owed_len = s'.owed_len ∧
        s1.deferred_mask = s'.deferred_mask ∧ s1.deferred_at = s'.deferred_at ∧
        s1.reports_owed = s'.reports_owed ∧ s1.advice_owed = s'.advice_owed ∧
        s1.key = s'.key := by
      unfold s1 TcpLayerStepClock.stepped; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp [s'']; split
    · rename_i hlt
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, rfl,
        fun n hn hpos => by
          have hne_c : n_slot = n := ok_inj (hcnt_t.symm.trans hn)
          subst hne_c; exact hlt, h1.2.2.2.2.2.2.2⟩
    · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, rfl,
        fun n hn hpos => hpos, h1.2.2.2.2.2.2.2⟩
  have hgen'' : s''.generation = s'.generation := by
    dsimp only [s'', s1]; split <;> (unfold TcpLayerStepClock.stepped; split <;> rfl)
  have hck'' : s''.cookies = s'.cookies := by
    dsimp only [s'', s1]; split <;> (unfold TcpLayerStepClock.stepped; split <;> rfl)
  have ham'' : s''.cookie_ack_mtu = s'.cookie_ack_mtu := by
    dsimp only [s'', s1]; split <;> (unfold TcpLayerStepClock.stepped; split <;> rfl)
  refine ⟨row, after, row', tos, hop, out', TcpProtoSpec.WireRoundTrip.sent net⟦row.ends.network⟧ s_w,
    endSeq, s'', hslot_keep, hready, htx_ip, hrq, hwrite, hout'_len, hencs, ?_, ?_, hdl', ?_, ?_,
    hunsent_layer, hsent, hcore, hslot', hcursor, hrow3_eq, hclk'', hs_other, hs_cnt,
    hrow_s''.1, hrow_s''.2.1, hrow_s''.2.2.1, hrow_s''.2.2.2.1, hrow_s''.2.2.2.2.1, hrow_s''.2.2.2.2.2.1,
    hrow_s''.2.2.2.2.2.2.1, hrow_s''.2.2.2.2.2.2.2.1, hrow_s''.2.2.2.2.2.2.2.2.1, hrow_s''.2.2.2.2.2.2.2.2.2, hgen'', hck'', ham''⟩
  · simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame] using hseq
  · intro ha
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame] at ha ⊢
    rw [hfl_ack] at ha
    exact hack ha
  · simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, TcpProtoSpec.Flags.ofNat] using hsyn
  · simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, TcpProtoSpec.Flags.ofNat] using hfin

end Section4B_UnsentRel

end TcpLayerTopTimersRowUnsent

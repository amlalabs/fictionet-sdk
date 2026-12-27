import TcpLayer.Inv.TopInv.RowsInv

/-! # The frame of the row clauses (`TcpLayerTopFrameRows`)

`RowsBody.rows` gives every slot its `RowClauses`. A step that changes some
rows proves those clauses for the rows it changes; every other row keeps them:

* `RowClauses.of_reads`: a row that keeps everything the clauses read
  (`RowReads`) keeps the clauses;
* `RowClauses.of_cold`: the same for a row whose cold mask changes, given its
  `ColdMaskSound`.

`RowReads` lists every field a row clause reads, so a clause added to
`RowClauses` that reads a new field breaks `of_cold` until the field is listed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrameRows

variable {M Bf Rn Rw Ow : Type}

/-- Everything `RowClauses` reads of a row but its cold mask, which only
`cold_mask_sound` reads. -/
def RowWarm (row : conn.Conn Bf Rn) :=
  (row.state, row.reset, row.reports.close,
    row.send.fin, row.send.una, row.send.iss, row.send.max,
    row.recv.fin, row.recv.next, row.recv.edge, row.recv_buffer.storage, row.recv_buffer.len,
    row.send_buffer.len, row.retrans.r2_syn_ms, row.next_rtt_config, row.ends, row.send_cold.ts_offset,
    row.agreed.receive_shift, row.agreed.scaling, row.early.len,
    row.settings.offer_timestamps, row.send_cold.active_ts_offer, row.agreed.stamps)

/-- Everything `RowClauses` reads of a row. -/
def RowReads (row : conn.Conn Bf Rn) :=
  (row.cold_mask, coldTx row, coldRx row, RowWarm row)

/-- The frame of `RowClauses` for a step that changes the cold mask: a row that
keeps the rest of what the clauses read keeps them, given its `ColdMaskSound`. -/
theorem _root_.TcpLayerTopInv.RowClauses.of_cold {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row row' : conn.Conn Bf Rn} (h : RowClauses laws config key row)
    (cold : ColdMaskSound row') (e : RowWarm row' = RowWarm row) :
    RowClauses laws config key row' := by
  simp only [RowWarm, Prod.mk.injEq] at e
  obtain ⟨st, rs, rc, sf, su, si, sm, rf, rn, re, rbs, rbl, sbl, r2, nrc, en, ts, ars, asc, el, ot, ato, ast⟩ := e
  have tstart : textStart row' = textStart row := by simp only [textStart, su, si]
  refine
    { cold_mask_sound := cold, live_no_reset := ?_, live_no_close_report := ?_,
      est_fin_none := ?_, est_recv_fin := ?_, closed_fin_none := ?_, iss_lt := ?_,
      rx_shift_eq := ?_, retrans_limits_wf := ?_, next_rtt_default := ?_,
      syn_una_iss_sync := ?_, ts_offset_sync := ?_, receive_shift_sync := ?_,
      pre_sync_clean := ?_, send_max_le_buf := ?_ }
  · rw [st, rs]; exact h.live_no_reset
  · rw [st, rc]; exact h.live_no_close_report
  · rw [st, sf]; exact h.est_fin_none
  · rw [st, rf]; exact h.est_recv_fin
  · rw [st, sf]; exact h.closed_fin_none
  · rw [si]; exact h.iss_lt
  · rw [rbs]; exact h.rx_shift_eq
  · rw [r2]; exact h.retrans_limits_wf
  · rw [nrc]; exact h.next_rtt_default
  · rw [st, su, si]; exact h.syn_una_iss_sync
  · exact h.ts_offset_sync.frame (fun hft => st ▸ hft)
      (fun hmay => hmay.of_eq ast (fun hs => ⟨st ▸ hs, connSynTimestampOffer_eq ato ot⟩)) en ts
  · rw [st, ars, asc]; exact h.receive_shift_sync
  · rw [st, re, rn, sf, rf, rbl, sm, si, ars, el]; exact h.pre_sync_clean
  · rw [st, sm, tstart, sbl, sf, su]; exact h.send_max_le_buf

/-- The frame of `RowClauses`: a row that keeps what the clauses read keeps them. -/
theorem _root_.TcpLayerTopInv.RowClauses.of_reads {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row row' : conn.Conn Bf Rn} (h : RowClauses laws config key row)
    (e : RowReads row' = RowReads row) : RowClauses laws config key row' := by
  simp only [RowReads, Prod.mk.injEq] at e
  obtain ⟨cm, ctx, crx, warm⟩ := e
  refine h.of_cold ?_ warm
  unfold ColdMaskSound; rw [cm, ctx, crx]; exact h.cold_mask_sound

end TcpLayerTopFrameRows

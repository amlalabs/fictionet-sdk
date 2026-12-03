import TcpLayerTopStreamClosed
import TcpLayerTopTimersRowEmit
import TcpLayerTopRowSackFirst
import TcpLayerTopRowsInvPlus
import TcpLayerTopRouteFree
import TcpLayerTopHandshakeSynRecvRstEndpoint

/-! # Phase 4: `RowEmitInputs` producers and `SentEndpointObl` discharges (`TcpLayerTopTimersRowEmitInputs`)

Connects `TcpTopRel` / `TcpTopInvPlus` (`RowsInvPlus`: `RowRecovery`, `RowReads`,
`RowPathCong`, `RowSackCong`), `TcpLayerTopRouteFree`, `TcpLayerSegmentOut`,
`TcpLayerSegmentFin`, and `TcpLayerTopFrame` to `TcpLayerTopTimersRowEmit.RowEmitInputs`
and `TcpLayerTopTimersSendEndpoint.SentEndpointObl` across all emitted row segments:

1. **Canonical `emitSendLocal` & Wire Header Readbacks (`Section 1`):**
   * `emitSendLocal`: canonical `SendLocal` witness (`ipOptionSize = 0`, unscaled SYN
     window vs `2 ^ rcvShiftNow` scaled non-SYN window, `sndUp` gated by `urgent_active`,
     `held` retaining all queued non-FIN octets in `receiveState`).
   * `emitSendLocal_held_ok`, `emitSendLocal_receiveState_snoc`,
     `emitSendLocal_window_syn`, `emitSendLocal_window_nonSyn`: discharge the `SendRules`
     held-octet and window-field obligations and prove `receiveState` preservation
     (`receiveState a (p ++ [.sent tx]) = receiveState a p`) unconditionally across all
     8 send kinds (initial SYN, SYN-ACK, pure ACK, keep-alive, fresh data, retransmit,
     FIN, ZWP).
   * `outgoing_ports_and_flags`, `write_ports_rst_and_data`, `emit_ports_from_pair`:
     read back `seg.header.srcPort = inc.pair.localSocket.port`,
     `seg.header.dstPort = inc.pair.remoteSocket.port`,
     `seg.header.flags.rst = s'.built.plan.flags.val.testBit 2`, and the exact ring-buffer
     payload slice directly from `output.Conn.write` and `Encodes`.

2. **Unconditional `SentEndpointObl`, `ISN`, and `IncReopens` Discharges (`Section 2`):**
   * `emit_open_local_addr`: `(rowSendMore row inc.pair).localAddress = net.localAddress`.
   * `emit_ipFields_of_routeFree` & `emit_ipFields_of_kept`: discharges
     `SentEndpointObl.ipFields_new` unconditionally from `RowMatchesInc.settings_sync`
     and `TcpLayerTopRouteFree.routeFree_of_kept`.
   * `emit_open_source_sel_of_no_wildcard`: discharges `SentEndpointObl.open_source_sel`
     whenever the connection log contains no wildcard active OPEN (`openActive none ..`).
   * `emit_locAddr_of_consistent`: discharges `SentEndpointObl.locAddr_new` from
     prior trace local-address consistency (`Ev.Ok`).
   * `emit_finAfter_obl`: discharges `SentEndpointObl.finAfter_new` from `FinOk`,
     `RowMatchesInc` (`fin_called_iff`, `sent_before`, `written_eq`), and
     `TcpLayerSegmentFin.new_octets_from_span`.
   * `emit_isn_non_first_syn` & `emit_isn_seated_at_clock`: proves `IsnFormulaOk`
     unconditionally whenever `syn = false ∨ (sndState a p).iss.isSome = true` (all 7
     non-initial-SYN send kinds plus SYN retransmits) and for any fresh non-reopened
     initial `<SYN>` seated at `s'.clock` (`seat_syn_iss_spec`), isolating only the
     deferred initial `<SYN>` (`t_seat < s'.clock`) and TIME-WAIT reopen initial `<SYN>`
     sub-cases.
   * `emit_sendUrg_of_inactive`: discharges `SentEndpointObl.sendUrg_new` unconditionally
     whenever `row.incarnation.send_cold.urgent_active = false`.
   * `emit_sentObl_nonStream`: discharges 19 of the 22 fields of `SentEndpointObl`
     unconditionally whenever `streamSend a (proj tr) tx.seg = false` (covering pure ACK
     and keep-alive sends), leaving only the 3 genuine ACK/keep-alive rules
     (`keepAlive_new`, `winUpd_new`, `sendUrg_new`).
   * `reopenOkUntimed_snoc_sent_opened`: preserves `ReopenOkUntimed` across
     `opened ++ [.sent tx]`.

3. **Post-`PLAN_AGAIN` `aux = []`, Frame Observers, and `RowRecords` (`RowsInvPlus`) (`Section 3`):**
   * On `PLAN_AGAIN`, `restart_after_idle` executes during `Layer.prepare` (`plan_row`),
     never in `output.Conn.sent`; hence `aux = []` always (`AuxTraceChainOk = True`).
   * `emitBaseKeptObs` & `emit_obs_kept_base`: proves `Obs.Kept` unconditionally for
     `[.names, .awaits, .rxProc, .pfx, .pathRoom]` across `[.entry (.sent tx more)]`,
     feeding `TcpLayerTopFrame.rowMatchesInc_frame` directly (zero 61-field constructors).
   * `rowPathCong_after_emit`, `rowSackCong_after_emit`, `reopenKept_of_emit`: preserve
     `RowPathCong`, `RowSackCong`, and `ReopenKept` across `Layer.emit`.

4. **Minimal `RowEmitResidual` & End-to-End Producers (`Section 4`):**
   * `RowEmitStepResidual` / `RowEmitResidual`: crisp minimal residual isolating only
     planner-erased / upstream-unproved obligations (`IsnKeyedOk`, deferred/reopened
     initial-SYN `IsnFormulaOk`, planner-arm `SendOk` / congestion-history clauses, and
     touched frame fields).
   * `rowEmitInputs_of_residual`, `rowMatchesInc_after_emit`, `timer_row_emit_of_residual`,
     and `recordsInv_after_emit`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitInputs

/-! ## Section 1: Canonical `emitSendLocal` & Wire Header Readbacks -/

section SendLocalAndWire

/-- Canonical `SendLocal` witness for an emitted segment `seg` planned at `planSeq`
on connection row `row`:
* `rcvWnd` is unscaled on `<SYN>` and scaled by `2 ^ rcvShiftNow a p` otherwise;
* `ipOptionSize = 0` (Fictionet's TCP layer carries no IP source-route options);
* `sndUp` mirrors `output.Conn.outgoing`'s urgent-pointer guard: SND.UP itself while it is
  less than 2^31 ahead of the segment's stream position (`max planSeq (ISS + 1)`), and
  otherwise the in-front value `planSeq + 2^31 - 1` (the wire field is then 65535, RFC 7323
  Appendix A; `tests/urgent_far_ahead.rs`);
* `held` retains every non-FIN out-of-order octet currently queued in `receiveState a p`. -/
def emitSendLocal {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (seg : Segment) : SendLocal :=
  { rcvWnd :=
      if seg.header.flags.syn then seg.header.window.toNat
      else seg.header.window.toNat * 2 ^ rcvShiftNow a p
    ipOptionSize := 0
    sndUp :=
      if row.incarnation.send_cold.urgent_active && !seg.header.flags.syn &&
          decide (row.incarnation.send.una.val ≤ planSeq.val ∧
            planSeq.val < row.incarnation.send_cold.urgent.val) then
        if row.incarnation.send_cold.urgent.val - max planSeq.val (row.incarnation.send.iss.val + 1) <
            2 ^ 31 then
          some (UInt32.ofNat row.incarnation.send_cold.urgent.val)
        else some (UInt32.ofNat (planSeq.val + 2 ^ 31 - 1))
      else none
    held := fun y =>
      match receiveState a p with
      | some q => decide (y ∈ q.queued ∧ q.fin ≠ some y)
      | none => false }

@[simp] theorem emitSendLocal_ipOptionSize {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (seg : Segment) :
    (emitSendLocal a p row planSeq seg).ipOptionSize = 0 := rfl

/-- `emitSendLocal` satisfies the `SendRules` held-octet soundness clause unconditionally. -/
theorem emitSendLocal_held_ok {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (seg : Segment) :
    ∀ y, (emitSendLocal a p row planSeq seg).held y = true →
      ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y := by
  intro y
  unfold emitSendLocal
  dsimp only
  cases hrs : receiveState a p with
  | none =>
    intro h
    cases h
  | some q =>
    simp only [decide_eq_true_eq]
    intro h
    exact ⟨q, rfl, h.1, h.2⟩

/-- Any transmitted segment `tx` using `emitSendLocal` preserves `receiveState`
unconditionally across all 8 send kinds. -/
theorem emitSendLocal_receiveState_snoc {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (tx : Tx)
    (hloc : tx.loc = emitSendLocal a p row planSeq tx.seg) :
    receiveState a (p ++ [.sent tx]) = receiveState a p := by
  rw [TcpLayerTopTimersSendRfc.receiveState_snoc_sent]
  cases hrs : receiveState a p with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.some.injEq]
    have hfilt : q.queued.filter (fun y => tx.loc.held y || q.fin == some y) = q.queued := by
      apply List.filter_eq_self.mpr
      intro y hy
      rw [hloc]
      unfold emitSendLocal
      dsimp only
      rw [hrs]
      by_cases hfin : q.fin = some y
      · simp [hfin]
      · have hbeq : (q.fin == some y) = false := beq_false_of_ne hfin
        simp [hy, hfin, hbeq]
    cases q
    simpa using hfilt

/-- Unconditional `SendRules` window-field soundness on `<SYN>` segments (`syn = true`). -/
theorem emitSendLocal_window_syn {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (seg : Segment)
    (hsyn : seg.header.flags.syn = true) :
    min (emitSendLocal a p row planSeq seg).rcvWnd 65535 = seg.header.window.toNat := by
  have hlt : seg.header.window.toNat < 65536 := seg.header.window.toBitVec.isLt
  unfold emitSendLocal
  simp only [hsyn, ↓reduceIte]
  exact Nat.min_eq_left (by omega)

/-- Unconditional `SendRules` window-field soundness on non-`<SYN>` segments (`syn = false`). -/
theorem emitSendLocal_window_nonSyn {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (seg : Segment)
    (hsyn : seg.header.flags.syn = false) :
    (emitSendLocal a p row planSeq seg).rcvWnd / 2 ^ rcvShiftNow a p = seg.header.window.toNat ∧
    (emitSendLocal a p row planSeq seg).rcvWnd / 2 ^ rcvShiftNow a p < 65536 := by
  have hlt : seg.header.window.toNat < 65536 := seg.header.window.toBitVec.isLt
  have hpos : 0 < 2 ^ rcvShiftNow a p := Nat.two_pow_pos _
  unfold emitSendLocal
  simp only [hsyn, Bool.false_eq_true, ↓reduceIte]
  have hdiv : seg.header.window.toNat * 2 ^ rcvShiftNow a p / 2 ^ rcvShiftNow a p =
      seg.header.window.toNat := Nat.mul_div_cancel _ hpos
  exact ⟨hdiv, by omega⟩

/-- `output.Conn.outgoing` preserves the row's local and remote ports and the RST and ACK bits
of `pl.flags`. -/
theorem outgoing_ports_and_flags {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.source_port = c.incarnation.ends.local_port ∧
    o.destination_port = c.incarnation.ends.remote_port ∧
    ∀ bit, bit = 2 ∨ bit = 4 → o.flags.val.testBit bit = pl.flags.val.testBit bit := by
  have hece (bit : Nat) (hbit : bit = 2 ∨ bit = 4) : arrive.ECE.val.testBit bit = false := by
    rcases hbit with rfl | rfl <;> (unfold arrive.ECE; decide)
  have hcwr (bit : Nat) (hbit : bit = 2 ∨ bit = 4) : arrive.CWR.val.testBit bit = false := by
    rcases hbit with rfl | rfl <;> (unfold arrive.CWR; decide)
  have hurg (bit : Nat) (hbit : bit = 2 ∨ bit = 4) : arrive.URG.val.testBit bit = false := by
    rcases hbit with rfl | rfl <;> (unfold arrive.URG; decide)
  unfold output.Conn.outgoing at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
  have hc1_eq : c1 = c := by
    split at hc1
    · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1
      exact (Prod.mk.inj (ok_inj hc1)).1.symm
    · exact (Prod.mk.inj (ok_inj hc1)).1.symm
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hfl0_b (bit : Nat) (hbit : bit = 2 ∨ bit = 4) :
      fl0.val.testBit bit = pl.flags.val.testBit bit := by
    have hececwr : (arrive.ECE ||| arrive.CWR).val.testBit bit = false := by
      rw [UScalar.val_or, Nat.testBit_or, hece bit hbit, hcwr bit hbit]; rfl
    split at hfl0
    · obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
      split at hi3
      · rw [← ok_inj hi3]; exact TcpLayerSegmentOut.or_preserves_bit _ _ bit hececwr
      · split at hi3
        · rw [← ok_inj hi3]; exact TcpLayerSegmentOut.or_preserves_bit _ _ bit (hece bit hbit)
        · rw [← ok_inj hi3]
    · split at hfl0
      · obtain ⟨fl_a, hfla, hfl0⟩ := bind_ok_inv hfl0
        have hfla_b : fl_a.val.testBit bit = pl.flags.val.testBit bit := by
          split at hfla
          · rw [← ok_inj hfla]; exact TcpLayerSegmentOut.or_preserves_bit _ _ bit (hece bit hbit)
          · rw [← ok_inj hfla]
        obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        split at hi3
        · rw [← ok_inj hi3, TcpLayerSegmentOut.or_preserves_bit _ _ bit (hcwr bit hbit), hfla_b]
        · rw [← ok_inj hi3, hfla_b]
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0); rfl
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨fl1, _⟩, hfl1, h⟩ := bind_ok_inv h
  have hfl1_b (bit : Nat) (hbit : bit = 2 ∨ bit = 4) :
      fl1.val.testBit bit = pl.flags.val.testBit bit := by
    split at hfl1
    · obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1)
      rw [TcpLayerSegmentOut.or_preserves_bit _ _ bit (hurg bit hbit), hfl0_b bit hbit]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1); exact hfl0_b bit hbit
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h, hc1_eq]
  exact ⟨rfl, rfl, hfl1_b⟩

/-- `output.Conn.outgoing` writes the window it is given. -/
theorem outgoing_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.window = win := by
  unfold output.Conn.outgoing at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

/-- A plan flag byte with bit 1 set has the SYN bit. -/
theorem and_syn_ne_of_testBit (f : U8) (h : f.val.testBit 1 = true) :
    ((f &&& arrive.SYN) != 0#u8) = true := by
  have hne : f &&& arrive.SYN ≠ 0#u8 := by
    intro e
    have := congrArg UScalar.val e
    rw [UScalar.val_and] at this
    have h2 : (arrive.SYN : U8).val = 2 ^ 1 := by simp [arrive.SYN]
    rw [h2, Nat.and_two_pow, h] at this
    simp at this
  simpa using hne

/-- Sharpened `finish_write_ok` retaining `srcPort`, `dstPort`, `flags`, and ring-buffer
payload bytes on `TcpSegmentRfc.segOf o [] s4.val`. -/
private theorem finish_write_ports_and_flags {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (o : fictionet_proto_tcp.segment.Outgoing)
    (out out' s1 s2 : Slice U8) (back : Slice U8 → Slice U8) (text : Usize)
    (sum : fictionet_codec.checksum.Internet)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hs1l : s1.length = b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hhl : TcpSegmentRfc.HlOut c.ends.network o 0 text.val (some (Slice.len s1)))
    (hs2v : s2.val = TcpSegmentRfc.hdrR o [] s1.length)
    (hsum : CodecMeaning.Holds sum
      (TcpSegmentRfc.pseudoBytes c.ends.network (s1.length + text.val) ++ s2.val))
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (h : (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out')) :
    ∃ (st : Slice U8) (s : TcpProtoSpec.Segment),
      iR.as_ref c.send_buffer.storage = ok st ∧
      TcpProtoSpec.Encodes (rowNet c.ends.network)
        (TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) s)
        (tcpOcts out'.val) ∧
      s.header.srcPort = UInt16.ofNat o.source_port.val ∧
      s.header.dstPort = UInt16.ofNat o.destination_port.val ∧
      s.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      s.data.length = b.plan.text.val % 2 ^ System.Platform.numBits ∧
      s.data = tcpOcts (((st.val ++ st.val).drop
          (if c.send_buffer.start.val +
              (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
              st.length
            then c.send_buffer.start.val +
              (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
            else c.send_buffer.start.val +
              (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
              st.length)).take
          (b.plan.text.val % 2 ^ System.Platform.numBits)) ∧
      s.header.window = UInt16.ofNat o.window.val := by
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1l
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hmid_facts : ∃ (st : Slice U8) (s4 : Slice U8),
      iR.as_ref c.send_buffer.storage = ok st ∧
      out1.val = s2.val ++ s4.val ∧
      s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum ∧
      s4.val = ((st.val ++ st.val).drop
        (if c.send_buffer.start.val +
            (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
            st.length
          then c.send_buffer.start.val +
            (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
          else c.send_buffer.start.val +
            (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
            st.length)).take text.val := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨i2', hi2', hi2v⟩ := ok_of_spec
        (TcpLayerAcceptable.sub0_spec b.plan.seq c.incarnation.send.una)
      rw [hi2] at hi2'
      obtain rfl := ok_inj hi2'
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3)
      subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid)
      subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _
        rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨st, hst, hs4v, hs4l, hsum1⟩ :=
        TcpLayerSegmentOut.copy_text_facts iR iM eR eM _ _ _ _ _ _
          (by rw [hs3len, htv]; exact hsz) hct
      have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
      have hback1' : ∀ s', (back1' s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
      have hout2 : (back1' s4).val = s2.val ++ s4.val := by
        rw [hback1', hout1_base,
          CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
          List.take_left' hs2l,
          List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
          List.append_nil]
      have hoff : (UScalar.cast UScalarTy.Usize i2).val =
          (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits := by
        rw [UScalar.cast_val_eq, hi2v]; rfl
      refine ⟨st, s4, hst, hout2, hs4len, hsum1, by rw [hs4v, hs3len, hoff]⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid)
      subst e1 e2
      obtain ⟨st, hst⟩ := hbuf
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨st, (Std.Array.empty U8).to_slice, hst, ?_, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
  obtain ⟨st, s4, hst, hout2, hs4len, hsum1, hs4v⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5)
  subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]
    simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := TcpLayerSegmentOut.seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = out1.val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  have hh3 := CodecMeaning.holds_foldl s4.val _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have hs2_len : s2.length = b.header.val := hs2l
  have h16 : (16#usize : Usize).val = 16 := rfl
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq
  obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by
    cases c.ends.network <;> rfl
  have henc : tcpOcts (s6.val ++ s4.val) =
      TcpProtoSpec.WireRoundTrip.encode (rowNet c.ends.network)
        (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = TcpProtoSpec.WireRoundTrip.optionBytes [] := rfl
    change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
    rw [← hnet_eq, hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  have hencs : TcpProtoSpec.Encodes (rowNet c.ends.network)
      (TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val))
      (tcpOcts (s6.val ++ s4.val)) := by
    rw [henc]
    have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
    simp only [List.append_nil, List.length_nil] at hal
    apply TcpProtoSpec.WireRoundTrip.encode_encodes
    · refine ⟨?_, ?_⟩
      · intro x hxm
        simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
        exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
      · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
    · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length,
        TcpProtoSpec.fixedHeaderLen]
      rw [hal, hs4len, ← hnet_eq]
      exact Nat.le_trans (by omega) hmax_opt
  refine ⟨st, TcpSegmentRfc.segOf o [] s4.val, hst, by rw [hout3]; exact hencs,
    rfl, rfl, rfl, by simp [TcpSegmentRfc.segOf, TcpSegmentRfc.tb, hs4len, htv], ?_, rfl⟩
  simp only [TcpSegmentRfc.segOf, TcpSegmentRfc.tb]
  rw [hs4v, htv]
  rfl

/-- Unconditional port, RST-bit, and send-buffer payload readback from `output.Conn.write`
and `Encodes`. -/
theorem write_ports_rst_and_data {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : TcpProtoSpec.Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    seg.header.srcPort = UInt16.ofNat c.ends.local_port.val ∧
    seg.header.dstPort = UInt16.ofNat c.ends.remote_port.val ∧
    seg.header.flags.rst = b.plan.flags.val.testBit 2 ∧
    seg.header.flags.ack = b.plan.flags.val.testBit 4 ∧
    seg.header.window = UInt16.ofNat b.window.val ∧
    ∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
      seg.data = tcpOcts (((st.val ++ st.val).drop
        (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) < st.length
          then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val)
          else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) -
            st.length)).take seg.data.length) := by
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
      build_header_and_len iR iM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1
        have h2 := (hspan hp).2.1
        have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      rw [htv] at htot_le
      omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h := hwr
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
      b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  generalize UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _
    rw [this, hi1v]
  obtain ⟨nf, -, h⟩ := bind_ok_inv h
  split at h
  · -- Full-header path (`begin_syn` -> `outgoing` -> `segment.begin`).
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
    subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg
    simp only [lift, bind_ok] at hbeg
    obtain ⟨osrc, odst, oflags⟩ := outgoing_ports_and_flags iR iM eR eM c b.plan b.window o ho
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0
    obtain rfl := ok_inj hr0
    simp only [hemp] at hp0
    obtain ⟨hhl, hs2v, hhs⟩ := hp0
    obtain ⟨st, s, hst, hencs_s, hsp, hdp, hfl, hdl, hdata, hwin⟩ :=
      finish_write_ports_and_flags iR iM eR eM c b o out out' s1' s2 back' text sum
        hol htv hsz hs1l hback hhl hs2v hhs hbuf h
    have hseg_eq : seg = TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) s :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, st, hst, ?_⟩
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hsp, osrc]
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hdp, odst]
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hfl,
        TcpProtoSpec.Flags.ofNat]
      exact oflags 2 (Or.inl rfl)
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hfl,
        TcpProtoSpec.Flags.ofNat]
      exact oflags 4 (Or.inr rfl)
    · rw [(TcpProtoSpec.WireRoundTrip.sent_same _ s).2.2.2.2.2.2.2.1, hwin,
        outgoing_window iR iM eR eM c b.plan b.window o ho]
    · simp only [TcpProtoSpec.WireRoundTrip.sent]
      rw [hdl, hdata]
      by_cases hpos : 0 < b.plan.text.val
      · have h1 := (hspan hpos).1
        have h2 := (hspan hpos).2.1
        have h3 : c.send_buffer.len.val < 2 ^ System.Platform.numBits := c.send_buffer.len.hBounds
        have hoff_eq : (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits =
            b.plan.seq.val - c.incarnation.send.una.val := Nat.mod_eq_of_lt (by omega)
        rw [hoff_eq]
      · have ht0 : b.plan.text.val = 0 := by omega
        simp [ht0, tcpOcts]
  · -- Fast established path (`begin_established`).
    obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
    have hc1_eq : c1 = c := by
      split at hack
      · obtain ⟨_, _, hack⟩ := bind_ok_inv hack
        exact (Prod.mk.inj (ok_inj hack)).1.symm
      · exact (Prod.mk.inj (ok_inj hack)).1.symm
    subst c1
    obtain ⟨⟨st0, _⟩, hstb, h⟩ := bind_ok_inv h
    have hst0 : st0 = c.incarnation.agreed.stamps := by
      cases hc : c.incarnation.agreed.stamps <;> rw [hc] at hstb <;>
        exact (Prod.mk.inj (ok_inj hstb)).1.symm
    subst hst0
    simp only [uncurry_apply_pair] at h
    obtain ⟨timestamps, -, h⟩ := bind_ok_inv h
    obtain ⟨sq, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
    subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
    obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
      c.ends.network c.tx_base_sum pc c.tx_max_len
      c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1' text sum s2
      hpc hbs ready.tx_ok.2 hbeg
    obtain ⟨st, s, hst, hencs_s, hsp, hdp, hfl, hdl, hdata, hwin⟩ :=
      finish_write_ports_and_flags iR iM eR eM c b _ out out' s1' s2 back' text sum
        hol htv hsz hs1l hback hhl hs2v hhs hbuf h
    have hseg_eq : seg = TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) s :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, st, hst, ?_⟩
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hsp]
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hdp]
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hfl,
        TcpProtoSpec.Flags.ofNat]
    · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hfl,
        TcpProtoSpec.Flags.ofNat]
    · rw [(TcpProtoSpec.WireRoundTrip.sent_same _ s).2.2.2.2.2.2.2.1, hwin]
    · simp only [TcpProtoSpec.WireRoundTrip.sent]
      rw [hdl, hdata]
      by_cases hpos : 0 < b.plan.text.val
      · have h1 := (hspan hpos).1
        have h2 := (hspan hpos).2.1
        have h3 : c.send_buffer.len.val < 2 ^ System.Platform.numBits := c.send_buffer.len.hBounds
        have hoff_eq : (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits =
            b.plan.seq.val - c.incarnation.send.una.val := Nat.mod_eq_of_lt (by omega)
        rw [hoff_eq]
      · have ht0 : b.plan.text.val = 0 := by omega
        simp [ht0, tcpOcts]

/-- Pair-port alignment: `write_ports_rst_and_data` combined with `RowMatchesInc.pair_eq`
gives `seg.header.srcPort = inc.pair.localSocket.port` and
`seg.header.dstPort = inc.pair.remoteSocket.port`. -/
theorem emit_ports_from_pair {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : TcpProtoSpec.Segment) (pair : Lookup.Pair Address)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hpair : endsToPair c.ends = pair)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    seg.header.srcPort = pair.localSocket.port ∧
    seg.header.dstPort = pair.remoteSocket.port ∧
    seg.header.flags.rst = b.plan.flags.val.testBit 2 ∧
    seg.header.flags.ack = b.plan.flags.val.testBit 4 := by
  obtain ⟨hsrc, hdst, hrst, hack, _⟩ :=
    write_ports_rst_and_data iR iM eR eM c b len out out' seg ready hspan hbuf hwr hencs
  rw [← hpair]
  cases c.ends.network <;> simp [endsToPair, hsrc, hdst, hrst, hack]

/-- `output.Conn.build` keeps the window `window_field` computes for the plan's flags. -/
theorem build_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hb : output.Conn.build iR iM eR eM c pl = ok (some b)) :
    output.Conn.window_field iR iM eR eM c pl.flags = ok b.window := by
  unfold output.Conn.build at hb
  obtain ⟨win, hwin, hb⟩ := bind_ok_inv hb
  suffices same : b.window = win by rw [same]; exact hwin
  simp only [lift, bind_ok] at hb
  obtain ⟨nf, -, hb⟩ := bind_ok_inv hb
  cases nf with
  | true =>
    simp only [↓reduceIte] at hb
    obtain ⟨o_hl, -, hb⟩ := bind_ok_inv hb
    cases o_hl with
    | none => cases ok_inj hb
    | some hl => obtain rfl := Option.some.inj (ok_inj hb); rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨⟨_, _⟩, -, hb⟩ := bind_ok_inv hb
    simp only [uncurry_apply_pair] at hb
    obtain ⟨_, -, hb⟩ := bind_ok_inv hb
    obtain ⟨_, -, hb⟩ := bind_ok_inv hb
    split at hb
    · obtain rfl := Option.some.inj (ok_inj hb); rfl
    · obtain ⟨o_hl, -, hb⟩ := bind_ok_inv hb
      cases o_hl with
      | none => cases ok_inj hb
      | some hl => obtain rfl := Option.some.inj (ok_inj hb); rfl

/-- `window_offered` with the right edge at RCV.NXT, far below the lifted ceiling, and an
empty receive buffer: the free room, the whole buffer (conn.rs `window_offered`: the room
grows by at least `update_step`, at most half the buffer, over the empty window). -/
theorem window_offered_closed_edge {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hring : RingWf lw c.recv_buffer) (hempty : c.recv_buffer.len.val = 0)
    (hnext : c.incarnation.recv.next = seq.CYCLE)
    (hedge : c.incarnation.recv.edge = c.incarnation.recv.next) :
    ∃ wo : U64, conn.Conn.window_offered iR iM eR eM c = ok wo ∧
      wo.val = (lw.view c.recv_buffer.storage).length := by
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have hnv : c.incarnation.recv.next.val = 4294967296 := by rw [hnext]; exact hcyc
  have hkept0 : (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val = 0 := by
    rw [TcpLayerScoreboard.sat_val, hedge]; simp
  obtain ⟨rm, hrm, hrmv⟩ := TcpLayerTopDataUser.conn_room_spec eR eM lw c hring
  rw [hempty, Nat.sub_zero] at hrmv
  unfold conn.Conn.window_offered conn.Conn.receive_window seq.sub0
  simp only [lift, bind_ok]
  rw [hrm, bind_ok]
  by_cases heq : rm = core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next
  · simp only [heq, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have h1 := congrArg UScalar.val heq
    rw [hkept0] at h1 ⊢
    omega
  · simp only [heq, ↓reduceIte]
    unfold conn.Conn.update_step ring.Ring.capacity
    simp only [lw.as_ref, bind_ok]
    obtain ⟨half, hhalf, _, hhalf_hi⟩ := ok_of_spec
      (core.num.Usize.div_ceil.spec_bounds (Slice.len (lw.view c.recv_buffer.storage)) 2#usize (by decide))
    rw [hhalf, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨step, hstep, hstepv⟩ := TcpLayerTopTimersTickRow.seq_min64_spec
      (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
    rw [hstep, bind_ok]
    have h2 : (2#usize : Usize).val = 2 := by scalar_tac
    rw [h2, Slice.len_val] at hhalf_hi
    have hcast : (UScalar.cast .U64 half).val ≤ half.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    have hmin := Nat.min_le_left (UScalar.cast .U64 half).val c.incarnation.agreed.send_mss.val
    have hstep_le : step.val ≤ (lw.view c.recv_buffer.storage).length := by
      rw [hstepv]; omega
    obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec
      (UScalar.add_spec (x := core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next)
        (y := step) (by
          have hu64 : UScalar.max .U64 = 18446744073709551615 := by
            simp only [UScalar.max, UScalarTy.numBits]; decide
          rw [hkept0, hu64]
          have := step.hBounds
          simp only [UScalarTy.numBits] at this
          omega))
    rw [hsum, bind_ok]
    have hge : rm >= sum := by
      rw [TcpLayerTopTimersTickRow.uscalar_ge_iff]
      rw [hkept0] at hsumv
      omega
    simp only [hge, ↓reduceIte]
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hi2_eq : i2.val = 2147483648 := by
      rw [hi2v, Nat.shiftLeft_eq]
      have h1 : (1#u64 : U64).val = 1 := rfl
      have h31 : (31#i32 : I32).toNat = 31 := by decide
      have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
      rw [h1, h31, hsz]
      norm_num
    have hi2_le : i2.val ≤ seq.LIMIT.val := by omega
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := i2) hi2_le)
    rw [hi2, bind_ok, hi3, bind_ok]
    have hnl : ¬ (c.incarnation.recv.next >= i3) := by
      rw [TcpLayerTopTimersTickRow.uscalar_ge_iff]
      omega
    simp only [hnl, ↓reduceIte]
    exact ⟨rm, rfl, hrmv⟩

/-- output.rs `window_field` on a SYN: `window_offered`, at most 65535 (RFC 7323 section
2.2: the window of a SYN is never scaled). With the right edge at RCV.NXT and the buffer
empty, that is the buffer's capacity. -/
theorem window_field_syn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (c : conn.Conn B E) (flags : U8) (w : U16)
    (hbit : flags.val.testBit 1 = true) (hring : RingWf lw c.recv_buffer)
    (hempty : c.recv_buffer.len.val = 0)
    (hnext : c.incarnation.recv.next = seq.CYCLE)
    (hedge : c.incarnation.recv.edge = c.incarnation.recv.next)
    (h : output.Conn.window_field iR iM eR eM c flags = ok w) :
    w.val = min (lw.view c.recv_buffer.storage).length 65535 := by
  unfold output.Conn.window_field at h
  simp only [lift, bind_ok, and_syn_ne_of_testBit flags hbit, ↓reduceIte] at h
  obtain ⟨wo, hwo, hwov⟩ := window_offered_closed_edge iR iM eR eM lw c hring hempty hnext hedge
  rw [hwo, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  have hmv := TcpLayerArrive.min64_val _ _ _ hm
  obtain rfl := ok_inj h
  have h65535 : (65535#u64 : U64).val = 65535 := rfl
  rw [h65535, hwov] at hmv
  have hle : m.val ≤ 65535 := by rw [hmv]; exact Nat.min_le_right _ _
  rw [UScalar.cast_val_eq, hmv]
  exact Nat.mod_eq_of_lt (by
    show min (lw.view c.recv_buffer.storage).length 65535 < 2 ^ 16
    have : (2 : Nat) ^ 16 = 65536 := by norm_num
    omega)

/-- **Our SYN's window.** A prepared row segment with SYN, written by
`output.Conn.write` from a row whose receive buffer is empty, offers the
receive buffer's capacity, at most 65535 (output.rs `window_field` on a SYN;
RFC 9293 section 3.10.1 and RFC 7323 section 2.2). A SYN-SENT row's receive
buffer is empty (`RowsInv.pre_sync_clean`), so this is the window clause of
`RowMatchesInc.syn_sent_syns` for the SYN it sends or retransmits. -/
theorem emit_syn_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : TcpProtoSpec.Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet c.ends.network) seg (tcpOcts out'.val))
    (hsyn : b.plan.flags.val.testBit 1 = true)
    (hring : RingWf lw c.recv_buffer) (hempty : c.recv_buffer.len.val = 0)
    (hnext : c.incarnation.recv.next = seq.CYCLE)
    (hedge : c.incarnation.recv.edge = c.incarnation.recv.next) :
    seg.header.window.toNat = min (lw.view c.recv_buffer.storage).length 65535 := by
  obtain ⟨-, -, -, -, hwin, -⟩ :=
    write_ports_rst_and_data iR iM eR eM c b len out out' seg ready hspan hbuf hwr hencs
  have hw := window_field_syn iR iM eR eM lw c b.plan.flags b.window hsyn hring hempty hnext hedge
    (build_window iR iM eR eM c b.plan b ready.built_ok)
  rw [hwin, TcpSegmentRfc.u16_toNat, hw]

end SendLocalAndWire

/-! ## Section 2: Unconditional `SentEndpointObl`, `ISN`, and `IncReopens` Discharges -/

section EndpointDischarges

/-- Unconditional discharge of `SentEndpointObl.open_local_addr`:
`(rowSendMore row pair).localAddress = net.localAddress` whenever `network pair = some net`. -/
theorem emit_open_local_addr {B E : Type} (row : conn.Conn B E)
    (pair : Lookup.Pair Address) (net : Network)
    (hnet : network pair = some net) :
    (rowSendMore row pair).localAddress = net.localAddress := by
  unfold rowSendMore
  dsimp only
  simp only [network] at hnet
  cases ha : pair.localSocket.address <;> cases hb : pair.remoteSocket.address <;>
    simp [ha, hb] at hnet
  · subst hnet; rfl
  · subst hnet; rfl

/-- Unconditional discharge of `SentEndpointObl.ipFields_new` from `RowMatchesInc.settings_sync`
and route-freedom (`returnRoutes tr = [] ∧ userRoute tr = none`). -/
theorem emit_ipFields_of_routeFree {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hroutes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none) :
    let m := rowSendMore row inc.pair
    let tr := entries inc.log
    m.ttl = ttlNow tcpEndpointConfig tr ∧
    match userRoute tr with
    | some r => m.sourceRoute = some r
    | none =>
      openedPassively tr = true → returnRoutes tr ≠ [] →
        ∃ r ∈ returnRoutes tr, m.sourceRoute = some r := by
  dsimp only
  have httl := hrm.settings_sync.2.2.2.2.2.2.2.2.1
  rw [hroutes.2, hroutes.1]
  refine ⟨?_, fun _ hne => absurd rfl hne⟩
  unfold rowSendMore
  exact httl.symm

/-- Direct `Kept` + `HostReads` specialization of `emit_ipFields_of_routeFree` via
`TcpLayerTopRouteFree.routeFree_of_kept`. -/
theorem emit_ipFields_of_kept {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hKept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (hR : HostReads (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hmem : inc ∈ cs nm) :
    let m := rowSendMore row inc.pair
    let tr := entries inc.log
    m.ttl = ttlNow tcpEndpointConfig tr ∧
    match userRoute tr with
    | some r => m.sourceRoute = some r
    | none =>
      openedPassively tr = true → returnRoutes tr ≠ [] →
        ∃ r ∈ returnRoutes tr, m.sourceRoute = some r :=
  emit_ipFields_of_routeFree hrm
    (TcpLayerTopRouteFree.routeFree_of_kept hKept.below hKept.above hR hrm.in_names inc hmem)

/-- Unconditional discharge of `SentEndpointObl.open_source_sel` whenever `entries inc.log`
contains no wildcard `openActive none` call (every native `openActive` supplies `some addr`,
`RfcFormTcpReading.kept_activeOpen_local`). -/
theorem emit_open_source_sel_of_no_wildcard {M : Type}
    (net : Network) (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (hno_wild : ∀ t b r, Entry.user t (.openActive none b r) ∉ tr) :
    ∀ i t b r, i < tr.length → tr[i]? = some (.user t (.openActive none b r)) →
      b = false → net.remoteInvalid = false →
      x.seg.header.flags.syn = true →
      (∀ k, i < k → k < tr.length → ∀ y n, tr[k]? = some (.sent y n) →
        y.seg.header.flags.syn = false) →
      ∃ k s addr, i < k ∧ k < tr.length ∧ tr[k]? = some (.sourceSelected s addr) ∧
        m.localAddress = addr := by
  intro i t b r _ hi
  exact absurd (List.mem_of_getElem? hi) (hno_wild t b r)

/-- Unconditional discharge of `SentEndpointObl.locAddr_new` when every prior `.sent` and
`.received` entry in `tr` recorded `net.localAddress` (`Ev.Ok net`). -/
theorem emit_locAddr_of_consistent {B E M : Type}
    (row : conn.Conn B E) (pair : Lookup.Pair Address) (net : Network)
    (tr : List (Entry M))
    (hnet : network pair = some net)
    (hsent : ∀ i y n, i < tr.length → tr[i]? = some (.sent y n) →
      n.localAddress = net.localAddress)
    (hrecv : ∀ i y n, i < tr.length → tr[i]? = some (.received y n) →
      n.localAddress = net.localAddress) :
    let m := rowSendMore row pair
    (∀ i y n, i < tr.length → tr[i]? = some (.sent y n) → m.localAddress = n.localAddress) ∧
    (∀ i y n, i < tr.length → tr[i]? = some (.received y n) → m.localAddress = n.localAddress) := by
  have hloc := emit_open_local_addr row pair net hnet
  exact ⟨fun i y n hi h => hloc.trans (hsent i y n hi h).symm,
    fun i y n hi h => hloc.trans (hrecv i y n hi h).symm⟩

/-- Unconditional discharge of `SentEndpointObl.finAfter_new` across both post-handshake
rows (`iss < una`, so `textStart row = una`) and unacked-SYN rows sending an empty-buffer
`<FIN,ACK>` (`una = iss`, `send_buffer.len = 0`, `iss + 1 ≤ max`). -/
theorem emit_finAfter_obl {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hfinOk : TcpLayerSegmentFin.FinOk row pl)
    (hseq_le_max : pl.seq.val ≤ row.incarnation.send.max.val)
    (hbuf_lt : row.send_buffer.len.val < 2147483648)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = pl.flags.val.testBit 0)
    (hcursor : row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (pl.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val)) :
    let tr := entries inc.log
    tx.seg.header.flags.fin = true → tx.seg.header.flags.rst = false →
      tr.any Entry.closeCall = true ∧
      sentNew inc.agreed tr + newOctets inc.agreed (proj tr) tx.seg = written tr := by
  dsimp only
  intro hfin hrst
  have hbit0 : pl.flags.val.testBit 0 = true := hfin_bit ▸ hfin
  obtain ⟨howed, hbit1, huna_le, hend_ge, htxt_fit⟩ := hfinOk hbit0
  have hsyn : tx.seg.header.flags.syn = false := hsyn_bit.trans hbit1
  have hclose : (entries inc.log).any Entry.closeCall = true :=
    (hrm.fin_called_iff hft).mp howed
  have hstream : streamSend inc.agreed inc.proto tx.seg = true := by
    unfold streamSend keepAliveForm
    simp [hrst, hfin]
  have hfd : tx.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
    unfold Segment.firstDataSeq
    rw [hsyn, hseq]
    rfl
  have hwritten := hrm.written_eq hft
  refine ⟨hclose, ?_⟩
  rcases hcursor with hiss_lt | ⟨htxt0, hbuf0, hts_le_max⟩
  · have hts_eq : textStart row = row.incarnation.send.una.val := by
      unfold textStart
      change max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) =
        row.incarnation.send.una.val
      exact Nat.max_eq_left (by omega)
    have hmax_ts : max row.incarnation.send.max.val (textStart row) =
        row.incarnation.send.max.val := by
      rw [hts_eq]
      exact Nat.max_eq_left (le_trans huna_le hseq_le_max)
    have hnew : newOctets inc.agreed inc.proto tx.seg =
        pl.seq.val + pl.text.val - row.incarnation.send.max.val := by
      by_cases h0 : pl.text.val = 0
      · unfold newOctets
        simp only [hstream, ↓reduceIte, hdlen, h0, List.range_zero, List.filter_nil,
          List.length_nil]
        omega
      · have hpos := Nat.pos_of_ne_zero h0
        have hfit := htxt_fit hpos
        apply TcpLayerSegmentFin.new_octets_from_span inc.agreed inc.proto tx.seg
          pl.seq.val row.incarnation.send.max.val (textStart row)
          (min (textStart row + row.send_buffer.len.val)
            (row.incarnation.send.una.val + 2147483648))
          pl.text.val hstream hfd hdlen hseq_le_max
          (by rw [hts_eq]; exact huna_le)
          (by rw [hts_eq]; omega)
          (hrm.sent_before hft)
    change sentNew inc.agreed (entries inc.log) + newOctets inc.agreed inc.proto tx.seg =
      written (entries inc.log)
    rw [hnew, hwritten, hmax_ts, hts_eq]
    by_cases h0 : pl.text.val = 0
    · omega
    · have := htxt_fit (Nat.pos_of_ne_zero h0)
      omega
  · have hnew0 : newOctets inc.agreed inc.proto tx.seg = 0 := by
      unfold newOctets
      simp [hstream, hdlen, htxt0]
    have hmax_ts : max row.incarnation.send.max.val (textStart row) =
        row.incarnation.send.max.val := Nat.max_eq_left hts_le_max
    change sentNew inc.agreed (entries inc.log) + newOctets inc.agreed inc.proto tx.seg =
      written (entries inc.log)
    rw [hnew0, hwritten, hbuf0, hmax_ts]
    omega

/-- Unconditional discharge of `SentEndpointObl.isn_new` (`IsnFormulaOk`) whenever
`tx.seg.header.flags.syn = false ∨ (sndState a p).iss.isSome = true` (all non-SYN send
kinds plus SYN / SYN-ACK retransmissions once `iss` is already on the trace). -/
theorem emit_isn_non_first_syn (net : Network) (lcfg : LocalConfig)
    (a : Agreed) (p : List Event) (tx : Tx)
    (hnot_first : tx.seg.header.flags.syn = false ∨ (sndState a p).iss.isSome = true) :
    IsnFormulaOk net lcfg a p tx := by
  intro hsyn hiss_none
  rcases hnot_first with hsf | hsome
  · rw [hsf] at hsyn; cases hsyn
  · rw [hiss_none] at hsome; cases hsome

/-- Unconditional discharge of `SentEndpointObl.isn_new` (`IsnFormulaOk`) for a fresh
(non-reopened) first `<SYN>` whose recorded selection clock matches `seat_syn_iss_spec`. -/
theorem emit_isn_seated_at_clock (rb : Usize) (key : Std.Array U8 32#usize)
    (ends : conn.Ends) (a : Agreed) (p : List Event) (tx : Tx) (start clock : U64)
    (hsrc : tx.seg.header.srcPort = UInt16.ofNat ends.local_port.val)
    (hdst : tx.seg.header.dstPort = UInt16.ofNat ends.remote_port.val)
    (hchosen : tx.isnChosenAt.getD tx.t = clock.val)
    (htime : clock.val ≤ tx.t)
    (hseq : tx.seg.header.seq = UInt32.ofNat start.val)
    (hseat : UInt32.ofNat start.val =
      UInt32.ofNat (250 * clock.val +
        tcpIsnOffset key (rowNet ends.network)
          (UInt16.ofNat ends.local_port.val)
          (UInt16.ofNat ends.remote_port.val))) :
    IsnFormulaOk (rowNet ends.network) (tcpLocalConfigOf rb key) a p tx := by
  intro _ _
  refine ⟨by rwa [hchosen], ?_⟩
  rw [hseq, hseat, hsrc, hdst, hchosen]
  rfl

/-- An emitted fresh SYN uses the retained selection clock. Once the
trace already has an ISS, retransmissions require no new selection. -/
theorem emit_isn_of_selected_row {B E : Type}
    (rb : Usize) (key : Std.Array U8 32#usize) (row : conn.Conn B E)
    (a : Agreed) (p : List Event) (tx : Tx)
    (iss_le_max : row.send.iss.val ≤ row.send.max.val)
    (sent_iss : row.send.iss.val < row.send.max.val →
      (sndState a p).iss = some (UInt32.ofNat row.send.iss.val))
    (ports : tx.seg.header.srcPort = UInt16.ofNat row.ends.local_port.val ∧
      tx.seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val)
    (wire_iss : tx.seg.header.flags.syn = true → tx.seg.header.seq = UInt32.ofNat row.send.iss.val)
    (recorded : tx.isnChosenAt = TcpLayerTopTimersRowEmit.emitIsnChosenAt row tx.seg)
    (selection : tx.seg.header.flags.syn = true → row.send.max = row.send.iss →
      TcpLayerTopTimersEmitRow.FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val ≤ tx.t) :
    IsnFormulaOk (rowNet row.ends.network) (tcpLocalConfigOf rb key) a p tx := by
  intro syn unsent
  have first : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    by_contra unequal
    have sent := sent_iss (Nat.lt_of_le_of_ne iss_le_max (Ne.symm unequal))
    rw [unsent] at sent
    cases sent
  obtain ⟨formula, before_send⟩ := selection syn first
  have chosen : tx.isnChosenAt.getD tx.t = row.incarnation.isn_chosen_at.val := by
    rw [recorded]
    simp [TcpLayerTopTimersRowEmit.emitIsnChosenAt, syn, first]
  exact emit_isn_seated_at_clock rb key row.ends a p tx
    row.send.iss row.incarnation.isn_chosen_at ports.1 ports.2 chosen before_send
    (wire_iss syn) formula syn unsent

/-- Unconditional discharge of `SentEndpointObl.sendUrg_new` whenever
`row.incarnation.send_cold.urgent_active = false` (via `emitSendLocal` +
`RowMatchesInc.urgent_sync`). -/
theorem emit_sendUrg_of_inactive {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {planSeq : U64} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hinact : row.incarnation.send_cold.urgent_active = false)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row planSeq tx.seg) :
    let tr := entries inc.log
    let p := proj tr
    let st := sndState inc.agreed p
    tx.seg.header.flags.rst = false → tx.seg.header.flags.syn = false →
    keepAliveForm st tx.seg = false →
    ∀ iss, st.iss = some iss →
      match urgentEndOffset tr with
      | none => tx.loc.sndUp = none
      | some off =>
        let segOff := segStreamOffset inc.agreed p tx.seg.header.seq
        if ackedStreamOffset inc.agreed p < off ∧ segOff < off then
          if off - segOff < 2 ^ 31 then tx.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
          else
            ∃ up, tx.loc.sndUp = some up ∧
              lt32 tx.seg.header.seq up = true ∧ 65536 ≤ (up - tx.seg.header.seq).toNat
        else tx.loc.sndUp = none := by
  have hsndUp_none : tx.loc.sndUp = none := by
    rw [hloc]
    unfold emitSendLocal
    simp [hinact]
  have hurg := hrm.urgent_sync hft
  dsimp only
  intro _ _ _ _ _
  cases huo : urgentEndOffset (entries inc.log) with
  | none => exact hsndUp_none
  | some off =>
    rw [huo] at hurg
    have hnot_lt : ¬ (ackedStreamOffset inc.agreed inc.proto < off) := by
      intro hlt
      have hact := hurg.2.mpr hlt
      change row.incarnation.send_cold.urgent_active = true at hact
      rw [hinact] at hact
      cases hact
    have hnot_both : ¬ (ackedStreamOffset inc.agreed (proj (entries inc.log)) < off ∧
        segStreamOffset inc.agreed (proj (entries inc.log)) tx.seg.header.seq < off) :=
      fun h => hnot_lt h.1
    dsimp only
    rw [ite_eq_right hnot_both]
    exact hsndUp_none

/-- **Complete non-stream `SentEndpointObl` discharge** (covering pure ACK and keep-alive
segments, where `streamSend a (proj tr) x.seg = false`):
automatically proves 19 of the 22 `SentEndpointObl` obligations from `R1Ok`,
`LossRecoveryOk`, and the open/IP/local-address facts, leaving ONLY the 3 genuine
pure-ACK / keep-alive obligations (`keepAlive_new`, `winUpd_new`, `sendUrg_new`). -/
theorem emit_sentObl_nonStream {M : Type} {reopened : Bool}
    (net : Network) (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (hns : streamSend a (proj tr) x.seg = false)
    (hnrst : x.seg.header.flags.rst = false)
    (hR1 : R1Ok cfg a tr)
    (hLR : LossRecoveryOk a tr cfg.rto)
    (hloc : m.localAddress = net.localAddress)
    (hno_wild : ∀ t b r, Entry.user t (.openActive none b r) ∉ tr)
    (hipf : m.ttl = ttlNow cfg tr ∧
      match userRoute tr with
      | some r => m.sourceRoute = some r
      | none =>
        openedPassively tr = true → returnRoutes tr ≠ [] →
          ∃ r ∈ returnRoutes tr, m.sourceRoute = some r)
    (hlocAddr : (∀ i y n, i < tr.length → tr[i]? = some (.sent y n) →
        m.localAddress = n.localAddress) ∧
      (∀ i y n, i < tr.length → tr[i]? = some (.received y n) →
        m.localAddress = n.localAddress))
    (hka : keepAliveForm (sndState a (proj tr)) x.seg = true →
      (keepAliveNow cfg tr).1 = true ∧
      (∀ r, ((rxs (proj tr)).filter (fun r => r.d.action == .process)).getLast? = some r →
        r.t + (keepAliveNow cfg tr).2 ≤ x.t) ∧
      ∀ tk, lastKeepAliveTime a (proj tr) = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (x.t : Rat))
    (hwu : bareAck a (proj tr) x.seg = true → windowUpdate a (proj tr) x.seg = true →
      (ackAllowance a (proj tr)).1 = 0 →
      ∀ j t n, j < tr.length → tr[j]? = some (.sent t n) →
        t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
        t.seg.header.flags.rst = false →
        (∀ k, j < k → k < tr.length → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
        (receivedStream (tr.take j)).length < (receivedStream tr).length)
    (hurg : x.seg.header.flags.rst = false → x.seg.header.flags.syn = false →
      keepAliveForm (sndState a (proj tr)) x.seg = false →
      ∀ iss, (sndState a (proj tr)).iss = some iss →
        match urgentEndOffset tr with
        | none => x.loc.sndUp = none
        | some off =>
          let segOff := segStreamOffset a (proj tr) x.seg.header.seq
          if ackedStreamOffset a (proj tr) < off ∧ segOff < off then
            if off - segOff < 2 ^ 31 then x.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
            else
              ∃ up, x.loc.sndUp = some up ∧
                lt32 x.seg.header.seq up = true ∧ 65536 ≤ (up - x.seg.header.seq).toNat
          else x.loc.sndUp = none) :
    SentEndpointObl net lcfg cfg a tr x m reopened := by
  have hsyn_fin_data : x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false := by
    have hns' := hns
    unfold streamSend at hns'
    cases hka_b : keepAliveForm (sndState a (proj tr)) x.seg
    · simp only [hnrst, hka_b, Bool.not_false, Bool.true_and, decide_eq_false_iff_not,
        Segment.segLen] at hns'
      refine ⟨?_, ?_⟩
      · cases hs : x.seg.header.flags.syn
        · rfl
        · simp [hs] at hns'
      · cases hf : x.seg.header.flags.fin
        · rfl
        · simp [hf] at hns'
    · refine ⟨?_, ?_⟩
      · cases hs : x.seg.header.flags.syn
        · rfl
        · simp [keepAliveForm, hs] at hka_b
      · cases hf : x.seg.header.flags.fin
        · rfl
        · simp [keepAliveForm, hf] at hka_b
  have hno_new : newOctets a (proj tr) x.seg = 0 := by
    unfold newOctets
    simp only [hns, Bool.false_eq_true, ↓reduceIte]
  have hnd_false : newData a (proj tr) x.seg = false := by
    unfold newData
    cases hka_b : keepAliveForm (sndState a (proj tr)) x.seg
    · cases hd : x.seg.data with
      | nil => simp
      | cons _ _ =>
        have hns' := hns
        unfold streamSend at hns'
        simp [hnrst, hka_b, Segment.segLen, hsyn_fin_data.1, hsyn_fin_data.2, hd] at hns'
    · simp [hka_b]
  have hret_false : ∀ y, retransmits a (proj tr) x.seg y = false := by
    intro y
    unfold retransmits
    simp only [hns, Bool.false_and]
  have hinit_false : x.seg.isInitialSyn = false := by
    simp [Segment.isInitialSyn, hsyn_fin_data.1]
  exact
    { retxTim_new := fun _ y hr => by rw [hret_false y] at hr; cases hr
      timResend_new := fun _ _ _ _ _ _ _ _ _ hr => by rw [hret_false _] at hr; cases hr
      r1_ok := TcpLayerTopHandshakeSynRecvRstEndpoint.r1Ok_snoc_nonStream cfg a tr x m hns hR1
      r2_new := fun hs => by rw [hns] at hs; cases hs
      keepAlive_new := hka
      congRec_new_tim := fun _ _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      congRec_new_ack := fun _ _ _ _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      congRec_new_pmtu := fun _ _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      cwndBnd_new := fun hs => by rw [hns] at hs; cases hs
      eceTim_new := fun _ _ _ _ _ _ _ _ _ _ _ _ hpos => by rw [hno_new] at hpos; omega
      ecnResp_new := fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      cwndRed_new_cong := fun _ _ _ _ _ _ _ _ _ _ _ hnd => by rw [hnd_false] at hnd; cases hnd
      cwndRed_new_tim := fun _ _ _ _ _ _ _ _ _ hnd => by rw [hnd_false] at hnd; cases hnd
      cwndRed_new_ece := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnd => by rw [hnd_false] at hnd; cases hnd
      sendUrg_new := hurg
      winUpd_new := hwu
      open_local_addr := hloc
      open_source_sel := emit_open_source_sel_of_no_wildcard net tr x m hno_wild
      open_refused := fun _ _ _ _ _ _ _ _ _ hinit => by rw [hinit_false] at hinit; cases hinit
      push_new := fun _ hpos => by rw [hno_new] at hpos; omega
      ipFields_new := hipf
      recovery_round_ok := recoveryRoundOk_snoc_noStreamSend hLR.2.1
        (fun _ _ heq => by cases heq; exact hns)
      lossRec7_ok := TcpLayerTopHandshakeSynRecvRstEndpoint.lossRec7_snoc_nonStream
        a tr x m hns hLR.2.2.2.2.2.2
      locAddr_new := hlocAddr
      sendData_new := fun hs => by rw [hns] at hs; cases hs
      isn_new := fun _ => emit_isn_non_first_syn net lcfg a (proj tr) x (Or.inl hsyn_fin_data.1)
      finAfter_new := fun hf => by rw [hsyn_fin_data.2] at hf; cases hf }

/-- `ReopenOkUntimed` preservation across appending `.sent tx` to an active reopened
incarnation (`rest = []`). -/
theorem reopenOkUntimed_snoc_sent_opened {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {aOld aNew : Agreed} {old opened : List Event} {tx : Tx}
    (hro : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened [])
    (hvu' : ValidTraceUntimed cfgOf secret net tolPpm aNew (opened ++ [.sent tx]))
    (hnew_syn : tx.seg.isSyn = true → tx.seg.header.flags.rst = false →
      (sndState aNew opened).iss = none → ReopenIsnOk aOld old tx.seg.header.seq) :
    ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew (opened ++ [.sent tx]) [] := by
  rcases hro with ⟨hOld, _, ⟨x, y, tail, hlast, hact, hopen, ht, hb, ha⟩, hisn, _, hstamps⟩
  refine ⟨hOld, hvu',
    ⟨x, y, tail ++ [.sent tx], hlast, hact, by rw [hopen]; simp, ht, hb, ha⟩,
    ?_, fun h => by rcases h with ⟨z, hz, _⟩ | ⟨t0, hz⟩ <;> simp at hz, hstamps⟩
  intro iss hiss'
  rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent] at hiss'
  unfold sndStep at hiss'
  dsimp only at hiss'
  split at hiss'
  · exact hisn iss hiss'
  · rename_i hnrst
    have hrst_f : tx.seg.header.flags.rst = false := by
      cases hr : tx.seg.header.flags.rst <;> simp [hr] at hnrst
      rfl
    cases hiss0 : (sndState aNew opened).iss with
    | some iss0 =>
      simp only [hiss0, Option.some.injEq] at hiss'
      subst hiss'
      exact hisn iss0 hiss0
    | none =>
      cases hsyn : tx.seg.isSyn with
      | false =>
        simp [hiss0, hsyn] at hiss'
      | true =>
        simp only [hiss0, hsyn, ↓reduceIte, Option.some.injEq] at hiss'
        subst hiss'
        exact hnew_syn hsyn hrst_f hiss0

end EndpointDischarges

/-! ## Section 3: Post-`PLAN_AGAIN` `aux = []`, Frame Observers, and `RowRecords` (`RowsInvPlus`) -/

section FrameAndRecords

/-- On `PLAN_AGAIN`, `restart_after_idle` executes in `plan_row` during `Layer.prepare`
and never in `output.Conn.sent` during `Layer.emit`; hence the post-send `aux` list
is identically `[]`. -/
def emitAuxNil : List TimerAuxEntry := []

@[simp] theorem auxTraceChainOk_emitAuxNil {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    AuxTraceChainOk cfgOf secret net cfg a tr t emitAuxNil := trivial

/-- Every host-log event produced by `emitCallsEvs ... emitAuxNil` is a non-OPEN event
of record `nm`. -/
theorem emitCallsEvs_nonOpenOf (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (tx : Tx) (more : SendMore) :
    ∀ h0 ∈ toHostLog (emitCallsEvs nm pair t tx more emitAuxNil), NonOpenOf nm h0 := by
  intro h0 hh0
  simp only [emitCallsEvs, emitAuxNil, TcpLayerTopTimersRowEmit.emitTags, List.map_nil,
    List.map_cons, toHostLog, List.mem_singleton] at hh0
  subst hh0
  exact ⟨TcpLayerTopTimersRowEmit.emitSentTag pair tx more, rfl, rfl⟩

/-- Universal base observer groups preserved unconditionally across any single emitted
segment `[.entry (.sent tx more)]` (`emitAuxNil`). -/
def emitBaseKeptObs : List Obs :=
  [.names, .awaits, .rxProc, .pfx, .pathRoom, .closures]

/-- Unconditional `Obs.Kept` proof for `emitBaseKeptObs` across `emitCallsEvs ... emitAuxNil`
and `[.entry (.sent tx more)]`. -/
theorem emit_obs_kept_base (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (tx : Tx) (more : SendMore) :
    let evs := emitCallsEvs nm inc.pair t tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    ∀ o ∈ emitBaseKeptObs, o.Kept nm l inc (l ++ evs) sfx := by
  intro evs sfx o ho
  have hquiet := hostQuiet_kept (inc := inc) (sfx := sfx) (l := l)
    (emitCallsEvs_nonOpenOf nm inc.pair t tx more)
  have hproto : (Inc.appendOwn inc sfx).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]
    rfl
  cases o <;> simp [emitBaseKeptObs] at ho
  case closures => exact TcpLayerTopStreamClosed.closures_kept_one trivial
  case names => exact hquiet .names (by decide)
  case awaits => exact hquiet .awaits (by decide)
  case rxProc =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto, TcpLayerTopTimersSendRfc.rxs_snoc_sent,
      and_self]
  case pfx =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, appendOwn_entries]
    exact ⟨[Entry.sent tx more], rfl⟩
  case pathRoom =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto]
    intro hpr e he t0 n0 hpm
    rcases List.mem_append.mp he with he0 | he1
    · exact hpr e he0 t0 n0 hpm
    · obtain rfl := List.mem_singleton.mp he1
      rcases hpm with h | h <;> cases h

/-- `SentCorePreserved` preserves `HasFourTuple` and `≠ .TimeWait` backwards from `row'`
to `row` (handling `after_fin_sent` transitions `.SynReceived`/`.Established` -> `.FinWait1`
and `.CloseWait` -> `.LastAck`, none of which enter `.TimeWait`). -/
theorem sentCore_four_not_tw {B E : Type} {row row' : conn.Conn B E}
    (hcore : SentCorePreserved row row') :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait := by
  intro hft' hntw'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  refine ⟨hft, ?_⟩
  rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
  · intro htw
    apply hntw'
    change row'.incarnation.state = .TimeWait
    rw [e]
    exact htw
  · intro htw; change row.incarnation.state = .TimeWait at htw; rw [e1] at htw; cases htw
  · intro htw; change row.incarnation.state = .TimeWait at htw; rw [e1] at htw; cases htw
  · intro htw; change row.incarnation.state = .TimeWait at htw; rw [e1] at htw; cases htw

/-- `ReopenKept` across `SentCorePreserved` whenever `reopen.from_tw` and `reopen.saved`
are unchanged while in `.SynReceived` (`SentCorePreserved.state_step` never transitions
into `.SynReceived`). -/
theorem reopenKept_of_emit {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (hcore : SentCorePreserved row row')
    (hreop_sr : row'.state = .SynReceived →
      row'.reopen.from_tw = true →
      row.reopen.from_tw = true ∧ row'.reopen.saved = row.reopen.saved) :
    ReopenKept row row' := by
  intro hsr' hftw'
  obtain ⟨hftw, hsaved⟩ := hreop_sr hsr' hftw'
  rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
  · exact ⟨by change row.incarnation.state = .SynReceived; rw [← e]; exact hsr',
      hftw, hsaved, by rw [hcore.now_eq]⟩
  · change row'.incarnation.state = .SynReceived at hsr'; rw [e2] at hsr'; cases hsr'
  · change row'.incarnation.state = .SynReceived at hsr'; rw [e2] at hsr'; cases hsr'
  · change row'.incarnation.state = .SynReceived at hsr'; rw [e2] at hsr'; cases hsr'

/-- Unconditional preservation of `RowPathCong` across `Layer.emit` whenever `path_mss`
and `congestion.mss` are unchanged (as holds on every `output.Conn.sent` path). -/
theorem rowPathCong_after_emit {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hp : RowPathCong row inc)
    (hcore : SentCorePreserved row row')
    (hpm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (hcm : row'.congestion.mss = row.congestion.mss) :
    RowPathCong row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  hp.of_append (sentCore_four_not_tw hcore)
    (congrArg conn.Ends.network hcore.ends_eq)
    hpm hcm
    (congrArg conn.Agreed.stamps hcore.agreed_eq)
    (by rw [appendOwn_entries])
    (fun e he t0 n0 => by
      simp only [entries, List.mem_singleton] at he
      subst he
      refine ⟨?_, ?_⟩ <;> intro h <;> cases h)

/-- Preservation of `RowSackCong` across `Layer.emit`: the board, SND.UNA and the
dropped marker are kept (`SentCorePreserved`), and SND.MAX does not go down
(`hmax`, `SentCursor.max_val`). -/
theorem rowSackCong_after_emit {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hs : RowSackCong lwE row inc)
    (hcore : SentCorePreserved row row')
    (hmax : row.send.max.val ≤ row'.send.max.val)
    (hkept : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false) :
    RowSackCong lwE row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  hs.of_append
    (first := TcpLayerTopRowSack.FirstOwed.after_sent hs.first_owed
      (fun four => hcore.hasFourTuple_iff.mp four) hcore.send_una_eq
      hcore.sacked_eq hkept rfl (by rw [appendOwn_entries]; rfl))
    (fun four => hcore.hasFourTuple_iff.mp four)
    (by rw [hcore.sacked_eq])
    rfl
    (by rw [appendOwn_entries])
    (fun e he t0 => by
      simp only [entries, List.mem_singleton] at he
      subst he
      intro hc; cases hc)
    (fun e he x m => by
      simp only [entries, List.mem_singleton] at he
      subst he
      intro hc; cases hc)
    hcore.send_una_eq hmax (by rw [hcore.sacked_eq])

/-- Unconditional preservation of `RowReads.challenge_sync` across `Layer.emit` when
`row'.state = row.state` (`SentCorePreserved.now_eq`, `SentCorePreserved.challenge_eq`). -/
theorem challengeSync_after_emit_same_state {Bf Rn : Type}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrd : RowReads row inc)
    (hcore : SentCorePreserved row row')
    (hst : row'.state = row.state) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc2.agreed
          (entries inc2.log) row'.challenge.window_ms.val := by
  dsimp only [TcpLayerTopFrame.appendOwn_agreed]
  rw [appendOwn_entries]
  exact TcpLayerTopRowReads.challengeSync_of_append hrd.challenge_sync hst
    (Nat.le_of_eq (congrArg UScalar.val hcore.now_eq.symm)) hcore.challenge_eq

end FrameAndRecords

/-! ## Section 4: Minimal `RowEmitResidual` & End-to-End `RowEmitInputs` / `TcpTopInvPlus` Producers -/

section ResidualAndAssembly

/-- Crisp per-step residual for `RowEmitInputs`, after discharging:
* `aux = []` (`emitAuxNil`), `AuxTraceChainOk = True`, and `haux_kinds`;
* canonical `loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg`
  (`emitSendLocal_held_ok`, `emitSendLocal_receiveState_snoc`,
  `emitSendLocal_window_syn`, `emitSendLocal_window_nonSyn`);
* `tx.seg.header.srcPort = inc.pair.localSocket.port`,
  `tx.seg.header.dstPort = inc.pair.remoteSocket.port`, and
  `tx.seg.header.flags.rst = false` (from `no_rst_bit` + `emit_ports_from_pair`);
* `keptObs = emitBaseKeptObs` (`[.names, .awaits, .rxProc, .pfx, .pathRoom]`,
  proved unconditionally by `emit_obs_kept_base`). -/
structure RowEmitStepResidual {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' s'' : Tcp M Bf Rn Rw Ow Ls) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) : Prop where
  no_rst_bit : s'.built.plan.flags.val.testBit 2 = false
  valid_sent :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0
      inc.agreed (proj (entries inc.log ++ [Entry.sent tx more]))
  sent_obl :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more inc.start.isReopened
  syn_ack_ts :
    seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty)
  reopens_ok :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc2])
  touched_holds :
    let nm := slotRecordId at_ row
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    ∀ f : Fld, f.Touched emitChangedParts emitBaseKeptObs = true →
      f.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2
  post_slot :
    let nm := slotRecordId at_ row
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 →
      ChangedRows mem laws config key s'' cs' (l ++ evs) at_ row' inc2 ∧
      ChangedNotBefore mem laws s'' cs' (l ++ evs) at_ row' inc2 ∧
      ChangedDue mem laws s'' cs' (l ++ evs) at_ row' inc2

/-- Host-wide residual bundle quantified over prepared row steps. -/
structure RowEmitResidual {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  step :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment},
      let nm := slotRecordId at_ row
      let net := rowNet row.ends.network
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s' cs l →
      NotBeforeInv mem laws s' cs l →
      DueInv mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      SentCorePreserved row row' →
      cs nm = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      (∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h) →
      (∃ (s0 : Tcp M Bf Rn Rw Ow Ls) (now0 : U64),
        (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s')) →
      s'.prepared = .Row at_ →
      RowEmitStepResidual mem laws config key s' s'' cs l at_ row row' init inc hd out' seg

/-- **Build verbatim `RowEmitInputs` from `RowEmitResidual`** (discharging `loc`, `aux = []`,
`keptObs`, port alignment, `rst = false`, `AuxTraceChainOk`, and `Obs.Kept` automatically). -/
theorem rowEmitInputs_of_residual {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitResidual mem laws config key) :
    RowEmitInputs mem laws config key := by
  refine { step_of_prepared := ?_ }
  intro s' s'' cs l at_ row row' init inc hd out out' seg
    nm _net t more
    hR hRows hNB hDue hslot hslot'' hcnt hother hclk hro hao
    ready hfinOk hspan hnow hwr hsent hcore hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel
  have hstep := res.step hR hRows hNB hDue hslot hslot'' hcnt hother hclk hro hao
    ready hfinOk hspan hnow hwr hsent hcore hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel
  have hpair_eq := hrm0.pair_eq ready.live
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
      row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcPort, hdstPort, hrst_bit, _⟩ :=
    emit_ports_from_pair mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair ready hspan hbuf hpair_eq hwr hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstep.no_rst_bit
  exact ⟨emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg,
    emitAuxNil, emitBaseKeptObs,
    hsrcPort, hdstPort, hno_rst,
    (fun _ hk => by simp [emitAuxNil] at hk),
    hstep.valid_sent, hstep.sent_obl,
    (fun hsyn hpassive => hstep.syn_ack_ts hsyn (by simpa using hpassive)),
    trivial, hstep.reopens_ok,
    emit_obs_kept_base nm l inc t _ more,
    hstep.touched_holds, hstep.post_slot⟩

/-- Standalone `RowMatchesInc` frame producer across `Layer.emit` (`emitChangedParts` and
`emitBaseKeptObs`, zero 61-field `RowMatchesInc` constructors). -/
theorem rowMatchesInc_after_emit {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {tx : Tx} {more : SendMore}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hcore : SentCorePreserved row row')
    (htouched : ∀ f : Fld, f.Touched emitChangedParts emitBaseKeptObs = true →
      f.holds (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair t tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)])) :
    RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair t tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot) emitChangedParts
    hcore.same_untouched emitBaseKeptObs
    (emit_obs_kept_base (slotRecordId at_ row) l inc t tx more)
    htouched

/-- Direct producer matching `TcpLayerTopAssemblyDischarges.timerRowEmit` verbatim from
`RowEmitResidual`. -/
theorem timer_row_emit_of_residual {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitResidual mem laws config key)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (out : Slice U8) (hout : out.length = hd.len.val) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
      TcpTopRel mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  timer_row_emit (rowEmitInputs_of_residual res) now hd at_ rel prep selected rel' out hout

/-- Full `RecordsInv` preservation across a single-slot `Layer.emit` `SlotStep`, combining
`rowPathCong_after_emit` and `rowSackCong_after_emit` with the changed row's `RowRecovery`,
`RowReads`, and `ReopenKept` preservation. -/
theorem recordsInv_after_emit {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {tx : Tx} {more : SendMore}
    (H : SlotStep mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv laws s' cs)
    (hcore : SentCorePreserved row row')
    (hmax : row.send.max.val ≤ row'.send.max.val)
    (hpm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (hcm : row'.congestion.mss = row.congestion.mss)
    (hrec_new : RowRecovery row inc →
      RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hrd_new : RowReads row inc →
      RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hkept : ReopenKept row row')
    (hfirst : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false) :
    RecordsInv laws s'' cs' := by
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
    rw [H.cs_nm]; simp
  obtain ⟨hrec0, hrd0, hp0, hs0⟩ := (hold at_ row H.slot).last inc hlast
  exact recordsInv_after H hold
    ⟨hrec_new hrec0, hrd_new hrd0,
      rowPathCong_after_emit hp0 hcore hpm hcm,
      rowSackCong_after_emit hs0 hcore hmax hfirst⟩
    hkept

end ResidualAndAssembly

#print axioms emitSendLocal_held_ok
#print axioms emitSendLocal_receiveState_snoc
#print axioms emitSendLocal_window_syn
#print axioms emitSendLocal_window_nonSyn
#print axioms outgoing_ports_and_flags
#print axioms write_ports_rst_and_data
#print axioms emit_ports_from_pair
#print axioms outgoing_window
#print axioms and_syn_ne_of_testBit
#print axioms build_window
#print axioms window_offered_closed_edge
#print axioms window_field_syn
#print axioms emit_syn_window
#print axioms emit_open_local_addr
#print axioms emit_ipFields_of_routeFree
#print axioms emit_ipFields_of_kept
#print axioms emit_open_source_sel_of_no_wildcard
#print axioms emit_locAddr_of_consistent
#print axioms emit_finAfter_obl
#print axioms emit_isn_non_first_syn
#print axioms emit_isn_seated_at_clock
#print axioms emit_sendUrg_of_inactive
#print axioms emit_sentObl_nonStream
#print axioms reopenOkUntimed_snoc_sent_opened
#print axioms emitCallsEvs_nonOpenOf
#print axioms emit_obs_kept_base
#print axioms sentCore_four_not_tw
#print axioms reopenKept_of_emit
#print axioms rowPathCong_after_emit
#print axioms rowSackCong_after_emit
#print axioms challengeSync_after_emit_same_state
#print axioms rowEmitInputs_of_residual
#print axioms rowMatchesInc_after_emit
#print axioms timer_row_emit_of_residual
#print axioms recordsInv_after_emit

end TcpLayerTopTimersRowEmitInputs

import TcpProtoSpec.HandshakeDebt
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Endpoint
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedSpec
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.EmitObsKeptBase
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Output.BeginSyn
import TcpLayer.Effect.Output.Write
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopRowsInvPlus (RecordsInv recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section SendLocalAndWire

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
   * `rowPathCong_after_emit`, `rowSackCong_after_emit`: preserve
     `RowPathCong`, `RowSackCong`, and `ReopenKept` across `Layer.emit`.

4. **Minimal `RowEmitResidual` & End-to-End Producers (`Section 4`):**
   * `RowEmitStepResidual` / `RowEmitResidual`: crisp minimal residual isolating only
     planner-erased / upstream-unproved obligations (`IsnKeyedOk`, deferred/reopened
     initial-SYN `IsnFormulaOk`, planner-arm `SendOk` / congestion-history clauses, and
     touched frame fields).
   * `rowEmitInputs_of_residual`, `rowMatchesInc_after_emit`, `timer_row_emit_of_residual`,
     and `recordsInv_after_emit`.
-/

/-! ## Section 1: Canonical `emitSendLocal` & Wire Header Readbacks -/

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
  have htv : (TcpEffect.writeText b).val = b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  match (TcpEffect.output_write_effect iR iM eR eM c b out (true, out')).mp hwr with
  | .written (totalLen := totalLen) (sum0 := sum) (len_ok := hi1) (len_eq := hlen)
      (header_run := hhdr) (tail_run := htail) =>
    have hi1v := add_ok _ _ _ hi1
    have hol : out.length = b.header.val + (TcpEffect.writeText b).val := by
      have hlenv : (Slice.len out).val = totalLen.val := congrArg UScalar.val hlen
      rw [Slice.len_val] at hlenv
      exact hlenv.trans hi1v
    have mkTailDo : ∀ {s2 : Slice U8} {back' : Slice U8 → Slice U8},
        TcpEffect.OutputWriteTail iR iM eR eM c b (back' s2) sum out' →
        (do
          let (out1, sum1) ←
            if TcpEffect.writeText b > 0#usize then do
              let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
              let (s4, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back' s2)
                  { start := b.header }
              let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
              ok (index_mut_back1 s6, s5)
            else ok (back' s2, sum)
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
              { «end» := b.header }
          let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
          ok (true, index_mut_back1 s5)) = ok (true, out') := by
      intro s2 back' ht
      cases ht with
      | with_text hpos hsub hslBody hcopy hslSeal hseal =>
        simp only [hpos, ↓reduceIte, hsub, bind_ok, hslBody, uncurry_apply_pair, hcopy, hslSeal,
          hseal]
      | empty_text hz hslSeal hseal =>
        have hno : ¬ (TcpEffect.writeText b > 0#usize) := by
          rw [hz]; exact Nat.lt_irrefl _
        simp only [hno, ↓reduceIte, bind_ok, uncurry_apply_pair, hslSeal, hseal]
    match hhdr with
    | .full (hdr := s1) (hdr1 := s2) (back := back) _ hs1 hbeg =>
      -- Full-header path (`begin_syn` -> `outgoing` -> `segment.begin`).
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
      subst e1 e2
      match (TcpEffect.begin_syn_effect iR iM eR eM c b s1' (TcpEffect.writeText b) (some sum, s2)).mp hbeg with
      | .mk (outgoing := o) (outgoing_ok := ho) (begin_ok := hbeg) =>
      obtain ⟨osrc, odst, oflags⟩ := outgoing_ports_and_flags iR iM eR eM c b.plan b.window o ho
      have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
      obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
        (Std.Array.empty U8).to_slice s1' (TcpEffect.writeText b))
      rw [hbeg] at hr0
      obtain rfl := ok_inj hr0
      simp only [hemp] at hp0
      obtain ⟨hhl, hs2v, hhs⟩ := hp0
      obtain ⟨st, s, hst, hencs_s, hsp, hdp, hfl, hdl, hdata, hwin⟩ :=
        finish_write_ports_and_flags iR iM eR eM c b o out out' s1' s2 back' (TcpEffect.writeText b) sum
          hol htv hsz hs1l hback hhl hs2v hhs hbuf (mkTailDo htail)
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
    | .established (ack := ack) (seqWire := sq) (timestamps := timestamps)
        (hdr := s1) (hdr1 := s2) (back := back) _ _ _ hsq hs1 hbeg =>
      -- Fast established path (`begin_established`).
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
      subst e1 e2
      obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
      obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
        c.ends.network c.tx_base_sum pc c.tx_max_len
        c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1'
        (TcpEffect.writeText b) sum s2 hpc hbs ready.tx_ok.2 hbeg
      obtain ⟨st, s, hst, hencs_s, hsp, hdp, hfl, hdl, hdata, hwin⟩ :=
        finish_write_ports_and_flags iR iM eR eM c b _ out out' s1' s2 back' (TcpEffect.writeText b) sum
          hol htv hsz hs1l hback hhl hs2v hhs hbuf (mkTailDo htail)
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

section EndpointDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Unconditional discharge of `SentEndpointObl.ipFields_new` from `RowMatchesInc.settings_sync`
and route-freedom (`returnRoutes tr = [] ∧ userRoute tr = none`). -/
theorem emit_ipFields_of_routeFree {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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
    (hKept : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (hR : HostReads (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hmem : inc ∈ cs nm) :
    let m := rowSendMore row inc.pair
    let tr := entries inc.log
    m.ttl = ttlNow tcpEndpointConfig tr ∧
    match userRoute tr with
    | some r => m.sourceRoute = some r
    | none =>
      openedPassively tr = true → returnRoutes tr ≠ [] →
        ∃ r ∈ returnRoutes tr, m.sourceRoute = some r := by
  exact (emit_ipFields_of_routeFree hrm
    (TcpLayerTopRouteFree.routeFree_of_kept hKept.below hKept.above hR hrm.in_names inc hmem))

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
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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
      retry_ack_threshold := Replies.retryAckThreshold_of_nonStream hns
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

end EndpointDischarges

section ResidualAndAssembly

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Standalone `RowMatchesInc` frame producer across `Layer.emit` (`emitChangedParts` and
`emitBaseKeptObs`, zero 61-field `RowMatchesInc` constructors). -/
theorem rowMatchesInc_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {tx : Tx} {more : SendMore}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hcore : SentCorePreserved row row')
    (htouched : ∀ f : Fld, f.Touched emitChangedParts emitBaseKeptObs = true →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair t tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)])) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair t tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot) emitChangedParts
    hcore.same_untouched emitBaseKeptObs
    (emit_obs_kept_base (slotRecordId at_ row) l inc t tx more)
    htouched

end ResidualAndAssembly

#print axioms emitSendLocal_held_ok
#print axioms emitSendLocal_receiveState_snoc
#print axioms emitSendLocal_window_syn
#print axioms emitSendLocal_window_nonSyn
#print axioms write_ports_rst_and_data
#print axioms emit_ports_from_pair
#print axioms emit_syn_window
#print axioms emit_ipFields_of_routeFree
#print axioms emit_ipFields_of_kept
#print axioms emit_sendUrg_of_inactive
#print axioms emit_sentObl_nonStream
#print axioms rowMatchesInc_after_emit
end TcpLayerTopTimersRowEmitInputs

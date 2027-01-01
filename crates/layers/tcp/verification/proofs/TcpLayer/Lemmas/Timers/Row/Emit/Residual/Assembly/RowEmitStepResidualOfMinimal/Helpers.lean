import TcpProtoSpec.Progress
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Row.Edge.Inside
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Agreed
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Arrive.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Fld Inc.appendOwn appendOwn_proto)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The first `<SYN,ACK>` the row emits carries Timestamps exactly when they are agreed, and
the row is past SYN-SENT: a SYN plan with ACK is `SYN ||| ACK` (`syn_flags`, never in SYN-SENT),
whose TS option is `stamps` (`write_wire_facts`). -/
theorem syn_ack_ts_stamps_of_emit {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8) (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write iR iM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hff : PlanFlagFacts row b.plan)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_bit : seg.header.flags.ack = b.plan.flags.val.testBit 4)
    (hsa : seg.isSynAck = true) :
    row.incarnation.state ≠ .SynSent ∧
      (!seg.tsValues.isEmpty) = (match row.incarnation.agreed.stamps with
        | .On => true | .Off => false) := by
  have hsy0 : seg.isSyn = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).1
  have hsy : seg.header.flags.syn = true := by unfold Segment.isSyn at hsy0; exact hsy0
  have hack1 : seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).2
  have hbit1 : b.plan.flags.val.testBit 1 = true := by rw [← hsyn]; exact hsy
  have hfl := hff.syn_flags hbit1
  have hnss : row.incarnation.state ≠ .SynSent := by
    intro h0
    rw [h0] at hfl
    have hb4 : b.plan.flags.val.testBit 4 = false := by rw [hfl]; rewrite [arrive.SYN_eq]; decide
    rw [hack_bit, hb4] at hack1; cases hack1
  have hsa_fl : b.plan.flags = arrive.SYN ||| arrive.ACK := by
    rw [hfl]; cases h0 : row.incarnation.state <;> simp_all
  have hb5 : b.plan.flags.val.testBit 5 = false := by
    rw [hsa_fl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
  have hb6 : b.plan.flags.val.testBit 6 = false := by
    rw [hsa_fl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
  have hb7 : b.plan.flags.val.testBit 7 = false := by
    rw [hsa_fl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
  have hb4 : b.plan.flags.val.testBit 4 = true := by
    rw [hsa_fl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
  obtain ⟨_, _, _, hts, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
    b len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
  refine ⟨hnss, ?_⟩
  rw [hts, hbit1, hb4]
  cases row.incarnation.agreed.stamps <;> rfl

section ResidualHelpers

variable {M Bf Rn Rw Ow : Type}

theorem emit_agreedOk_after
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hack_bit : seg.header.flags.ack = s'.built.plan.flags.val.testBit 4)
    (hreads : RowReads deviceMtu row inc)
    (hff : PlanFlagFacts row s'.built.plan)
    (hvu0 : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key
      (rowNet row.ends.network) 0 inc.agreed inc.proto)
    (htx_seg : tx.seg = seg) :
    AgreedOk (rowNet row.ends.network).version
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).rcvShiftWanted (inc.proto ++ [.sent tx])
      inc.agreed := by
  have hft : HasFourTuple row.state := ready.live
  have hag0 := TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvu0
  cases hb1 : s'.built.plan.flags.val.testBit 1
  · have hns : tx.seg.isSyn = false := by
      rw [htx_seg]; change seg.header.flags.syn = false; rw [hsyn, hb1]
    exact TcpLayerTopTimersRowEmitActive.agreedOk_after_emit_nonSyn hag0 hns
  · by_cases hss : row.state = .SynSent
    · exact TcpLayerTopTimersRowEmitActive.agreedOk_after_emit_synSent
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss hrm0)
    · have hfl : s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
        have h := hff.syn_flags hb1
        have hss' : row.incarnation.state ≠ .SynSent := hss
        cases hst : row.incarnation.state <;> simp only [hst] at h <;>
          first | exact (hss' hst).elim | exact h
      have hb5 : s'.built.plan.flags.val.testBit 5 = false := by
        rw [hfl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      have hb6 : s'.built.plan.flags.val.testBit 6 = false := by
        rw [hfl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      have hb7 : s'.built.plan.flags.val.testBit 7 = false := by
        rw [hfl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      have hb4 : s'.built.plan.flags.val.testBit 4 = true := by
        rw [hfl, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      obtain ⟨_, hws, _, hts, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
        s'.built hd.len out out' seg ready hspan hb5 hb6 hb7 hwr hencs
      rw [hb1, hb4] at hws hts
      have hsa : tx.seg.isSynAck = true := by
        rw [htx_seg]; change (seg.header.flags.syn && seg.header.flags.ack) = true
        rw [hsyn, hack_bit, hb1, hb4]; rfl
      obtain ⟨_, hrs, hss2, htsok, _⟩ := hrm0.agreed_sync hft hss
      obtain ⟨hscale, hshift, hpeer_ts⟩ := hrm0.agreed_scaling_sync hft hss
      have hrsync := hRows.receive_shift_sync at_ row hslot hft
      refine agreedOk_after_emit_synAck
        (TcpLayerTopTimersRowEmitActive.scalingIsOn row.agreed.scaling)
        (TcpLayerTopTimersRowEmitActive.stampsIsOn row.agreed.stamps) hag0 hsa ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [htx_seg]
        rw [hws]; cases row.incarnation.agreed.scaling <;> rfl
      · rw [htx_seg]
        have h := hts
        cases hsc : row.incarnation.agreed.stamps <;>
          simp only [hsc, TcpLayerTopTimersRowEmitActive.stampsIsOn, Bool.false_or, Bool.true_or,
            Bool.and_false, Bool.not_true, Bool.or_false] at h ⊢ <;>
          cases hv : seg.tsValues.isEmpty <;> simp_all
      · cases hsc : row.agreed.scaling
        · have h := hscale.not.mp (by rw [hsc]; intro h0; cases h0)
          simp only [TcpLayerTopTimersRowEmitActive.scalingIsOn]
          cases hv : TcpLayerTopInv.peerWsOffered (peerSyns inc.proto)
          · rfl
          · exact absurd hv h
        · have h := hscale.mp hsc
          simp only [TcpLayerTopTimersRowEmitActive.scalingIsOn]; exact h.symm
      · intro hon
        have hsc : row.agreed.scaling = .On := by
          cases h : row.agreed.scaling
          · rw [h] at hon; cases hon
          · rfl
        refine ⟨?_, ?_⟩
        · rw [hrs]
          exact (rshift_on_off hrsync hss).1 hsc
        · obtain ⟨ps, hps, -, sc, hsc', he⟩ := hshift hsc
          exact ⟨ps, hps, sc, hsc', by rw [hss2]; exact he⟩
      · intro hoff
        have hsc : row.agreed.scaling = .Off := by
          cases h : row.agreed.scaling
          · rfl
          · rw [h] at hoff; cases hoff
        refine ⟨?_, ?_⟩
        · rw [hrs]
          exact (rshift_on_off hrsync hss).2 hsc
        · rw [hss2]; exact hreads.shift_off hft hss hsc
      · rw [htsok]; cases row.incarnation.agreed.stamps <;> rfl
      · intro hon
        apply hpeer_ts
        cases h : row.agreed.stamps
        · rw [h] at hon; cases hon
        · rfl

theorem emit_ceil_after
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hfin_lt_max : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      at'.val < row.incarnation.send.max.val)
    (hfin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val)
    (hgt : row.send.max.val < end1.val) :
    end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val + finRoom row'.send.fin ≤ 1073741826 := by
  have hft : HasFourTuple row.state := ready.live
  have hwf0 := hRows.slot_wf at_ row hslot
  have w_sack := hwf0.sack_board
  obtain ⟨_, f_iss_una, f_una_nxt, f_nxt_max, _, f_max_span, f_wnd, _⟩ := hwf0.connected hft
  have hev := hcur.end_val
  have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hsp : row.incarnation.send.max.val - row.incarnation.send.una.val +
    finRoom row.incarnation.send.fin ≤ 1073741826 := f_max_span.1
  have hwnd : row.incarnation.send.window.val ≤ 1073741824 := f_wnd
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := f_iss_una
  have hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
  have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := f_nxt_max
  have hr1 := finRoom_le_one row.incarnation.send.fin
  have hroom' : finRoom row'.incarnation.send.fin =
      if (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      then 0 else finRoom row.incarnation.send.fin := by
    rw [hpost.fin_eq]; split <;> rfl
  change row.incarnation.send.max.val < end1.val at hgt
  have hfinbit : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      s'.built.plan.flags.val.testBit 0 = true := by
    intro hfin_b
    have hne0 : (s'.built.plan.flags &&& arrive.FIN) ≠ 0#u8 := by
      intro h0; exact (bne_iff_ne.mp hfin_b) ((syn_fin_fin_eq _).mpr h0)
    have hv : (s'.built.plan.flags &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hv
    have hf1 : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
    rw [hf1, Nat.and_two_pow] at hv
    cases hb : s'.built.plan.flags.val.testBit 0 <;> simp [hb] at hv; rfl
  have hsynbit : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      s'.built.plan.flags.val.testBit 1 = true := by
    intro hsyn_b
    have hne0 : (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 := by
      intro h0; exact (bne_iff_ne.mp hsyn_b) ((syn_fin_syn_eq _).mpr h0)
    have hv : (s'.built.plan.flags &&& arrive.SYN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hv
    have hf1 : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
    rw [hf1, Nat.and_two_pow] at hv
    cases hb : s'.built.plan.flags.val.testBit 1 <;> simp [hb] at hv; rfl
  have hfin_end : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = row.incarnation.send.max.val →
      finRoom row.incarnation.send.fin = 1 := by
    intro hfin_b heq
    cases hf : row.incarnation.send.fin with
    | None => rfl
    | Queued => rfl
    | Sent at0 =>
      have h1 := hfin_resent_at at0 hf (hfinbit hfin_b)
      have h2 := hfin_lt_max at0 hf
      change at0.val < row.incarnation.send.max.val at h2
      omega
  have hLim : end1.val < seq.LIMIT.val := by
    have hse : sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val := f_max_span.2
    suffices h : end1.val ≤ sendEnd row by omega
    have hterm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        (match row.incarnation.send.fin with
          | .Sent at' => if row.incarnation.send.una.val ≤ at'.val then 1 else 0
          | _ => 1) = 1 := by
      intro hF
      have hbit0 := hfinbit hF
      obtain ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
      cases hf : row.incarnation.send.fin with
      | None => rfl
      | Queued => rfl
      | Sent at0 =>
        dsimp only
        have hle0 : row.incarnation.send.una.val ≤ at0.val := by
          rcases hff.fin_sent_at_ge hbit0 at0 hf with h | h <;> omega
        simp only [hle0, ↓reduceIte]
    have hmb := hRows.send_max_le_buf at_ row hslot hft
    unfold sendEnd textStart at hmb ⊢
    dsimp only [conn.Conn.send] at hmb ⊢
    by_cases hS : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨hseq_iss, htext0, hnofin⟩ := hff.syn_at_iss (hsynbit hS)
      have hsqv : s'.built.plan.seq.val = row.incarnation.send.iss.val := by rw [hseq_iss]
      have htv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
      have hF : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
        fun h => by rw [hfinbit h] at hnofin; cases hnofin
      simp only [hS, hF, ite_true, ite_false, Bool.false_eq_true] at hev
      omega
    have hS' : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := hS
    simp only [hS', ite_false, Bool.false_eq_true] at hev
    by_cases hF : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have ht1 := hterm hF
      simp only [hF, ↓reduceIte] at hev
      rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht0 | htpos
      · have heq : s'.built.plan.seq.val + s'.built.plan.text.val = row.incarnation.send.max.val := by
          omega
        have hr := hfin_end hF heq
        cases hf : row.incarnation.send.fin with
        | Sent at0 => rw [hf] at hr; simp [finRoom] at hr
        | None => rw [hf] at hmb ht1; dsimp only at hmb ht1 ⊢; omega
        | Queued => rw [hf] at hmb ht1; dsimp only at hmb ht1 ⊢; omega
      · have hsp2 := (hspan htpos).2.1
        cases hf : row.incarnation.send.fin with
        | Sent at0 =>
          simp only [hf] at ht1 ⊢
          split_ifs at ht1 ⊢
          omega
        | None => simp only [hf] at ht1 ⊢; omega
        | Queued => simp only [hf] at ht1 ⊢; omega
    · simp only [hF, Bool.false_eq_true, ite_false, ↓reduceIte] at hev
      have hterm0 : 0 ≤ (match row.incarnation.send.fin with
          | .Sent at' => if row.incarnation.send.una.val ≤ at'.val then 1 else 0
          | _ => 1) := Nat.zero_le _
      rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht0 | htpos
      · omega
      · have hsp2 := (hspan htpos).2.1
        omega
  refine ⟨hLim, ?_⟩
  change end1.val - row.incarnation.send.una.val + finRoom row'.incarnation.send.fin ≤ 1073741826
  rw [hroom']
  by_cases hS : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
  · obtain ⟨hseq_iss, htext0, hnofin⟩ := hff.syn_at_iss (hsynbit hS)
    have hsqv : s'.built.plan.seq.val = row.incarnation.send.iss.val := by rw [hseq_iss]
    have htv : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
    have hF : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
      fun h => by rw [hfinbit h] at hnofin; cases hnofin
    rw [ite_eq_right hF]
    simp only [hS, hF, ite_true, ite_false, Bool.false_eq_true] at hev
    omega
  have hS' : ¬ (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := hS
  simp only [hS', ite_false, Bool.false_eq_true] at hev
  have hold_end : s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.incarnation.send.max.val →
      end1.val - row.incarnation.send.una.val +
        (if (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          then 0 else finRoom row.incarnation.send.fin) ≤ 1073741826 := by
    intro hle
    by_cases hF : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [ite_eq_left hF]; rw [ite_eq_left hF] at hev
      have heq : s'.built.plan.seq.val + s'.built.plan.text.val = row.incarnation.send.max.val := by omega
      have := hfin_end hF heq
      omega
    · rw [ite_eq_right hF]; rw [ite_eq_right hF] at hev
      omega
  rcases Nat.eq_zero_or_pos s'.built.plan.text.val with ht0 | htpos
  · exact hold_end (by omega)
  obtain ⟨source, hss, hsk, hpl⟩ := ready.plan_origin htpos
  have hsackS : TcpLayerSackInv.SackBoardInv (runsLaw laws) source := by
    have hss' : source.incarnation.send = row.incarnation.send := hss
    unfold TcpLayerSackInv.SackBoardInv; rw [hsk, hss']; exact w_sack
  have hss' : source.incarnation.send = row.incarnation.send := hss
  have hpo := TcpLayerSegmentOut.plan_ok _ _ _ _ source s'.built.plan (by rw [hss']; exact hnm) hpl
    (TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) hsackS)
  unfold TcpLayerSegmentOut.PlanOk TcpLayerSegmentOut.LimitedTransmitPlan at hpo
  rw [hss'] at hpo
  have hnew : s'.built.plan.seq.val + s'.built.plan.text.val ≤
      row.incarnation.send.una.val + 1073741824 →
      end1.val - row.incarnation.send.una.val +
        (if (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          then 0 else finRoom row.incarnation.send.fin) ≤ 1073741826 := by
    intro hle
    by_cases hF : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [ite_eq_left hF]; rw [ite_eq_left hF] at hev; omega
    · rw [ite_eq_right hF]; rw [ite_eq_right hF] at hev; omega
  rcases hpo with ⟨hseqn, h0 | ⟨hw, -⟩ | ⟨-, -, -, -, -, -, hw, -⟩⟩ | ⟨-, h0⟩ |
      ⟨-, hle, -, -⟩ | ⟨-, h0, -⟩
  · omega
  · have hsqv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [hseqn]
    obtain ⟨_, -, matched, -⟩ := (hwf0.connected hft).matched
    have taken := (matched.edge_sync hft (ready.occupied_not_time_wait (.inl htpos))).taken_le
    have inside := openWindow_cases (send := row.incarnation.send)
      (hw.trans (Nat.add_le_add_left (Nat.min_le_left _ _) _))
    simp only [conn.Conn.send] at taken
    exact hnew (by omega)
  · have hsqv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [hseqn]
    exact hnew (by omega)
  · omega
  · exact hold_end (by omega)
  · omega

theorem emit_reop_first
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {seg : TcpProtoSpec.Segment}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hvalid0 : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key
      (rowNet row.ends.network) 0 inc.agreed inc.proto)
    (hreop : inc.start = .reopened) (_ : seg.isSyn = true)
    (hissNone : (sndState inc.agreed inc.proto).iss = none)
    (prev : Inc Msg) (_ : init.getLast? = some prev) :
    ReopenIsnOk prev.agreed prev.proto seg.header.seq := by
  have hft : HasFourTuple row.state := ready.live
  have hrec := hR.1 (slotRecordId at_ row) hrm0.in_names
  rw [hcs_nm] at hrec
  have hmaxiss : row.send.max.val = row.send.iss.val := by
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have h := (hrm0.snd_sync hft hlt).1
      rw [hissNone] at h; cases h
    · have h1 := ready.iss_una
      have h2 := ready.una_max
      omega
  have hnoSyns : ourSyns inc.proto = [] := (hrm0.unsent_syn_no_syns hft hmaxiss).1
  have hnotAcked := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto hnoSyns
  have hnoFin : ourFinSeq inc.proto = none := by
    cases hf : ourFinSeq inc.proto with
    | none => rfl
    | some f =>
      have h := TcpProtoSpec.SendStream.iss_isSome_of_ourFinSeq hvalid0.2.2.2.2.2.2.2.2.2.2 hf
      rw [hissNone] at h; cases h
  have hnotSync : phase inc.agreed inc.proto ≠ .synchronized := by
    intro h
    unfold phase at h
    rw [ite_eq_right (by simp [established, hnotAcked, hnoFin])] at h
    split at h
    · cases h
    · split at h <;> cases h
  have hst : row.state = .SynReceived := by
    have hph := hrm0.phase_eq
    cases hs : row.state
    case SynReceived => rfl
    case SynSent =>
      have hstart : phase inc.agreed inc.proto = .start := by
        rw [hph]; simp [rowPhase, hs, hmaxiss]
      have hnr := TcpLayerTopTimersRowEmit.not_reopened_of_early_phase hrec
        (show (init ++ [inc])[init.length]? = some inc by simp) (Or.inl hstart)
      rw [hreop] at hnr; cases hnr
    all_goals first
      | exact absurd hft (by rw [hs]; exact id)
      | exact absurd (show phase inc.agreed inc.proto = .synchronized by
          rw [hph]; simp [rowPhase, hs]) hnotSync
  have hftw : row.reopen.from_tw = true := hrm0.syn_recv_reopened hst hreop
  have hne_cl : row.state ≠ .Closed := by rw [hst]; exact fun h => by cases h
  have hlast0 : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have hact0 : ActiveRowInc deviceMtu mem laws s' cs l at_ row inc := ⟨hslot, hne_cl, hlast0, hrm0⟩
  obtain ⟨-, hpassive, -⟩ := hRows.reopen_saved_sync at_ row inc hact0 hftw
  exact absurd hreop (hrm0.syn_recv_listen_carried hst hpassive).1

theorem emit_syn_sack_and_ws
    {mem : memory.Memory M Bf Rn Rw Ow}
    {s' : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hack_bit : seg.header.flags.ack = s'.built.plan.flags.val.testBit 4)
    (hff : PlanFlagFacts row s'.built.plan) :
    (seg.isSyn = true → row.agreed.sack = conn.Sack.On → seg.hasSackPermitted = true) ∧
    (seg.isSynAck = true → (seg.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off)) := by
  refine ⟨?_, ?_⟩
  · intro hsyn_t hon
    have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
      unfold Segment.isSyn at hsyn_t; rwa [hsyn] at hsyn_t
    have hor : s'.built.plan.flags = arrive.SYN ∨ s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
      rw [hff.syn_flags hbit1]; cases row.incarnation.state <;> simp
    have hbits : s'.built.plan.flags.val.testBit 5 = false ∧
        s'.built.plan.flags.val.testBit 6 = false ∧ s'.built.plan.flags.val.testBit 7 = false := by
      rcases hor with e | e <;> rw [e]
      · rewrite [arrive.SYN_eq]; decide
      · rw [UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
    obtain ⟨_, _, hsp, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built
      hd.len out out' seg ready hspan hbits.1 hbits.2.1 hbits.2.2 hwr hencs
    have hon' : row.incarnation.agreed.sack = conn.Sack.On := hon
    rw [hsp, hbit1, hon']; simp
  · intro hsa
    have hsa2 : seg.header.flags.syn = true ∧ seg.header.flags.ack = true :=
      Bool.and_eq_true _ _ |>.mp hsa
    have hsyn_t : seg.isSyn = true := hsa2.1
    have hack_t : seg.header.flags.ack = true := hsa2.2
    have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
      unfold Segment.isSyn at hsyn_t; rwa [hsyn] at hsyn_t
    have hbit4 : s'.built.plan.flags.val.testBit 4 = true := by rw [← hack_bit]; exact hack_t
    have hor : s'.built.plan.flags = arrive.SYN ∨ s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
      rw [hff.syn_flags hbit1]; cases row.incarnation.state <;> simp
    have hbits : s'.built.plan.flags.val.testBit 5 = false ∧
        s'.built.plan.flags.val.testBit 6 = false ∧ s'.built.plan.flags.val.testBit 7 = false := by
      rcases hor with e | e <;> rw [e]
      · rewrite [arrive.SYN_eq]; decide
      · rw [UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
    obtain ⟨_, hws, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built
      hd.len out out' seg ready hspan hbits.1 hbits.2.1 hbits.2.2 hwr hencs
    rw [hws, hbit1, hbit4]
    change _ ↔ row.incarnation.agreed.scaling = conn.Scaling.Off
    cases row.incarnation.agreed.scaling <;> simp [TcpLayerTopTimersRowEmitActive.scalingIsOn]

theorem emit_syn_sent_syns_and_ts_stamps
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hcore : SentCorePreserved row row')
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hack_bit : seg.header.flags.ack = s'.built.plan.flags.val.testBit 4)
    (hreads : RowReads deviceMtu row inc)
    (hff : PlanFlagFacts row s'.built.plan)
    (htx_seg : tx.seg = seg) :
    let nm := slotRecordId at_ row
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 .syn_sent_syns ∧
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 .syn_ack_ts_stamps := by
  intro nm inc2
  have hft : HasFourTuple row.state := ready.live
  have hwf0 := hRows.slot_wf at_ row hslot
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  refine ⟨?_, ?_⟩
  · dsimp only [Fld.holds]
    intro hss'
    have hss0 : row.state = .SynSent := by
      have h : row'.incarnation.state = .SynSent := hss'
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · rw [e] at h; cases h
      · rw [e] at h; cases h
      · rw [e] at h; cases h
    have hfl : s'.built.plan.flags = arrive.SYN := by
      rw [hff.syn_flags (hff.synSent_only hss0).2.2]
      have h0 : row.incarnation.state = .SynSent := hss0
      simp only [h0]
    have hb4 : s'.built.plan.flags.val.testBit 4 = false := by rw [hfl]; rewrite [arrive.SYN_eq]; decide
    have hb5 : s'.built.plan.flags.val.testBit 5 = false := by rw [hfl]; rewrite [arrive.SYN_eq]; decide
    have hb6 : s'.built.plan.flags.val.testBit 6 = false := by rw [hfl]; rewrite [arrive.SYN_eq]; decide
    have hb7 : s'.built.plan.flags.val.testBit 7 = false := by rw [hfl]; rewrite [arrive.SYN_eq]; decide
    have hoff : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row := by
      unfold TcpLayerUser.connSynTimestampOffer
      simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, hcore.send_cold_active_ts_offer_eq,
        hcore.settings_eq]
    have hempty : row.state = .SynSent → row.recv_buffer.len.val = 0 := fun hss => by
      rw [((hRows.pre_sync_clean at_ row hslot).2.2 hss).2.1]; rfl
    exact TcpLayerTopTimersRowEmitActive.syn_sent_syns_after_emit (tx := tx) (more := more)
      hrm0 hcore ready hspan hbuf hwf0.recv_ring hempty hrm0.syn_sent_edge (fun hss => (hreads.syn_sent hss).stamps_off)
      (fun _ => hb4) (by rw [htx_seg]; exact hsyn) (by rw [htx_seg]; exact hack_bit)
      hb5 hb6 hb7 hwr (by rw [htx_seg]; exact hencs) hoff hss'
  · dsimp only [Fld.holds]
    intro _ s hfind
    have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
    rw [hproto2, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.find?_append] at hfind
    have hst_eq : row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps := by
      rw [hcore.agreed_eq]
    have hss_iff : row'.incarnation.state = .SynSent ↔ row.incarnation.state = .SynSent := by
      rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e]
      all_goals (rw [e1, e2]; constructor <;> intro h <;> cases h)
    change row'.incarnation.state ≠ .SynSent ∧ _ = (match row'.incarnation.agreed.stamps with
      | .On => true | .Off => false)
    rw [hst_eq]
    cases hold : (ourSyns inc.proto).find? (·.isSynAck) with
    | some s0 =>
      rw [hold] at hfind
      simp only [Option.some_or, Option.some.injEq] at hfind
      subst hfind
      obtain ⟨h1, h2⟩ := hrm0.syn_ack_ts_stamps hft s0 hold
      exact ⟨fun h => h1 (hss_iff.mp h), h2⟩
    | none =>
      rw [hold] at hfind
      simp only [Option.none_or] at hfind
      rw [htx_seg] at hfind
      by_cases hsy : seg.isSyn = true
      · simp only [hsy, ↓reduceIte, List.find?_cons, List.find?_nil] at hfind
        split at hfind
        · rename_i hsa
          have hs : seg = s := Option.some.inj hfind
          subst hs
          obtain ⟨h1, h2⟩ := syn_ack_ts_stamps_of_emit _ _ _ _ row s'.built hd.len out out' seg ready
            hspan hwr hencs hff hsyn hack_bit hsa
          exact ⟨fun h => h1 (hss_iff.mp h), h2⟩
        · cases hfind
      · have hsy' : seg.isSyn = false := by simpa using hsy
        simp [hsy'] at hfind

end ResidualHelpers

end TcpLayerTopTimersRowEmitResidual

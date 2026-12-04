import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Tick.Row
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Data.Ring
import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Data.Cong
import TcpLayer.Lemmas.Data.Kept
import TcpLayer.Lemmas.Timers.Progress
/-! # TcpLayerTopTimersRowUnsent: write total from a built segment -/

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
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section3_WriteTotalAndReading

private theorem u64_add_val {a b c : U64} (h : a + b = ok c) : c.val = a.val + b.val :=
  add_ok a b c h

private theorem wire_total (x : U64) : ∃ w : U32, seq.wire x = ok w ∧ w.val = x.val % 4294967296 := by
  unfold seq.wire
  simp only [lift, bind_ok]
  refine ⟨UScalar.cast .U32 (x &&& 4294967295#u64), rfl, ?_⟩
  rw [UScalar.cast_val_eq, TcpLayerAcceptable.and_low]
  simp only [UScalarTy.numBits]
  rw [show (2 ^ 32 : Nat) = 4294967296 from rfl, Nat.mod_mod]

private theorem tx_tsval_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ ts : U32, conn.Conn.tx_tsval bR bM eR eM row = ok ts := by
  unfold conn.Conn.tx_tsval
  obtain ⟨w, hw, _⟩ := wire_total row.now
  rw [hw, bind_ok]
  exact ⟨_, rfl⟩

private theorem seal_total (header : Slice U8) (sum : fictionet_codec.checksum.Internet)
    (hlen : 18 ≤ header.length) :
    ∃ out : Slice U8, fictionet_proto_tcp.segment.seal header sum = ok out ∧ out.length = header.length := by
  unfold fictionet_proto_tcp.segment.seal
  obtain ⟨c, hc, -⟩ := ok_of_spec (CodecMeaning.value_spec sum)
  rw [hc, bind_ok]
  obtain ⟨out, hout, _⟩ := ok_of_spec (TcpSegmentRfc.put16_spec header 16#usize c (by simpa using hlen))
  refine ⟨out, hout, TcpLayerSegmentOut.seal_length header sum out hlen ?_⟩
  unfold fictionet_proto_tcp.segment.seal
  rw [hc, bind_ok, hout]

private theorem pseudo_const_bound (net : fictionet_proto_tcp.segment.Network) (pc : U64)
    (h : fictionet_proto_tcp.segment.pseudo_const net = ok pc) :
    pc.val < 68719476743 := by
  have hb : ∀ u : U32, (UScalar.cast UScalarTy.U64 u).val ≤ 4294967295 := by
    intro u
    have hbu := u.hBounds
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    · simp [U32.max] at hbu; omega
    · simp [U32.max, UScalarTy.numBits] at hbu ⊢; omega
  have hp : (UScalar.cast UScalarTy.U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    simp [fictionet_proto_tcp.segment.PROTOCOL]
  have hquads : ∀ (a : Std.U128) (q : U64),
      fictionet_proto_tcp.segment.quads a = ok q → q.val ≤ 4 * 4294967295 := by
    intro a q hq
    unfold fictionet_proto_tcp.segment.quads at hq
    obtain ⟨i, _, hq⟩ := bind_ok_inv hq
    simp only [lift, bind_ok] at hq
    obtain ⟨i3, _, hq⟩ := bind_ok_inv hq
    obtain ⟨i6, hi6, hq⟩ := bind_ok_inv hq
    obtain ⟨i7, _, hq⟩ := bind_ok_inv hq
    obtain ⟨i10, hi10, hq⟩ := bind_ok_inv hq
    have := add_ok _ _ _ hi6
    have := add_ok _ _ _ hi10
    have := add_ok _ _ _ hq
    have h1 := hb (UScalar.cast UScalarTy.U32 i)
    have h2 := hb (UScalar.cast UScalarTy.U32 i3)
    have h3 := hb (UScalar.cast UScalarTy.U32 i7)
    have h4 := hb (UScalar.cast UScalarTy.U32 a)
    omega
  cases net with
  | V4 s d =>
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have := add_ok _ _ _ hi2
    have := add_ok _ _ _ h
    have := hb s
    have := hb d
    omega
  | V6 s d =>
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    obtain ⟨q1, hq1, h⟩ := bind_ok_inv h
    obtain ⟨q2, hq2, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    have := hquads s q1 hq1
    have := hquads d q2 hq2
    have := add_ok _ _ _ hi2
    have := add_ok _ _ _ h
    omega

/-- `output.Conn.write` succeeds with `true` on a fresh slice of length `hd.len`
whenever `row` satisfies `PreparedRowReady`, `HasFourTuple`, `RingWf`, and `send_max_le_buf`. -/
theorem write_total_of_built {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn} {b : output.Built} {len : Usize}
    (hready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b len)
    (_hft : HasFourTuple row.state)
    (hwf : RingWf (bufLaw laws) row.send_buffer)
    (hbuf_bound : b.plan.text.val = 0 ∨
      (row.send.una.val ≤ b.plan.seq.val ∧
        (b.plan.seq.val - row.send.una.val) + b.plan.text.val ≤ row.send_buffer.len.val)) :
    ∃ out' : Slice U8,
      let out0 : Slice U8 := Slice.from (List.replicate len.val 0#u8)
        (by rw [List.length_replicate]; scalar_tac)
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row b out0 = ok (true, out') ∧
      out'.length = len.val := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  let out0 : Slice U8 := Slice.from (List.replicate len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0_len : out0.length = len.val := by simp [out0, Slice.length]
  obtain ⟨hpl, htot_le, hml_hi, hhdr_fast, hhdr_full⟩ :=
    build_header_and_len bR bM eR eM row b.plan b hready.cold_tx_sound hready.tx_ok hready.built_ok
  have husize_size : UScalar.max .Usize < UScalar.size .Usize := by
    simp only [UScalar.max, UScalar.size]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  have husize_eq : Usize.max = UScalar.max .Usize := TcpLayerTopDataRing.usize_max_eq.symm
  have htext_v : (UScalar.cast UScalarTy.Usize b.plan.text).val = b.plan.text.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    rcases hbuf_bound with h0 | ⟨_, hspan⟩
    · rw [h0]; rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    · exact lt_of_le_of_lt (by omega : b.plan.text.val ≤ row.send_buffer.len.val) row.send_buffer.len.hBounds
  have hsum_add : b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ UScalar.max .Usize := by
    have h1 : b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ row.tx_max_len.val := htot_le
    have husize_ge : 65535 ≤ UScalar.max .Usize := by
      simp only [UScalar.max]
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := b.header)
    (y := UScalar.cast UScalarTy.Usize b.plan.text) hsum_add)
  have hlen_eq : Slice.len out0 = i1 := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hout0_len, hready.len_eq, hi1v]
  have hlen_eq' : ∀ pf, ((Slice.from (List.replicate len.val 0#u8) pf : Slice U8).len != i1) = false := by
    intro pf
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len_val, Slice.length, hi1v, hready.len_eq]
  have hcopy_step : ∀ (out_mid : Slice U8) (sum_in : fictionet_codec.checksum.Internet),
      out_mid.length = len.val →
      ∃ out_after sum_after,
        (if (UScalar.cast UScalarTy.Usize b.plan.text) > 0#usize then do
          let i4 ← seq.sub0 b.plan.seq row.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out_mid
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text bR bM eR eM row sum_in (UScalar.cast .Usize i4) s4
          ok (index_mut_back1 s6, s5)
        else ok (out_mid, sum_in)) = ok (out_after, sum_after) ∧
        out_after.length = len.val := by
    intro out_mid sum_in hmid_len
    by_cases hgt : (UScalar.cast UScalarTy.Usize b.plan.text) > 0#usize
    · have hgt_v : 0 < b.plan.text.val := by
        have : 0 < (UScalar.cast UScalarTy.Usize b.plan.text).val := hgt
        omega
      rcases hbuf_bound with h0 | ⟨huna_le, hspan_le⟩
      · omega
      have hsub_ok : seq.sub0 b.plan.seq row.incarnation.send.una =
          ok (core.num.U64.saturating_sub b.plan.seq row.incarnation.send.una) := rfl
      let off64 := core.num.U64.saturating_sub b.plan.seq row.incarnation.send.una
      have hoff64 : off64.val = b.plan.seq.val - row.incarnation.send.una.val := by
        simp [off64, RttProofs.saturating_sub_u64_val]
      let offset : Usize := UScalar.cast .Usize off64
      have hoff_v : offset.val = b.plan.seq.val - row.incarnation.send.una.val := by
        rw [UScalar.cast_val_eq, hoff64, Nat.mod_eq_of_lt]
        dsimp only [conn.Conn.send] at huna_le hspan_le
        exact lt_of_le_of_lt (by omega : b.plan.seq.val - row.incarnation.send.una.val ≤ row.send_buffer.len.val)
          row.send_buffer.len.hBounds
      obtain ⟨⟨s4, back4⟩, hs4, _, hs4_len, hback4⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          out_mid (by show b.header.val ≤ out_mid.length; rw [hmid_len, hready.len_eq]; omega))
      simp only at hs4_len hback4
      have hs4_len' : s4.length = b.plan.text.val := by
        rw [hs4_len, hmid_len, hready.len_eq, htext_v]; omega
      have hspan' : offset.val + s4.length ≤ row.send_buffer.len.val := by
        rw [hoff_v, hs4_len']; exact hspan_le
      have hbounded : s4.length + 8 ≤ Usize.max := by
        have : 65543 ≤ Usize.max := by
          rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
        omega
      obtain ⟨sum', out', hcopy, hout'_len, -⟩ :=
        TcpLayerTopDataRing.copy_text_total eR eM (bufLaw laws) row sum_in offset s4 hwf hspan' hbounded
      dsimp only [offset, off64] at hcopy
      simp only [hgt, ↓reduceIte, hsub_ok, lift, bind_ok,
        Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs4, uncurry_apply_pair]
      rw [hcopy, bind_ok]
      refine ⟨back4 out', sum', rfl, ?_⟩
      change (back4 out').val.length = len.val
      rw [hback4]
      have hmid_v : out_mid.val.length = len.val := hmid_len
      have hbh_le : b.header.val ≤ out_mid.val.length := by rw [hmid_v, hready.len_eq]; omega
      have hout'_v : out'.val.length = s4.val.length := hout'_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      omega
    · simp only [hgt, ↓reduceIte]
      exact ⟨out_mid, sum_in, rfl, hmid_len⟩
  have htail_step : ∀ (out_mid : Slice U8) (sum_in : fictionet_codec.checksum.Internet),
      out_mid.length = len.val → 20 ≤ b.header.val →
      ∃ out_fin : Slice U8,
        (do
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out_mid
              { «end» := b.header }
          let s5 ← fictionet_proto_tcp.segment.seal s4 sum_in
          ok (true, index_mut_back1 s5)) = ok (true, out_fin) ∧
        out_fin.length = len.val := by
    intro out_mid sum_in hmid_len hhdr20
    obtain ⟨⟨s4, back4⟩, hs4, _, hs4_len, hback4⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out_mid (by show b.header.val ≤ out_mid.length; rw [hmid_len, hready.len_eq]; omega))
    simp only at hs4_len hback4
    obtain ⟨s5, hs5, hs5_len⟩ := seal_total s4 sum_in (by omega)
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs4, bind_ok, uncurry_apply_pair, hs5]
    refine ⟨back4 s5, rfl, ?_⟩
    change (back4 s5).val.length = len.val
    rw [hback4]
    have hmid_v : out_mid.val.length = len.val := hmid_len
    have hs5_v : s5.val.length = b.header.val := hs5_len.trans hs4_len
    simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
    omega
  change ∃ out', output.Conn.write bR bM eR eM row b out0 = ok (true, out') ∧ out'.length = len.val
  unfold output.Conn.write
  simp only [lift, bind_ok, hi1, hlen_eq, hlen_eq', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨nf, hnf, -⟩ : ∃ nf, output.Conn.needs_full_header bR bM eR eM row b.plan = ok nf ∧ True := by
    unfold output.Conn.needs_full_header; simp [lift]
  rw [hnf, bind_ok]
  cases nf with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨outg, houtg, hhl⟩ := hhdr_full hnf
    have hhdr20 : 20 ≤ b.header.val := by have := hhl.2.2.1; omega
    obtain ⟨⟨s1, back1⟩, hs1, _, hs1_len, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out0 (by show b.header.val ≤ out0.length; rw [hout0_len, hready.len_eq]; omega))
    simp only at hs1_len hback1
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec
      (TcpSegmentRfc.begin_spec row.incarnation.ends.network outg
        (Array.to_slice (Std.Array.empty U8)) s1 (UScalar.cast UScalarTy.Usize b.plan.text))
    have hbeg : output.Conn.begin_syn bR bM eR eM row b s1
        (UScalar.cast UScalarTy.Usize b.plan.text) = ok r0 := by
      unfold output.Conn.begin_syn
      simp only [lift, bind_ok, houtg]
      exact hr0
    have hsum_some : ∃ sum s2, r0 = (some sum, s2) := by
      cases r0 with
      | mk osum s2 =>
        cases osum with
        | none =>
          exfalso
          have hemp : (Array.to_slice (Std.Array.empty U8)).length = 0 := by simp [Std.Array.empty]
          have hsl : Slice.len s1 = b.header := UScalar.eq_of_val_eq (by rw [Slice.len_val, hs1_len])
          rw [hemp, hsl] at hp0
          exact hp0.2 hhl
        | some sum => exact ⟨sum, s2, rfl⟩
    obtain ⟨sum, s2, rfl⟩ := hsum_some
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok, uncurry_apply_pair, hbeg]
    have hs2_len : s2.length = b.header.val := by
      rcases hp0 with ⟨_, hs2v, _⟩
      change s2.val.length = b.header.val
      have hopt : 20 + (TcpSegmentRfc.optBytesR outg.options).length +
          (Array.to_slice (Std.Array.empty U8)).val.length ≤ s1.length := by
        have hlen_opt := hhl.2.2.1
        have hdiv : (TcpSegmentRfc.optBytesR outg.options).length ≤
            ((TcpSegmentRfc.optBytesR outg.options).length + 0 + 3) / 4 * 4 := by omega
        have hemp : (Array.to_slice (Std.Array.empty U8)).val.length = 0 := by simp [Std.Array.empty]
        rw [hs1_len, hlen_opt, hemp]; omega
      rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ hopt]
      exact hs1_len
    have hback1_len : (back1 s2).length = len.val := by
      change (back1 s2).val.length = len.val
      rw [hback1]
      have hs2_v : s2.val.length = b.header.val := hs2_len
      change out0.val.length = len.val at hout0_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      rw [hout0_len, hready.len_eq]
      omega
    obtain ⟨out_mid, sum_mid, hmid, hmid_len⟩ := hcopy_step (back1 s2) sum hback1_len
    rw [hmid, bind_ok]
    simp only [uncurry_apply_pair]
    exact htail_step out_mid sum_mid hmid_len hhdr20
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hhdr_v := hhdr_fast hnf
    have hhdr20 : 20 ≤ b.header.val := by
      cases hs : row.incarnation.agreed.stamps <;> simp [hs] at hhdr_v <;> omega
    have hack_branch : ∃ ack : U32,
        (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
          let ack1 ← seq.wire row.incarnation.recv.next
          ok (row, ack1)
        else ok (row, 0#u32)) = ok (row, ack) := by
      split
      · obtain ⟨w, hw, _⟩ := wire_total row.incarnation.recv.next
        rw [hw, bind_ok]; exact ⟨w, rfl⟩
      · exact ⟨0#u32, rfl⟩
    obtain ⟨ack, hack_eq⟩ := hack_branch
    rw [hack_eq, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨sq32, hsq32, _⟩ := wire_total b.plan.seq
    obtain ⟨⟨s1, back1⟩, hs1, _, hs1_len, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out0 (by show b.header.val ≤ out0.length; rw [hout0_len, hready.len_eq]; omega))
    simp only at hs1_len hback1
    have hbase_bound : row.incarnation.tx_base_sum.val < 137438953472 := by
      obtain ⟨pc, hpc, hsum⟩ := hready.tx_ok.1
      change fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc at hpc
      change row.incarnation.tx_base_sum.val = pc.val + row.incarnation.ends.local_port.val +
        row.incarnation.ends.remote_port.val at hsum
      have hpc_v : pc.val < 68719476743 := pseudo_const_bound row.incarnation.ends.network pc hpc
      have hp1 : row.incarnation.ends.local_port.val ≤ 65535 := by have := row.incarnation.ends.local_port.hBounds; simp [U16.max] at this; omega
      have hp2 : row.incarnation.ends.remote_port.val ≤ 65535 := by have := row.incarnation.ends.remote_port.hBounds; simp [U16.max] at this; omega
      omega
    have hag_stamps_on_eq : row.incarnation.agreed.stamps = conn.Stamps.On →
        { row with incarnation := { row.incarnation with
            agreed := { row.incarnation.agreed with stamps := conn.Stamps.On } } } = row := by
      intro hs
      have hag_id : ∀ (a : conn.Agreed), a.stamps = conn.Stamps.On →
          { a with stamps := conn.Stamps.On } = a := by
        intro a ha; cases a; dsimp only at ha; simp [ha]
      have hinc_id : ∀ (inc : conn.Incarnation), { inc with agreed := inc.agreed } = inc := by
        intro inc; cases inc; rfl
      have hconn_id : ∀ (r : conn.Conn Bf Rn), { r with incarnation := r.incarnation } = r := by
        intro r; cases r; rfl
      rw [hag_id row.incarnation.agreed hs]
    have hts_step : ∃ ts : Option (U32 × U32),
        (do
          let (s, b1) ← match row.incarnation.agreed.stamps with
            | .Off => ok (conn.Stamps.Off, false)
            | .On => ok (conn.Stamps.On, true)
          let timestamps ← if b1 = true then do
              let i3 ← conn.Conn.tx_tsval bR bM eR eM
                { row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := s } } }
              ok (some (i3, row.incarnation.ts_recent))
            else ok none
          ok timestamps) = ok ts ∧
        s1.length = if ts.isSome then 32 else 20 := by
      cases hs : row.incarnation.agreed.stamps
      · simp [hs, hs1_len, hhdr_v]
      · obtain ⟨ts_v, hts_v⟩ := tx_tsval_total bR bM eR eM row
        simp [hs, hag_stamps_on_eq hs, hts_v, hs1_len, hhdr_v]
    obtain ⟨ts, hts_eq, hhdr_sz⟩ := hts_step
    have hpkt_sz : s1.length + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ row.incarnation.tx_max_len.val := by
      rw [hs1_len]; exact htot_le
    obtain ⟨sum, s3, hbeg, hs3_len⟩ := TcpLayerSegmentOut.begin_established_total
      row.incarnation.tx_base_sum row.incarnation.tx_max_len
      row.incarnation.ends.local_port row.incarnation.ends.remote_port
      sq32 ack b.plan.flags b.window ts s1 (UScalar.cast UScalarTy.Usize b.plan.text)
      hbase_bound hml_hi hhdr_sz hpkt_sz
    have hfinish_after_beg :
        ∃ out', (do
          let (out_mid, sum_mid) ←
            if (UScalar.cast UScalarTy.Usize b.plan.text) > 0#usize then do
              let i4 ← seq.sub0 b.plan.seq row.incarnation.send.una
              let (s4, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) (back1 s3)
                  { start := b.header }
              let (s5, s6) ← output.Conn.copy_text bR bM eR eM row sum
                (UScalar.cast UScalarTy.Usize i4) s4
              ok (index_mut_back1 s6, s5)
            else ok (back1 s3, sum)
          let (s4, index_mut_back1) ←
            core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := b.header } out_mid
          let s5 ← fictionet_proto_tcp.segment.seal s4 sum_mid
          ok (true, index_mut_back1 s5)) = ok (true, out') ∧ out'.length = len.val := by
      have hback1_len : (back1 s3).length = len.val := by
        change (back1 s3).val.length = len.val
        rw [hback1]
        have hs3_v : s3.val.length = b.header.val := hs3_len.trans hs1_len
        change out0.val.length = len.val at hout0_len
        simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
        rw [hout0_len, hready.len_eq]
        omega
      obtain ⟨out_mid, sum_mid, hmid, hmid_len⟩ := hcopy_step (back1 s3) sum hback1_len
      obtain ⟨out_fin, htail_eq, htail_len⟩ := htail_step out_mid sum_mid hmid_len hhdr20
      refine ⟨out_fin, ?_, htail_len⟩
      rw [hmid, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at htail_eq
      exact htail_eq
    cases hs_m : row.incarnation.agreed.stamps <;> simp only [hs_m, bind_ok, uncurry_apply_pair]
    · simp only [Bool.false_eq_true, ↓reduceIte, hsq32, bind_ok,
        Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, uncurry_apply_pair]
      have hts_none : ts = none := by
        cases ts with | none => rfl | some _ => simp [hs_m, hhdr_v, hs1_len] at hhdr_sz
      subst hts_none
      rw [hbeg, bind_ok]; simp only [uncurry_apply_pair]
      have hag_stamps_off_eq : { row with incarnation := { row.incarnation with
          agreed := { row.incarnation.agreed with stamps := conn.Stamps.Off } } } = row := by
        have hag_id : ∀ (a : conn.Agreed), a.stamps = conn.Stamps.Off →
            { a with stamps := conn.Stamps.Off } = a := by
          intro a ha; cases a; dsimp only at ha; simp [ha]
        rw [hag_id row.incarnation.agreed hs_m]
      rw [hag_stamps_off_eq]
      exact hfinish_after_beg
    · obtain ⟨ts_v, hts_v⟩ := tx_tsval_total bR bM eR eM row
      simp only [↓reduceIte, hag_stamps_on_eq hs_m, hts_v, bind_ok, hsq32,
        Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, uncurry_apply_pair]
      have hts_some : ts = some (ts_v, row.incarnation.ts_recent) := by
        simp [hs_m, hag_stamps_on_eq hs_m, hts_v] at hts_eq; exact hts_eq.symm
      rw [← hts_some, hbeg, bind_ok]; simp only [uncurry_apply_pair]
      exact hfinish_after_beg

end Section3_WriteTotalAndReading

#print axioms write_total_of_built

end TcpLayerTopTimersRowUnsent

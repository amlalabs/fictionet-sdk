import TcpLayer.Lemmas.Timers.Tick.Close.Row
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Send.Rfc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs Inc.appendOwn appendOwn_entries appendOwn_proto NonOpenOf
  hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopRowsInvPlus (RecordsInv recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitInputs

section SendLocalAndWire

/-- Sharpened `finish_write_ok` retaining `srcPort`, `dstPort`, `flags`, and ring-buffer
payload bytes on `TcpSegmentRfc.segOf o [] s4.val`. -/
theorem finish_write_ports_and_flags {B E : Type}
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

end SendLocalAndWire

section EndpointDischarges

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
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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

end EndpointDischarges

section FrameAndRecords

/-- Unconditional `Obs.Kept` proof for `emitBaseKeptObs` across `emitCallsEvs ... emitAuxNil`
and `[.entry (.sent tx more)]`. -/
theorem emit_obs_kept_base (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (tx : Tx) (more : SendMore) :
    let evs := emitCallsEvs nm inc.pair t tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    ∀ o ∈ emitBaseKeptObs, o.Kept deviceMtu nm l inc (l ++ evs) sfx := by
  intro evs sfx o ho
  have hquiet := hostQuiet_kept (deviceMtu := deviceMtu) (inc := inc) (sfx := sfx) (l := l)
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

end FrameAndRecords

section ResidualAndAssembly

variable {M Bf Rn Rw Ow : Type}

/-- Full `RecordsInv` preservation across a single-slot `Layer.emit` `SlotStep`, combining
`rowPathCong_after_emit` and `rowSackCong_after_emit` with the changed row's `RowRecovery`,
`RowReads` preservation. -/
theorem recordsInv_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {tx : Tx} {more : SendMore}
    (H : SlotStep deviceMtu mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv deviceMtu laws s' cs)
    (hcore : SentCorePreserved row row')
    (hmax : row.send.max.val ≤ row'.send.max.val)
    (hpm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (hcm : row'.congestion.mss = row.congestion.mss)
    (hrec_new : RowRecovery row inc →
      RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hrd_new : RowReads deviceMtu row inc →
      RowReads deviceMtu row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hfirst : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false)
    (cursor : TcpLayerSackInv.SendCursor (runsLaw laws) row → TcpLayerSackInv.SendCursor (runsLaw laws) row')
    (hretry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row' (init ++ [Inc.appendOwn inc [.entry (.sent tx more)]]))
    (live : HasFourTuple row.state)
    (expiry : TcpLayerSynExpiry.Row row inc →
      TcpLayerSynExpiry.Row row' (Inc.appendOwn inc [.entry (.sent tx more)])) :
    RecordsInv deviceMtu laws s'' cs' := by
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
    rw [H.cs_nm]; simp
  obtain ⟨hrec0, hrd0, hp0, hs0⟩ := (hold.records at_ row H.slot).last inc hlast
  exact recordsInv_after H hold
    ⟨hrec_new hrec0, hrd_new hrd0,
      rowPathCong_after_emit hp0 hcore hpm hcm,
      rowSackCong_after_emit hs0 hcore hmax hfirst cursor⟩
    (TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_snoc_match matched (TcpLayerTopFrame.appendOwn_entries inc _)
      rfl rfl hcore.closing_state.1.mp
      hcore.orphaned_eq hcore.time_wait_eq hcore.tw_at_far_eq) hretry
    (fun _ => .of_four (hcore.hasFourTuple_iff.mpr live)) expiry

end ResidualAndAssembly

#print axioms emit_finAfter_obl
#print axioms emit_obs_kept_base
#print axioms recordsInv_after_emit

end TcpLayerTopTimersRowEmitInputs

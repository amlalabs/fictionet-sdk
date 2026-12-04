import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.TsSynAckPrefix
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Handshake.Reclaim
/-! # Row emit: the Timestamps clauses of `SendRules`

The `tsSynAck`, `tsOn` and `tsVals` clauses of `TcpProtoSpec.SendRules` for the segment a row
emits, each from the facts in hand when it goes out (`EmitSendCtx`).

`write_opts` reads the emitted segment's options back from `output.Conn.write` for every plan,
and `write_ts_facts` its Timestamps option: unlike `TcpLayerTopTimersRowEmitActive.write_wire_facts`
they need no facts about the plan's URG, ECE and CWR bits, which only the flag readback uses. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerTopTimersRowEmitActive (stampsIsOn options_wire_facts)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopEmitSendHTsFill

/-! ## The Timestamps option `write` puts on the wire -/

/-- `output.Conn.outgoing` takes its options from `output.Conn.options` of the plan's flags. -/
theorem outgoing_options {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    output.Conn.options iR iM eR eM c pl.flags (pl.text > 0#u64) = ok o.options := by
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨c1, ack⟩, hc1, h⟩ := bind_ok_inv h
  have hc1_eq : c1 = c := by
    split at hc1
    · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1; exact (Prod.mk.inj (ok_inj hc1)).1.symm
    · exact (Prod.mk.inj (ok_inj hc1)).1.symm
  rw [hc1_eq] at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e0, ecn_on⟩, he0, h⟩ := bind_ok_inv h
  have he0_eq : e0 = c.incarnation.agreed.ecn := by
    cases he : c.incarnation.agreed.ecn <;> rw [he] at he0 <;>
      exact (Prod.mk.inj (ok_inj he0)).1.symm
  obtain ⟨⟨e1, ecn_en⟩, he1, h⟩ := bind_ok_inv h
  have he1_eq : e1 = c.incarnation.ecn.enabled := by
    cases he : c.incarnation.ecn.enabled <;> rw [he] at he1 <;>
      exact (Prod.mk.inj (ok_inj he1)).1.symm
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s0, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hs0 : s0 = c.incarnation.send := by
    split at hfl0
    · obtain ⟨_, _, hfl0⟩ := bind_ok_inv hfl0
      exact (Prod.mk.inj (ok_inj hfl0)).1.symm
    · split at hfl0
      · obtain ⟨_, _, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨_, _, hfl0⟩ := bind_ok_inv hfl0
        exact (Prod.mk.inj (ok_inj hfl0)).1.symm
      · exact (Prod.mk.inj (ok_inj hfl0)).1.symm
  subst hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨opts, hopts, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have hc_rest : { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with ecn := e0 },
      send := c.incarnation.send,
      ecn := { c.incarnation.ecn with enabled := e1 } } } = c := by
    rw [he0_eq, he1_eq]
  rw [hc_rest] at hopts
  exact hopts


/-- Copy of the file-private lemma of `TcpLayerTopTimersRowEmitActive`. -/
private theorem testBit_and_mask_ne_zero (f mask : U8) (k : Nat)
    (hm : mask.val = 2 ^ k) :
    ((f &&& mask) != 0#u8) = f.val.testBit k := by
  have hval : (f &&& mask).val = if f.val.testBit k then 2 ^ k else 0 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
    cases f.val.testBit k <;> simp
  cases hb : f.val.testBit k with
  | true =>
    rw [hb] at hval
    simp only [↓reduceIte] at hval
    apply bne_iff_ne.mpr
    intro heq
    have hv := congrArg UScalar.val heq
    rw [hval] at hv
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    change 2 ^ k = 0 at hv
    omega
  | false =>
    rw [hb] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval
    apply bne_eq_false_iff_eq.mpr
    exact UScalar.eq_of_val_eq hval

/-- Copy of the file-private lemma of `TcpLayerTopTimersRowEmitActive`. -/
private theorem seg_tsValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.tsValues = match s.timestamps with
      | some t => [(UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)]
      | none => [] := by
  unfold Segment.tsValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

/-- Copy of the file-private lemma of `TcpLayerTopTimersRowEmitActive`. -/
private theorem finish_write_segOf_eq {B E : Type}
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
    ∃ (pay : List U8),
      Encodes (rowNet c.ends.network)
        (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay))
        (tcpOcts out'.val) := by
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
  have hmid_facts : ∃ (s4 : Slice U8),
      out1.val = s2.val ++ s4.val ∧ s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3); subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid); subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _; rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨_, _, _, hs4l, hsum1⟩ :=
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
      exact ⟨s4, hout2, hs4len, hsum1⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid); subst e1 e2
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨(Std.Array.empty U8).to_slice, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
  obtain ⟨s4, hout2, hs4len, hsum1⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5); subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]; simp only [List.drop_zero, Nat.sub_zero]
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
  have h16 : (16#usize : Usize).val = 16 := rfl
  have hbh20 : 20 ≤ b.header.val := by
    have hlen := hhl.2.2.1
    rw [Slice.len_val] at hlen
    have hs1v : s1.val.length = b.header.val := hs1l
    omega
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      show (16#usize : Usize).val + 2 ≤ s2.val.length
      rw [h16, hs2l]; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq; obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by
    cases c.ends.network <;> rfl
  have henc : tcpOcts (s6.val ++ s4.val) =
      WireRoundTrip.encode (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = WireRoundTrip.optionBytes [] := rfl
    change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
    rw [← hnet_eq, hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  refine ⟨s4.val, ?_⟩
  rw [hout3, henc]
  have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
  simp only [List.append_nil, List.length_nil] at hal
  apply WireRoundTrip.encode_encodes
  · refine ⟨?_, ?_⟩
    · intro x hxm
      simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
      exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
    · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
  · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length]
    rw [hal, hs4len, ← hnet_eq]
    exact Nat.le_trans (by omega) hmax_opt

/-- The options `output.Conn.write` puts on the segment, for any plan: those of
`output.Conn.options` on the full header, or on the fast established header (no SYN) only the
Timestamps option the row's agreement asks for, with TSval the row's clock and TSecr TS.Recent. -/
theorem write_opts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    ∃ s, seg.options = TcpSegmentRfc.optsOf s ∧
      (output.Conn.options iR iM eR eM c b.plan.flags (b.plan.text > 0#u64) = ok s ∨
        (b.plan.flags.val.testBit 1 = false ∧
          ∃ ts, s = TcpLayerSegmentOut.estSummary ts ∧
            ts.isSome = stampsIsOn c.incarnation.agreed.stamps ∧
            ∀ p, ts = some p →
              conn.Conn.tx_tsval iR iM eR eM c = ok p.1 ∧ p.2 = c.incarnation.ts_recent)) := by
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, _, _, _⟩ :=
      TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM c b.plan b
        ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1; have h2 := (hspan hp).2.1
        have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      rw [htv] at htot_le; omega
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
      b.plan.text.val % 2 ^ System.Platform.numBits := by rw [UScalar.cast_val_eq]; rfl
  generalize UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _; rw [this, hi1v]
  obtain ⟨nf, hnf, h⟩ := bind_ok_inv h
  split at h
  · -- Full-header path (`begin_syn` -> `outgoing` -> `segment.begin`).
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg
    simp only [lift, bind_ok] at hbeg
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0; obtain rfl := ok_inj hr0
    simp only [hemp] at hp0; obtain ⟨hhl, hs2v, hhs⟩ := hp0
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b o out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
    have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay) :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    have hopt_eq : (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay)).options =
        TcpSegmentRfc.optsOf o.options := by
      simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]
    exact ⟨o.options, hopt_eq, Or.inl (outgoing_options iR iM eR eM c b.plan b.window o ho)⟩
  · -- Fast established path (`needs_full_header = false` → `SYN = 0` and `cold_mask &&& COLD_TX = 0`).
    rename_i hfast
    have hnf_f : nf = false := Bool.eq_false_iff.mpr hfast
    unfold output.Conn.needs_full_header at hnf
    simp only [lift, bind_ok] at hnf
    have hor_f : ((b.plan.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = false :=
      (ok_inj hnf).trans hnf_f
    have hsyn_f : b.plan.flags.val.testBit 1 = false := by
      have h1 := (Bool.or_eq_false_iff.mp hor_f).1
      rwa [testBit_and_mask_ne_zero b.plan.flags arrive.SYN 1 (by simp [arrive.SYN])] at h1
    have hcm0 : (c.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
      have h2 := (Bool.or_eq_false_iff.mp hor_f).2
      have heq := bne_eq_false_iff_eq.mp h2
      have hv := congrArg UScalar.val heq
      rwa [UScalar.val_and] at hv
    have hcold_f : coldTx c = false := by
      by_contra hne_c
      exact ready.cold_tx_sound (Bool.eq_true_of_not_eq_false hne_c) hcm0
    obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
    have hc1_eq : c1 = c := by
      split at hack
      · obtain ⟨_, _, hack⟩ := bind_ok_inv hack; exact (Prod.mk.inj (ok_inj hack)).1.symm
      · exact (Prod.mk.inj (ok_inj hack)).1.symm
    rw [hc1_eq] at h
    obtain ⟨⟨st0, b_st⟩, hstb, h⟩ := bind_ok_inv h
    have hst_eq : st0 = c.incarnation.agreed.stamps ∧ b_st = stampsIsOn c.incarnation.agreed.stamps := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hstb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstb) <;> exact ⟨rfl, rfl⟩
    obtain ⟨hst0_eq, hbst_eq⟩ := hst_eq
    have hc_st : { c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := st0 } } } = c := by
      rw [hst0_eq]
    simp only [uncurry_apply_pair, hc_st] at h
    obtain ⟨timestamps, hts_step, h⟩ := bind_ok_inv h
    have hts_facts : timestamps.isSome = stampsIsOn c.incarnation.agreed.stamps ∧
        ∀ p, timestamps = some p → conn.Conn.tx_tsval iR iM eR eM c = ok p.1 ∧ p.2 = c.incarnation.ts_recent := by
      rw [hbst_eq] at hts_step
      cases hs : c.incarnation.agreed.stamps with
      | On =>
        simp only [hs, stampsIsOn, ↓reduceIte] at hts_step
        obtain ⟨tv, htv, hts_step⟩ := bind_ok_inv hts_step
        obtain rfl := ok_inj hts_step
        exact ⟨rfl, fun p hp => by obtain rfl := Option.some.inj hp; exact ⟨htv, rfl⟩⟩
      | Off =>
        simp only [hs, stampsIsOn, Bool.false_eq_true, ↓reduceIte] at hts_step
        obtain rfl := ok_inj hts_step
        exact ⟨rfl, fun _ hp => by cases hp⟩
    obtain ⟨sq, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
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
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b _ out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
    have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf _ [] pay) :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    have hopt_eq : (WireRoundTrip.sent (rowNet c.ends.network)
        (TcpSegmentRfc.segOf
          { source_port := c.ends.local_port, destination_port := c.ends.remote_port,
            sequence := sq, acknowledgment := ack, flags := b.plan.flags,
            window := b.window, urgent := 0#u16, options := TcpLayerSegmentOut.estSummary timestamps }
          [] pay)).options = TcpSegmentRfc.optsOf (TcpLayerSegmentOut.estSummary timestamps) := by
      simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]
    exact ⟨_, hopt_eq, Or.inr ⟨hsyn_f, timestamps, rfl, hts_facts⟩⟩


/-- The Timestamps option `output.Conn.write` puts on the segment, for any plan: present exactly
when Timestamps are agreed or the segment is an active `<SYN>` offering them, with TSval the row's
clock and TSecr TS.Recent (0 on an active `<SYN>`). -/
theorem write_ts_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    let syn := b.plan.flags.val.testBit 1
    let ack := b.plan.flags.val.testBit 4
    (!seg.tsValues.isEmpty) = (stampsIsOn c.incarnation.agreed.stamps ||
      (syn && !ack && TcpLayerUser.connSynTimestampOffer c)) ∧
    (∀ q ∈ seg.tsValues,
      (∃ tv, conn.Conn.tx_tsval iR iM eR eM c = ok tv ∧ q.1 = UInt32.ofNat tv.val) ∧
      q.2 = (if syn && !ack then 0 else UInt32.ofNat c.incarnation.ts_recent.val)) := by
  obtain ⟨s, hopt_eq, hs | ⟨hsyn_f, timestamps, rfl, hts_facts⟩⟩ :=
    write_opts iR iM eR eM c b len out out' seg ready hspan hwr hencs
  · obtain ⟨_, _, _, hts_some, hts_val⟩ := options_wire_facts iR iM eR eM c b.plan.flags _ s hs
    refine ⟨?_, ?_⟩
    · rw [seg_tsValues_of_opts _ _ hopt_eq]
      cases ht : s.timestamps <;> rw [ht] at hts_some <;> simp [← hts_some]
    · intro q hq
      rw [seg_tsValues_of_opts _ _ hopt_eq] at hq
      cases ht : s.timestamps with
      | none => rw [ht] at hq; cases hq
      | some ts =>
        rw [ht] at hq; simp only [List.mem_singleton] at hq; subst hq
        obtain ⟨htv_ok, hec_eq⟩ := hts_val ts ht
        refine ⟨⟨ts.value, htv_ok, rfl⟩, ?_⟩
        rw [hec_eq]; cases (b.plan.flags.val.testBit 1 && !b.plan.flags.val.testBit 4) <;> rfl
  · refine ⟨?_, ?_⟩
    · rw [seg_tsValues_of_opts _ _ hopt_eq, hsyn_f]
      cases ht : timestamps with
      | none => rw [ht] at hts_facts; simp [← hts_facts.1, TcpLayerSegmentOut.estSummary]
      | some p => rw [ht] at hts_facts; simp [← hts_facts.1, TcpLayerSegmentOut.estSummary]
    · intro q hq
      rw [seg_tsValues_of_opts _ _ hopt_eq] at hq
      cases ht : timestamps with
      | none => rw [ht] at hq; simp [TcpLayerSegmentOut.estSummary] at hq
      | some p =>
        rw [ht] at hq; simp [TcpLayerSegmentOut.estSummary] at hq
        rw [hq]
        obtain ⟨htv_ok, hec_eq⟩ := hts_facts.2 p ht
        rw [hsyn_f, hec_eq]
        exact ⟨⟨p.1, htv_ok, rfl⟩, rfl⟩


/-! ## The clauses -/

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}


namespace CtxTs

variable (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-- The Timestamps option of the emitted segment, as `write` builds it. -/
theorem wire_ts :
    (!seg.tsValues.isEmpty) = (stampsIsOn row.incarnation.agreed.stamps ||
      (s'.built.plan.flags.val.testBit 1 && !s'.built.plan.flags.val.testBit 4 &&
        TcpLayerUser.connSynTimestampOffer row)) ∧
    (∀ q ∈ seg.tsValues,
      (∃ tv, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok tv ∧ q.1 = UInt32.ofNat tv.val) ∧
      q.2 = (if s'.built.plan.flags.val.testBit 1 && !s'.built.plan.flags.val.testBit 4 then 0
        else UInt32.ofNat row.incarnation.ts_recent.val)) :=
  write_ts_facts _ _ _ _ row s'.built hd.len out out' seg C.ready C.hspan C.hwr C.hencs

/-- A row in SYN-SENT sends only its `<SYN>`, which carries no ACK. -/
theorem not_synSent_of_ack (ha : seg.header.flags.ack = true) : row.state ≠ .SynSent := by
  intro hst
  have hst' : row.incarnation.state = .SynSent := hst
  have hb1 := (C.hff.synSent_only hst').2.2
  have hfl := C.hff.syn_flags hb1
  rw [hst'] at hfl
  have hb4 : s'.built.plan.flags.val.testBit 4 = false := by rw [hfl]; unfold arrive.SYN; decide
  rw [C.hack_bit, hb4] at ha
  cases ha

/-- Once the peer's SYN is processed the row has left SYN-SENT. -/
theorem not_synSent_of_peerSyn (hps : (peerSyn inc.proto).isSome = true) : row.state ≠ .SynSent := by
  intro hst
  have hp := C.hrm0.phase_eq
  have hst' : row.incarnation.state = .SynSent := hst
  unfold phase rowPhase at hp
  simp only [hps, Bool.true_and] at hp
  rw [hst] at hp
  simp only [ite_true] at hp
  split at hp <;> split at hp <;> cases hp

end CtxTs

theorem tsOn_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    tsOkNow inc.agreed inc.proto = true →
      (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
        (emitTx s' row inc hd out' seg).seg.tsValues ≠ [] := by
  intro hok _
  change seg.tsValues ≠ []
  have hok' := hok
  unfold tsOkNow handshakeSeen at hok'
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨hps, -⟩, htsOk⟩, -⟩, -⟩ := hok'
  have hne := CtxTs.not_synSent_of_peerSyn C hps
  have hag := (C.hrm0.agreed_sync C.hft hne).2.2.2.1
  rw [htsOk] at hag
  have hon : row.incarnation.agreed.stamps = .On := by
    change row.agreed.stamps = .On
    cases h : row.agreed.stamps with
    | On => rfl
    | Off => rw [h] at hag; cases hag
  have hw := (CtxTs.wire_ts C).1
  rw [hon] at hw
  intro hnil
  rw [hnil] at hw
  simp at hw

theorem tsVals_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    ∀ q ∈ (emitTx s' row inc hd out' seg).seg.tsValues,
      (q.1 = (tcpLocalConfigOf config.receive_bytes key).tsValue (rowNet row.ends.network)
            (emitTx s' row inc hd out' seg).seg.header.srcPort
            (emitTx s' row inc hd out' seg).seg.header.dstPort
            (emitTx s' row inc hd out' seg).t ∨
        (emitTx s' row inc hd out' seg).seg.header.flags.rst = true ∧
          (ended inc.proto = true ∨ awaitingRstClose inc.proto = true ∨
            tsOkNow inc.agreed inc.proto = false) ∧
          q.1 = 0) ∧
      ((emitTx s' row inc hd out' seg).seg.header.flags.ack = true →
        (match tsState inc.agreed inc.proto with
          | some c => q.2 = c.st.tsRecent
          | none => (emitTx s' row inc hd out' seg).seg.isSynAck = true ∧
              crossingSyns inc.proto = true) ∨
          (emitTx s' row inc hd out' seg).seg.header.flags.rst = true ∧
            q.2 ∈ lastRxTsVals inc.proto) := by
  intro q hq
  change q ∈ seg.tsValues at hq
  show (q.1 = (tcpLocalConfigOf config.receive_bytes key).tsValue (rowNet row.ends.network)
      seg.header.srcPort seg.header.dstPort s'.clock.val ∨ _) ∧ (seg.header.flags.ack = true → _)
  obtain ⟨⟨tv, htv, hq1⟩, hq2⟩ := (CtxTs.wire_ts C).2 q hq
  refine ⟨Or.inl ?_, fun ha => Or.inl ?_⟩
  · rw [hq1, C.wire_bits.1, C.wire_bits.2.1, ← C.hrm0.pair_eq C.hft, ← C.hnow]
    have hoff := C.hRows.ts_offset_sync at_ row C.hslot C.hft
    obtain ⟨native, nativeRun, nativeClock⟩ :=
      TcpLayerTopCloseSpec.tx_tsval_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row
    rw [htv] at nativeRun
    obtain rfl := Result.ok_injective nativeRun
    rw [nativeClock]
    apply UInt32.toNat_inj.mp
    have hnet : rowNet row.ends.network = (match row.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
      cases row.ends.network <;> rfl
    have hoff' : row.send_cold.ts_offset.val = tcpTsOffset key (rowNet row.ends.network)
        (UInt16.ofNat row.ends.local_port.val) (UInt16.ofNat row.ends.remote_port.val) % 4294967296 := by
      rw [hnet]; exact hoff
    simp only [endsToPair, LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq,
      UInt32.toNat_add, UInt32.toNat_ofNat']
    rw [hoff']
    omega
  · have hb4 : s'.built.plan.flags.val.testBit 4 = true := C.hack_bit.symm.trans ha
    have hne := CtxTs.not_synSent_of_ack C ha
    have hon : row.agreed.stamps = .On := by
      have hw := (CtxTs.wire_ts C).1
      have hnn : seg.tsValues.isEmpty = false := by
        cases h : seg.tsValues with
        | nil => rw [h] at hq; cases hq
        | cons _ _ => rfl
      rw [hnn, hb4] at hw
      change true = (stampsIsOn row.agreed.stamps || _) at hw
      cases h : row.agreed.stamps with
      | On => rfl
      | Off => rw [h] at hw; simp at hw
    obtain ⟨hsome, -, -, -, -, -, hrec⟩ := C.hrm0.ts_sync C.hft hon
    rw [hb4] at hq2
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hq2
    cases htc : tsState inc.agreed inc.proto with
    | none => rw [htc] at hsome; cases hsome hne
    | some tc => exact hq2.trans (hrec tc htc).1.symm

/-- RFC 7323 section 3.2: a `<SYN,ACK>` carries Timestamps only answering a peer initial SYN
that carried them, or with crossing SYNs after our initial SYN carried them.

The emitted `<SYN,ACK>` carries Timestamps only with Timestamps agreed. If we sent a `<SYN,ACK>`
before, the first one carried Timestamps too (`syn_ack_ts_stamps`), and its own `SendOk` in the
log gives the clause on its prefix, which a longer log keeps. Otherwise either we sent no SYN yet
(passive SYN-RECEIVED: the peer SYNs are the peer's initial SYN alone, and the agreement needs a
peer SYN with Timestamps), or every SYN we sent is an initial SYN, which outside SYN-SENT with our
SYN unacknowledged means crossing SYNs (`syn_unacked_syn_acks`), and with Timestamps agreed one of
our SYNs carried them (`crossing_offers` before the crossing options settle, `AgreedOk` after). -/
theorem tsSynAck_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).seg.isSynAck = true →
      (emitTx s' row inc hd out' seg).seg.tsValues ≠ [] →
        (peerInitialSynHas inc.proto fun o => !o.tsValues.isEmpty) = true ∨
          crossingSyns inc.proto = true ∧
            ((ourSyns inc.proto).any fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true := by
  intro hsa hts
  change seg.isSynAck = true at hsa
  change seg.tsValues ≠ [] at hts
  have hsa' := hsa
  unfold Segment.isSynAck at hsa'
  obtain ⟨hsyn, hack⟩ := (Bool.and_eq_true _ _).mp hsa'
  have hb4 : s'.built.plan.flags.val.testBit 4 = true := C.hack_bit.symm.trans hack
  have hb1 : s'.built.plan.flags.val.testBit 1 = true := C.hsyn.symm.trans hsyn
  have hne : row.state ≠ .SynSent := CtxTs.not_synSent_of_ack C hack
  -- Timestamps are agreed: the `<SYN,ACK>` carries them only then
  have hon : row.agreed.stamps = .On := by
    have hw := (CtxTs.wire_ts C).1
    have hnn : seg.tsValues.isEmpty = false := by
      cases h : seg.tsValues with
      | nil => exact absurd h hts
      | cons _ _ => rfl
    rw [hnn, hb4] at hw
    change true = (stampsIsOn row.agreed.stamps || _) at hw
    cases h : row.agreed.stamps with
    | On => rfl
    | Off => rw [h] at hw; simp at hw
  -- our SYN is unacknowledged: a SYN goes at SND.NXT = ISS outside SYN-SENT
  have hnext : row.incarnation.send.next = row.incarnation.send.iss :=
    (C.hff.syn_only_at_unacked hb1).resolve_left hne
  have hune := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  have hiu := C.ready.iss_una
  have huna : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have hv := congrArg UScalar.val hnext
    change row.send.next.val = row.send.iss.val at hv
    omega
  -- the log of the row's connection is valid
  obtain ⟨net0, -, -, het0⟩ :=
    (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [C.hcs_nm]; simp)
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0 inc.agreed
      inc.proto := het0.2.2.2.2.1
  have hEvs : ∀ pe ∈ withPrefix inc.proto,
      EventOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed pe := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := hvalid
    exact hevok
  cases hfa : (ourSyns inc.proto).find? (·.isSynAck) with
  | some s1 =>
    -- an earlier `<SYN,ACK>` of ours carried Timestamps and met the clause when it went out
    obtain ⟨-, hs1ts⟩ := C.hrm0.syn_ack_ts_stamps C.hft s1 hfa
    have hs1ts' : (!s1.tsValues.isEmpty) = true := by rw [hs1ts, hon]
    have hs1mem : s1 ∈ ourSyns inc.proto := List.mem_of_find?_eq_some hfa
    have hs1sa : s1.isSynAck = true := List.find?_some hfa
    obtain ⟨l0, r0, x, hsplit, hxs⟩ := TcpLayerTopTsSynAckPrefix.sent_of_mem_ourSyns hs1mem
    have hmem : (l0, Event.sent x) ∈ withPrefix inc.proto := by
      rw [hsplit]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid l0 r0 _
    have hok : SendOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed l0 x :=
      (hEvs _ hmem).2.2.2.2.2.2
    obtain ⟨-, hrules, -⟩ := hok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, htsSA, -⟩ := hrules
    have hxsa : x.seg.isSynAck = true := by rw [hxs]; exact hs1sa
    have hxts : x.seg.tsValues ≠ [] := by
      rw [hxs]; intro hnil; rw [hnil] at hs1ts'; simp at hs1ts'
    rw [hsplit]
    rcases htsSA hxsa hxts with h | ⟨h1, h2⟩
    · exact Or.inl (TcpLayerTopTsSynAckPrefix.peerInitialSynHas_append h)
    · exact Or.inr ⟨TcpLayerTopTsSynAckPrefix.crossingSyns_append h1,
        TcpLayerTopTsSynAckPrefix.ourSyns_any_append h2⟩
  | none =>
    have hnoSA : ∀ s ∈ ourSyns inc.proto, s.isSynAck = false := fun s hs =>
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfa s hs)
    have hpw := (C.hrm0.agreed_scaling_sync C.hft hne).2.2 hon
    by_cases hnil : ourSyns inc.proto = []
    · -- no SYN of ours yet: SYN-RECEIVED, whose only peer SYN is the peer's initial SYN
      have hph := C.hrm0.phase_eq
      have hnsync : phase inc.agreed inc.proto ≠ .synchronized := fun h =>
        TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvalid
          C.hrm0.not_ended h hnil
      have hphS : phase inc.agreed inc.proto = .synReceived := by
        rw [hph] at hnsync ⊢
        have hft := C.hft
        unfold rowPhase at hnsync ⊢
        cases hst : row.state <;> simp only [hst] at hnsync hft hne ⊢ <;>
          simp_all [HasFourTuple]
      have hfin := TcpLayerTopRowEmitRecords.ourFinSeq_none_of_phase_synReceived hphS
      rw [TcpLayerTopRowEmitRecords.peerSyns_unsent hEvs hnil hfin] at hpw
      left
      unfold peerInitialSynHas
      cases hpi : peerInitialSyn inc.proto with
      | none => rw [hpi] at hpw; simp at hpw
      | some s0 => rw [hpi] at hpw; simpa using hpw
    · -- every SYN of ours is an initial SYN: crossing SYNs
      have hcross : crossingSyns inc.proto = true := by
        cases hc : crossingSyns inc.proto with
        | true => rfl
        | false =>
          obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hnil
          have h := (C.hrm0.syn_unacked_syn_acks C.hft huna hne hc s hs).1
          rw [hnoSA s hs] at h
          cases h
      have hlt : row.send.iss.val < row.send.max.val := by
        have h1 := C.ready.iss_next
        have h2 := C.ready.next_max
        have hmaxne : row.send.max.val ≠ row.send.iss.val := fun h =>
          hnil (C.hrm0.unsent_syn_no_syns C.hft h).1
        omega
      have hest : established inc.agreed inc.proto = false := by
        obtain ⟨-, -, -, hsAck, -⟩ := C.hrm0.snd_sync C.hft hlt
        unfold established
        rw [hsAck, huna]
        simp
      have hoursTs : (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true := by
        cases hset : crossingOptionsSettled inc.proto with
        | false => exact ((C.hrm0.crossing_offers C.hft hest hcross hset).2 hon).2
        | true =>
          have hag := TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvalid
          have hts_ok : inc.agreed.tsOk = true := by
            rw [(C.hrm0.agreed_sync C.hft hne).2.2.2.1, hon]
          have hps : (peerSyn inc.proto).isSome = true := by
            unfold crossingSyns at hcross
            obtain ⟨r, hr, hrp⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hcross).2
            obtain ⟨hri, hrpr⟩ := (Bool.and_eq_true _ _).mp hrp
            unfold Segment.isInitialSyn at hri
            unfold peerSyn
            rw [List.find?_isSome]
            exact ⟨r, hr, by simp [Segment.isSyn, ((Bool.and_eq_true _ _).mp hri).1, hrpr]⟩
          have hhs : handshakeSeen inc.proto = true := by
            unfold handshakeSeen
            rw [hps]
            simp [hnil]
          have h2 := hag.2 hhs
          dsimp only at h2
          obtain ⟨-, h3⟩ := h2
          cases hno : (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) with
          | true => rfl
          | false =>
            have hc2 : ¬ (((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
                (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty)) = true) := by
              rw [hno, Bool.and_false]; exact Bool.false_ne_true
            rw [ite_eq_left hcross, ite_eq_right hc2, ite_eq_left hset, hts_ok] at h3
            cases h3
      right
      refine ⟨hcross, ?_⟩
      obtain ⟨s, hs, hsts⟩ := List.any_eq_true.mp hoursTs
      have hsts' : (!s.tsValues.isEmpty) = true := hsts
      apply List.any_eq_true.mpr
      refine ⟨s, hs, ?_⟩
      show (s.isInitialSyn && !s.tsValues.isEmpty) = true
      have hsyn_s : s.isSyn = true := by
        unfold ourSyns at hs; exact (List.mem_filter.mp hs).2
      have hnsa := hnoSA s hs
      unfold Segment.isSyn at hsyn_s
      unfold Segment.isSynAck at hnsa
      rw [hsyn_s, Bool.true_and] at hnsa
      rw [hsts', Bool.and_true]
      simp [Segment.isInitialSyn, hsyn_s, hnsa]

end TcpLayerTopEmitSendHTsFill

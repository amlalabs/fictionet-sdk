import LinkNdOptionWrites
import LinkNdSender
import PzProofs
import LinkWire.Constants

/-! # What `PutOption::new` builds

For each option, the emitter `PutOption::new` returns and the octets it
writes (`LinkNdOptionWrites.Left`), or why it refuses. -/

open Aeneas Aeneas.Std Result Wire
open fictionet_proto_link fictionet_codec CodecMeaning Library LinkNdOptionWrites

namespace LinkNdOptionNew

/-- Two `PutArray`s, from `Seq::new`, write the first array and then the
second. -/
theorem left_seq {N : Usize} (kind units : U8) (a : Std.Array U8 N) :
    Writes (seqI N)
      ⟨⟨Std.Array.make 2#usize [kind, units], 0#usize⟩, ⟨a, 0#usize⟩, false, false, false⟩
      ([kind, units] ++ a.val) :=
  seq_writes _ _ (putArray_writes _ _ rfl) (putArray_writes _ _ rfl) _ rfl

theorem new_link_source (mac : Std.Array U8 6#usize) (bytes : Slice U8) :
    ∃ e, ndp.PutOption.new (.SourceLinkLayer mac) bytes = ok (.Ok e) ∧
      Left e ([1#u8, 1#u8] ++ mac.val) := by
  refine ⟨.Link ⟨⟨Std.Array.make 2#usize [1#u8, 1#u8], 0#usize⟩,
    ⟨ndp.option_fixed.LinkBody.toBytes { address := mac }, 0#usize⟩, false, false, false⟩, ?_, ?_⟩
  · simp [ndp.PutOption.new, ndp.option_fixed.header, ndp.option_fixed.LinkBody.pz_write_eq,
      emit.PutArray.new, parse.Seq.new, LinkWire.option_source_link_layer_eq]
  · show Writes (seqI 6#usize) _ _
    simpa [ndp.option_fixed.LinkBody.bytes] using left_seq 1#u8 1#u8
      (ndp.option_fixed.LinkBody.toBytes { address := mac })

theorem new_link_target (mac : Std.Array U8 6#usize) (bytes : Slice U8) :
    ∃ e, ndp.PutOption.new (.TargetLinkLayer mac) bytes = ok (.Ok e) ∧
      Left e ([2#u8, 1#u8] ++ mac.val) := by
  refine ⟨.Link ⟨⟨Std.Array.make 2#usize [2#u8, 1#u8], 0#usize⟩,
    ⟨ndp.option_fixed.LinkBody.toBytes { address := mac }, 0#usize⟩, false, false, false⟩, ?_, ?_⟩
  · simp [ndp.PutOption.new, ndp.option_fixed.header, ndp.option_fixed.LinkBody.pz_write_eq,
      emit.PutArray.new, parse.Seq.new, LinkWire.option_target_link_layer_eq]
  · show Writes (seqI 6#usize) _ _
    simpa [ndp.option_fixed.LinkBody.bytes] using left_seq 2#u8 1#u8
      (ndp.option_fixed.LinkBody.toBytes { address := mac })

/-- The MTU body `new` writes. -/
def mtuBody (m : U32) : ndp.option_fixed.MtuBody :=
  { reserved := core.num.U16.to_be_bytes 0#u16, mtu := core.num.U32.to_be_bytes m }

theorem new_mtu (m : U32) (bytes : Slice U8) :
    ∃ e, ndp.PutOption.new (.Mtu m) bytes = ok (.Ok e) ∧
      Left e ([5#u8, 1#u8] ++ (beBytes 2 0 ++ beBytes 4 m.val)) := by
  refine ⟨.Mtu ⟨⟨Std.Array.make 2#usize [5#u8, 1#u8], 0#usize⟩,
    ⟨ndp.option_fixed.MtuBody.toBytes (mtuBody m), 0#usize⟩, false, false, false⟩, ?_, ?_⟩
  · simp [ndp.PutOption.new, ndp.option_fixed.header, ndp.option_fixed.MtuBody.pz_write_eq,
      emit.PutArray.new, parse.Seq.new, LinkWire.option_mtu_eq, Pz.u16_new, Pz.u32_new, mtuBody]
  · show Writes (seqI 6#usize) _ _
    simpa [ndp.option_fixed.MtuBody.bytes, LinkPz.to_be16, u32_to_be_bytes, mtuBody] using
      left_seq 5#u8 1#u8 (ndp.option_fixed.MtuBody.toBytes (mtuBody m))

/-- The Prefix Information body `new` writes. -/
def prefixBody (p : ndp.PrefixInformation) : ndp.option_fixed.PrefixBody :=
  { prefix_len := p.prefix_len, flags := LinkNdFixed.raFlags p.on_link p.autonomous,
    valid_lifetime := core.num.U32.to_be_bytes p.valid_lifetime,
    preferred_lifetime := core.num.U32.to_be_bytes p.preferred_lifetime,
    reserved := core.num.U32.to_be_bytes 0#u32,
    «prefix» := core.num.U128.to_be_bytes p.prefix }

/-- `new` checks the Prefix Information body with `sent_prefix` and, when
it passes, writes it; otherwise it refuses with `sent_prefix`'s error. -/
theorem new_prefix (p : ndp.PrefixInformation) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new (.PrefixInformation p) bytes = ok r ∧
      match r with
      | .Ok e => ndp.option_fixed.sent_prefix (prefixBody p) = ok (.Ok ()) ∧
          Left e ([3#u8, 4#u8] ++ ([p.prefix_len, LinkNdFixed.raFlags p.on_link p.autonomous] ++
            (beBytes 4 p.valid_lifetime.val ++ (beBytes 4 p.preferred_lifetime.val ++
              (beBytes 4 0 ++ beBytes 16 p.prefix.val)))))
      | .Err err => ndp.option_fixed.sent_prefix (prefixBody p) = ok (.Err err) := by
  obtain ⟨sr, hsr⟩ := LinkNdSender.sent_prefix_total (prefixBody p)
  have hsr' : ndp.option_fixed.sent_prefix
      { prefix_len := p.prefix_len, flags := LinkNdFixed.raFlags p.on_link p.autonomous,
        valid_lifetime := core.num.U32.to_be_bytes p.valid_lifetime,
        preferred_lifetime := core.num.U32.to_be_bytes p.preferred_lifetime,
        reserved := core.num.U32.to_be_bytes 0#u32,
        «prefix» := core.num.U128.to_be_bytes p.prefix } = ok sr := hsr
  have hnew : ndp.PutOption.new (.PrefixInformation p) bytes =
      (match sr with
        | .Ok _ => ok (.Ok (.Prefix ⟨⟨Std.Array.make 2#usize [3#u8, 4#u8], 0#usize⟩,
            ⟨ndp.option_fixed.PrefixBody.toBytes (prefixBody p), 0#usize⟩, false, false, false⟩))
        | .Err e => ok (.Err e)) := by
    simp only [ndp.PutOption.new]
    rw [LinkNdFixed.ra_flags_continuation]
    simp only [Pz.u32_new, lift, bind_ok, hsr']
    cases sr with
    | Ok v =>
      simp only [Library.result_branch_ok, bind_ok, ndp.option_fixed.header, emit.PutArray.new,
        ndp.option_fixed.PrefixBody.pz_write_eq, parse.Seq.new, LinkWire.option_prefix_information_eq,
        prefixBody]
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
  rw [hnew]
  cases sr with
  | Ok v =>
    cases v
    refine ⟨_, rfl, hsr, ?_⟩
    show Writes (seqI 30#usize) _ _
    simpa [ndp.option_fixed.PrefixBody.bytes, prefixBody, u32_to_be_bytes, u128_to_be_bytes] using
      left_seq 3#u8 4#u8 (ndp.option_fixed.PrefixBody.toBytes (prefixBody p))
  | Err e => exact ⟨_, rfl, hsr⟩

/-- The octets of the span `s` of `bytes`. -/
abbrev spanOf (s : parse.Span) (bytes : Slice U8) : List U8 :=
  (bytes.val.drop s.start.val).take (s.end.val - s.start.val)

theorem span_of_ok (s : parse.Span) (bytes : Slice U8) (h1 : s.start.val ≤ s.end.val)
    (h2 : s.end.val ≤ bytes.val.length) :
    ∃ v : Slice U8, parse.Span.of s bytes = ok (some v) ∧ v.val = spanOf s bytes := by
  have hc : s.start ≤ s.end ∧ s.end ≤ bytes.length := ⟨h1, h2⟩
  simp only [parse.Span.of, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, hc, and_self, ↓reduceIte]
  exact ⟨_, rfl, by simp [List.slice]⟩

theorem span_of_none (s : parse.Span) (bytes : Slice U8)
    (h : ¬ (s.start.val ≤ s.end.val ∧ s.end.val ≤ bytes.val.length)) :
    parse.Span.of s bytes = ok none := by
  have hc : ¬ (s.start ≤ s.end ∧ s.end ≤ bytes.length) := h
  simp only [parse.Span.of, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, hc, ↓reduceIte]

theorem span_length (s : parse.Span) (bytes : Slice U8) (h1 : s.start.val ≤ s.end.val)
    (h2 : s.end.val ≤ bytes.val.length) : (spanOf s bytes).length = s.end.val - s.start.val := by
  simp only [spanOf, List.length_take, List.length_drop]
  omega

/-- What `PutOption::new` gives a Redirected Header option: an emitter of
its type, its length in 8-octet units, six zero octets and the data, or a
refusal when that length is not a whole number of units that fit 8 bits. -/
theorem new_redirected (s : parse.Span) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new (.RedirectedHeader s) bytes = ok r ∧
      match r with
      | .Ok e => ∃ units : U8, 8 * units.val = (spanOf s bytes).length + 8 ∧
          Left e ([4#u8, units] ++ (beBytes 2 0 ++ beBytes 4 0) ++ spanOf s bytes)
      | .Err _ => s.start.val ≤ s.end.val → s.end.val ≤ bytes.val.length →
          (spanOf s bytes).length % 8 ≠ 0 ∨ 255 < ((spanOf s bytes).length + 8) / 8 := by
  by_cases hs : s.start.val ≤ s.end.val ∧ s.end.val ≤ bytes.val.length
  · obtain ⟨v, hv, hvv⟩ := span_of_ok s bytes hs.1 hs.2
    have hvl : v.val.length = (spanOf s bytes).length := by rw [hvv]
    have hcheck := Usize.checked_add_bv_spec (Slice.len v) 8#usize
    simp only [ndp.PutOption.new, hv, bind_ok, core.option.Option.ok_or_some, result_branch_ok]
    cases hadd : Usize.checked_add (Slice.len v) 8#usize with
    | none =>
      simp only [hadd] at hcheck
      refine ⟨.Err .Length, ?_, fun _ _ => Or.inr ?_⟩
      · simp [lift, core.option.Option.ok_or_none, result_branch_err, result_residual_same]
      · have : Usize.max < v.val.length + 8 := by simpa using hcheck
        have hm : 4294967295 ≤ Usize.max := by scalar_tac
        omega
    | some c =>
      simp only [hadd] at hcheck
      have hcv : c.val = (spanOf s bytes).length + 8 := by
        rw [hcheck.2.1, ← hvl]; simp
      simp only [lift, bind_ok, core.option.Option.ok_or_some, result_branch_ok,
        core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
      by_cases hm : c.val % 8 = 0
      · obtain ⟨q, hq, hqv⟩ := UScalar.div_spec c (y := 8#usize) (by decide)
        have hm' : (c.val % (8#usize).val == 0) = true := by simpa using hm
        simp only [hm', ↓reduceIte, hq, bind_ok]
        by_cases hbig : q > 255#usize
        · refine ⟨.Err .OptionLength, by simp [hbig], fun _ _ => Or.inr ?_⟩
          have : 255 < q.val := by scalar_tac
          rw [hqv, hcv] at this
          simpa using this
        · simp only [hbig, ↓reduceIte, ndp.option_fixed.header, emit.PutArray.new, bind_ok,
            Pz.u16_new, Pz.u32_new, ndp.option_fixed.RedirectBody.pz_write_eq, parse.Seq.new,
            emit.PutBytes.new, LinkWire.option_redirected_header_eq]
          refine ⟨_, rfl, UScalar.cast .U8 q, ?_, ?_⟩
          · have hq255 : q.val ≤ 255 := by scalar_tac
            rw [UScalar.cast_val_eq]
            simp only [UScalarTy.numBits]
            rw [Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 8 = 256 := rfl; omega), hqv, ← hcv]
            simp only [show (8#usize).val = 8 from rfl]
            omega
          · refine ⟨[4#u8, UScalar.cast .U8 q] ++ (ndp.option_fixed.RedirectBody.toBytes
                { reserved := core.num.U16.to_be_bytes 0#u16,
                  reserved_more := core.num.U32.to_be_bytes 0#u32 }).val, v.val,
              left_seq 4#u8 _ _, putBytes_writes v _ rfl, ?_⟩
            simp [ndp.option_fixed.RedirectBody.bytes, LinkPz.to_be16, u32_to_be_bytes, hvv]
      · refine ⟨.Err .OptionLength, by simp [hm],
          fun _ _ => Or.inl ?_⟩
        rw [hcv] at hm
        omega
  · refine ⟨.Err .Span, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    simp [ndp.PutOption.new, span_of_none s bytes hs, core.option.Option.ok_or_none,
      result_branch_err, result_residual_same]

/-- What `PutOption::new` gives an option of an unknown type: an emitter
of its type, its length in 8-octet units and the data, or a refusal when
the type is a defined one or that length is not a whole number of units
that fit 8 bits. -/
theorem new_unknown (k : U8) (s : parse.Span) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new (.Unknown k s) bytes = ok r ∧
      match r with
      | .Ok e => ¬ (1 ≤ k.val ∧ k.val ≤ 5) ∧ ∃ units : U8,
          8 * units.val = (spanOf s bytes).length + 2 ∧ Left e ([k, units] ++ spanOf s bytes)
      | .Err _ => s.start.val ≤ s.end.val → s.end.val ≤ bytes.val.length →
          (1 ≤ k.val ∧ k.val ≤ 5) ∨ ((spanOf s bytes).length + 2) % 8 ≠ 0 ∨
            255 < ((spanOf s bytes).length + 2) / 8 := by
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ 5
  · refine ⟨.Err .Type, ?_, fun _ _ => Or.inl hk⟩
    have h1 : k ≥ ndp.option.SOURCE_LINK_LAYER := by simp [LinkWire.option_source_link_layer_eq]; scalar_tac
    have h2 : k ≤ ndp.option.MTU := by simp [LinkWire.option_mtu_eq]; scalar_tac
    simp [ndp.PutOption.new, h1, h2]
  have hdef : ¬ ((decide (k ≥ ndp.option.SOURCE_LINK_LAYER) && decide (k ≤ ndp.option.MTU)) = true) := by
    simp only [LinkWire.option_source_link_layer_eq, LinkWire.option_mtu_eq, Bool.and_eq_true, decide_eq_true_eq]
    intro h
    exact hk ⟨by scalar_tac, by scalar_tac⟩
  by_cases hs : s.start.val ≤ s.end.val ∧ s.end.val ≤ bytes.val.length
  · obtain ⟨v, hv, hvv⟩ := span_of_ok s bytes hs.1 hs.2
    have hvl : v.val.length = (spanOf s bytes).length := by rw [hvv]
    have hcheck := Usize.checked_add_bv_spec (Slice.len v) 2#usize
    simp only [ndp.PutOption.new, hdef, Bool.false_eq_true, ↓reduceIte, hv, bind_ok,
      core.option.Option.ok_or_some, result_branch_ok]
    cases hadd : Usize.checked_add (Slice.len v) 2#usize with
    | none =>
      simp only [hadd] at hcheck
      refine ⟨.Err .Length, ?_, fun _ _ => Or.inr (Or.inr ?_)⟩
      · simp [lift, core.option.Option.ok_or_none, result_branch_err, result_residual_same]
      · have : Usize.max < v.val.length + 2 := by simpa using hcheck
        have hm : 4294967295 ≤ Usize.max := by scalar_tac
        omega
    | some c =>
      simp only [hadd] at hcheck
      have hcv : c.val = (spanOf s bytes).length + 2 := by
        rw [hcheck.2.1, ← hvl]; simp
      simp only [lift, bind_ok, core.option.Option.ok_or_some, result_branch_ok,
        core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
      by_cases hm : c.val % 8 = 0
      · obtain ⟨q, hq, hqv⟩ := UScalar.div_spec c (y := 8#usize) (by decide)
        have hm' : (c.val % (8#usize).val == 0) = true := by simpa using hm
        simp only [hm', ↓reduceIte, hq, bind_ok]
        by_cases hbig : q > 255#usize
        · refine ⟨.Err .OptionLength, by simp [hbig], fun _ _ => Or.inr (Or.inr ?_)⟩
          have : 255 < q.val := by scalar_tac
          rw [hqv, hcv] at this
          simpa using this
        · simp only [hbig, ↓reduceIte, ndp.option_fixed.header, emit.PutArray.new, bind_ok,
            emit.PutBytes.new]
          refine ⟨_, rfl, hk, UScalar.cast .U8 q, ?_, [k, UScalar.cast .U8 q], v.val,
            putArray_writes _ _ rfl, putBytes_writes v _ rfl, ?_⟩
          · have hq255 : q.val ≤ 255 := by scalar_tac
            rw [UScalar.cast_val_eq]
            simp only [UScalarTy.numBits]
            rw [Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 8 = 256 := rfl; omega), hqv, ← hcv]
            simp only [show (8#usize).val = 8 from rfl]
            omega
          · simp [hvv]
      · refine ⟨.Err .OptionLength, by simp [hm],
          fun _ _ => Or.inr (Or.inl ?_)⟩
        rw [hcv] at hm
        exact hm
  · refine ⟨.Err .Span, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    simp only [ndp.PutOption.new, hdef, Bool.false_eq_true, ↓reduceIte, span_of_none s bytes hs,
      bind_ok]
    simp [core.option.Option.ok_or_none, result_branch_err, result_residual_same]

end LinkNdOptionNew

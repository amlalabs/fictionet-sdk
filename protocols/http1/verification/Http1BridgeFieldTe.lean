import Http1BridgeFieldKnown
import Http1BridgeFieldCodings
import Http1Reference.Framing

/-! # Bridge: `field.rs`, the Transfer-Encoding field

`Transfer-Encoding = #transfer-coding` (RFC 9112 6.1). `field::transfer_encoding`
reads the combined value with `field::list` and the member `Codings`, which
reads as `scanTransferCoding` (`codings_reads`). Its result is what the
reference reads: as a recipient, `transferCodingsOf`, `chunkedFinal`,
`chunkedHasParamsB` and `compressionHasParamsB` over the fields. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

theorem getLast?_map_cons {β : Type} (f : TransferCoding → β) (tc : TransferCoding)
    (tcs : List TransferCoding) (d : β) :
    (((tc :: tcs).getLast?).map f).getD d = ((tcs.getLast?).map f).getD (f tc) := by
  cases tcs with
  | nil => simp
  | cons t ts =>
    cases h : (t :: ts).getLast? with
    | none => simp at h
    | some x => simp [h]

/-- What the Transfer-Encoding member holds after a run of codings: the
counts grow by the codings and the chunked codings (without wrapping, the
run being short enough), the last flag is the last coding's, and the
parameter flags gather. -/
theorem codingsAbsorb_fold (tcs : List TransferCoding) (m : http1.field.Codings)
    (hc : m.count.val + tcs.length ≤ Usize.max) (hk : m.chunked.val + tcs.length ≤ Usize.max) :
    (tcs.foldl codingsAbsorb m).sender = m.sender ∧
    (tcs.foldl codingsAbsorb m).count.val = m.count.val + tcs.length ∧
    (tcs.foldl codingsAbsorb m).chunked.val = m.chunked.val + (tcs.filter isChunked).length ∧
    (tcs.foldl codingsAbsorb m).last_chunked =
      ((tcs.getLast?).map isChunked).getD m.last_chunked ∧
    (tcs.foldl codingsAbsorb m).chunked_params =
      (m.chunked_params || tcs.any (fun tc => isChunked tc && !tc.params.isEmpty)) ∧
    (tcs.foldl codingsAbsorb m).compression_params =
      (m.compression_params || tcs.any (fun tc => isCompressionCoding tc && !tc.params.isEmpty)) := by
  induction tcs generalizing m with
  | nil => simp
  | cons tc tcs ih =>
    simp only [List.length_cons] at hc hk
    have hc1 : (codingsAbsorb m tc).count.val = m.count.val + 1 := by
      simp only [codingsAbsorb]
      rw [wadd_val _ _ (by simp; omega)]
      simp
    have hk1 : (codingsAbsorb m tc).chunked.val =
        m.chunked.val + (if isChunked tc then 1 else 0) := by
      simp only [codingsAbsorb]
      cases h : isChunked tc
      · simp
      · simp only [↓reduceIte]
        rw [wadd_val _ _ (by simp; omega)]
        simp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (codingsAbsorb m tc) (by omega)
      (by rw [hk1]; split <;> omega)
    rw [List.foldl_cons]
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2, hc1]
      simp only [List.length_cons]
      omega
    · rw [h3, hk1, List.filter_cons]
      cases isChunked tc <;> simp
      omega
    · rw [h4, getLast?_map_cons]
      rfl
    · rw [h5]
      simp only [codingsAbsorb, List.any_cons, Bool.or_assoc]
    · rw [h6]
      simp only [codingsAbsorb, List.any_cons, Bool.or_assoc]

/-- `field::transfer_encoding` over the combined value `v`: whether `v` is a
list of transfer codings (`listOf` with `scanTransferCoding`, BWS accepted
only for a recipient), and for such a list, whether chunked is final, how
many codings and chunked codings it has, and whether a chunked or a
compression coding has parameters. The value is no longer than the largest
`usize`, so the counts do not wrap. -/
theorem transfer_encoding_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (v : Bytes) (hj : Joined sec rows first.val v) (hv : v.length ≤ Usize.max) (sender : Bool) :
    ∃ found, http1.field.transfer_encoding sec rows first sender = ok found ∧
      match listOf sender (scanTransferCoding (!sender)) v with
      | none => found.valid = false
      | some tcs =>
        found.valid = true ∧ found.chunked_final = chunkedFinal tcs ∧
          found.count.val = tcs.length ∧ found.chunked.val = (tcs.filter isChunked).length ∧
          found.chunked_params = tcs.any (fun tc => isChunked tc && !tc.params.isEmpty) ∧
          found.compression_params =
            tcs.any (fun tc => isCompressionCoding tc && !tc.params.isEmpty) := by
  unfold http1.field.transfer_encoding
  have hr := codings_reads sec rows sender
  obtain ⟨m', hl, hes⟩ := list_spec_on _ _ sec rows (scanTransferCoding (!sender)) codingsAbsorb hr
    (elemScan_first (scanTransferCoding_ok _)) (elemScan_empty (scanTransferCoding_ok _))
    first v hj ⟨sender, 0#usize, 0#usize, false, false, false⟩ rfl sender
  rw [hl, bind_ok]
  refine ⟨_, rfl, ?_⟩
  cases hlo : listOf sender (scanTransferCoding (!sender)) v with
  | none => simp
  | some tcs =>
    have hlen := listOf_length (scanTransferCoding (!sender))
      (elemScan_shrink (scanTransferCoding_ok _)) (elemScan_first (scanTransferCoding_ok _))
      (elemScan_empty (scanTransferCoding_ok _)) sender v tcs hlo
    rw [hes tcs hlo]
    obtain ⟨_, h2, h3, h4, h5, h6⟩ := codingsAbsorb_fold tcs ⟨sender, 0#usize, 0#usize, false, false, false⟩
      (by simp; omega) (by simp; omega)
    simp only [Option.isSome_some, Bool.true_and]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h4]
      unfold chunkedFinal
      cases tcs.getLast? <;> rfl
    · rw [h2]
      simp
    · rw [h3]
      simp
    · rw [h5]
      simp
    · rw [h6]
      simp

/-- `field::transfer_encoding` reports parameters on a chunked or a
compression coding only for a valid value. -/
theorem transfer_encoding_flags (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (v : Bytes) (hj : Joined sec rows first.val v) (sender : Bool) :
    ∃ found, http1.field.transfer_encoding sec rows first sender = ok found ∧
      found.chunked_params = (found.valid && found.chunked_params) ∧
      found.compression_params = (found.valid && found.compression_params) := by
  unfold http1.field.transfer_encoding
  have hr := codings_reads sec rows sender
  obtain ⟨⟨valid, cod⟩, hl, -⟩ := list_spec_on _ _ sec rows (scanTransferCoding (!sender))
    codingsAbsorb hr (elemScan_first (scanTransferCoding_ok _))
    (elemScan_empty (scanTransferCoding_ok _)) first v hj
    ⟨sender, 0#usize, 0#usize, false, false, false⟩ rfl sender
  rw [hl, bind_ok]
  refine ⟨_, rfl, ?_⟩
  cases valid <;> simp

/-- `field::transfer_encoding` as a recipient reads it, over the fields `fs`
whose combined Transfer-Encoding value the section holds: the reference's
`transferCodingsOf`, `chunkedFinal`, `chunkedHasParamsB` and
`compressionHasParamsB` (RFC 9112 6.1, 6.3, 7.1, 7.2). -/
theorem transfer_encoding_recipient (sec : Slice U8) (rows : Slice http1.lines.Row)
    (first : Usize) (fs : List Field) (v : Bytes)
    (hc : combinedValue fs (str "Transfer-Encoding") = some v)
    (hj : Joined sec rows first.val v) (hv : v.length ≤ Usize.max) :
    ∃ found, http1.field.transfer_encoding sec rows first false = ok found ∧
      match transferCodingsOf fs with
      | none => found.valid = false
      | some tcs =>
        found.valid = true ∧ found.chunked_final = chunkedFinal tcs ∧
          found.count.val = tcs.length ∧ found.chunked.val = (tcs.filter isChunked).length ∧
          found.chunked_params = chunkedHasParamsB fs ∧
          found.compression_params = compressionHasParamsB fs := by
  obtain ⟨found, hf, hm⟩ := transfer_encoding_spec sec rows first v hj hv false
  refine ⟨found, hf, ?_⟩
  have ht : transferCodingsOf fs = parseTransferEncoding v := by
    simp [transferCodingsOf, hc]
  have hl : listOf false (scanTransferCoding (!false)) v = parseTransferEncoding v := rfl
  rw [hl] at hm
  unfold chunkedHasParamsB compressionHasParamsB
  rw [ht]
  revert hm
  cases parseTransferEncoding v with
  | none => exact id
  | some tcs => exact id

#print axioms codingsAbsorb_fold
#print axioms transfer_encoding_spec
#print axioms transfer_encoding_recipient
#print axioms transfer_encoding_flags

end Http1Bridge.Field

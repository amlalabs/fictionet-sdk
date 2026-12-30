import TcpSegmentRfc

/-! # The TCP segment codec against the RFC spec

The top theorems of `crates/protocols/tcp/src/segment.rs`, one per public reader
and writer, each stated in the terms of the TCP spec (`rfc/tcp`,
`TcpProtoSpec`) and the translation alone, for every input:

* `options_rfc`: `options` agrees with `parseOptions` on every option area
  a header can carry (at most forty octets, RFC 9293 section 3.1).
* `decode_rfc`: `decode` agrees with `decode` on every octet string and
  network: the same first error, or every header field, the data, and the
  options a connection reads.
* `decode_as_received_rfc`: the strict reader accepts with the header,
  data and option summary of a segment `Received` allows, or drops for
  an error the segment has.
* `decode_received_rfc`: the reader used on arrival returns an outcome
  allowed by `Received`. Its header, payload and option summary describe
  one accepted segment. A drop names an error the segment has.
* `encode_with_rfc`, `encode_rfc`, `write_rfc`: the octets written are
  `WireRoundTrip.encode` of the segment given, a correct encoding of it
  (`Encodes`), and the encoder refuses only a segment whose options or
  length the spec cannot send.
* `begin_seal_rfc`: the header `begin` writes, its checksum taken over the
  payload by `run` and written by `seal`, is the same encoding in front of
  the payload.

`ProtoTcpAcceptance.lean` checks them. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

set_option autoImplicit false

namespace TcpSegmentRfc

/-! ## The statements, in the RFC spec's terms and the translation's

Notations, not definitions: a statement below names only the translation,
the RFC spec (`rfc/tcp`) and Lean. -/

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- An error of the translation as the spec's. -/
local notation "err⟦" e "⟧" => (match e with
  | segment.DecodeError.TooShort => TcpProtoSpec.DecodeError.tooShort
  | segment.DecodeError.TooLong => TcpProtoSpec.DecodeError.tooLong
  | segment.DecodeError.DataOffsetTooSmall => TcpProtoSpec.DecodeError.dataOffsetTooSmall
  | segment.DecodeError.DataOffsetBeyondSegment => TcpProtoSpec.DecodeError.dataOffsetBeyondSegment
  | segment.DecodeError.BadChecksum => TcpProtoSpec.DecodeError.badChecksum
  | segment.DecodeError.IllegalOptionLength k => TcpProtoSpec.DecodeError.illegalOptionLength (UInt8.ofNat (UScalar.val k))
  | segment.DecodeError.NonZeroPadding => TcpProtoSpec.DecodeError.nonZeroPadding)


theorem netOf_eq (net : segment.Network) : net⟦net⟧ = netOf net := by cases net <;> rfl

theorem errOf_eq (e : segment.DecodeError) : err⟦e⟧ = errOf e := by cases e <;> rfl

theorem choice_of_head {α : Type} (l : List α) (c : Option α) (h : c = l.head?) :
    TcpProtoSpec.OptionChoice l c := by
  cases l with
  | nil => subst h; rfl
  | cons a r => subst h; simp [TcpProtoSpec.OptionChoice]

theorem mssValues_eq (s : TcpProtoSpec.Segment) : s.mssValues = s.options.filterMap mssOf := by
  unfold TcpProtoSpec.Segment.mssValues; congr

theorem wsValues_eq (s : TcpProtoSpec.Segment) : s.wsValues = s.options.filterMap wsOf := by
  unfold TcpProtoSpec.Segment.wsValues; congr

theorem tsValues_eq (s : TcpProtoSpec.Segment) : s.tsValues = s.options.filterMap tsOf := by
  unfold TcpProtoSpec.Segment.tsValues; congr

theorem sackValues_eq (s : TcpProtoSpec.Segment) : s.sackValues = s.options.filterMap sackOf := by
  unfold TcpProtoSpec.Segment.sackValues; congr

/-- What a summary holds of a segment's options, as the decode theorems
state it. -/
theorem summary_of_rep (s : segment.Summary) (seg : TcpProtoSpec.Segment) (h : Rep s seg.options) :
    s.mss.map (fun v => v.val) = seg.mssValues.head? ∧
      TcpProtoSpec.OptionChoice seg.mssValues (s.mss.map (fun v => v.val)) ∧
      s.window_scale.map (fun v => v.val) = seg.wsValues.head? ∧
      TcpProtoSpec.OptionChoice seg.wsValues (s.window_scale.map (fun v => v.val)) ∧
      s.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) = seg.tsValues.head? ∧
      TcpProtoSpec.OptionChoice seg.tsValues
        (s.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val))) ∧
      (match s.sack_permitted with | .Yes => true | .No => false) = seg.hasSackPermitted ∧
      s.sack_len.val ≤ 4 ∧
      (s.sack.val.take s.sack_len.val).map (fun b =>
        ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)) =
        seg.sackValues.flatten := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  rw [mssValues_eq, wsValues_eq, tsValues_eq, sackValues_eq]
  refine ⟨a, choice_of_head _ _ a, b, choice_of_head _ _ b, c, choice_of_head _ _ c, ?_, e, f⟩
  rw [TcpProtoSpec.Segment.hasSackPermitted, ← d]; cases s.sack_permitted <;> rfl

/-- The strict option parser fails only on an option length or on padding. -/
theorem po_errors : ∀ (n : Nat) (bs : TcpProtoSpec.Bytes) (e : TcpProtoSpec.DecodeError), bs.length ≤ n →
    TcpProtoSpec.parseOptions bs = .error e → (∃ k, e = .illegalOptionLength k) ∨ e = .nonZeroPadding := by
  intro n
  induction n with
  | zero =>
    intro bs e hl h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [TcpProtoSpec.parseOptions.eq_1] at h; cases h
  | succ n ih =>
    intro bs e hl h
    match bs with
    | [] => rw [TcpProtoSpec.parseOptions.eq_1] at h; cases h
    | [k] =>
      rw [TcpProtoSpec.parseOptions.eq_2] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact Or.inl ⟨k, rfl⟩
    | k :: l :: body =>
      rw [TcpProtoSpec.parseOptions.eq_3] at h
      split at h
      · split at h
        · cases h
        · cases h; exact Or.inr rfl
      · split at h
        · exact ih _ e (by simp at hl ⊢; omega) h
        · dsimp only at h
          split at h
          · cases h; exact Or.inl ⟨k, rfl⟩
          · split at h
            · cases h; exact Or.inl ⟨k, rfl⟩
            · split at h
              · cases h
              · rename_i e2 he2
                cases h
                exact ih _ e (by simp at hl ⊢; omega) he2

/-- The decoder's errors are errors the spec gives the segment. -/
theorem hasError_of_decode (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) (e : TcpProtoSpec.DecodeError)
    (h : TcpProtoSpec.decode net bs = .error e) : TcpProtoSpec.HasError net bs e := by
  unfold TcpProtoSpec.decode at h
  by_cases a1 : bs.length < TcpProtoSpec.fixedHeaderLen
  · simp [a1] at h; subst h; exact a1
  by_cases a2 : TcpProtoSpec.maxSegmentLen net < bs.length
  · simp [a1, a2] at h; subst h; exact a2
  by_cases a3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
  · simp [a1, a2, a3] at h; subst h; exact ⟨by omega, a3⟩
  by_cases a4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
  · simp [a1, a2, a3, a4] at h; subst h; exact ⟨by omega, a4⟩
  by_cases a5 : TcpProtoSpec.checksumOk net bs = true
  · simp only [a1, a2, a3, a4, a5, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h
    cases hos : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
    | ok os => rw [hos] at h; cases h
    | error e' =>
      rw [hos] at h
      cases h
      have hpe : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) = .error e := hos
      rcases po_errors _ _ e (Nat.le_refl _) hpe with ⟨k, rfl⟩ | rfl
      · exact ⟨by omega, by omega, by omega, by omega, a5, hpe⟩
      · exact ⟨by omega, by omega, by omega, by omega, a5, hpe⟩
  · simp [a1, a2, a3, a4, a5] at h; subst h; exact ⟨by omega, by simpa using a5⟩

theorem options_rfc (area : Slice U8) (h40 : area.length ≤ 40) :
    ∃ r, segment.options area = ok r ∧
      match r, TcpProtoSpec.parseOptions ⟪area.val⟫ with
      | .Ok s, .ok os =>
          s.mss.map (fun v => v.val) = (os.filterMap fun o => match o with
            | .mss v => some v.toNat | _ => none).head? ∧
          s.window_scale.map (fun v => v.val) = (os.filterMap fun o => match o with
            | .windowScale c => some c.toNat | _ => none).head? ∧
          s.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
            (os.filterMap fun o => match o with | .timestamps v e => some (v, e) | _ => none).head? ∧
          (match s.sack_permitted with | .Yes => true | .No => false) = os.contains .sackPermitted ∧
          s.sack_len.val ≤ 4 ∧
          (s.sack.val.take s.sack_len.val).map (fun b =>
            ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)) =
            (os.filterMap fun o => match o with | .sack bs => some bs | _ => none).flatten
      | .Err e, .error e' => err⟦e⟧ = e'
      | _, _ => False := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (options_spec area h40)
  refine ⟨r, hr, ?_⟩
  have hm : (fun o => match o with | TcpProtoSpec.TcpOption.mss v => some v.toNat | _ => none) = mssOf := by
    funext o; cases o <;> rfl
  have hw : (fun o => match o with | TcpProtoSpec.TcpOption.windowScale c => some c.toNat | _ => none) = wsOf := by
    funext o; cases o <;> rfl
  have ht : (fun o => match o with | TcpProtoSpec.TcpOption.timestamps v e => some (v, e) | _ => none) = tsOf := by
    funext o; cases o <;> rfl
  have hk : (fun o => match o with | TcpProtoSpec.TcpOption.sack bs => some bs | _ => none) = sackOf := by
    funext o; cases o <;> rfl
  rw [hm, hw, ht, hk]
  have htb : List.map (fun b : U8 => UInt8.ofNat b.val) area.val = tb area.val := rfl
  rw [htb]
  cases r with
  | Ok s =>
    cases hpo : TcpProtoSpec.parseOptions (tb area.val) with
    | ok os =>
      rw [hpo] at hp
      dsimp only
      obtain ⟨a, b, c, d, e, f⟩ := hp
      simp only [List.nil_append] at a b c d e f
      refine ⟨a, b, c, ?_, e, f⟩
      rw [← d]; cases s.sack_permitted <;> rfl
    | error e' => rw [hpo] at hp; exact hp.elim
  | Err e =>
    cases hpo : TcpProtoSpec.parseOptions (tb area.val) with
    | ok os => rw [hpo] at hp; exact hp.elim
    | error e' =>
      rw [hpo] at hp
      dsimp only
      have hp' : errOf e = e' := hp
      rw [← hp']; cases e <;> rfl

/-- What a decoded segment says, against the spec's segment `seg`: every
header field, the data after the Data Offset, and the summary of the
options (the first MSS, Window Scale and Timestamps option, which is one
of the values a receiver may choose; SACK-Permitted; every SACK block). -/
theorem decode_rfc (net : segment.Network) (bytes : Slice U8) :
    ∃ r, segment.decode net bytes = ok r ∧
      match r, TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ with
      | .Ok d, .ok seg =>
          seg.header =
            { srcPort := UInt16.ofNat d.fields.source_port.val
              dstPort := UInt16.ofNat d.fields.destination_port.val
              seq := UInt32.ofNat d.fields.sequence.val
              ack := UInt32.ofNat d.fields.acknowledgment.val
              dataOffset := d.fields.data_offset.val
              reserved := d.fields.reserved.val
              flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val
              window := UInt16.ofNat d.fields.window.val
              checksum := UInt16.ofNat d.fields.checksum.val
              urgent := UInt16.ofNat d.fields.urgent.val } ∧
          seg.data = List.map (fun b : U8 => UInt8.ofNat b.val) (bytes.val.drop (4 * d.fields.data_offset.val)) ∧
          d.options.mss.map (fun v => v.val) = seg.mssValues.head? ∧
          TcpProtoSpec.OptionChoice seg.mssValues (d.options.mss.map (fun v => v.val)) ∧
          d.options.window_scale.map (fun v => v.val) = seg.wsValues.head? ∧
          TcpProtoSpec.OptionChoice seg.wsValues (d.options.window_scale.map (fun v => v.val)) ∧
          d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
            seg.tsValues.head? ∧
          TcpProtoSpec.OptionChoice seg.tsValues
            (d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val))) ∧
          (match d.options.sack_permitted with | .Yes => true | .No => false) = seg.hasSackPermitted ∧
          d.options.sack_len.val ≤ 4 ∧
          (d.options.sack.val.take d.options.sack_len.val).map (fun b =>
            ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)) =
            seg.sackValues.flatten
      | .Err e, .error e' => err⟦e⟧ = e'
      | _, _ => False := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (decode_spec net bytes)
  refine ⟨r, hr, ?_⟩
  rw [netOf_eq]
  have htb : List.map (fun b : U8 => UInt8.ofNat b.val) bytes.val = tb bytes.val := rfl
  rw [htb]
  cases r with
  | Ok d =>
    cases hdc : TcpProtoSpec.decode (netOf net) (tb bytes.val) with
    | ok seg =>
      rw [hdc] at hp
      obtain ⟨hh, hrep, hdata⟩ := hp
      dsimp only
      exact ⟨hh.symm, hdata, summary_of_rep _ _ hrep⟩
    | error e' => rw [hdc] at hp; exact hp.elim
  | Err e =>
    cases hdc : TcpProtoSpec.decode (netOf net) (tb bytes.val) with
    | ok seg => rw [hdc] at hp; exact hp.elim
    | error e' =>
      rw [hdc] at hp
      dsimp only
      rw [errOf_eq]; exact hp

theorem decode_as_received_rfc (net : segment.Network) (bytes : Slice U8) :
    ∃ r, segment.decode net bytes = ok r ∧
      match r with
      | .Ok d => ∃ seg, TcpProtoSpec.Received net⟦net⟧ ⟪bytes.val⟫ (.accept seg) ∧
          seg.header =
            { srcPort := UInt16.ofNat d.fields.source_port.val
              dstPort := UInt16.ofNat d.fields.destination_port.val
              seq := UInt32.ofNat d.fields.sequence.val
              ack := UInt32.ofNat d.fields.acknowledgment.val
              dataOffset := d.fields.data_offset.val
              reserved := d.fields.reserved.val
              flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val
              window := UInt16.ofNat d.fields.window.val
              checksum := UInt16.ofNat d.fields.checksum.val
              urgent := UInt16.ofNat d.fields.urgent.val } ∧
          seg.data = List.map (fun b : U8 => UInt8.ofNat b.val) (bytes.val.drop (4 * d.fields.data_offset.val)) ∧
          d.options.mss.map (fun v => v.val) = seg.mssValues.head? ∧
          TcpProtoSpec.OptionChoice seg.mssValues (d.options.mss.map (fun v => v.val)) ∧
          d.options.window_scale.map (fun v => v.val) = seg.wsValues.head? ∧
          TcpProtoSpec.OptionChoice seg.wsValues (d.options.window_scale.map (fun v => v.val)) ∧
          d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
            seg.tsValues.head? ∧
          TcpProtoSpec.OptionChoice seg.tsValues
            (d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val))) ∧
          (match d.options.sack_permitted with | .Yes => true | .No => false) = seg.hasSackPermitted ∧
          d.options.sack_len.val ≤ 4 ∧
          (d.options.sack.val.take d.options.sack_len.val).map (fun b =>
            ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)) =
            seg.sackValues.flatten
      | .Err e => TcpProtoSpec.Received net⟦net⟧ ⟪bytes.val⟫ (.drop err⟦e⟧) := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (decode_spec net bytes)
  refine ⟨r, hr, ?_⟩
  rw [netOf_eq]
  have htb : List.map (fun b : U8 => UInt8.ofNat b.val) bytes.val = tb bytes.val := rfl
  rw [htb]
  cases r with
  | Ok d =>
    cases hdc : TcpProtoSpec.decode (netOf net) (tb bytes.val) with
    | ok seg =>
      rw [hdc] at hp
      obtain ⟨hh, hrep, hdata⟩ := hp
      exact ⟨seg, (TcpProtoSpec.Wire.received_accept_iff_decode _ _ seg seg hdc).2 rfl, hh.symm, hdata,
        summary_of_rep _ _ hrep⟩
    | error e' => rw [hdc] at hp; exact hp.elim
  | Err e =>
    cases hdc : TcpProtoSpec.decode (netOf net) (tb bytes.val) with
    | ok seg => rw [hdc] at hp; exact hp.elim
    | error e' =>
      rw [hdc] at hp
      have hp' : errOf e = e' := hp
      dsimp only
      rw [errOf_eq, hp']
      exact hasError_of_decode _ _ _ hdc

theorem decode_received_rfc (net : segment.Network) (bytes : Slice U8) :
    ∃ r, segment.decode_received net bytes = ok r ∧
      match r with
      | .Ok d => ∃ seg, TcpProtoSpec.Received net⟦net⟧ ⟪bytes.val⟫ (.accept seg) ∧
          seg.header =
            { srcPort := UInt16.ofNat d.fields.source_port.val
              dstPort := UInt16.ofNat d.fields.destination_port.val
              seq := UInt32.ofNat d.fields.sequence.val
              ack := UInt32.ofNat d.fields.acknowledgment.val
              dataOffset := d.fields.data_offset.val
              reserved := d.fields.reserved.val
              flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val
              window := UInt16.ofNat d.fields.window.val
              checksum := UInt16.ofNat d.fields.checksum.val
              urgent := UInt16.ofNat d.fields.urgent.val } ∧
          seg.data = List.map (fun b : U8 => UInt8.ofNat b.val) (bytes.val.drop (4 * d.fields.data_offset.val)) ∧
          d.options.mss.map (fun v => v.val) = seg.mssValues.head? ∧
          TcpProtoSpec.OptionChoice seg.mssValues (d.options.mss.map (fun v => v.val)) ∧
          d.options.window_scale.map (fun v => v.val) = seg.wsValues.head? ∧
          TcpProtoSpec.OptionChoice seg.wsValues (d.options.window_scale.map (fun v => v.val)) ∧
          d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
            seg.tsValues.head? ∧
          TcpProtoSpec.OptionChoice seg.tsValues
            (d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val))) ∧
          (match d.options.sack_permitted with | .Yes => true | .No => false) = seg.hasSackPermitted ∧
          d.options.sack_len.val ≤ 4 ∧
          (d.options.sack.val.take d.options.sack_len.val).map (fun b =>
            ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)) =
            seg.sackValues.flatten
      | .Err e => TcpProtoSpec.Received net⟦net⟧ ⟪bytes.val⟫ (.drop err⟦e⟧) := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (decode_received_spec net bytes)
  refine ⟨r, hr, ?_⟩
  rw [netOf_eq]
  cases r with
  | Ok d =>
    obtain ⟨seg, received, header, data, rep⟩ := hp
    exact ⟨seg, received, header, data, summary_of_rep _ _ rep⟩
  | Err e =>
    dsimp only
    rw [errOf_eq]
    exact hp

theorem optsOf_encodable (s : segment.Summary) (hs : s.sack_len.val ≤ 4) :
    ∀ x ∈ optsOf s, TcpProtoSpec.WireRoundTrip.OptionEncodable x := by
  intro x hx
  unfold optsOf at hx
  simp only [List.mem_append] at hx
  rcases hx with (((h | h) | h) | h) | h
  · cases hm : s.mss <;> simp [hm] at h; subst h; trivial
  · cases hm : s.window_scale <;> simp [hm] at h; subst h; trivial
  · cases hm : s.timestamps <;> simp [hm] at h; subst h; trivial
  · cases hm : s.sack_permitted <;> simp [hm] at h; subst h; trivial
  · split at h
    · simp at h; subst h
      simp only [TcpProtoSpec.WireRoundTrip.OptionEncodable]
      have hl4 : s.sack.val.length = 4 := by simp
      constructor
      · intro h0; have := congrArg List.length h0; simp at this; omega
      · simp; omega
    · simp at h

theorem area_length (o : segment.Outgoing) (xs : List TcpProtoSpec.TcpOption) (extra : List U8)
    (hx : tb extra = TcpProtoSpec.WireRoundTrip.optionBytes xs) (hs : o.options.sack_len.val ≤ 4) :
    (TcpProtoSpec.WireRoundTrip.optionAreaOf (optsOf o.options ++ xs)).length =
      ((optBytesR o.options).length + extra.length + 3) / 4 * 4 := by
  rw [area_eq o xs extra hx hs, tb_length]; simp; omega


theorem encode_with_seg (net : segment.Network) (o : segment.Outgoing) (extra payload : Slice U8)
    (xs : List TcpProtoSpec.TcpOption) (hx : tb extra.val = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hxs : ∀ x ∈ xs, TcpProtoSpec.WireRoundTrip.OptionEncodable x) :
    ∃ r, segment.encode_with net o extra payload = ok r ∧
      (fun (s : TcpProtoSpec.Segment) => match r with
        | some h =>
            tb (h.bytes.val.take h.len.val ++ payload.val) = TcpProtoSpec.WireRoundTrip.encode (netOf net) s ∧
            TcpProtoSpec.Encodes (netOf net) (TcpProtoSpec.WireRoundTrip.sent (netOf net) s)
              (tb (h.bytes.val.take h.len.val ++ payload.val))
        | none =>
            4 < o.options.sack_len.val ∨
            ¬ (TcpProtoSpec.WireRoundTrip.OptionsEncodable s.options ∧
              TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length +
                s.data.length ≤ TcpProtoSpec.maxSegmentLen (netOf net)))
      (segOf o xs payload.val) := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (encode_with_spec net o extra payload xs hx)
  refine ⟨r, hr, ?_⟩
  have hxl : extra.val.length = extra.length := rfl
  have hpl : payload.val.length = payload.length := rfl
  dsimp only
  cases r with
  | none =>
    simp only [HlOut] at hp
    by_cases hs : o.options.sack_len.val ≤ 4
    · have hal := area_length o xs extra.val hx hs
      rcases hp with h | h | h
      · exact Or.inl h
      · right
        rintro ⟨⟨-, h40⟩, -⟩
        simp only [segOf] at h40
        rw [hal] at h40
        omega
      · right
        rintro ⟨-, hl⟩
        simp only [segOf, tb_length, TcpProtoSpec.fixedHeaderLen] at hl
        rw [hal] at hl
        omega
    · exact Or.inl (by omega)
  | some h =>
    obtain ⟨⟨hs, hL, hhl, hmax⟩, he⟩ := hp
    refine ⟨he, ?_⟩
    rw [he]
    have hal := area_length o xs extra.val hx hs
    apply TcpProtoSpec.WireRoundTrip.encode_encodes
    · refine ⟨?_, ?_⟩
      · intro x hxm
        simp only [segOf, List.mem_append] at hxm
        rcases hxm with hxm | hxm
        · exact optsOf_encodable _ hs x hxm
        · exact hxs x hxm
      · simp only [segOf]; rw [hal]; omega
    · simp only [segOf, tb_length]; rw [hal]; omega

theorem encode_with_rfc (net : segment.Network) (o : segment.Outgoing) (extra payload : Slice U8)
    (xs : List TcpProtoSpec.TcpOption) (hx : ⟪extra.val⟫ = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hxs : ∀ x ∈ xs, TcpProtoSpec.WireRoundTrip.OptionEncodable x) :
    ∃ r, segment.encode_with net o extra payload = ok r ∧
      (fun (s : TcpProtoSpec.Segment) => match r with
        | some h =>
            ⟪h.bytes.val.take h.len.val ++ payload.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦net⟧ s ∧
            TcpProtoSpec.Encodes net⟦net⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦net⟧ s)
              ⟪h.bytes.val.take h.len.val ++ payload.val⟫
        | none =>
            4 < o.options.sack_len.val ∨
            ¬ (TcpProtoSpec.WireRoundTrip.OptionsEncodable s.options ∧
              TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length +
                s.data.length ≤ TcpProtoSpec.maxSegmentLen net⟦net⟧))
      { header :=
          { srcPort := UInt16.ofNat o.source_port.val
            dstPort := UInt16.ofNat o.destination_port.val
            seq := UInt32.ofNat o.sequence.val
            ack := UInt32.ofNat o.acknowledgment.val
            dataOffset := 0
            reserved := 0
            flags := TcpProtoSpec.Flags.ofNat o.flags.val
            window := UInt16.ofNat o.window.val
            checksum := 0
            urgent := UInt16.ofNat o.urgent.val }
        options :=
          (match o.options.mss with
            | some m => [TcpProtoSpec.TcpOption.mss (UInt16.ofNat m.val)] | none => []) ++
          (match o.options.window_scale with
            | some c => [TcpProtoSpec.TcpOption.windowScale (UInt8.ofNat c.val)] | none => []) ++
          (match o.options.timestamps with
            | some t => [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat t.value.val) (UInt32.ofNat t.echo.val)]
            | none => []) ++
          (match o.options.sack_permitted with
            | .Yes => [TcpProtoSpec.TcpOption.sackPermitted] | .No => []) ++
          (if 0 < o.options.sack_len.val then
            [TcpProtoSpec.TcpOption.sack ((o.options.sack.val.take o.options.sack_len.val).map (fun b =>
              ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)))]
          else []) ++ xs
        data := ⟪payload.val⟫ } := by
  exact encode_with_seg net o extra payload xs hx hxs

theorem encode_rfc (net : segment.Network) (o : segment.Outgoing) (payload : Slice U8) :
    ∃ r, segment.encode net o payload = ok r ∧
      (fun (s : TcpProtoSpec.Segment) => match r with
        | some h =>
            ⟪h.bytes.val.take h.len.val ++ payload.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦net⟧ s ∧
            TcpProtoSpec.Encodes net⟦net⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦net⟧ s)
              ⟪h.bytes.val.take h.len.val ++ payload.val⟫
        | none =>
            4 < o.options.sack_len.val ∨
            ¬ (TcpProtoSpec.WireRoundTrip.OptionsEncodable s.options ∧
              TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length +
                s.data.length ≤ TcpProtoSpec.maxSegmentLen net⟦net⟧))
      { header :=
          { srcPort := UInt16.ofNat o.source_port.val
            dstPort := UInt16.ofNat o.destination_port.val
            seq := UInt32.ofNat o.sequence.val
            ack := UInt32.ofNat o.acknowledgment.val
            dataOffset := 0
            reserved := 0
            flags := TcpProtoSpec.Flags.ofNat o.flags.val
            window := UInt16.ofNat o.window.val
            checksum := 0
            urgent := UInt16.ofNat o.urgent.val }
        options :=
          (match o.options.mss with
            | some m => [TcpProtoSpec.TcpOption.mss (UInt16.ofNat m.val)] | none => []) ++
          (match o.options.window_scale with
            | some c => [TcpProtoSpec.TcpOption.windowScale (UInt8.ofNat c.val)] | none => []) ++
          (match o.options.timestamps with
            | some t => [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat t.value.val) (UInt32.ofNat t.echo.val)]
            | none => []) ++
          (match o.options.sack_permitted with
            | .Yes => [TcpProtoSpec.TcpOption.sackPermitted] | .No => []) ++
          (if 0 < o.options.sack_len.val then
            [TcpProtoSpec.TcpOption.sack ((o.options.sack.val.take o.options.sack_len.val).map (fun b =>
              ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)))]
          else [])
        data := ⟪payload.val⟫ } := by
  unfold segment.encode
  simp only [lift, bind_ok]
  have h := encode_with_seg net o (Std.Array.empty U8).to_slice payload [] (by simp [tb, Std.Array.empty, Array.to_slice, TcpProtoSpec.WireRoundTrip.optionBytes]) (by simp)
  simp only [segOf, List.append_nil] at h
  exact h

theorem write_seg (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (length : Usize)
    (octets : Slice U8) (xs : List TcpProtoSpec.TcpOption)
    (hx : tb extra.val = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hxs : ∀ x ∈ xs, TcpProtoSpec.WireRoundTrip.OptionEncodable x) :
    ∃ r, segment.write net o extra length octets = ok r ∧
      (fun (s : TcpProtoSpec.Segment) => match r.1 with
        | true =>
            length.val ≤ octets.length ∧
            tb r.2.val = TcpProtoSpec.WireRoundTrip.encode (netOf net) s ∧
            TcpProtoSpec.Encodes (netOf net) (TcpProtoSpec.WireRoundTrip.sent (netOf net) s) (tb r.2.val)
        | false =>
            r.2 = octets ∧
            ¬ (length.val ≤ octets.length ∧ o.options.sack_len.val ≤ 4 ∧
              TcpProtoSpec.WireRoundTrip.OptionsEncodable s.options ∧
              length.val = TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length ∧
              TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length +
                s.data.length ≤ TcpProtoSpec.maxSegmentLen (netOf net)))
      (segOf o xs (octets.val.drop length.val)) := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (write_spec net o extra length octets xs hx)
  refine ⟨r, hr, ?_⟩
  have hxl : extra.val.length = extra.length := rfl
  have hol : octets.val.length = octets.length := rfl
  dsimp only
  obtain ⟨b, r2⟩ := r
  cases b with
  | true =>
    obtain ⟨⟨hs, hL, hhl, hmax⟩, hle, he⟩ := hp
    have hal := area_length o xs extra.val hx hs
    refine ⟨hle, he, ?_⟩
    rw [he]
    apply TcpProtoSpec.WireRoundTrip.encode_encodes
    · refine ⟨?_, ?_⟩
      · intro x hxm
        simp only [segOf, List.mem_append] at hxm
        rcases hxm with hxm | hxm
        · exact optsOf_encodable _ hs x hxm
        · exact hxs x hxm
      · simp only [segOf]; rw [hal]; omega
    · simp only [segOf, tb_length, List.length_drop]; rw [hal]; omega
  | false =>
    obtain ⟨h2, hn⟩ := hp
    refine ⟨h2, ?_⟩
    rintro ⟨hle, hs, ⟨-, h40⟩, hlen, hfit⟩
    apply hn
    have hal := area_length o xs extra.val hx hs
    simp only [segOf, tb_length, List.length_drop, TcpProtoSpec.fixedHeaderLen] at h40 hlen hfit
    rw [hal] at h40 hlen hfit
    refine ⟨hle, hs, by omega, by omega, by omega⟩

theorem write_rfc (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (length : Usize)
    (octets : Slice U8) (xs : List TcpProtoSpec.TcpOption)
    (hx : ⟪extra.val⟫ = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hxs : ∀ x ∈ xs, TcpProtoSpec.WireRoundTrip.OptionEncodable x) :
    ∃ r, segment.write net o extra length octets = ok r ∧
      (fun (s : TcpProtoSpec.Segment) => match r.1 with
        | true =>
            length.val ≤ octets.length ∧
            ⟪r.2.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦net⟧ s ∧
            TcpProtoSpec.Encodes net⟦net⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦net⟧ s) ⟪r.2.val⟫
        | false =>
            r.2 = octets ∧
            ¬ (length.val ≤ octets.length ∧ o.options.sack_len.val ≤ 4 ∧
              TcpProtoSpec.WireRoundTrip.OptionsEncodable s.options ∧
              length.val = TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length ∧
              TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length +
                s.data.length ≤ TcpProtoSpec.maxSegmentLen net⟦net⟧))
      { header :=
          { srcPort := UInt16.ofNat o.source_port.val
            dstPort := UInt16.ofNat o.destination_port.val
            seq := UInt32.ofNat o.sequence.val
            ack := UInt32.ofNat o.acknowledgment.val
            dataOffset := 0
            reserved := 0
            flags := TcpProtoSpec.Flags.ofNat o.flags.val
            window := UInt16.ofNat o.window.val
            checksum := 0
            urgent := UInt16.ofNat o.urgent.val }
        options :=
          (match o.options.mss with
            | some m => [TcpProtoSpec.TcpOption.mss (UInt16.ofNat m.val)] | none => []) ++
          (match o.options.window_scale with
            | some c => [TcpProtoSpec.TcpOption.windowScale (UInt8.ofNat c.val)] | none => []) ++
          (match o.options.timestamps with
            | some t => [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat t.value.val) (UInt32.ofNat t.echo.val)]
            | none => []) ++
          (match o.options.sack_permitted with
            | .Yes => [TcpProtoSpec.TcpOption.sackPermitted] | .No => []) ++
          (if 0 < o.options.sack_len.val then
            [TcpProtoSpec.TcpOption.sack ((o.options.sack.val.take o.options.sack_len.val).map (fun b =>
              ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)))]
          else []) ++ xs
        data := ⟪octets.val.drop length.val⟫ } := by
  exact write_seg net o extra length octets xs hx hxs

theorem begin_seal_seg (net : segment.Network) (o : segment.Outgoing) (extra header payload : Slice U8)
    (xs : List TcpProtoSpec.TcpOption) (hx : tb extra.val = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hxs : ∀ x ∈ xs, TcpProtoSpec.WireRoundTrip.OptionEncodable x) :
    ∃ r, segment.begin net o extra header (Slice.len payload) = ok r ∧
      (fun (s : TcpProtoSpec.Segment) => match r.1 with
        | some sum =>
            ∃ t, checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum payload = ok t ∧
            ∃ sealed, segment.seal r.2 t.2 = ok sealed ∧
            tb (sealed.val ++ payload.val) = TcpProtoSpec.WireRoundTrip.encode (netOf net) s ∧
            TcpProtoSpec.Encodes (netOf net) (TcpProtoSpec.WireRoundTrip.sent (netOf net) s)
              (tb (sealed.val ++ payload.val))
        | none =>
            r.2 = header ∧
            ¬ (o.options.sack_len.val ≤ 4 ∧ TcpProtoSpec.WireRoundTrip.OptionsEncodable s.options ∧
              header.length = TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length ∧
              TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length +
                s.data.length ≤ TcpProtoSpec.maxSegmentLen (netOf net)))
      (segOf o xs payload.val) := by
  obtain ⟨r, hr, hp⟩ := ok_of_spec (begin_spec net o extra header (Slice.len payload))
  refine ⟨r, hr, ?_⟩
  have hxl : extra.val.length = extra.length := rfl
  have hpl : payload.val.length = payload.length := rfl
  have hhv : header.val.length = header.length := rfl
  dsimp only
  obtain ⟨b, h2⟩ := r
  cases b with
  | none =>
    obtain ⟨he, hn⟩ := hp
    refine ⟨he, ?_⟩
    rintro ⟨hs, ⟨-, h40⟩, hlen, hfit⟩
    apply hn
    have hal := area_length o xs extra.val hx hs
    simp only [segOf, tb_length, TcpProtoSpec.fixedHeaderLen] at h40 hlen hfit
    rw [hal] at h40 hlen hfit
    simp only [HlOut, Slice.len_val]
    refine ⟨hs, by omega, by omega, by omega⟩
  | some sum =>
    obtain ⟨hh, h2v, hsum⟩ := hp
    obtain ⟨⟨n, t⟩, hrun, -, ht⟩ := ok_of_spec (run_spec sum payload)
    simp only at ht
    have hh3 := holds_foldl payload.val _ _ hsum
    rw [← ht] at hh3
    obtain ⟨c, hcv, hc⟩ := ok_of_spec (value_holds _ _ hh3)
    have hhl := hh
    simp only [HlOut, Slice.len_val] at hhl
    obtain ⟨hs, hL, hlen, hmax⟩ := hhl
    have h2l : h2.length = header.length := by
      show h2.val.length = header.val.length
      rw [h2v]; simp [hdrR]; omega
    obtain ⟨sealed, hseal, hsv⟩ := ok_of_spec (put16_spec h2 16#usize c (by rw [h2l]; simp; omega))
    refine ⟨(n, t), hrun, sealed, ?_, ?_⟩
    · unfold segment.seal; rw [hcv, bind_ok]; exact hseal
    have henc : tb (sealed.val ++ payload.val) =
        TcpProtoSpec.WireRoundTrip.encode (netOf net) (segOf o xs payload.val) := by
      have h16 : (16#usize : Usize).val = 16 := rfl
      have hpv : payload.len.val = payload.val.length := by simp
      rw [hsv, hc, h2v, h16, hpv]
      unfold hdrR
      rw [hxl]
      exact encode_eq net o xs extra.val payload.val hx hs (by rw [hxl]; omega) header.length
        (by rw [hxl]; omega)
    refine ⟨henc, ?_⟩
    rw [henc]
    have hal := area_length o xs extra.val hx hs
    apply TcpProtoSpec.WireRoundTrip.encode_encodes
    · refine ⟨?_, ?_⟩
      · intro x hxm
        simp only [segOf, List.mem_append] at hxm
        rcases hxm with hxm | hxm
        · exact optsOf_encodable _ hs x hxm
        · exact hxs x hxm
      · simp only [segOf]; rw [hal]; omega
    · simp only [segOf, tb_length]; rw [hal]; omega

theorem begin_seal_rfc (net : segment.Network) (o : segment.Outgoing) (extra header payload : Slice U8)
    (xs : List TcpProtoSpec.TcpOption) (hx : ⟪extra.val⟫ = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hxs : ∀ x ∈ xs, TcpProtoSpec.WireRoundTrip.OptionEncodable x) :
    ∃ r, segment.begin net o extra header (Slice.len payload) = ok r ∧
      (fun (s : TcpProtoSpec.Segment) => match r.1 with
        | some sum =>
            ∃ t, checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum payload = ok t ∧
            ∃ sealed, segment.seal r.2 t.2 = ok sealed ∧
            ⟪sealed.val ++ payload.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦net⟧ s ∧
            TcpProtoSpec.Encodes net⟦net⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦net⟧ s) ⟪sealed.val ++ payload.val⟫
        | none =>
            r.2 = header ∧
            ¬ (o.options.sack_len.val ≤ 4 ∧ TcpProtoSpec.WireRoundTrip.OptionsEncodable s.options ∧
              header.length = TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length ∧
              TcpProtoSpec.fixedHeaderLen + (TcpProtoSpec.WireRoundTrip.optionAreaOf s.options).length +
                s.data.length ≤ TcpProtoSpec.maxSegmentLen net⟦net⟧))
      { header :=
          { srcPort := UInt16.ofNat o.source_port.val
            dstPort := UInt16.ofNat o.destination_port.val
            seq := UInt32.ofNat o.sequence.val
            ack := UInt32.ofNat o.acknowledgment.val
            dataOffset := 0
            reserved := 0
            flags := TcpProtoSpec.Flags.ofNat o.flags.val
            window := UInt16.ofNat o.window.val
            checksum := 0
            urgent := UInt16.ofNat o.urgent.val }
        options :=
          (match o.options.mss with
            | some m => [TcpProtoSpec.TcpOption.mss (UInt16.ofNat m.val)] | none => []) ++
          (match o.options.window_scale with
            | some c => [TcpProtoSpec.TcpOption.windowScale (UInt8.ofNat c.val)] | none => []) ++
          (match o.options.timestamps with
            | some t => [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat t.value.val) (UInt32.ofNat t.echo.val)]
            | none => []) ++
          (match o.options.sack_permitted with
            | .Yes => [TcpProtoSpec.TcpOption.sackPermitted] | .No => []) ++
          (if 0 < o.options.sack_len.val then
            [TcpProtoSpec.TcpOption.sack ((o.options.sack.val.take o.options.sack_len.val).map (fun b =>
              ({ left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val } : TcpProtoSpec.SackBlock)))]
          else []) ++ xs
        data := ⟪payload.val⟫ } := by
  exact begin_seal_seg net o extra header payload xs hx hxs

/-! ## Consequences used when taking a segment

Keep the fields visible so a caller can rewrite a single field of the
decoded header. -/

set_option quotPrecheck false in
local notation "header⟦" f "⟧" =>
  ({ srcPort := UInt16.ofNat (f : segment.Fields).source_port.val
     dstPort := UInt16.ofNat (f : segment.Fields).destination_port.val
     seq := UInt32.ofNat (f : segment.Fields).sequence.val
     ack := UInt32.ofNat (f : segment.Fields).acknowledgment.val
     dataOffset := (f : segment.Fields).data_offset.val
     reserved := (f : segment.Fields).reserved.val
     flags := TcpProtoSpec.Flags.ofNat (f : segment.Fields).flags.val
     window := UInt16.ofNat (f : segment.Fields).window.val
     checksum := UInt16.ofNat (f : segment.Fields).checksum.val
     urgent := UInt16.ofNat (f : segment.Fields).urgent.val } : TcpProtoSpec.Header)

theorem decode_received_rfc_detailed (network : segment.Network) (bytes : Slice U8)
    (r : core.result.Result segment.Decoded segment.DecodeError)
    (hdec : segment.decode_received network bytes = ok r) :
    match r with
    | .Err e => TcpProtoSpec.Received (netOf network) ⟪bytes.val⟫ (.drop (errOf e))
    | .Ok d => ∃ seg, TcpProtoSpec.Received (netOf network) ⟪bytes.val⟫ (.accept seg) ∧
        seg.header = header⟦d.fields⟧ ∧ Rep d.options seg.options := by
  obtain ⟨answer, run, result⟩ := decode_received_rfc network bytes
  rw [hdec, Result.ok.injEq] at run
  subst answer
  cases r with
  | Err e =>
    dsimp only at result
    rw [errOf_eq] at result
    exact result
  | Ok d =>
    obtain ⟨seg, received, header, -, mss, -, ws, -, ts, -, sp, len, sack⟩ := result
    rw [mssValues_eq] at mss
    rw [wsValues_eq] at ws
    rw [tsValues_eq] at ts
    rw [sackValues_eq] at sack
    refine ⟨seg, received, header, ⟨mss, ws, ts, ?_, len, sack⟩⟩
    cases h : d.options.sack_permitted <;> rw [h] at sp <;> exact sp

theorem decode_received_rfc_with_options (network : segment.Network) (bytes : Slice U8)
    (r : core.result.Result segment.Decoded segment.DecodeError)
    (hdec : segment.decode_received network bytes = ok r) :
    match r with
    | .Err _ => ∃ e, TcpProtoSpec.Received (netOf network) ⟪bytes.val⟫ (.drop e)
    | .Ok d => ∃ seg, TcpProtoSpec.Received (netOf network) ⟪bytes.val⟫ (.accept seg) ∧
        seg.header = header⟦d.fields⟧ ∧ Rep d.options seg.options := by
  cases r with
  | Ok d => exact decode_received_rfc_detailed network bytes (.Ok d) hdec
  | Err e => exact ⟨errOf e, decode_received_rfc_detailed network bytes (.Err e) hdec⟩

theorem decode_received_total_rfc (network : segment.Network) (bytes : Slice U8) :
    ∃ r, segment.decode_received network bytes = ok r ∧
      match r with
      | .Err _ => ∃ e, TcpProtoSpec.Received (netOf network) ⟪bytes.val⟫ (.drop e)
      | .Ok d => ∃ seg, TcpProtoSpec.Received (netOf network) ⟪bytes.val⟫ (.accept seg) ∧
          seg.header = header⟦d.fields⟧ ∧ seg.data = ⟪bytes.val.drop (4 * d.fields.data_offset.val)⟫ := by
  obtain ⟨r, run, result⟩ := decode_received_rfc network bytes
  refine ⟨r, run, ?_⟩
  cases r with
  | Err e =>
    dsimp only at result
    exact ⟨_, result⟩
  | Ok d =>
    obtain ⟨seg, received, header, data, -⟩ := result
    exact ⟨seg, received, header, data⟩

end TcpSegmentRfc

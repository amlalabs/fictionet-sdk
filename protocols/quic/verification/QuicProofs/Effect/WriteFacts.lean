import QuicProofs.Lemmas.WriterRfc
import QuicProofs.Effect.FrameRead

/-! # Writing QUIC frames: writer step effect lemmas

What each translated writer step of `src/quic/wire.rs` puts down: the
octets `d` it writes at the writer's position (`Wrote w w' d`), the rest
of the room left as it was, and what the QUIC RFC spec says those octets
encode. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicWriterFacts

namespace QuicWriteFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- The writer's position is inside its room. -/
def WOk (w : quic.wire.Writer) : Prop := w.at.val ≤ w.out.val.length

/-- `w'` is `w` after writing the octets `d` at its position. -/
def Wrote (w w' : quic.wire.Writer) (d : List U8) : Prop :=
  w.at.val + d.length ≤ w.out.val.length ∧ w'.at.val = w.at.val + d.length ∧
    w'.out.val = put w.out.val w.at.val d

/-- The five writer output properties implied by `Wrote w w' d`. -/
structure WroteFacts (w w' : quic.wire.Writer) (d : List U8) : Prop where
  len_eq : w'.out.val.length = w.out.val.length
  at_le : w.at.val ≤ w'.at.val
  take_eq : w'.out.val.take w.at.val = w.out.val.take w.at.val
  drop_eq : w'.out.val.drop w'.at.val = w.out.val.drop w'.at.val
  written : (w'.out.val.drop w.at.val).take (w'.at.val - w.at.val) = d

theorem wrote_ok {w w' : quic.wire.Writer} {d : List U8} (t : Wrote w w' d) : WOk w' := by
  obtain ⟨h, ha, ho⟩ := t
  unfold WOk
  rw [ha, ho, put_length _ _ _ h]
  exact h

theorem put_put (o : List U8) (a : Nat) (d1 d2 : List U8)
    (h : a + d1.length + d2.length ≤ o.length) :
    put (put o a d1) (a + d1.length) d2 = put o a (d1 ++ d2) := by
  have hta : (o.take a).length = a := by simp; omega
  have hpre : (o.take a ++ d1).length = a + d1.length := by simp [hta]
  have e1 : (o.take a ++ d1 ++ o.drop (a + d1.length)).take (a + d1.length) = o.take a ++ d1 :=
    List.take_left' hpre
  have e2 : (o.take a ++ d1 ++ o.drop (a + d1.length)).drop (a + d1.length + d2.length) =
      o.drop (a + (d1 ++ d2).length) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hpre]; omega),
      List.nil_append, List.drop_drop, hpre]
    congr 1
    simp only [List.length_append]
    omega
  simp only [put]
  rw [e1, e2]
  simp only [List.append_assoc]

theorem wrote_trans {w w1 w2 : quic.wire.Writer} {d1 d2 : List U8} (t1 : Wrote w w1 d1)
    (t2 : Wrote w1 w2 d2) : Wrote w w2 (d1 ++ d2) := by
  obtain ⟨h1, ha1, ho1⟩ := t1
  obtain ⟨h2, ha2, ho2⟩ := t2
  have hl1 : w1.out.val.length = w.out.val.length := by rw [ho1, put_length _ _ _ h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [ha2, ha1, List.length_append]; omega
  · rw [ho2, ho1, ha1, put_put _ _ _ _ (by omega)]

theorem wrote_nil (w : quic.wire.Writer) (h : WOk w) : Wrote w w [] := by
  refine ⟨by simp only [List.length_nil, Nat.add_zero]; exact h, by simp, ?_⟩
  simp [put]

/-- Equal around the octets after the position: the writer wrote them. -/
theorem wrote_of {w w' : quic.wire.Writer} {k : Nat} (hk : w.at.val + k ≤ w.out.val.length)
    (hl : w'.out.val.length = w.out.val.length) (ha : w'.at.val = w.at.val + k)
    (hp : w'.out.val.take w.at.val = w.out.val.take w.at.val)
    (hs : w'.out.val.drop w'.at.val = w.out.val.drop w'.at.val) :
    Wrote w w' ((w'.out.val.drop w.at.val).take k) := by
  refine ⟨by simp; omega, by simp; omega, ?_⟩
  have hlen : ((w'.out.val.drop w.at.val).take k).length = k := by simp; omega
  simp only [put, hlen]
  rw [← hp, ← ha, ← hs]
  conv_lhs => rw [← List.take_append_drop w.at.val w'.out.val]
  rw [List.append_assoc]
  congr 1
  rw [ha, ← List.drop_drop, List.take_append_drop]

/-- The octets a writer wrote, as the statements about writers give them. -/
theorem wrote_facts {w w' : quic.wire.Writer} {d : List U8} (t : Wrote w w' d) :
    WroteFacts w w' d := by
  obtain ⟨h, ha, ho⟩ := t
  have hat : w.at.val ≤ w.out.val.length := by omega
  refine WroteFacts.mk (by rw [ho, put_length _ _ _ h]) (by omega)
    (by rw [ho, put_prefix _ _ _ hat]) ?_ ?_
  · rw [ho, ha, put_suffix _ _ _ hat]
  · rw [ho, show w'.at.val - w.at.val = d.length by omega, put_written _ _ _ hat]

/-! ## The writer's steps -/

theorem bytes_wrote (w : quic.wire.Writer) (data : Slice U8) (hw : WOk w) :
    quic.wire.Writer.bytes w data ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' data.val
      | .Err _ => True ⦄ := by
  apply spec_mono (writer_bytes_spec w data (by simpa [WOk, Slice.length] using hw))
  rintro ⟨res, w', back⟩ hres
  cases res with
  | Err e => trivial
  | Ok u =>
    obtain ⟨hle, ha, ho⟩ := hres
    simp only [Slice.length] at hle hw
    exact ⟨by unfold WOk at hw; omega, ha, ho⟩

theorem byte_wrote (w : quic.wire.Writer) (b : U8) (hw : WOk w) :
    quic.wire.Writer.byte w b ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' [b]
      | .Err _ => True ⦄ := by
  unfold quic.wire.Writer.byte
  simp only [lift, bind_ok]
  step with bytes_wrote w _ hw as ⟨res, w', back, hres⟩
  cases res with
  | Err e => trivial
  | Ok u => simpa [Array.to_slice, Array.make] using hres

theorem varint_wrote (w : quic.wire.Writer) (v : quic.varint.VarInt) (hw : WOk w) :
    quic.wire.Writer.varint w v ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d, Wrote w w' d ∧ QuicSpec.VarintEnc v.value.val (octs d) ∧
          d.length = v.width.val
      | .Err _ => True ⦄ := by
  apply spec_mono (writer_varint_spec w v (by simpa [WOk, Slice.length] using hw))
  rintro ⟨res, w', back⟩ hres
  cases res with
  | Err e => trivial
  | Ok u =>
    obtain ⟨k, hvw⟩ := hres
    have hlen := beBytes_length v.width.val (k.val * 2 ^ (8 * 2 ^ k.val - 2) + v.value.val)
    have hroom := hvw.room
    simp only [Slice.length] at hroom
    unfold WOk at hw
    refine ⟨_, ⟨by rw [hlen]; omega, by rw [hvw.at_eq, hlen], hvw.out_eq⟩, ?_, hlen⟩
    refine ⟨k, by rw [List.length_map, hlen, hvw.width_eq], hvw.val_lt, ?_⟩
    rw [QuicWriterRfc.value_beBytes _ _ (by rw [hvw.width_eq]; exact QuicWriterRfc.tag_lt k _ hvw.val_lt)]

/-- The octets of `bytes` at a span inside it. -/
theorem slice_span (bytes : Slice U8) (sp : fictionet_codec.parse.Span) :
    List.slice sp.start.val sp.end.val bytes.val = spanBytes bytes sp := by
  simp [List.slice, spanBytes]

theorem span_wrote (w : quic.wire.Writer) (bytes : Slice U8) (sp : fictionet_codec.parse.Span)
    (hw : WOk w) :
    quic.wire.Writer.span w bytes sp ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' (spanBytes bytes sp) ∧ sp.start.val ≤ sp.end.val ∧
          sp.end.val ≤ bytes.val.length
      | .Err _ => True ⦄ := by
  unfold quic.wire.Writer.span
  split
  · simp
  · rename_i h1
    dsimp only
    split
    · simp
    · rename_i h2
      have hse : sp.start.val ≤ sp.end.val := by scalar_tac
      have hel : sp.end.val ≤ bytes.val.length := by simp [Slice.len] at h2; scalar_tac
      step as ⟨s, hsv, hsl⟩
      step with bytes_wrote w s hw as ⟨res, w', back, hres⟩
      cases res with
      | Err e => trivial
      | Ok u =>
        refine ⟨?_, hse, hel⟩
        rw [hsv, slice_span] at hres
        exact hres

theorem octets_wrote (w : quic.wire.Writer) (bytes : Slice U8) (o : quic.wire.Octets)
    (hw : WOk w) :
    quic.wire.Writer.octets w bytes o ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ hd, Wrote w w' (hd ++ spanBytes bytes o.data) ∧
          QuicSpec.VarintEnc (spanBytes bytes o.data).length (octs hd) ∧ hd.length = o.width.val
      | .Err _ => True ⦄ := by
  unfold quic.wire.Writer.octets
  simp only [fictionet_codec.parse.Span.len, lift, bind_ok]
  step with varint_wrote w _ hw as ⟨res, w1, back, hres⟩
  cases res with
  | Err e => err_case
  | Ok u =>
    obtain ⟨hd, t1, henc, hlen⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with span_wrote w1 bytes o.data (wrote_ok t1) as ⟨res, w2, back2, hres2⟩
    cases res with
    | Err e => trivial
    | Ok u =>
      obtain ⟨t2, hse, hel⟩ := hres2
      refine ⟨hd, wrote_trans t1 t2, ?_, hlen⟩
      have hv : (UScalar.cast .U64 (core.num.Usize.saturating_sub o.data.end o.data.start)).val =
          (spanBytes bytes o.data).length := by
        rw [cast_u64_val, sat_sub_val]
        simp [spanBytes]
        omega
      simpa [hv] using henc

theorem writer_put_wrote {T B : Type} (instF : fictionet_pz.FromBytes T)
    (instI : fictionet_pz.IntoBytes T B) (n : Usize) (hpos : 0 < n.val)
    (hsize : instF.SIZE = ok n) (w : quic.wire.Writer) (x : T)
    (bytes : List U8) (hlen : bytes.length = n.val)
    (hwrite : ∀ s : Slice U8, n.val ≤ s.length →
      instI.write_to_prefix x s ⦃ r s1 => r = .Ok () ∧ s1.val = bytes ++ s.val.drop n.val ⦄) :
    quic.wire.Writer.put instF instI w x ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' bytes
      | .Err _ => True ⦄ := by
  unfold quic.wire.Writer.put
  have hs := sat_sub_val (Slice.len w.out) w.at
  rw [hsize]
  simp only [lift, bind_ok]
  split
  · simp
  · rename_i hc
    have hroom : w.at.val + n.val ≤ w.out.val.length := by
      simp only [Slice.len] at hs; scalar_tac
    step as ⟨s, back⟩
    rename_i hsv _hsl0 hback
    have hsl : n.val ≤ s.length := by
      simp only [Slice.length, hsv, List.length_drop]; omega
    step with hwrite s hsl as ⟨r, s1, hr, hs1⟩
    subst hr
    step as ⟨i2, hi2⟩
    refine ⟨by omega, by simp [hi2, hlen], ?_⟩
    rw [hback, hs1, hsv]
    rw [setSlice_eq _ _ _ (by simp only [List.length_append, List.length_drop, hlen]; omega)]
    have hz : List.drop (w.at.val + (bytes ++ List.drop n.val (List.drop w.at.val w.out.val)).length)
        w.out.val = [] := List.drop_eq_nil_of_le (by simp [hlen]; omega)
    simp only [put]
    rw [hz, List.drop_drop, hlen]
    simp only [List.append_nil, List.append_assoc]

theorem path_wrote (w : quic.wire.Writer) (x : quic.PathData) :
    quic.wire.Writer.put quic.PathData.Insts.Fictionet_pzFromBytes
      quic.PathData.Insts.Fictionet_pzIntoBytesArrayU88 w x ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' x.data.val
      | .Err _ => True ⦄ := by
  refine writer_put_wrote quic.PathData.Insts.Fictionet_pzFromBytes
    quic.PathData.Insts.Fictionet_pzIntoBytesArrayU88 8#usize (by decide) path_data_pz_size
    w x x.data.val (by simp) ?_
  intro s hsl
  show quic.PathData.Insts.Fictionet_pzIntoBytesArrayU88.write_to_prefix x s ⦃ _ _ => _ ⦄
  apply spec_mono (quic.PathData.write_to_prefix_spec x s)
  rintro ⟨r, s1⟩ hr
  have hnot : ¬ s.length < 8 := by simp only [Slice.length] at hsl ⊢; scalar_tac
  simp only [hnot, ↓reduceIte, quic.PathData.bytes] at hr
  exact hr

end QuicWriteFacts

import DnsEncEmitDefs
import DnsEncEmitCopy
import DnsEncEmitNext

/-! # `WriteMessage::emit` with room for every piece

`Piece::copy` writes a piece whole into `out` at `written` when it fits
(`copy_piece`). Given room for all of them, `WriteMessage::emit` writes the
header, then the pieces of a run of `Pieces::advance` moves, one after
another, and reports the message complete once the moves reach section 4
(`emit_pieces`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncEmit

open DnsEncWalk

/-- The piece's octets are the ones written into `out` after `written`:
the spec's `spec out'` is `out`'s octets with the piece spliced in. -/
theorem copy_finish (x : dns_message.Piece) (bytes out out' : Slice U8) (written len : Usize)
    (d : List U8) (hd : d.map (fun b : U8 => UInt8.ofBitVec b.bv) = pieceOcts bytes x)
    (hl : len.val = d.length) (hfit : written.val + d.length ≤ out.length)
    (hout : out'.val = out.val.setSlice! written.val d) :
    len.val = (pieceOcts bytes x).length ∧ out'.length = out.length ∧
      spec out' = (spec out).take written.val ++ pieceOcts bytes x ++
        (spec out).drop (written.val + len.val) := by
  have hlen : (pieceOcts bytes x).length = d.length := by rw [← hd, List.length_map]
  refine ⟨by rw [hl, hlen], ?_, ?_⟩
  · simp only [Slice.length, hout]
    exact setSlice_length _ _ _
  · rw [spec_val out', hout, map_setSlice _ _ _ _ hfit, hl, ← hd, spec_val out]

/-- A `Header` piece: `Header::pz_write`, then `copy_fixed` of its twelve octets. -/
theorem copy_header (h : dns_message.Header) (bytes out : Slice U8) (written : Usize)
    (hroom : written.val + (pieceOcts bytes (.Header h)).length ≤ out.length) :
    ∃ (len : Usize) (out' : Slice U8),
      dns_message.Piece.copy (.Header h) bytes 0#usize out written = ok (some (len, true), out') ∧
      len.val = (pieceOcts bytes (.Header h)).length ∧ out'.length = out.length ∧
      spec out' = (spec out).take written.val ++ pieceOcts bytes (.Header h) ++
        (spec out).drop (written.val + len.val) := by
  have hd : (dns_message.Header.bytes h).map (fun b : U8 => UInt8.ofBitVec b.bv) =
      pieceOcts bytes (.Header h) := rfl
  have hl12 : (dns_message.Header.bytes h).length = 12 := dns_message.Header.bytes_length h
  have h12 : (12#usize).val = 12 := rfl
  have hroom' : written.val + 12 ≤ out.length := by
    rw [← hd, List.length_map, hl12] at hroom
    exact hroom
  obtain ⟨out', hcf, hout', hol⟩ := copy_fixed_fit (dns_message.Header.toBytes h) out written
    (by rw [h12]; exact hroom')
  have hcopy : dns_message.Piece.copy (.Header h) bytes 0#usize out written =
      ok (some (12#usize, true), out') := by
    simp only [dns_message.Piece.copy]
    rw [dns_message.Header.pz_write_eq]
    simp only [bind_ok]
    rw [hcf, bind_pair_ok]
  have hout2 : out'.val = out.val.setSlice! written.val (dns_message.Header.bytes h) := by
    rw [hout', dns_message.Header.toBytes_val]
  obtain ⟨c1, c2, c3⟩ := copy_finish (.Header h) bytes out out' written 12#usize
    (dns_message.Header.bytes h) hd (by rw [h12, hl12]) (by rw [hl12]; omega) hout2
  exact ⟨12#usize, out', hcopy, c1, c2, c3⟩

/-- A `Question` piece: its TYPE and CLASS, four octets by `copy_fixed`. -/
theorem copy_question (kd cl : Std.U16) (bytes out : Slice U8) (written : Usize)
    (hroom : written.val + (pieceOcts bytes (.Question kd cl)).length ≤ out.length) :
    ∃ (len : Usize) (out' : Slice U8),
      dns_message.Piece.copy (.Question kd cl) bytes 0#usize out written = ok (some (len, true), out') ∧
      len.val = (pieceOcts bytes (.Question kd cl)).length ∧ out'.length = out.length ∧
      spec out' = (spec out).take written.val ++ pieceOcts bytes (.Question kd cl) ++
        (spec out).drop (written.val + len.val) := by
  obtain ⟨a, b, hab, ha, hb⟩ := be16_octets kd
  obtain ⟨c, d, hcd, hc, hd⟩ := be16_octets cl
  have i0 : Array.index_usize (core.num.U16.to_be_bytes kd) 0#usize = ok a :=
    index_usize_of _ _ _ (by simp [hab])
  have i1 : Array.index_usize (core.num.U16.to_be_bytes kd) 1#usize = ok b :=
    index_usize_of _ _ _ (by simp [hab])
  have i2 : Array.index_usize (core.num.U16.to_be_bytes cl) 0#usize = ok c :=
    index_usize_of _ _ _ (by simp [hcd])
  have i3 : Array.index_usize (core.num.U16.to_be_bytes cl) 1#usize = ok d :=
    index_usize_of _ _ _ (by simp [hcd])
  have hkv : kd.val < 65536 := by scalar_tac
  have hcv : cl.val < 65536 := by scalar_tac
  have hm : [a, b, c, d].map (fun x : U8 => UInt8.ofBitVec x.bv) =
      pieceOcts bytes (.Question kd cl) := by
    have e1 := wire_two a b kd.val hkv ha hb
    have e2 := wire_two c d cl.val hcv hc hd
    simp only [pieceOcts]
    rw [← e1, ← e2]
    rfl
  have hlen4 : (pieceOcts bytes (.Question kd cl)).length = 4 := by
    rw [← hm, List.length_map]; rfl
  have hfit : written.val + (Std.Array.make 4#usize [a, b, c, d] (by simp)).val.length ≤ out.length := by
    rw [Std.Array.make_val, List.length_cons, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    rw [hlen4] at hroom
    omega
  obtain ⟨out', hcf, hout', hol⟩ := copy_fixed_fit (Std.Array.make 4#usize [a, b, c, d] (by simp))
    out written (by rw [show (4#usize).val = 4 from rfl]; omega)
  have hcopy : dns_message.Piece.copy (.Question kd cl) bytes 0#usize out written =
      ok (some (4#usize, true), out') := by
    simp only [dns_message.Piece.copy]
    simp only [lift, bind_ok, i0, i1, i2, i3]
    rw [hcf, bind_pair_ok]
  have hout2 : out'.val = out.val.setSlice! written.val [a, b, c, d] := by
    rw [hout', Std.Array.make_val]
  obtain ⟨c1, c2, c3⟩ := copy_finish (.Question kd cl) bytes out out' written 4#usize
    [a, b, c, d] hm (by rw [show (4#usize).val = 4 from rfl]; rfl)
    (by rw [hlen4] at hroom; omega) hout2
  exact ⟨4#usize, out', hcopy, c1, c2, c3⟩

/-- A `Record` piece: TYPE, CLASS, TTL and RDLENGTH, ten octets by `copy_fixed`. -/
theorem copy_record (kd cl : Std.U16) (ttl : Std.U32) (ln : Std.U16) (bytes out : Slice U8)
    (written : Usize)
    (hroom : written.val + (pieceOcts bytes (.Record kd cl ttl ln)).length ≤ out.length) :
    ∃ (len : Usize) (out' : Slice U8),
      dns_message.Piece.copy (.Record kd cl ttl ln) bytes 0#usize out written =
        ok (some (len, true), out') ∧
      len.val = (pieceOcts bytes (.Record kd cl ttl ln)).length ∧ out'.length = out.length ∧
      spec out' = (spec out).take written.val ++ pieceOcts bytes (.Record kd cl ttl ln) ++
        (spec out).drop (written.val + len.val) := by
  obtain ⟨a, b, hab, ha, hb⟩ := be16_octets kd
  obtain ⟨c, d, hcd, hc, hd⟩ := be16_octets cl
  obtain ⟨e, f, g, k, htt, he, hf, hg, hk⟩ := be32_octets ttl
  obtain ⟨m, n, hln, hm1, hn1⟩ := be16_octets ln
  have i0 : Array.index_usize (core.num.U16.to_be_bytes kd) 0#usize = ok a :=
    index_usize_of _ _ _ (by simp [hab])
  have i1 : Array.index_usize (core.num.U16.to_be_bytes kd) 1#usize = ok b :=
    index_usize_of _ _ _ (by simp [hab])
  have i2 : Array.index_usize (core.num.U16.to_be_bytes cl) 0#usize = ok c :=
    index_usize_of _ _ _ (by simp [hcd])
  have i3 : Array.index_usize (core.num.U16.to_be_bytes cl) 1#usize = ok d :=
    index_usize_of _ _ _ (by simp [hcd])
  have i4 : Array.index_usize (core.num.U32.to_be_bytes ttl) 0#usize = ok e :=
    index_usize_of _ _ _ (by simp [htt])
  have i5 : Array.index_usize (core.num.U32.to_be_bytes ttl) 1#usize = ok f :=
    index_usize_of _ _ _ (by simp [htt])
  have i6 : Array.index_usize (core.num.U32.to_be_bytes ttl) 2#usize = ok g :=
    index_usize_of _ _ _ (by simp [htt])
  have i7 : Array.index_usize (core.num.U32.to_be_bytes ttl) 3#usize = ok k :=
    index_usize_of _ _ _ (by simp [htt])
  have i8 : Array.index_usize (core.num.U16.to_be_bytes ln) 0#usize = ok m :=
    index_usize_of _ _ _ (by simp [hln])
  have i9 : Array.index_usize (core.num.U16.to_be_bytes ln) 1#usize = ok n :=
    index_usize_of _ _ _ (by simp [hln])
  have hkv : kd.val < 65536 := by scalar_tac
  have hcv : cl.val < 65536 := by scalar_tac
  have htv : ttl.val < 2 ^ 32 := by scalar_tac
  have hlv : ln.val < 65536 := by scalar_tac
  have hm : [a, b, c, d, e, f, g, k, m, n].map (fun x : U8 => UInt8.ofBitVec x.bv) =
      pieceOcts bytes (.Record kd cl ttl ln) := by
    have e1 := wire_two a b kd.val hkv ha hb
    have e2 := wire_two c d cl.val hcv hc hd
    have e3 := wire_four e f g k ttl.val htv he hf hg hk
    have e4 := wire_two m n ln.val hlv hm1 hn1
    simp only [pieceOcts]
    rw [← e1, ← e2, ← e3, ← e4]
    rfl
  have hlen10 : (pieceOcts bytes (.Record kd cl ttl ln)).length = 10 := by
    rw [← hm, List.length_map]; rfl
  have hroom10 : written.val + 10 ≤ out.length := by
    have h10 := hroom
    rw [hlen10] at h10
    exact h10
  obtain ⟨out', hcf, hout', hol⟩ := copy_fixed_fit
    (Std.Array.make 10#usize [a, b, c, d, e, f, g, k, m, n] (by simp)) out written
    (by simp; omega)
  have hcopy : dns_message.Piece.copy (.Record kd cl ttl ln) bytes 0#usize out written =
      ok (some (10#usize, true), out') := by
    simp only [dns_message.Piece.copy]
    simp only [lift, bind_ok, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9]
    rw [hcf, bind_pair_ok]
  have hout2 : out'.val = out.val.setSlice! written.val [a, b, c, d, e, f, g, k, m, n] := by
    rw [hout', Std.Array.make_val]
  obtain ⟨c1, c2, c3⟩ := copy_finish (.Record kd cl ttl ln) bytes out out' written 10#usize
    [a, b, c, d, e, f, g, k, m, n] hm (by rw [show (10#usize).val = 10 from rfl]; rfl)
    (by simp; omega) hout2
  exact ⟨10#usize, out', hcopy, c1, c2, c3⟩

/-- A `Bytes` piece: the span of the caller's octets, `copy_part` of it. -/
theorem copy_bytes (sp : fictionet_codec.parse.Span) (bytes out : Slice U8) (written : Usize)
    (hok : PieceOk bytes (.Bytes sp))
    (hroom : written.val + (pieceOcts bytes (.Bytes sp)).length ≤ out.length) :
    ∃ (len : Usize) (out' : Slice U8),
      dns_message.Piece.copy (.Bytes sp) bytes 0#usize out written = ok (some (len, true), out') ∧
      len.val = (pieceOcts bytes (.Bytes sp)).length ∧ out'.length = out.length ∧
      spec out' = (spec out).take written.val ++ pieceOcts bytes (.Bytes sp) ++
        (spec out).drop (written.val + len.val) := by
  have hok' : sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length := hok
  obtain ⟨sub, hget, hsubv⟩ := get_range bytes sp.start sp.end hok'
  have hspan : fictionet_codec.parse.Span.of sp bytes = ok (some sub) := by
    unfold fictionet_codec.parse.Span.of
    exact hget
  have hsl : sub.val.length = sp.end.val - sp.start.val := by
    rw [hsubv, List.length_take, List.length_drop]
    have := hok'.2
    omega
  have hd : sub.val.map (fun x : U8 => UInt8.ofBitVec x.bv) = pieceOcts bytes (.Bytes sp) := by
    rw [hsubv]
    simp only [pieceOcts, Dns.slice, spec_val, List.map_take, List.map_drop]
  have hlen : (pieceOcts bytes (.Bytes sp)).length = sub.val.length := by
    rw [← hd, List.length_map]
  obtain ⟨n, out', hn, hcp, hout', hol⟩ := copy_part_fit sub out written
    (by rw [hlen] at hroom; exact hroom)
  have hcopy : dns_message.Piece.copy (.Bytes sp) bytes 0#usize out written =
      ok (some (n, true), out') := by
    simp only [dns_message.Piece.copy]
    simp only [bind_ok, hspan]
    rw [hcp, bind_pair_ok]
  obtain ⟨c1, c2, c3⟩ := copy_finish (.Bytes sp) bytes out out' written n sub.val hd
    (by rw [hn]) (by rw [hlen] at hroom; omega) hout'
  exact ⟨n, out', hcopy, c1, c2, c3⟩

/-- `Piece::copy` writes a piece whole into `out` at `written` when it fits
(`copy_piece`). -/
theorem copy_piece (x : dns_message.Piece) (bytes out : Slice U8) (written : Usize)
    (hok : PieceOk bytes x) (hroom : written.val + (pieceOcts bytes x).length ≤ out.length) :
    ∃ (len : Usize) (out' : Slice U8),
      dns_message.Piece.copy x bytes 0#usize out written = ok (some (len, true), out') ∧
      len.val = (pieceOcts bytes x).length ∧ out'.length = out.length ∧
      spec out' = (spec out).take written.val ++ pieceOcts bytes x ++
        (spec out).drop (written.val + len.val) := by
  cases x with
  | Header h => exact copy_header h bytes out written hroom
  | Question kd cl => exact copy_question kd cl bytes out written hroom
  | Record kd cl ttl ln => exact copy_record kd cl ttl ln bytes out written hroom
  | Bytes sp => exact copy_bytes sp bytes out written hok hroom

/-- The loop with no piece left in the pieces: `Pieces::next` gives none, and
the loop reports the message complete at the pieces' end state. -/
theorem emit_loop_end (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P2 : dns_message.Pieces) (i written : Usize)
    (out : Slice U8)
    (hn : dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok none, P2)) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i
      out written = ok (written, true, P2, none, 0#usize, out) := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take, hn]
  simp only [bind_ok]
  rfl

/-- One piece of the loop: `Pieces::next` gives it, `Piece::copy` writes it
whole, and the loop goes on from the state the piece leaves. -/
theorem emit_loop_step (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P1 : dns_message.Pieces)
    (x : dns_message.Piece) (i written len : Usize) (out out1 : Slice U8)
    (hn : dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1))
    (hc : dns_message.Piece.copy x bytes 0#usize out written = ok (some (len, true), out1)) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P i
      out written =
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P1
      (core.num.Usize.saturating_add 0#usize len) out1
      (core.num.Usize.saturating_add written len) := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take]
  change (do let (r, p1) ← dns_message.Pieces.next P qs an ns ar bytes ch; (match r with | core.result.Result.Ok piece => (match piece with | none => ok (written, true, p1, none, 0#usize, out) | some piece1 => (do let (o3, out1) ← dns_message.Piece.copy piece1 bytes 0#usize out written; (match o3 with | none => ok (written, true, p1, none, 0#usize, out1) | some p2 => (match p2 with | (take, complete) => (do let i1 ← lift (core.num.Usize.saturating_add 0#usize take); let written1 ← lift (core.num.Usize.saturating_add written take); if complete = true then dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch p1 i1 out1 written1 else ok (written1, false, p1, piece, i1, out1)))))) | core.result.Result.Err _ => ok (written, true, p1, none, 0#usize, out)) : Result _) = _
  rw [hn, bind_pair_ok]
  dsimp only
  rw [hc, bind_pair_ok]
  dsimp only
  simp only [lift, bind_ok, ↓reduceIte]

/-- Splicing a piece `A` into `S` at `w`, then `B` after it: the octets
of `S` with `A ++ B` written at `w`. -/
theorem splice_spec {α : Type} (S A B : List α) (w : Nat)
    (hw : w + A.length + B.length ≤ S.length) :
    List.take (w + A.length) (List.take w S ++ A ++ List.drop (w + A.length) S) ++ B ++
      List.drop (w + A.length + B.length) (List.take w S ++ A ++ List.drop (w + A.length) S) =
    List.take w S ++ (A ++ B) ++ List.drop (w + (A.length + B.length)) S := by
  have hlt : (List.take w S).length = w := List.length_take_of_le (by omega)
  have h1 : List.take (w + A.length) (List.take w S ++ A ++ List.drop (w + A.length) S) =
      List.take w S ++ A :=
    List.take_left' (by simp only [List.length_append, hlt])
  have h2 : List.drop (w + A.length + B.length)
      (List.take w S ++ A ++ List.drop (w + A.length) S) = List.drop B.length
      (List.drop (w + A.length) S) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_append, hlt]; omega),
      List.nil_append,
      show w + A.length + B.length - (List.take w S ++ A).length = B.length by
        simp only [List.length_append, hlt]; omega]
  rw [h1, h2, List.drop_drop]
  rw [show w + (A.length + B.length) = w + A.length + B.length by omega]
  simp only [List.append_assoc]

/-- The loop over a run of pieces: it writes them whole one after another,
from `written`, and ends at the run's end state, reporting the message
complete. -/
theorem emit_loop_adv (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (ps : List dns_message.Piece) :
    ∀ (P P2 : dns_message.Pieces) (i written : Usize) (out : Slice U8),
      Adv qs an ns ar bytes ch P ps P2 → 4 ≤ P2.section.val → P.header = none →
      (∀ x ∈ ps, PieceOk bytes x) →
      written.val + (ps.flatMap (pieceOcts bytes)).length ≤ out.length →
      ∃ (w : Usize) (out' : Slice U8),
        w.val = written.val + (ps.flatMap (pieceOcts bytes)).length ∧
        dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
          P i out written = ok (w, true, P2, none, 0#usize, out') ∧
        spec out' = (spec out).take written.val ++ ps.flatMap (pieceOcts bytes) ++
          (spec out).drop (written.val + (ps.flatMap (pieceOcts bytes)).length) := by
  induction ps with
  | nil =>
    intro P P2 i written out hadv hend hh _ _
    have hnl := (next_of_adv qs an ns ar bytes ch P P2 [] hadv hend).1 rfl
    have hnext := next_of_loop qs an ns ar bytes ch P P2 none hh hnl
    refine ⟨written, out, by simp, emit_loop_end qs an ns ar bytes ch P P2 i written out hnext, ?_⟩
    simp [List.take_append_drop]
  | cons x ps ih =>
    intro P P2 i written out hadv hend hh hok hroom
    obtain ⟨-, hx⟩ := next_of_adv qs an ns ar bytes ch P P2 (x :: ps) hadv hend
    obtain ⟨P1, hnl, hadv1, hh1⟩ := hx x ps rfl
    have hnext := next_of_loop qs an ns ar bytes ch P P1 (some x) hh hnl
    have hflat : (x :: ps).flatMap (pieceOcts bytes) =
        pieceOcts bytes x ++ ps.flatMap (pieceOcts bytes) := by
      simp [List.flatMap_cons]
    have hpx : PieceOk bytes x := hok x List.mem_cons_self
    have hroom2 : written.val + ((pieceOcts bytes x).length +
        (ps.flatMap (pieceOcts bytes)).length) ≤ out.length := by
      rw [hflat, List.length_append] at hroom
      exact hroom
    have hroomx : written.val + (pieceOcts bytes x).length ≤ out.length := by
      omega
    obtain ⟨len, out1, hc, hl, hol, hsp⟩ := copy_piece x bytes out written hpx hroomx
    have hstep := emit_loop_step qs an ns ar bytes ch P P1 x i written len out out1 hnext hc
    have hlen_le : written.val + len.val ≤ out.val.length := by
      rw [hl]
      exact hroomx
    have hsat : (core.num.Usize.saturating_add written len).val = written.val + len.val :=
      sat_add_eq _ _ (by have := Slice.length_ineq out; omega)
    have hroom1 : (core.num.Usize.saturating_add written len).val +
        (ps.flatMap (pieceOcts bytes)).length ≤ out1.length := by
      rw [hsat, hol]
      omega
    obtain ⟨w, out', hw, hel, hsp'⟩ := ih P1 P2 (core.num.Usize.saturating_add 0#usize len)
      (core.num.Usize.saturating_add written len) out1 hadv1 hend (hh1.trans hh)
      (fun y hy => hok y (List.mem_cons_of_mem _ hy)) hroom1
    refine ⟨w, out', ?_, ?_, ?_⟩
    · rw [hw, hsat, hl, hflat, List.length_append]
      omega
    · rw [hstep]
      exact hel
    · rw [hsp', hsat, hsp, hl, hflat, List.length_append]
      have hS : written.val + (pieceOcts bytes x).length + (ps.flatMap (pieceOcts bytes)).length ≤
          (spec out).length := by
        rw [spec_val, List.length_map]
        have h3 : written.val + ((pieceOcts bytes x).length +
            (ps.flatMap (pieceOcts bytes)).length) ≤ out.val.length := hroom2
        omega
      exact splice_spec (spec out) (pieceOcts bytes x) (ps.flatMap (pieceOcts bytes)) written.val hS

/-- A six-tuple bound from `ok` is the body at its components. -/
theorem bind_six_ok {α1 α2 α3 α4 α5 α6 β : Type} (x1 : α1) (x2 : α2) (x3 : α3) (x4 : α4)
    (x5 : α5) (x6 : α6) (K : α1 → α2 → α3 → α4 → α5 → α6 → Result β) :
    (do let (a, b, c, d, e, f) ← ok (x1, x2, x3, x4, x5, x6); K a b c d e f : Result β) =
      K x1 x2 x3 x4 x5 x6 := by
  simp only [bind_ok]
  rfl

theorem emit_pieces (w : dns_message.WriteMessage) (out : Slice U8) (h : dns_message.Header)
    (ps : List dns_message.Piece) (p2 : dns_message.Pieces)
    (hcur : w.current = none) (hhdr : w.pieces.header = some h)
    (hadv : Adv w.questions w.answers w.authorities w.additionals w.bytes w.chains
      { w.pieces with header := none } ps p2)
    (hend : 4 ≤ p2.section.val) (hok : ∀ x ∈ ps, PieceOk w.bytes x)
    (hroom : ((.Header h :: ps).flatMap (pieceOcts w.bytes)).length ≤ out.length)
    (hmax : out.length + 65600 ≤ Usize.max) :
    ∃ (n : Usize) (w' : dns_message.WriteMessage) (out' : Slice U8),
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out = ok ((n, true), w', out') ∧
      n.val = ((.Header h :: ps).flatMap (pieceOcts w.bytes)).length ∧
      (spec out').take n.val = (.Header h :: ps).flatMap (pieceOcts w.bytes) ∧
      out'.length = out.length := by
  have _hmax_unused := hmax
  have hnext := next_header w.questions w.answers w.authorities w.additionals w.bytes w.chains
    w.pieces h hhdr
  have hroomh : (0#usize).val + (pieceOcts w.bytes (.Header h)).length ≤ out.length := by
    have h0 : (0#usize).val = 0 := rfl
    rw [h0, Nat.zero_add]
    simp only [List.flatMap_cons, List.length_append] at hroom
    omega
  obtain ⟨len, out1, hc, hl, hol, hsp⟩ := copy_header h w.bytes out 0#usize hroomh
  have hstep := emit_loop_step w.questions w.answers w.authorities w.additionals w.bytes w.chains
    w.pieces { w.pieces with header := none } (.Header h) w.at 0#usize len out out1 hnext hc
  have h0 : (0#usize).val = 0 := rfl
  have hsa : (core.num.Usize.saturating_add 0#usize len).val = len.val := by
    rw [sat_add_eq _ _ (by scalar_tac), h0, Nat.zero_add]
  have hh' : ({ w.pieces with header := none } : dns_message.Pieces).header = none := rfl
  have hroom1 : (core.num.Usize.saturating_add 0#usize len).val +
      (ps.flatMap (pieceOcts w.bytes)).length ≤ out1.length := by
    rw [hsa, hol]
    simp only [List.flatMap_cons, List.length_append] at hroom
    omega
  obtain ⟨w', out', hw, hel, hsp'⟩ := emit_loop_adv w.questions w.answers w.authorities
    w.additionals w.bytes w.chains ps { w.pieces with header := none } p2
    (core.num.Usize.saturating_add 0#usize len) (core.num.Usize.saturating_add 0#usize len) out1
    hadv hend hh' hok hroom1
  have hS1 : spec out1 = pieceOcts w.bytes (.Header h) ++ (spec out).drop len.val := by
    rw [hsp, h0, Nat.zero_add, List.take_zero, List.nil_append]
  have hlen_h : (pieceOcts w.bytes (.Header h)).length = len.val := hl.symm
  have hT : List.take len.val (spec out1) = pieceOcts w.bytes (.Header h) := by
    rw [hS1]
    exact List.take_left' hlen_h
  refine ⟨w', { w with pieces := p2, current := none, «at» := 0#usize }, out', ?_, ?_, ?_, ?_⟩
  · unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
    rw [hcur, hstep, hel, bind_six_ok]
  · rw [hw, hsa]
    simp only [List.flatMap_cons, List.length_append]
    omega
  · rw [hw, hsp', hsa, hT]
    rw [List.take_left' (l₁ := pieceOcts w.bytes (.Header h) ++
      (ps.flatMap (pieceOcts w.bytes))) (by simp [List.length_append, hlen_h])]
    simp [List.flatMap_cons]
  · have hl := congrArg List.length hsp'
    simp only [spec, List.length_append, List.length_take, List.length_drop, List.length_map] at hl
    have hl1 : out1.val.length = out.val.length := by simpa [Slice.length] using hol
    rw [hsa] at hl
    simp only [Slice.length]
    have hr1 : len.val + (ps.flatMap (pieceOcts w.bytes)).length ≤ out1.val.length := by
      simpa [Slice.length, hsa] using hroom1
    omega

/-- One bind of a hypothesis `x >>= f = ok y`, forgetting `x`'s value. -/
local macro "eat " h:ident : tactic => `(tactic| obtain ⟨_, -, $h:ident⟩ := bind_inv _ _ _ $h:ident)

/-- `Piece::copy` keeps the output's length and its octets before `written`. -/
theorem copy_gen (x : dns_message.Piece) (bytes : Slice U8) (at' : Usize) (out : Slice U8)
    (written : Usize) (r : Option (Usize × Bool)) (out1 : Slice U8)
    (h : dns_message.Piece.copy x bytes at' out written = ok (r, out1)) :
    out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val := by
  unfold dns_message.Piece.copy at h
  split at h
  · eat h
    obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
    simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact copy_fixed_gen _ _ _ _ _ _ hc
  · eat h; eat h; eat h; eat h; eat h; eat h
    obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
    simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact copy_fixed_gen _ _ _ _ _ _ hc
  · eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h
    eat h
    obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
    simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact copy_fixed_gen _ _ _ _ _ _ hc
  · obtain ⟨o, -, h⟩ := bind_inv _ _ _ h
    cases o with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | some part =>
      obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact copy_part_gen _ _ _ _ _ _ hc

theorem take_take_le (l m : List U8) (a b : Nat) (hab : a ≤ b) (h : l.take b = m.take b) :
    l.take a = m.take a := by
  have h1 : (l.take b).take a = (m.take b).take a := by rw [h]
  simpa [List.take_take, Nat.min_eq_left hab] using h1

theorem sat_ge (x y : Usize) : x.val ≤ (core.num.Usize.saturating_add x y).val := by
  rw [sat_val]; have := x.hBounds; scalar_tac

/-- After a copy: the loop's result keeps what the copy kept. -/
theorem after_copy (out out1 out' : Slice U8) (written written1 : Usize)
    (h1 : out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val)
    (hw : written.val ≤ written1.val)
    (h2 : out'.length = out1.length ∧ out'.val.take written1.val = out1.val.take written1.val) :
    out'.length = out.length ∧ out'.val.take written.val = out.val.take written.val :=
  ⟨h2.1.trans h1.1, (take_take_le _ _ _ _ hw h2.2).trans h1.2⟩

/-- **`WriteMessage::emit`'s loop keeps the output's length and its octets
before `written`, and reports at least `written`**, whatever the pieces. -/
theorem emit_loop_gen (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) :
    ∀ (o : Option dns_message.Piece) (P : dns_message.Pieces) (i : Usize) (out : Slice U8)
      (written : Usize),
      Ok (dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop o qs an ns ar bytes ch P i
        out written) (fun r => written.val ≤ r.1.val ∧ r.2.2.2.2.2.length = out.length ∧
          r.2.2.2.2.2.val.take written.val = out.val.take written.val) := by
  apply dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop.fixpoint_induct
    qs an ns ar bytes ch
    (motive := fun f => ∀ o P i out written, Ok (f o P i out written) (fun r =>
      written.val ≤ r.1.val ∧ r.2.2.2.2.2.length = out.length ∧
        r.2.2.2.2.2.val.take written.val = out.val.take written.val))
  · exact Ok.admissible5 _
  · intro f ih o P i out written r h
    dsimp only at h
    rw [Library.option_take] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hcont : ∀ (out1 : Slice U8) (j tk : Usize) (cp : Bool) (P1 : dns_message.Pieces)
        (kont : Option dns_message.Piece),
        out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val →
        (do
          let i1 ← lift (core.num.Usize.saturating_add j tk)
          let written1 ← lift (core.num.Usize.saturating_add written tk)
          if cp = true then f none P1 i1 out1 written1
          else ok (written1, false, P1, kont, i1, out1)) = ok r →
        written.val ≤ r.1.val ∧ r.2.2.2.2.2.length = out.length ∧
          r.2.2.2.2.2.val.take written.val = out.val.take written.val := by
      intro out1 j tk cp P1 kont hcg h
      obtain ⟨i1, hi1, h⟩ := bind_inv _ _ _ h
      obtain ⟨w1, hw1, h⟩ := bind_inv _ _ _ h
      simp only [lift, ok.injEq] at hi1 hw1
      subst hi1 hw1
      have hge := sat_ge written tk
      cases cp with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨hw, hl, ht⟩ := ih none P1 _ out1 _ r h
        exact ⟨le_trans hge hw, (after_copy out out1 r.2.2.2.2.2 written _ hcg hge ⟨hl, ht⟩)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact ⟨hge, hcg⟩
    cases o with
    | none =>
      obtain ⟨⟨rr, p1⟩, hn, h⟩ := bind_inv _ _ _ h
      cases rr with
      | Err err =>
        have h' : (ok (written, true, p1, (none : Option dns_message.Piece), 0#usize, out) :
          Result _) = ok r := h
        rw [ok.injEq] at h'; subst h'
        exact ⟨le_refl _, rfl, rfl⟩
      | Ok piece =>
        cases piece with
        | none =>
          have h' : (ok (written, true, p1, (none : Option dns_message.Piece), 0#usize, out) :
            Result _) = ok r := h
          rw [ok.injEq] at h'; subst h'
          exact ⟨le_refl _, rfl, rfl⟩
        | some piece1 =>
          obtain ⟨⟨o3, out1⟩, hc, h⟩ := bind_inv _ _ _ h
          have hcg := copy_gen _ bytes _ out written o3 out1 hc
          cases o3 with
          | none =>
            have h' : (ok (written, true, p1, (none : Option dns_message.Piece), 0#usize, out1) :
              Result _) = ok r := h
            rw [ok.injEq] at h'; subst h'
            exact ⟨le_refl _, hcg⟩
          | some p2 =>
            obtain ⟨tk, cp⟩ := p2
            simp only [Aeneas.Std.uncurry_apply_pair] at h
            exact hcont out1 0#usize tk cp p1 (some piece1) hcg h
    | some piece =>
      obtain ⟨⟨o3, out1⟩, hc, h⟩ := bind_inv _ _ _ h
      have hcg := copy_gen _ bytes _ out written o3 out1 hc
      cases o3 with
      | none =>
        have h' : (ok (written, true, P, (none : Option dns_message.Piece), i, out1) :
          Result _) = ok r := h
        rw [ok.injEq] at h'; subst h'
        exact ⟨le_refl _, hcg⟩
      | some p2 =>
        obtain ⟨tk, cp⟩ := p2
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact hcont out1 i tk cp P (some piece) hcg h

/-- `WriteMessage::emit` keeps the output's length. -/
theorem emit_len (w w' : dns_message.WriteMessage) (out out' : Slice U8) (n : Usize) (d : Bool)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out = ok ((n, d), w', out')) :
    out'.length = out.length := by
  unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit at h
  obtain ⟨r, hr, h⟩ := bind_inv _ _ _ h
  obtain ⟨-, hl, -⟩ := emit_loop_gen _ _ _ _ _ _ _ _ _ _ _ r hr
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
  simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hl

theorem emit_inv (w w' : dns_message.WriteMessage) (out out' : Slice U8) (n : Usize) (d : Bool)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out = ok ((n, d), w', out')) :
    ∃ RP Rc Ri,
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop w.current w.questions w.answers
        w.authorities w.additionals w.bytes w.chains w.pieces w.at out 0#usize =
        ok (n, d, RP, Rc, Ri, out') := by
  unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit at h
  obtain ⟨⟨Rn, Rd, RP, Rc, Ri, Rout⟩, hR, h⟩ := bind_inv _ _ _ h
  simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
  exact ⟨RP, Rc, Ri, hR⟩

theorem pieceOcts_len_header (bytes : Slice U8) (hd : dns_message.Header) :
    (pieceOcts bytes (.Header hd)).length = 12 := by
  simp [pieceOcts]

theorem pieceOcts_len_question (bytes : Slice U8) (k c : U16) :
    (pieceOcts bytes (.Question k c)).length = 4 := by
  simp [pieceOcts, Dns.beBytes]

theorem pieceOcts_len_record (bytes : Slice U8) (k c : U16) (t : U32) (l : U16) :
    (pieceOcts bytes (.Record k c t l)).length = 10 := by
  simp [pieceOcts, Dns.beBytes]

/-- **A copy reported complete, from the piece's start, wrote the whole
piece** at `written`. -/
theorem copy_full (x : dns_message.Piece) (bytes out : Slice U8) (written tk : Usize)
    (out1 : Slice U8) (hw : written.val ≤ out.length)
    (h : dns_message.Piece.copy x bytes 0#usize out written = ok (some (tk, true), out1)) :
    PieceOk bytes x ∧ tk.val = (pieceOcts bytes x).length ∧
      written.val + tk.val ≤ out.length ∧
      spec out1 = (spec out).take written.val ++ pieceOcts bytes x ++
        (spec out).drop (written.val + tk.val) := by
  have hfit : PieceOk bytes x ∧ written.val + (pieceOcts bytes x).length ≤ out.length := by
    cases x with
    | Header hd =>
      unfold dns_message.Piece.copy at h
      eat h
      obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := copy_fixed_complete _ out written tk _ hw hc
      rw [pieceOcts_len_header]
      exact ⟨trivial, by simpa using this⟩
    | Question k c =>
      unfold dns_message.Piece.copy at h
      eat h; eat h; eat h; eat h; eat h; eat h
      obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := copy_fixed_complete _ out written tk _ hw hc
      rw [pieceOcts_len_question]
      exact ⟨trivial, by simpa using this⟩
    | Record k c t l =>
      unfold dns_message.Piece.copy at h
      eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h
      eat h
      obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := copy_fixed_complete _ out written tk _ hw hc
      rw [pieceOcts_len_record]
      exact ⟨trivial, by simpa using this⟩
    | Bytes sp =>
      unfold dns_message.Piece.copy at h
      obtain ⟨o, ho, h⟩ := bind_inv _ _ _ h
      cases o with
      | none => simp at h
      | some part =>
        obtain ⟨⟨p, o⟩, hc, h⟩ := bind_inv _ _ _ h
        simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hsp : sp.start ≤ sp.end ∧ sp.end.val ≤ bytes.length := by
          unfold fictionet_codec.parse.Span.of at ho
          simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at ho
          by_contra hc
          simp only [hc, ↓reduceIte] at ho
          simp at ho
        have hpart : part.val = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val) := by
          unfold fictionet_codec.parse.Span.of at ho
          simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, hsp,
            and_self, ↓reduceIte, ok.injEq, Option.some.injEq] at ho
          rw [← ho, Slice.from_val]
          simp [List.slice]
        have hse := (UScalar.le_equiv _ _).mp hsp.1
        have := copy_part_complete part out written tk _ hw hc
        have hpl : part.length = (pieceOcts bytes (.Bytes sp)).length := by
          simp only [Slice.length, hpart, pieceOcts, Dns.slice, spec, List.length_take,
            List.length_drop, List.length_map]
        refine ⟨⟨hse, hsp.2⟩, by rw [← hpl]; exact this⟩
  obtain ⟨hok, hroom⟩ := hfit
  obtain ⟨len, out', hc, hl, hol, hsp⟩ := copy_piece x bytes out written hok hroom
  rw [hc, ok.injEq, Prod.mk.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, -⟩, rfl⟩ := h
  exact ⟨hok, hl, by rw [hl]; exact hroom, hsp⟩

/-- The writer's loop where the next piece ends the run (an error, or none
left): it reports what it had written. -/
theorem emit_stop (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P1 : dns_message.Pieces)
    (i written : Usize) (out : Slice U8)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error)
    (hr : r = .Ok none ∨ ∃ e, r = .Err e)
    (hn : dns_message.Pieces.next P qs an ns ar bytes ch = ok (r, P1)) (R : _)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out written = ok R) : R.1 = written ∧ R.2.2.2.2.2 = out := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rr, p1⟩, hnx, h⟩ := bind_inv _ _ _ h
  rw [hn, ok.injEq, Prod.mk.injEq] at hnx
  obtain ⟨rfl, rfl⟩ := hnx
  rcases hr with rfl | ⟨e, rfl⟩
  · have h' : (ok (written, true, P1, (none : Option dns_message.Piece), 0#usize, out) : Result _) =
      ok R := h
    rw [ok.injEq] at h'; subst h'; exact ⟨rfl, rfl⟩
  · have h' : (ok (written, true, P1, (none : Option dns_message.Piece), 0#usize, out) : Result _) =
      ok R := h
    rw [ok.injEq] at h'; subst h'; exact ⟨rfl, rfl⟩

/-- **One piece of the writer's loop**, when the loop goes on past it: the
piece was copied whole at `written`, and the loop goes on from there. -/
theorem emit_step_full (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P1 : dns_message.Pieces)
    (x : dns_message.Piece) (i written : Usize) (out : Slice U8)
    (hn : dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1))
    (R : _) (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar
      bytes ch P i out written = ok R)
    (hd : R.2.1 = true) (hlt : written.val < R.1.val) (hw : written.val ≤ out.length) :
    ∃ (tk : Usize) (out1 : Slice U8),
      PieceOk bytes x ∧ tk.val = (pieceOcts bytes x).length ∧ written.val + tk.val ≤ out.length ∧
      spec out1 = (spec out).take written.val ++ pieceOcts bytes x ++
        (spec out).drop (written.val + tk.val) ∧ out1.length = out.length ∧
      (core.num.Usize.saturating_add written tk).val = written.val + tk.val ∧
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P1
        (core.num.Usize.saturating_add 0#usize tk) out1
        (core.num.Usize.saturating_add written tk) = ok R := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rr, p1⟩, hnx, h⟩ := bind_inv _ _ _ h
  rw [hn, ok.injEq, Prod.mk.injEq] at hnx
  obtain ⟨rfl, rfl⟩ := hnx
  obtain ⟨⟨o3, out1⟩, hc, h⟩ := bind_inv _ _ _ h
  have hcg := copy_gen _ bytes _ out written o3 out1 hc
  cases o3 with
  | none =>
    have h' : (ok (written, true, P1, (none : Option dns_message.Piece), 0#usize, out1) : Result _) =
      ok R := h
    rw [ok.injEq] at h'; subst h'; simp at hlt
  | some p2 =>
    obtain ⟨tk, cp⟩ := p2
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i1, hi1, h⟩ := bind_inv _ _ _ h
    obtain ⟨w1, hw1, h⟩ := bind_inv _ _ _ h
    simp only [lift, ok.injEq] at hi1 hw1
    subst hi1 hw1
    cases cp with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h; simp at hd
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨hok, htk, hroom, hsp⟩ := copy_full x bytes out written tk out1 hw hc
      refine ⟨tk, out1, hok, htk, hroom, hsp, hcg.1, ?_, h⟩
      have h1 : written.val + tk.val ≤ out.val.length := hroom
      have h2 : out.val.length ≤ Usize.max := by scalar_tac
      rw [sat_val]; omega

/-- A move of `Pieces::advance` giving no piece does not change the writer's loop. -/
theorem emit_skip (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P P1 : dns_message.Pieces)
    (hh : P.header = none) (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P1)) (i w : Usize)
    (out : Slice U8) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out w =
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P1 i out w := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop,
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [next_skip qs an ns ar bytes ch P P1 hh hs h]

theorem emit_next_ok (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (P : dns_message.Pieces) (i w : Usize)
    (out : Slice U8) (R : _)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out w = ok R) :
    ∃ v, dns_message.Pieces.next P qs an ns ar bytes ch = ok v := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨v, hv, -⟩ := bind_inv _ _ _ h
  exact ⟨v, hv⟩

end DnsEncEmit

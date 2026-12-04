import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import CodecMeaning.Copy
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanFinSpan
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSegmentFin

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok min64_val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem plan_syn_fin (c : conn.Conn B E) (f : U8) (pl : output.Plan) (hf : f.val.testBit 0 = false)
    (h : output.Conn.plan_syn iR iM eR eM c f = ok (some pl)) : FinOk c pl :=
  (plan_syn_fin_span iR iM eR eM c f pl hf h).1

theorem plan_ecn_hold_fin (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (huv : u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val))
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : FinOk c pl :=
  (plan_ecn_hold_fin_span iR iM eR eM c u pl hN huv h).1

theorem plan_again_fin (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (hstart : c.incarnation.send.una.val ≤ start.val)
    (htext : 0 < text.val → start.val + text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) : FinOk c pl :=
  (plan_again_fin_span iR iM eR eM c start text pl hstart htext finAt h).1

theorem plan_first_fin (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_first_fin_span iR iM eR eM c pl finAt h).1

theorem plan_lost_fin (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_lost_fin_span iR iM eR eM c pl finAt h).1

theorem plan_resend_fin (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_resend iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_resend_fin_span iR iM eR eM c pl finAt h).1

theorem plan_new_fin (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) : FinOk c pl :=
  (plan_new_fin_span iR iM eR eM c pl hN h).1

theorem plan_fin (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : FinOk c pl :=
  (plan_fin_span iR iM eR eM c pl hN finAt h).1

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

/-- RFC 9293 section 3.10.4 (the FIN "after all preceding SENDs have been
segmentized") as `rfc/tcp` places a FIN (`finSeqOf`): for the segment `plan`
chooses, `build` builds and `write` writes (the steps `Tcp::choose` and
`Tcp::write_chosen` take), the segment `rfc/tcp`'s decoder reads from the
octets written has the FIN bit exactly when the plan has it; and when it has
it, the FIN is owed (the row's FIN is queued or sent: CLOSE was called), the
segment has no SYN, it starts at or after SND.UNA, every octet the row holds
queued lies before the FIN, the segment's text (if any) ends at the last
queued octet, and the FIN's sequence number (`finSeqOf`) is the position after
the text: SEQ + the text's length.

Hypotheses, each a layer invariant of every reachable row: those of
`segment_out_rfc`, and the place of a sent FIN not yet acknowledged follows
every queued octet (the first FIN goes there by this theorem; no SEND is
taken after CLOSE). -/
theorem segment_fin_rfc (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (hplan : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∀ s : TcpProtoSpec.Segment, TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok s →
      s.header.flags.fin = pl.flags.val.testBit 0 ∧
      (s.header.flags.fin = true →
        c.incarnation.send.fin ≠ conn.Fin.None ∧ s.header.flags.syn = false ∧
        c.incarnation.send.una.val ≤ pl.seq.val ∧
        c.incarnation.send.una.val + c.send_buffer.len.val ≤ pl.seq.val + pl.text.val ∧
        (0 < pl.text.val → pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val) ∧
        s.header.seq = UInt32.ofNat pl.seq.val ∧ s.data.length = pl.text.val ∧
        TcpProtoSpec.finSeqOf s = UInt32.ofNat (pl.seq.val + pl.text.val)) := by
  intro s hs
  obtain ⟨s1, hs1, hseq, -, -, hlen, -⟩ :=
    TcpLayerSegmentOut.segment_out_rfc iR iM eR eM c pl b out out' hN hX hN2 hW hsum hml hbuf hlost
      hplan hbuild hw
  have e1 : s = s1 := by
    have h' := hs.symm.trans hs1
    injection h'
  subst e1
  have hpo := TcpLayerSegmentOut.plan_ok iR iM eR eM c pl hplan hlost
  have hbp := TcpLayerSegmentOut.build_facts iR iM eR eM c pl b hbuild
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have htlt := (TcpLayerSegmentOut.PlanOk.native_bounds c pl hpo hN hX hN2 hW).2.1
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨-, s2, -, -, hencs, -, -, -, hsyn, hfin, -, -⟩ := TcpLayerSegmentOut.write_facts iR iM eR eM c b out out'
    (by rw [hbp, Nat.mod_eq_of_lt (by omega)]; omega) hsum hml hbuf hw
  have e2 : TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s2 = s := by
    have h' := hencs.1.symm.trans hs
    injection h'
  have hfl : s.header.flags = s2.header.flags := by
    rw [← e2]; simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
  simp only [TcpProtoSpec.Flags.ofNat] at hfin hsyn
  rw [hbp] at hfin hsyn
  have hfin' : s.header.flags.fin = pl.flags.val.testBit 0 := by rw [hfl, hfin]
  refine ⟨hfin', fun hf => ?_⟩
  rw [hfin'] at hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := plan_fin iR iM eR eM c pl hN finAt hplan hf
  have hsyn' : s.header.flags.syn = false := by rw [hfl, hsyn, h2]
  refine ⟨h1, hsyn', h3, h4, h5, hseq, hlen, ?_⟩
  unfold TcpProtoSpec.finSeqOf TcpProtoSpec.Segment.segLen
  rw [hsyn', hfin', hf, hseq, hlen]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel]
  exact ofNat32_add _ _

/-- RFC 9293 section 3.10.4 as `rfc/tcp` states it (`FinAfterCloseOk`): a FIN
this side sends comes after the application's CLOSE, and with it every octet
the application gave SEND has been sent. The segment the row writes (as in
`segment_fin_rfc`), entered in an endpoint log the RFC allows, leaves the log
one `FinAfterCloseOk` allows.

The row is read against the log, each reading a fact of every reachable row
and its log: the row's FIN is queued or sent only once the log has the CLOSE
(`finR`, as `TcpLayerUser.calls_rfc` reads it); a queued octet's position was
sent before exactly when it lies below the highest position sent
(`send.max`, `sentR`); and the octets the application gave SEND are those
sent as new data plus those queued at or past `send.max` (`writtenR`). -/
theorem fin_after_close_rfc {M : Type} (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (hplan : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (a : TcpProtoSpec.Agreed) (tr : List (TcpProtoSpec.Entry M))
    (x : TcpProtoSpec.Tx) (m : TcpProtoSpec.SendMore)
    (hx : TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok x.seg)
    (prior : TcpProtoSpec.FinAfterCloseOk a tr)
    (finR : c.incarnation.send.fin ≠ conn.Fin.None → List.any tr TcpProtoSpec.Entry.closeCall = true)
    (sentR : ∀ y : Nat, c.incarnation.send.una.val ≤ y →
      y < min (c.incarnation.send.una.val + c.send_buffer.len.val) (c.incarnation.send.una.val + 2147483648) →
      TcpProtoSpec.sentBefore a (TcpProtoSpec.proj tr) (UInt32.ofNat y) = decide (y < c.incarnation.send.max.val))
    (writtenR : TcpProtoSpec.written tr =
      TcpProtoSpec.sentNew a tr + (c.incarnation.send.una.val + c.send_buffer.len.val - c.incarnation.send.max.val)) :
    TcpProtoSpec.FinAfterCloseOk a (tr ++ [TcpProtoSpec.Entry.sent x m]) := by
  unfold TcpProtoSpec.FinAfterCloseOk
  rw [TcpLayerUser.forall_snoc]
  refine ⟨prior, ?_⟩
  simp only
  intro hfin hrst
  obtain ⟨-, hrow⟩ := segment_fin_rfc iR iM eR eM c pl b out out' hN hX hN2 hW hsum hml hbuf hlost finAt
    hplan hbuild hw x.seg hx
  obtain ⟨howed, hsyn, hus, hend, htext, hseq, hlen, -⟩ := hrow hfin
  have hpo := TcpLayerSegmentOut.plan_ok iR iM eR eM c pl hplan hlost
  have hsq := (TcpLayerSegmentOut.PlanOk.native_bounds c pl hpo hN hX hN2 hW).1
  refine ⟨finR howed, ?_⟩
  have hstream : TcpProtoSpec.streamSend a (TcpProtoSpec.proj tr) x.seg = true := by
    unfold TcpProtoSpec.streamSend TcpProtoSpec.keepAliveForm
    simp [hrst, hfin]
  have hfd : x.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
    unfold TcpProtoSpec.Segment.firstDataSeq; rw [hsyn, hseq]; rfl
  have hnew : TcpProtoSpec.newOctets a (TcpProtoSpec.proj tr) x.seg =
      pl.seq.val + pl.text.val - c.incarnation.send.max.val := by
    by_cases h0 : pl.text.val = 0
    · unfold TcpProtoSpec.newOctets
      simp only [hstream, ↓reduceIte, hlen, h0, List.range_zero, List.filter_nil, List.length_nil]
      omega
    · have hpl_end := (TcpLayerSegmentOut.PlanOk.native_bounds c pl hpo hN hX hN2 hW).2.2
      apply new_octets_from_span a (TcpProtoSpec.proj tr) x.seg pl.seq.val c.incarnation.send.max.val
        c.incarnation.send.una.val (min (c.incarnation.send.una.val + c.send_buffer.len.val)
          (c.incarnation.send.una.val + 2147483648)) pl.text.val hstream hfd hlen hsq hus
      · have fits := htext (by omega)
        omega
      · exact sentR
  rw [hnew, writtenR]
  by_cases h0 : pl.text.val = 0
  · omega
  · have := htext (by omega); omega

end plan

end TcpLayerSegmentFin

#print axioms TcpLayerSegmentFin.plan_fin
#print axioms TcpLayerSegmentFin.segment_fin_rfc
#print axioms TcpLayerSegmentFin.fin_after_close_rfc

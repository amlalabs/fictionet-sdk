import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec
import DnsFraming
import DnsMessage
import DnsRowsShape

/-! # Per-rule DNS codec rows

Each theorem states one rule of `rfc/dns` (`DnsProtoSpec`) over the
translated codec for all inputs, and is one of the shape lemmas of
`DnsRowsShape` applied to that rule. Every statement names only the RFC
spec, the Aeneas translation and Lean's core: the reader's loop and the
frame loop are written out in full, as `DnsMessage.read_message_rfc` writes
the reader's loop.

Writes and frames on a TCP stream (RFC 1035 4.2.2, RFC 7766 6.2.1.1, 8):

* `write_tcpWrites`: the frame `StreamMessage::write_to_prefix` writes is
  one whole frame, as `Dns.TcpWritesRecommended` asks of every write.
* `parse_pipelined`: reading frames with `StreamMessage::parse` until it
  gives `None` takes up every complete framed message of the stream, in
  order (`Dns.PipelinedQueriesHandled`), and keeps the incomplete rest.

What the reader accepts (RFC 6891 5, 6.1.1, 6.2.6, 7), where it "accepts"
a message when `ReadMessage`, run over it to its end, ends with no error at
its last octet having given an event:

* `reader_no_binary_labels`: the reader accepts no message whose structure
  places a binary label (`Dns.ForwarderNoBinaryLabels`).
* `reader_middlebox_limit`: the reader accepts every valid message of any
  size up to any limit above 512 (`Dns.MiddleboxUdpLimit`).
* `reader_mustReply`: the reader accepts no message that obliges a FORMERR
  (`Dns.MustReplyFormErr`): every such message is refused. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRows

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-! ## Writes and frames on a TCP stream -/

/-- RFC 7766 8: "DNS clients and servers SHOULD pass the two-octet length
field, and the message described by that length field, to the TCP layer at
the same time". What `StreamMessage::write_to_prefix` writes, for every
message that fits the 16-bit length and every `out` with room, is one whole
frame: handed to TCP as one write it meets `Dns.TcpWritesRecommended`. -/
theorem write_tcpWrites (m : dns_framing.StreamMessage) (out : Slice U8)
    (hm : m.message.length < 2 ^ 16) (hout : m.message.length + 2 ≤ out.length) :
    ∃ n out', dns_framing.StreamMessage.write_to_prefix m out = ok (.Ok n, out') ∧
      Dns.TcpWritesRecommended [wire(out'.val.take n.val)] := by
  obtain ⟨r, out', hw, hok, -, -⟩ := DnsFraming.write_tcpFrame m out
  obtain ⟨n, rfl, -, htake, -⟩ := hok hm hout
  refine ⟨n, out', hw, ?_⟩
  rw [htake]
  apply DnsRowsShape.tcpFrame_whole
  simp only [List.length_map]
  exact hm

/-- RFC 7766 6.2.1.1: "DNS servers (especially recursive) MUST expect to
receive pipelined queries." Reading a received stream `s` with
`StreamMessage::parse`, frame after frame until it gives `None`, takes up
exactly the complete framed messages of `s`, in order
(`Dns.PipelinedQueriesHandled`), and keeps the incomplete rest
(`Dns.deframe`, RFC 1035 4.2.2). One more read than `s` has octets always
reaches `None`. -/
theorem parse_pipelined (s : Slice U8) :
    ∃ (handled : List (Slice U8)) (rest : Slice U8),
      List.foldlM
        (fun (st : List (Slice U8) × Slice U8 × Bool) (_ : Nat) =>
          if st.2.2 then ok st
          else do
            let r ← dns_framing.StreamMessage.parse st.2.1
            match r with
            | none => ok (st.1, st.2.1, true)
            | some (m, rest) => ok (st.1 ++ [m.message], rest, false))
        ([], s, false) (List.range (s.val.length + 1)) = ok (handled, rest, true) ∧
      Dns.PipelinedQueriesHandled wire(s.val) (handled.map fun m => wire(m.val)) ∧
      wire(rest.val) = (Dns.deframe wire(s.val)).2 := by
  obtain ⟨hs, rest, hf, hh, hr⟩ :=
    DnsRowsShape.frames_loop (s.val.length + 1) [] s (List.range (s.val.length + 1)) (le_refl _)
      List.length_range
  rw [List.nil_append] at hf
  exact ⟨hs, rest, hf, hh, hr⟩

/-! ## What the reader accepts -/

/-- RFC 6891 5: "implementations MUST NOT generate or pass Binary Labels in
their communications". A forwarder that passes on what `ReadMessage`
accepts passes no message whose structure places a binary label, valid or
not (`Dns.ForwarderNoBinaryLabels`). -/
theorem reader_no_binary_labels :
    Dns.ForwarderNoBinaryLabels (fun b => ∃ (msg : Slice U8) (p0 : dns_message.ReadMessage)
      (posF : Usize) (pF : dns_message.ReadMessage) (evs : List dns_message.Event),
      wire(msg.val) = b ∧ msg.val.length + 65600 ≤ Usize.max ∧
      dns_message.Message.parser = ok p0 ∧
      List.foldlM
        (fun (st : Usize × dns_message.ReadMessage × List dns_message.Event ×
              Option dns_message.Error × Bool) (_ : Nat) =>
          if st.2.2.2.2 then ok st
          else do
            let (n, p1) ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
              st.2.1 (Slice.drop msg st.1)
            let pos1 := core.num.Usize.saturating_add st.1 n
            let (out, p2) ←
              dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1
            match out with
            | some (.Ok (.More ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, false)
            | some (.Ok (.Last ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, true)
            | some (.Err e) =>
              ok (pos1, p2, st.2.2.1, some e, true)
            | none =>
              let (e, p3) ←
                dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
              match e with
              | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
              | .Err err => ok (pos1, p3, st.2.2.1, some err, true))
        (0#usize, p0, [], none, false) (List.range (msg.val.length + 2)) =
        ok (posF, pF, evs, none, true) ∧
      posF.val = msg.val.length ∧ evs ≠ []) := by
  rintro b ⟨msg, p0, posF, pF, evs, rfl, hmax, hacc⟩
  obtain ⟨m, hm⟩ := (DnsRowsShape.accepts_iff msg hmax).mp ⟨p0, posF, pF, evs, hacc⟩
  exact Dns.placesBinaryLabel_eq_false_of_decodeWith hm

/-- RFC 6891 6.2.6: "Conformant middleboxes MUST NOT limit DNS messages
over UDP to 512 bytes." For every limit above 512, a middlebox that passes
on what `ReadMessage` accepts passes every valid message up to that limit
(`Dns.MiddleboxUdpLimit`). -/
theorem reader_middlebox_limit (limit : Nat) (h512 : 512 < limit)
    (hlim : limit + 65600 ≤ Usize.max) :
    Dns.MiddleboxUdpLimit (fun b => ∃ (msg : Slice U8) (p0 : dns_message.ReadMessage)
      (posF : Usize) (pF : dns_message.ReadMessage) (evs : List dns_message.Event),
      wire(msg.val) = b ∧ msg.val.length + 65600 ≤ Usize.max ∧
      dns_message.Message.parser = ok p0 ∧
      List.foldlM
        (fun (st : Usize × dns_message.ReadMessage × List dns_message.Event ×
              Option dns_message.Error × Bool) (_ : Nat) =>
          if st.2.2.2.2 then ok st
          else do
            let (n, p1) ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
              st.2.1 (Slice.drop msg st.1)
            let pos1 := core.num.Usize.saturating_add st.1 n
            let (out, p2) ←
              dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1
            match out with
            | some (.Ok (.More ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, false)
            | some (.Ok (.Last ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, true)
            | some (.Err e) =>
              ok (pos1, p2, st.2.2.1, some e, true)
            | none =>
              let (e, p3) ←
                dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
              match e with
              | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
              | .Err err => ok (pos1, p3, st.2.2.1, some err, true))
        (0#usize, p0, [], none, false) (List.range (msg.val.length + 2)) =
        ok (posF, pF, evs, none, true) ∧
      posF.val = msg.val.length ∧ evs ≠ []) limit := by
  refine ⟨h512, fun b hv hb => ?_⟩
  let l : List U8 := b.map (fun x : UInt8 => (⟨x.toBitVec⟩ : U8))
  have hl : l.length ≤ Usize.max := by simp only [l, List.length_map]; omega
  let msg : Slice U8 := ⟨_, Aeneas.Data.ListN.ListN.fromList l, hl⟩
  have hval : msg.val = l := by
    simp only [msg, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]
  have hw : wire(msg.val) = b := by
    rw [hval]
    simp only [l, List.map_map]
    conv => rhs; rw [← List.map_id b]
    rfl
  have hmax : msg.val.length + 65600 ≤ Usize.max := by
    rw [hval]; simp only [l, List.length_map]; omega
  obtain ⟨m, hm⟩ := hv
  have hlen := Dns.Profiles.decodeLenient_of_decode hm
  rw [← hw] at hlen
  obtain ⟨p0, posF, pF, evs, hacc⟩ := (DnsRowsShape.accepts_iff msg hmax).mpr ⟨m, hlen⟩
  exact ⟨msg, p0, posF, pF, evs, hw, hmax, hacc⟩

/-- RFC 6891 6.1.1: "If a query message with more than one OPT RR is
received, a FORMERR (RCODE=1) MUST be returned", and RFC 6891 7: "If there
is a problem with processing the OPT record itself ... a FORMERR MUST be
returned". `ReadMessage` accepts no message that obliges a FORMERR
(`Dns.MustReplyFormErr`): on every such message it ends with an error,
short of the end, or with no event. -/
theorem reader_mustReply (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max)
    (hrule : Dns.MustReplyFormErr true wire(msg.val)) :
    ∃ (p0 : dns_message.ReadMessage) (posF : Usize) (pF : dns_message.ReadMessage)
      (evs : List dns_message.Event) (errOpt : Option dns_message.Error),
      dns_message.Message.parser = ok p0 ∧
      List.foldlM
        (fun (st : Usize × dns_message.ReadMessage × List dns_message.Event ×
              Option dns_message.Error × Bool) (_ : Nat) =>
          if st.2.2.2.2 then ok st
          else do
            let (n, p1) ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
              st.2.1 (Slice.drop msg st.1)
            let pos1 := core.num.Usize.saturating_add st.1 n
            let (out, p2) ←
              dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1
            match out with
            | some (.Ok (.More ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, false)
            | some (.Ok (.Last ev)) =>
              ok (pos1, p2, st.2.2.1 ++ [ev], none, true)
            | some (.Err e) =>
              ok (pos1, p2, st.2.2.1, some e, true)
            | none =>
              let (e, p3) ←
                dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
              match e with
              | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
              | .Err err => ok (pos1, p3, st.2.2.1, some err, true))
        (0#usize, p0, [], none, false) (List.range (msg.val.length + 2)) =
        ok (posF, pF, evs, errOpt, true) ∧
      (errOpt.isSome = true ∨ posF.val ≠ msg.val.length ∨ evs = []) := by
  obtain ⟨p0, posF, pF, evs, errOpt, hp0, hfold, -⟩ := DnsMessage.parse_message_full msg hmax
  refine ⟨p0, posF, pF, evs, errOpt, hp0, hfold, ?_⟩
  by_contra hne
  simp only [not_or, Option.isSome_iff_ne_none, ne_eq, not_not, Bool.not_eq_true] at hne
  obtain ⟨he, hp, hev⟩ := hne
  have he' : errOpt = none := by
    cases errOpt with
    | none => rfl
    | some _ => simp at he
  subst he'
  obtain ⟨m, hm⟩ := (DnsRowsShape.accepts_iff msg hmax).mp ⟨p0, posF, pF, evs, hp0, hfold, hp, hev⟩
  exact DnsRowsShape.lenient_not_mustReply _ m hm hrule

end DnsRows

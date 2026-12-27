import SshProofs.Lemmas.Ident

/-! # The SSH codec against the RFC spec

The top theorems of `crates/protocols/ssh/src/packet.rs` and
`crates/protocols/ssh/src/ident.rs`, each stated in the terms of the RFC spec
(`rfc/ssh`, `SshProtoSpec`) and the translation alone: the Rust bytes are
read as spec bytes by `List.map (fun b => UInt8.ofBitVec b.bv)`, and every
rule is the spec's own definition. `ProtoSshAcceptance.lean` checks them. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfc

open SshPacket SshPacketFacts SshIdent SshIdentFacts

/-! ## The binary packet protocol (RFC 4253 sections 6 and 6.4) -/

/-- A packet `seal` reports is one `SendPacket` allows for the payload at
offset 5, under the caller's MAC; and when `seal` reports none, given a
pool of 255 bytes after the payload and a tag of the MAC length, no packet
`SendPacket` allows carries that payload. -/
theorem seal_rfc {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Ssh.Bytes → Ssh.Bytes)
    (fr : packet.Framing)
    (sign : ∀ (seq : U32) (p tag : Slice U8), tag.length = fr.mac_len.val →
      I.sign m seq p tag ⦃ t => t.length = tag.length ∧
        t.val.map (fun b => UInt8.ofBitVec b.bv) =
          mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄)
    (check : ∀ (seq : U32) (p tag : Slice U8),
      I.check m seq p tag ⦃ b => b = decide (tag.val.map (fun b => UInt8.ofBitVec b.bv) =
        mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv))) ⦄)
    (pm : Usize) (seq : U32) (bytes : Slice U8) (L : Usize) (tag : Slice U8) :
    packet.seal I fr m pm seq bytes L tag ⦃ r =>
      (∀ t, r.1 = some t →
        Ssh.SendPacket ⟨fr.block.val, fr.mac_len.val, mac⟩ pm.val seq.val
          (((bytes.val.drop 5).take L.val).map (fun b => UInt8.ofBitVec b.bv))
          ((r.2.1.val.take t.val).map (fun b => UInt8.ofBitVec b.bv))
          (r.2.2.val.map (fun b => UInt8.ofBitVec b.bv))) ∧
      (r.1 = none → 5 + L.val + 255 ≤ bytes.length → tag.length = fr.mac_len.val →
        ¬ ∃ u w, Ssh.SendPacket ⟨fr.block.val, fr.mac_len.val, mac⟩ pm.val seq.val
          (((bytes.val.drop 5).take L.val).map (fun b => UInt8.ofBitVec b.bv)) u w) ⦄ := by
  have law : MacLaw I m mac fr.mac_len.val := ⟨sign, check⟩
  apply WP.spec_mono (seal_spec I m mac fr law pm seq bytes L tag)
  rintro ⟨_ | t', bytes', tag'⟩ hs
  · refine ⟨fun t ht => (by cases ht), fun _ hpool htag hsome => ?_⟩
    have hL : (payloadOf bytes L).length = L.val := by
      simp only [payloadOf, octs_length, List.length_take, List.length_drop]
      have : bytes.val.length = bytes.length := rfl
      omega
    have hfits : ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p := by
      obtain ⟨u, w, hp⟩ := hsome
      obtain ⟨padding, hf, -⟩ := (sendPacket_iff _ _ _ _ _ _).mp hp
      change (payloadOf bytes L).length = L.val at hL
      rw [show ((bytes.val.drop 5).take L.val).map (fun b => UInt8.ofBitVec b.bv) =
        payloadOf bytes L from rfl, hL] at hf
      exact ⟨padding.length, hf⟩
    have hleast := (fits_iff_least _ _ _ _).mp hfits
    obtain ⟨-, hlow, -⟩ := leastTotal_spec fr.block.val L.val
    obtain ⟨-, -, hno | hshort | hne⟩ := hs
    · exact hno hfits
    · omega
    · exact hne htag
  · refine ⟨fun t ht => ?_, fun h => (by cases h)⟩
    cases ht
    have ht := hs.total_eq
    have hfit := hs.fits
    have h4 := hfit.pad_min
    have hroom := hs.room
    have hu := hs.unenc_eq
    have htl := hs.tag_len
    have hm := hs.tag_eq
    have hlen : bytes.val.length = bytes.length := rfl
    have hL : (payloadOf bytes L).length = L.val := by
      simp only [payloadOf, octs_length, List.length_take, List.length_drop]; omega
    have hP : (octs ((bytes.val.drop (5 + L.val)).take (t'.val - L.val - 5))).length =
        t'.val - L.val - 5 := by
      simp only [octs_length, List.length_take, List.length_drop]; omega
    change Ssh.SendPacket (specFraming fr mac) pm.val seq.val (payloadOf bytes L)
      (octs (bytes'.val.take t'.val)) (octs tag'.val)
    rw [sendPacket_iff]
    refine ⟨octs ((bytes.val.drop (5 + L.val)).take (t'.val - L.val - 5)), ?_⟩
    refine ⟨?_, hu, hm, ?_⟩
    · rw [hL, hP]
      exact hfit
    · simp only [octs_length, specFraming]
      exact htl

/-- `open` gives the payload of a packet `RecvPacketForm` accepts, between
the header and the padding; and none exactly when it accepts no payload. -/
theorem open_rfc {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Ssh.Bytes → Ssh.Bytes)
    (fr : packet.Framing)
    (sign : ∀ (seq : U32) (p tag : Slice U8), tag.length = fr.mac_len.val →
      I.sign m seq p tag ⦃ t => t.length = tag.length ∧
        t.val.map (fun b => UInt8.ofBitVec b.bv) =
          mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄)
    (check : ∀ (seq : U32) (p tag : Slice U8),
      I.check m seq p tag ⦃ b => b = decide (tag.val.map (fun b => UInt8.ofBitVec b.bv) =
        mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv))) ⦄)
    (lim : Usize) (seq : U32) (bytes tag : Slice U8) :
    packet.open I fr m lim seq bytes tag ⦃ r => match r with
      | some sp => sp.start.val = 5 ∧ 5 ≤ sp.end.val ∧ sp.end.val ≤ bytes.length ∧
          Ssh.RecvPacketForm ⟨fr.block.val, fr.mac_len.val, mac⟩ lim.val seq.val
            (((bytes.val.drop 5).take (sp.end.val - 5)).map (fun b => UInt8.ofBitVec b.bv))
            (bytes.val.map (fun b => UInt8.ofBitVec b.bv))
            (tag.val.map (fun b => UInt8.ofBitVec b.bv))
      | none => ¬ ∃ payload, Ssh.RecvPacketForm ⟨fr.block.val, fr.mac_len.val, mac⟩ lim.val
          seq.val payload (bytes.val.map (fun b => UInt8.ofBitVec b.bv))
          (tag.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄ := by
  apply WP.spec_mono (open_spec I m mac fr ⟨sign, check⟩ lim seq bytes tag)
  rintro (_ | sp) h <;> exact h

/-! ## The identification exchange (RFC 4253 sections 4.2 and 5.1) -/

/-- The server reading the client's identification: given a prefix
`scanned` known to hold no LF (0 always qualifies), `recv_client_ident`
returns exactly what `recvClientIdent` gives: the identification, read
from the spans it reports, and the bytes after its line; or the same
error. -/
theorem recv_client_ident_rfc (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_client_ident mode bytes scanned ⦃ r => match r with
      | .Ok (i, n) => n.val ≤ bytes.length ∧
          Ssh.recvClientIdent (match mode with | .Strict => .strict | .Lenient => .lenient)
            (bytes.val.map (fun b => UInt8.ofBitVec b.bv)) =
          .ok (⟨(bytes.val.slice i.proto.start.val i.proto.end.val).map
                  (fun b => UInt8.ofBitVec b.bv),
                (bytes.val.slice i.software.start.val i.software.end.val).map
                  (fun b => UInt8.ofBitVec b.bv),
                i.comments.map (fun c => (bytes.val.slice c.start.val c.end.val).map
                  (fun b => UInt8.ofBitVec b.bv))⟩,
              (bytes.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val)
      | .Err er => Ssh.recvClientIdent (match mode with | .Strict => .strict | .Lenient => .lenient)
            (bytes.val.map (fun b => UInt8.ofBitVec b.bv)) =
          .error (match er with
            | .Incomplete => .incomplete
            | .TooLong => .tooLong
            | .MissingCr => .missingCR
            | .NotIdent => .notIdent
            | .Malformed => .malformed
            | .BadChar => .badChar
            | .NullChar => .nullChar
            | .VersionNotSupported sp => .versionNotSupported
                ((bytes.val.slice sp.start.val sp.end.val).map (fun b => UInt8.ofBitVec b.bv))) ⦄ := by
  apply WP.spec_mono (recv_client_ident_spec mode bytes scanned hscan)
  rintro (⟨i, n⟩ | er) h
  · exact ⟨h.2.1, by cases mode <;> exact h.1⟩
  · cases mode <;> cases er <;> exact h.1

/-- The client reading the server's lines: `recv_server_ident` returns
exactly what `recvServerIdent` gives: the lines before the
identification (each without its CR LF), the identification, and the
bytes after its line; or the same error. -/
theorem recv_server_ident_rfc (mode : ident.IdentMode) (bytes : Slice U8) :
    ident.recv_server_ident mode bytes ⦃ r => match r with
      | .Ok (p, i, n) => p.val ≤ bytes.length ∧
          Ssh.recvServerIdent (match mode with | .Strict => .strict | .Lenient => .lenient)
            (bytes.val.map (fun b => UInt8.ofBitVec b.bv)) =
          .ok (((Ssh.splitOnByte 10 ((bytes.val.take p.val).map
                  (fun b => UInt8.ofBitVec b.bv))).dropLast).map
                  (fun l => if l.getLast? = some 13 then l.dropLast else l),
              ⟨(bytes.val.slice i.proto.start.val i.proto.end.val).map
                  (fun b => UInt8.ofBitVec b.bv),
                (bytes.val.slice i.software.start.val i.software.end.val).map
                  (fun b => UInt8.ofBitVec b.bv),
                i.comments.map (fun c => (bytes.val.slice c.start.val c.end.val).map
                  (fun b => UInt8.ofBitVec b.bv))⟩,
              (bytes.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val)
      | .Err er => Ssh.recvServerIdent (match mode with | .Strict => .strict | .Lenient => .lenient)
            (bytes.val.map (fun b => UInt8.ofBitVec b.bv)) =
          .error (match er with
            | .Incomplete => .incomplete
            | .TooLong => .tooLong
            | .MissingCr => .missingCR
            | .NotIdent => .notIdent
            | .Malformed => .malformed
            | .BadChar => .badChar
            | .NullChar => .nullChar
            | .VersionNotSupported sp => .versionNotSupported
                ((bytes.val.slice sp.start.val sp.end.val).map (fun b => UInt8.ofBitVec b.bv))) ⦄ := by
  apply WP.spec_mono (recv_server_ident_spec mode bytes)
  rintro (⟨p, i, n⟩ | er) h
  · exact ⟨h.1, by cases mode <;> exact h.2⟩
  · cases mode <;> cases er <;> exact h

/-- Writing the identification line: `out` keeps its length; a line
`ident_line` reports is an identification that follows the sender rules
(`Ident.SendValid`), written exactly as `identLine` at the front of
`out`; and every identification that follows them is written when `out`
has room for a line of 255 bytes. -/
theorem ident_line_rfc (proto software : Slice U8) (comments : Option (Slice U8))
    (out : Slice U8) :
    ident.ident_line proto software comments out ⦃ r out' =>
      out'.length = out.length ∧
      (∀ n, r = some n →
        Ssh.Ident.SendValid ⟨proto.val.map (fun b => UInt8.ofBitVec b.bv),
          software.val.map (fun b => UInt8.ofBitVec b.bv),
          comments.map (fun t => t.val.map (fun b => UInt8.ofBitVec b.bv))⟩ ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val =
          Ssh.identLine ⟨proto.val.map (fun b => UInt8.ofBitVec b.bv),
            software.val.map (fun b => UInt8.ofBitVec b.bv),
            comments.map (fun t => t.val.map (fun b => UInt8.ofBitVec b.bv))⟩) ∧
      (Ssh.Ident.SendValid ⟨proto.val.map (fun b => UInt8.ofBitVec b.bv),
          software.val.map (fun b => UInt8.ofBitVec b.bv),
          comments.map (fun t => t.val.map (fun b => UInt8.ofBitVec b.bv))⟩ →
        255 ≤ out.length → r.isSome = true) ⦄ :=
  ident_line_spec proto software comments out

#print axioms seal_rfc
#print axioms open_rfc
#print axioms recv_client_ident_rfc
#print axioms recv_server_ident_rfc
#print axioms ident_line_rfc

end SshRfc

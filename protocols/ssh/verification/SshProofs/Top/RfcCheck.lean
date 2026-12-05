import SshProofs.Top.Rfc

/-! # Witnesses and mutants for the SSH top theorems

For each theorem of `SshRfc`: inputs that meet all of its hypotheses (the
initial framing with no MAC, RFC 4253 section 6: "Initially, ... the MAC
is 'none'"), and a broken stand-in for the translated function the
theorem is about, with a proof that the theorem's statement is false of
it. `ProtoSshAcceptance.lean` hands them to `#rfc_acceptance`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcCheck

/-- The initial framing: block size 8, no MAC (RFC 4253 section 6). -/
def initial : packet.Framing := packet.Framing.INITIAL

theorem nomac_sign : ∀ (seq : U32) (p tag : Slice U8), tag.length = initial.mac_len.val →
    packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac.sign () seq p tag ⦃ t =>
      t.length = tag.length ∧ t.val.map (fun b => UInt8.ofBitVec b.bv) =
        (fun (_ : Nat) (_ : Ssh.Bytes) => ([] : Ssh.Bytes)) seq.val
          (p.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄ := by
  intro seq p tag h
  have h0 : tag.val.length = 0 := by
    simpa [initial, SshPacket.framing_initial_mac_len, Slice.length] using h
  rw [SshPacket.nomac_sign_effect, WP.spec_ok]
  simp [List.length_eq_zero_iff.mp h0]

theorem nomac_check : ∀ (seq : U32) (p tag : Slice U8),
    packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac.check () seq p tag ⦃ b =>
      b = decide (tag.val.map (fun b => UInt8.ofBitVec b.bv) =
        (fun (_ : Nat) (_ : Ssh.Bytes) => ([] : Ssh.Bytes)) seq.val
          (p.val.map (fun b => UInt8.ofBitVec b.bv))) ⦄ := by
  intro seq p tag
  rw [SshPacket.nomac_check_effect, WP.spec_ok]
  simp

/-- A slice of the given bytes. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

@[simp] theorem sl_length (l : List U8) (h : l.length ≤ 4294967295) :
    (sl l h).length = l.length := by
  simp [Slice.length]

/-- One packet with no MAC carrying the one-byte payload `SSH_MSG_NEWKEYS`
(21): packet_length 12, padding_length 10, ten bytes of padding; 16 bytes
in all, a multiple of the block size 8. -/
def newkeysPacket : List U8 :=
  [0#u8, 0#u8, 0#u8, 12#u8, 10#u8, 21#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8]

theorem newkeys_form :
    Ssh.RecvPacketForm ⟨initial.block.val, initial.mac_len.val, fun _ _ => []⟩ 35000 0
      [21] (newkeysPacket.map (fun b => UInt8.ofBitVec b.bv))
      (([] : List U8).map (fun b => UInt8.ofBitVec b.bv)) := by
  rw [initial, SshPacket.framing_initial_block, SshPacket.framing_initial_mac_len]
  exact ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩

theorem newkeys_send :
    Ssh.SendPacket ⟨initial.block.val, initial.mac_len.val, fun _ _ => []⟩ 35000 0
      [21] (newkeysPacket.map (fun b => UInt8.ofBitVec b.bv)) [] := by
  rw [initial, SshPacket.framing_initial_block, SshPacket.framing_initial_mac_len]
  exact ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩

/-- The one-byte payload 0 framed with no MAC: ten bytes of padding. -/
theorem zero_send :
    Ssh.SendPacket ⟨initial.block.val, initial.mac_len.val, fun _ _ => []⟩ (35000#usize).val
      (0#u32).val ((List.replicate (min 1 (261 - 5)) 0#u8).map (fun b => UInt8.ofBitVec b.bv))
      (Ssh.unencryptedPacket [0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) [] := by
  rw [initial, SshPacket.framing_initial_block, SshPacket.framing_initial_mac_len]
  exact ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩

/-! ## seal -/

theorem seal_witness :
    ∃ (M : Type) (I : packet.PacketMac M) (m : M) (mac : Nat → Ssh.Bytes → Ssh.Bytes)
      (fr : packet.Framing)
      (_ : ∀ (seq : U32) (p tag : Slice U8), tag.length = fr.mac_len.val →
        I.sign m seq p tag ⦃ t => t.length = tag.length ∧
          t.val.map (fun b => UInt8.ofBitVec b.bv) =
            mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄)
      (_ : ∀ (seq : U32) (p tag : Slice U8),
        I.check m seq p tag ⦃ b => b = decide (tag.val.map (fun b => UInt8.ofBitVec b.bv) =
          mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv))) ⦄)
      (_ : Usize) (_ : U32) (_ : Slice U8) (_ : Usize) (_ : Slice U8), True := by
  refine ⟨packet.NoMac, packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac, (), ?_⟩
  refine ⟨fun _ _ => [], initial, nomac_sign, ?_⟩
  refine ⟨nomac_check, 35000#usize, 0#u32, ?_⟩
  exact ⟨sl newkeysPacket, 1#usize, sl [], trivial⟩

/-- The broken sealer: it never frames anything. -/
def sealNever {M : Type} (_ : packet.PacketMac M) (_ : packet.Framing) (_ : M) (_ : Usize)
    (_ : U32) (bytes : Slice U8) (_ : Usize) (tag : Slice U8) :
    Result (Option Usize × Slice U8 × Slice U8) :=
  ok (none, bytes, tag)

/-- Its refutation: with room for 255 bytes of padding, it frames no
payload, though `SendPacket` allows `SSH_MSG_NEWKEYS`. -/
theorem seal_refuted :
    ¬ ∀ {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Ssh.Bytes → Ssh.Bytes)
      (fr : packet.Framing)
      (_ : ∀ (seq : U32) (p tag : Slice U8), tag.length = fr.mac_len.val →
        I.sign m seq p tag ⦃ t => t.length = tag.length ∧
          t.val.map (fun b => UInt8.ofBitVec b.bv) =
            mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄)
      (_ : ∀ (seq : U32) (p tag : Slice U8),
        I.check m seq p tag ⦃ b => b = decide (tag.val.map (fun b => UInt8.ofBitVec b.bv) =
          mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv))) ⦄)
      (pm : Usize) (seq : U32) (bytes : Slice U8) (L : Usize) (tag : Slice U8),
      sealNever I fr m pm seq bytes L tag ⦃ r =>
        (∀ t, r.1 = some t →
          Ssh.SendPacket ⟨fr.block.val, fr.mac_len.val, mac⟩ pm.val seq.val
            (((bytes.val.drop 5).take L.val).map (fun b => UInt8.ofBitVec b.bv))
            ((r.2.1.val.take t.val).map (fun b => UInt8.ofBitVec b.bv))
            (r.2.2.val.map (fun b => UInt8.ofBitVec b.bv))) ∧
        (r.1 = none → 5 + L.val + 255 ≤ bytes.length → tag.length = fr.mac_len.val →
          ¬ ∃ u w, Ssh.SendPacket ⟨fr.block.val, fr.mac_len.val, mac⟩ pm.val seq.val
            (((bytes.val.drop 5).take L.val).map (fun b => UInt8.ofBitVec b.bv)) u w) ⦄ := by
  intro h
  have hs := h packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac () (fun _ _ => []) initial
    nomac_sign nomac_check 35000#usize 0#u32
    (sl (List.replicate 261 0#u8) (by rw [List.length_replicate]; decide)) 1#usize (sl [])
  rw [sealNever, WP.spec_ok] at hs
  have hz := zero_send
  rw [← List.take_replicate, ← List.drop_replicate,
    ← sl_val (List.replicate 261 0#u8) (by rw [List.length_replicate]; decide)] at hz
  exact hs.2 rfl (by rw [sl_length, List.length_replicate]; decide)
    (by simp [initial, SshPacket.framing_initial_mac_len])
    ⟨_, _, hz⟩

/-! ## open -/

theorem open_witness :
    ∃ (M : Type) (I : packet.PacketMac M) (m : M) (mac : Nat → Ssh.Bytes → Ssh.Bytes)
      (fr : packet.Framing)
      (_ : ∀ (seq : U32) (p tag : Slice U8), tag.length = fr.mac_len.val →
        I.sign m seq p tag ⦃ t => t.length = tag.length ∧
          t.val.map (fun b => UInt8.ofBitVec b.bv) =
            mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄)
      (_ : ∀ (seq : U32) (p tag : Slice U8),
        I.check m seq p tag ⦃ b => b = decide (tag.val.map (fun b => UInt8.ofBitVec b.bv) =
          mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv))) ⦄)
      (_ : Usize) (_ : U32) (_ : Slice U8) (_ : Slice U8), True := by
  refine ⟨packet.NoMac, packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac, (), ?_⟩
  refine ⟨fun _ _ => [], initial, nomac_sign, ?_⟩
  refine ⟨nomac_check, 35000#usize, 0#u32, ?_⟩
  exact ⟨sl newkeysPacket, sl [], trivial⟩

/-- The broken opener: it never accepts a packet. -/
def openNever {M : Type} (_ : packet.PacketMac M) (_ : packet.Framing) (_ : M) (_ : Usize)
    (_ : U32) (_ _ : Slice U8) : Result (Option fictionet_codec.parse.Span) :=
  ok none

/-- Its refutation: it refuses the `SSH_MSG_NEWKEYS` packet, which
`RecvPacketForm` accepts. -/
theorem open_refuted :
    ¬ ∀ {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Ssh.Bytes → Ssh.Bytes)
      (fr : packet.Framing)
      (_ : ∀ (seq : U32) (p tag : Slice U8), tag.length = fr.mac_len.val →
        I.sign m seq p tag ⦃ t => t.length = tag.length ∧
          t.val.map (fun b => UInt8.ofBitVec b.bv) =
            mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄)
      (_ : ∀ (seq : U32) (p tag : Slice U8),
        I.check m seq p tag ⦃ b => b = decide (tag.val.map (fun b => UInt8.ofBitVec b.bv) =
          mac seq.val (p.val.map (fun b => UInt8.ofBitVec b.bv))) ⦄)
      (lim : Usize) (seq : U32) (bytes tag : Slice U8),
      openNever I fr m lim seq bytes tag ⦃ r => match r with
        | some sp => sp.start.val = 5 ∧ 5 ≤ sp.end.val ∧ sp.end.val ≤ bytes.length ∧
            Ssh.RecvPacketForm ⟨fr.block.val, fr.mac_len.val, mac⟩ lim.val seq.val
              (((bytes.val.drop 5).take (sp.end.val - 5)).map (fun b => UInt8.ofBitVec b.bv))
              (bytes.val.map (fun b => UInt8.ofBitVec b.bv))
              (tag.val.map (fun b => UInt8.ofBitVec b.bv))
        | none => ¬ ∃ payload, Ssh.RecvPacketForm ⟨fr.block.val, fr.mac_len.val, mac⟩ lim.val
            seq.val payload (bytes.val.map (fun b => UInt8.ofBitVec b.bv))
            (tag.val.map (fun b => UInt8.ofBitVec b.bv)) ⦄ := by
  intro h
  have hs := h packet.NoMac.Insts.Fictionet_proto_sshPacketPacketMac () (fun _ _ => []) initial
    nomac_sign nomac_check 35000#usize 0#u32 (sl newkeysPacket) (sl [])
  rw [openNever, WP.spec_ok] at hs
  simp only [sl_val] at hs
  exact hs ⟨_, newkeys_form⟩

/-! ## The identification exchange -/

/-- The client line `SSH-2.0-x` with CR LF (RFC 4253 section 4.2). -/
def clientLine : List U8 :=
  [83#u8, 83#u8, 72#u8, 45#u8, 50#u8, 46#u8, 48#u8, 45#u8, 120#u8, 13#u8, 10#u8]

theorem client_ident_witness :
    ∃ (_ : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
      (_ : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8), True := by
  refine ⟨.Strict, sl clientLine, 0#usize, ?_⟩
  exact ⟨fun j hj => absurd hj (by simp), trivial⟩

/-- The broken reader: it always wants more bytes. -/
def clientNever (_ : ident.IdentMode) (_ : Slice U8) (_ : Usize) :
    Result (core.result.Result (ident.Ident × Usize) ident.IdentError) :=
  ok (.Err .Incomplete)

theorem clientLine_reads :
    (Ssh.recvClientIdent .strict (clientLine.map (fun b => UInt8.ofBitVec b.bv))).toBool = true := by
  decide

/-- Its refutation: `recvClientIdent` reads `SSH-2.0-x` CR LF. -/
theorem client_ident_refuted :
    ¬ ∀ (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
      (_ : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8),
      clientNever mode bytes scanned ⦃ r => match r with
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
  intro h
  have hs := h .Strict (sl clientLine) 0#usize (fun j hj => absurd hj (by simp))
  rw [clientNever, WP.spec_ok] at hs
  simp only [sl_val] at hs
  have hr := clientLine_reads
  rw [hs] at hr
  exact absurd hr (by decide)

/-- The server line `SSH-2.0-x` with CR LF. -/
theorem server_ident_witness : ∃ (_ : ident.IdentMode) (_ : Slice U8), True :=
  ⟨.Strict, sl clientLine, trivial⟩

/-- The broken reader: it always wants more bytes. -/
def serverNever (_ : ident.IdentMode) (_ : Slice U8) :
    Result (core.result.Result (Usize × ident.Ident × Usize) ident.IdentError) :=
  ok (.Err .Incomplete)

theorem serverLine_reads :
    (Ssh.recvServerIdent .strict (clientLine.map (fun b => UInt8.ofBitVec b.bv))).toBool = true := by
  decide

/-- Its refutation: `recvServerIdent` reads `SSH-2.0-x` CR LF. -/
theorem server_ident_refuted :
    ¬ ∀ (mode : ident.IdentMode) (bytes : Slice U8),
      serverNever mode bytes ⦃ r => match r with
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
  intro h
  have hs := h .Strict (sl clientLine)
  rw [serverNever, WP.spec_ok] at hs
  simp only [sl_val] at hs
  have hr := serverLine_reads
  rw [hs] at hr
  exact absurd hr (by decide)

/-! ## Writing the identification line -/

theorem ident_line_witness :
    ∃ (_ _ : Slice U8) (_ : Option (Slice U8)) (_ : Slice U8), True := by
  refine ⟨sl [50#u8, 46#u8, 48#u8], sl [120#u8], ?_⟩
  exact ⟨none, sl (List.replicate 255 0#u8) (by rw [List.length_replicate]; decide), trivial⟩

/-- The broken writer: it never writes a line. -/
def lineNever (_ _ : Slice U8) (_ : Option (Slice U8)) (out : Slice U8) :
    Result (Option Usize × Slice U8) :=
  ok (none, out)

theorem two_x_valid :
    Ssh.Ident.SendValid ⟨[50#u8, 46#u8, 48#u8].map (fun b => UInt8.ofBitVec b.bv),
      [120#u8].map (fun b => UInt8.ofBitVec b.bv), none⟩ := by
  unfold Ssh.Ident.SendValid
  decide

/-- Its refutation: it writes no line for `SSH-2.0-x`, which follows the
sender rules, into 255 bytes of room. -/
theorem ident_line_refuted :
    ¬ ∀ (proto software : Slice U8) (comments : Option (Slice U8)) (out : Slice U8),
      lineNever proto software comments out ⦃ r out' =>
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
          255 ≤ out.length → r.isSome = true) ⦄ := by
  intro h
  have hs := h (sl [50#u8, 46#u8, 48#u8]) (sl [120#u8]) none (sl (List.replicate 255 0#u8) (by rw [List.length_replicate]; decide))
  rw [lineNever, WP.spec_ok] at hs
  simp only [WP.uncurry', sl_val] at hs
  exact absurd (hs.2.2 two_x_valid (by rw [sl_length, List.length_replicate])) (by decide)

#print axioms seal_witness
#print axioms seal_refuted
#print axioms open_witness
#print axioms open_refuted
#print axioms client_ident_witness
#print axioms client_ident_refuted
#print axioms server_ident_witness
#print axioms server_ident_refuted
#print axioms ident_line_witness
#print axioms ident_line_refuted

end SshRfcCheck

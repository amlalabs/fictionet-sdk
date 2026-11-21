import QuicTls

/-!
# TLS over QUIC: the rules can be met, and QUIC reads the TLS framing TLS writes

* Agreement with TLS (RFC 9001 4 and 6 against RFC 8446 4). QUIC carries the
  TLS handshake messages in CRYPTO frames and reads them for one rule, the
  ban on KeyUpdate (RFC 9001 6), with its own statement of the RFC 8446 4
  framing (`QuicSpec.TlsMsgAt`, `QuicSpec.TlsMsgWhole`). On every CRYPTO
  stream the TLS rules of `rfc/tls` produce (`Tls.StreamSplits`: complete
  messages written by `Tls.handshakeG`, then a part of one), QUIC finds a
  whole message of a type exactly when TLS wrote one of that type
  (`whole_iff`), and QUIC's KeyUpdate type is TLS's (`key_update_type`).
* Satisfiable: a QUIC client's ClientHello offering only TLS 1.3 with an
  empty legacy_session_id, an authenticated completion, a negotiated suite
  with header protection, ALPN agreed, and a server that does not reject a
  ClientHello for unsupported suites (`satisfiable`).
* Doing nothing breaks the MUST-act rules: a ClientHello without
  supported_versions, and an endpoint that does not close when ALPN fails
  (`do_nothing_fails`).
-/

namespace QuicSpec.TlsProperties

open QuicSpec QuicSpec.TlsRules

/-! ## The handshake message framing -/

/-- QUIC's KeyUpdate message type is the TLS one (RFC 8446 4:
`key_update(24)`). -/
theorem key_update_type : tlsKeyUpdateType = Tls.HsType.keyUpdate.toNat := rfl

theorem beNat_three (a b c : UInt8) :
    QuicSpec.beNat [a, b, c] = a.toNat * 65536 + b.toNat * 256 + c.toNat := by
  simp only [QuicSpec.beNat, QuicSpec.toWire, List.map_cons, List.map_nil, Wire.beNat,
    List.foldl_cons, List.foldl_nil]
  show ((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat = _
  ring

theorem be_three (n : Nat) :
    Tls.be 3 n = [UInt8.ofNat (n / 65536 % 256), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by
  simp [Tls.be, List.range_succ]

/-- RFC 8446 4: the uint24 length TLS writes is the length QUIC reads. -/
theorem beNat_be {n : Nat} (h : n < 2 ^ 24) : QuicSpec.beNat (Tls.be 3 n) = n := by
  rw [be_three, beNat_three]
  simp only [UInt8.toNat_ofNat', Nat.reducePow]
  omega

/-- RFC 8446 4: three octets QUIC reads as a length are the uint24 TLS writes
for that length. -/
theorem be_beNat {bs : Bytes} (h : bs.length = 3) : Tls.be 3 (QuicSpec.beNat bs) = bs := by
  match bs, h with
  | [a, b, c], _ =>
    rw [beNat_three, be_three]
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp only [UInt8.toNat_ofNat', Nat.reducePow] <;> omega

theorem enc_length (m : Tls.Handshake) : (Tls.handshakeG.enc m).length = 4 + m.body.length := by
  simp only [Tls.handshakeG, Tls.u8, List.length_append, List.length_cons, List.length_nil]
  rw [be_three]
  simp

theorem enc_drop {m : Tls.Handshake} (syn : Tls.handshakeG.syn m) (r : Bytes) :
    QuicSpec.beNat (((Tls.handshakeG.enc m ++ r).drop 1).take 3) = m.body.length := by
  have e : ((Tls.handshakeG.enc m ++ r).drop 1).take 3 = Tls.be 3 m.body.length := by
    simp only [Tls.handshakeG, Tls.u8, be_three, List.cons_append, List.nil_append,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  rw [e]
  exact beNat_be syn

theorem drop_after {l₁ l₂ : Bytes} (k : Nat) : (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, List.length_cons, show l.length + 1 + k = (l.length + k) + 1 by omega,
      List.drop_succ_cons, ih]

theorem getD_after {l₁ l₂ : Bytes} (k : Nat) : (l₁ ++ l₂).getD (l₁.length + k) 0 = l₂.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  congr 2
  omega

theorem beNat_lt3 {bs : Bytes} (h : bs.length = 3) : QuicSpec.beNat bs < 2 ^ 24 := by
  match bs, h with
  | [a, b, c], _ =>
    rw [beNat_three]
    have := a.toNat_lt
    have := b.toNat_lt
    have := c.toNat_lt
    simp only [Nat.reducePow] at *
    omega

/-- RFC 8446 4: the message boundaries QUIC finds in a message followed by
more bytes are the start of the message and the boundaries in what follows
it, shifted by the message's length. -/
theorem at_append {m : Tls.Handshake} (syn : Tls.handshakeG.syn m) (r : Bytes) (o : Nat) :
    TlsMsgAt (Tls.handshakeG.enc m ++ r) o ↔
      o = 0 ∨ ∃ o', TlsMsgAt r o' ∧ o = (Tls.handshakeG.enc m).length + o' := by
  have len := enc_length m
  have shift : ∀ o', (Tls.handshakeG.enc m ++ r).drop ((Tls.handshakeG.enc m).length + o' + 1) =
      r.drop (o' + 1) := fun o' => by
    rw [show (Tls.handshakeG.enc m).length + o' + 1 = (Tls.handshakeG.enc m).length + (o' + 1)
      by omega, drop_after]
  constructor
  · intro h
    induction h with
    | first => exact .inl rfl
    | @next o _ le ih =>
      right
      rcases ih with rfl | ⟨o', h', rfl⟩
      · refine ⟨0, .first, ?_⟩
        rw [Nat.zero_add, enc_drop syn, len]
        omega
      · rw [List.length_append] at le
        refine ⟨_, .next h' (by omega), ?_⟩
        rw [shift]
        omega
  · rintro (rfl | ⟨o', h, rfl⟩)
    · exact .first
    · induction h with
      | first =>
        have step := TlsMsgAt.next (s := Tls.handshakeG.enc m ++ r) .first
          (by rw [List.length_append]; omega)
        rw [Nat.zero_add, enc_drop syn, ← len] at step
        simpa using step
      | @next o' _ le ih =>
        have step := TlsMsgAt.next ih (by rw [List.length_append]; omega)
        rw [shift] at step
        rw [show (Tls.handshakeG.enc m).length + (o' + 4 + QuicSpec.beNat ((r.drop (o' + 1)).take 3)) =
          (Tls.handshakeG.enc m).length + o' + 4 + QuicSpec.beNat ((r.drop (o' + 1)).take 3) by omega]
        exact step

/-- What follows the complete messages has no complete message where QUIC
looks for one: if it had, it would start with a complete message. -/
theorem pending_no_whole {pending : Bytes}
    (none : ¬ ∃ m rest, Tls.handshakeG.syn m ∧ pending = Tls.handshakeG.enc m ++ rest) {o : Nat}
    (h : TlsMsgAt pending o) :
    ¬ (o + 4 ≤ pending.length ∧ o + 4 + QuicSpec.beNat ((pending.drop (o + 1)).take 3) ≤ pending.length) := by
  induction h with
  | first =>
    rintro ⟨h4, hl⟩
    apply none
    simp only [Nat.zero_add] at h4 hl
    obtain ⟨a, b, c, d, rest, rfl⟩ : ∃ a b c d rest, pending = a :: b :: c :: d :: rest := by
      match pending, h4 with
      | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.length_cons] at hl
    have L_lt := beNat_lt3 (bs := [b, c, d]) rfl
    have bodyLen : (rest.take (QuicSpec.beNat [b, c, d])).length = QuicSpec.beNat [b, c, d] := by
      simp only [List.length_take]
      omega
    refine ⟨⟨a, rest.take (QuicSpec.beNat [b, c, d])⟩, rest.drop (QuicSpec.beNat [b, c, d]), ?_, ?_⟩
    · show (rest.take (QuicSpec.beNat [b, c, d])).length < 2 ^ 24
      omega
    · simp only [Tls.handshakeG, Tls.u8]
      rw [bodyLen, be_beNat rfl]
      simp
  | @next o _ le ih =>
    rintro ⟨h4, -⟩
    exact ih ⟨le, by omega⟩

/-- RFC 9001 6 against RFC 8446 4 and 5.1: on a CRYPTO stream TLS wrote as
complete messages `msgs` followed by the start of one more (`Tls.StreamSplits`),
QUIC finds a whole message of type `t` exactly when one of the complete
messages has that type. -/
theorem whole_iff {stream pending : Bytes} {msgs : List Tls.Handshake}
    (split : Tls.StreamSplits stream msgs pending) (t : Nat) :
    TlsMsgWhole t stream ↔ ∃ m ∈ msgs, m.msgType.toNat = t := by
  obtain ⟨syn, rfl, none⟩ := split
  induction msgs with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.not_mem_nil, false_and, exists_false,
      iff_false]
    rintro ⟨o, h, h4, -, hl⟩
    exact pending_no_whole none h ⟨h4, hl⟩
  | cons m msgs ih =>
    have synm := syn m (by simp)
    have ih := ih (fun x hx => syn x (by simp [hx]))
    simp only [List.flatMap_cons, List.append_assoc]
    have shift : ∀ o', (Tls.handshakeG.enc m ++ (msgs.flatMap Tls.handshakeG.enc ++ pending)).drop
        ((Tls.handshakeG.enc m).length + o' + 1) =
        (msgs.flatMap Tls.handshakeG.enc ++ pending).drop (o' + 1) := fun o' => by
      rw [show (Tls.handshakeG.enc m).length + o' + 1 = (Tls.handshakeG.enc m).length + (o' + 1)
        by omega, drop_after]
    constructor
    · rintro ⟨o, h, h4, ht, hl⟩
      rcases (at_append synm _ o).mp h with rfl | ⟨o', h', rfl⟩
      · refine ⟨m, by simp, ?_⟩
        simp [Tls.handshakeG, Tls.u8] at ht
        exact ht
      · rw [List.length_append] at h4
        rw [getD_after] at ht
        rw [shift, List.length_append] at hl
        obtain ⟨x, hx, hxt⟩ := ih.mp ⟨o', h', by omega, ht, by omega⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
    · rintro ⟨x, hx, hxt⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨0, .first, by rw [List.length_append, enc_length]; omega, ?_, ?_⟩
        · simp [Tls.handshakeG, Tls.u8, hxt]
        · rw [Nat.zero_add, enc_drop synm, List.length_append, enc_length]
          omega
      · obtain ⟨o', h', h4, ht, hl⟩ := ih.mpr ⟨x, hx, hxt⟩
        refine ⟨(Tls.handshakeG.enc m).length + o', (at_append synm _ _).mpr (.inr ⟨o', h', rfl⟩),
          by rw [List.length_append]; omega, by rw [getD_after]; exact ht, ?_⟩
        rw [shift, List.length_append]
        omega

/-- RFC 9001 6: "Endpoints MUST treat the receipt of a TLS KeyUpdate
message as a connection error": on a CRYPTO stream TLS wrote, QUIC's
KeyUpdate rule fires exactly when TLS wrote a KeyUpdate. -/
theorem key_update_iff {stream pending : Bytes} {msgs : List Tls.Handshake}
    (split : Tls.StreamSplits stream msgs pending) :
    TlsMsgWhole tlsKeyUpdateType stream ↔ ∃ m ∈ msgs, m.msgType = Tls.HsType.keyUpdate := by
  rw [whole_iff split]
  constructor
  · rintro ⟨m, hm, ht⟩
    exact ⟨m, hm, UInt8.toNat_inj.mp ht⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, by rw [h]; rfl⟩

/-! ## Satisfiable -/

/-- A QUIC client's ClientHello: supported_versions offers only TLS 1.3, the
legacy_session_id is empty, the cipher suites are TLS_AES_128_GCM_SHA256 and
TLS_CHACHA20_POLY1305_SHA256. -/
def hello : Tls.ClientHello where
  legacyVersion := 0x0303
  random := List.replicate 32 7
  legacySessionId := []
  cipherSuites := [0x1301, 0x1303]
  legacyCompressionMethods := [0]
  extensions := some [⟨Tls.ExtType.supportedVersions, Tls.supportedVersionsCH.enc [0x0304]⟩]

/-- "h3". -/
def h3 : Tls.Bytes := [0x68, 0x33]

/-- A server that accepts a ClientHello when it offers TLS_AES_128_GCM_SHA256. -/
def acceptsAes (ch : Tls.ClientHello) : Bool := ch.cipherSuites.contains 0x1301

/-- The rules of `tls/QuicTls.lean`, met at once: the client's ClientHello
(RFC 9001 4.2, 8.4), a completion after authentication (4.1), a server's
post-handshake NewSessionTicket and a client's Finished (4.4, 8.3), the
negotiated suite (5.3), ALPN agreed on "h3" with no close, ALPN failed with
the 0x0178 close (8.1), and a server that accepts a ClientHello for the suite
it supports whatever else it offers (5.3). -/
theorem satisfiable :
    ClientHelloVersionsOk hello ∧ ClientHelloSessionIdOk hello ∧ ClientCompletionOk true true ∧
    PostHandshakeSendOk .server Tls.HsType.newSessionTicket ∧
    ClientMessageOk Tls.HsType.finished ∧ NegotiatedSuiteOk 0x1301 ∧
    AlpnOutcomeOk (some h3) (fun p => p = h3) none ∧
    AlpnOutcomeOk none (fun p => p = h3) (some (alertError Tls.Alert.noApplicationProtocol)) ∧
    UnsupportedSuitesNotRejected (fun s => s == 0x1301) acceptsAes := by
  refine ⟨⟨[0x0304], ⟨_, rfl, ?_, rfl⟩, ?_⟩, rfl, fun _ => rfl, fun _ => by decide,
    by unfold ClientMessageOk; decide,
    .inl rfl, ⟨?_, ?_⟩, ⟨fun _ => rfl, fun _ => .inl rfl⟩, ?_⟩
  · simp [Tls.supportedVersionsCH, Tls.u16Vec, Tls.Bound.Holds, Tls.u16, Tls.be]
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    decide
  · rintro (h | ⟨p, hp, bad⟩)
    · cases h
    · cases hp
      exact absurd rfl bad
  · intro h
    cases h
  · intro ch h
    simp only [acceptsAes, List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨_, (List.mem_filter.mp hx).1, rfl⟩

/-- Where RFC 9001 requires a QUIC endpoint to act, doing nothing breaks the
rule: a ClientHello that offers no supported_versions (4.2: "Clients MUST
NOT offer TLS versions older than 1.3", which a ClientHello does only with
the extension), and an endpoint that does not close when no application
protocol is negotiated (8.1: "MUST close the connection"). -/
theorem do_nothing_fails :
    ¬ ClientHelloVersionsOk { hello with extensions := none } ∧
    ¬ AlpnOutcomeOk none (fun p => p = h3) none := by
  refine ⟨?_, ?_⟩
  · rintro ⟨vs, ⟨d, hd, -⟩, -⟩
    simp [Tls.ClientHello.exts, Tls.findExt] at hd
  · rintro ⟨h, -⟩
    cases h (.inl rfl)

end QuicSpec.TlsProperties

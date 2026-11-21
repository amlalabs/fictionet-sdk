import QuicPacketSatisfiable

/-!
# The server may not close on a valid packet

`QuicPacketSatisfiable.must_process` proves that the server may not discard,
buffer or treat as a Stateless Reset the client's valid 1-RTT packet. This
file proves the remaining case: it may not close the connection on it either,
with any error code (`may_not_close`). So accepting the packet is the only
outcome the rules leave (`only_accept`).

That needs every close the rules allow ruled out, the permissive (MAY) frame
errors included: the packet's payload has one reading, the request on stream
0 with the FIN in the shortest Frame Type encoding (`payload_readings`); no
frame rule, MUST or MAY, applies to it (`no_stream_violation_any`); and the
packet has no other reading, no other key generation, and is not past the
integrity limit.
-/

namespace QuicSpec.MayNotClose

open QuicSpec QuicSpec.KeySchedule QuicSpec.KeyProperties QuicSpec.HeaderProtection
  QuicSpec.PacketWire QuicSpec.PacketRoundTrip QuicSpec.WireProofs QuicSpec.Satisfiable
  QuicSpec.PacketSatisfiable

/-- RFC 9000 19.8 and the rules on streams: no frame rule, MUST or MAY,
applies to the client's request at the server. -/
theorem no_stream_violation_any {e : TransportError} {r : Req} :
    ¬ FrameViolation serverPacket serverRecv (.stream 0 0 request true) e r := by
  intro h
  cases h <;> simp_all [serverPacket, serverRecv, request, Frame.PermittedIn, Frame.pkts,
    LocalUncreated, SendOnly, streamInitiator, streamDir, OverLimit, streamIndex, Frame.streamId?,
    varintMax, Wire.Varint.max]

/-- RFC 9000 12.4: the payload has one reading, to any point: nothing, or
the one frame with nothing after it. -/
theorem payload_readings {bs rest : Bytes} {items : List (Frame × Bool)} (enc : FramesEnc [frame] bs)
    (parse : PrefixParse bs items rest) :
    (items = [] ∧ rest = bs) ∨ (items = [(frame, true)] ∧ rest = []) := by
  have whole := frames_parse enc
  simp only [List.map_cons, List.map_nil] at whole
  rcases prefix_inv parse with ⟨rfl, rfl⟩ | ⟨f, m, e1, r, items', rfl, hbs, hf, hr⟩
  · exact .inl ⟨rfl, rfl⟩
  · rcases prefix_inv whole with ⟨h, -⟩ | ⟨f', m', e', r', items'', he, hbs', hf', hr'⟩
    · cases h
    · simp only [List.cons.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := frame_front hf hf' (hbs.symm.trans hbs')
      have r0 : r = [] := by
        rcases prefix_inv hr' with ⟨-, h⟩ | ⟨_, _, _, _, _, h, -⟩
        · exact h
        · cases h
      subst r0
      rcases prefix_inv hr with ⟨rfl, rfl⟩ | ⟨_, _, e2, r2, _, -, h, hf2, -⟩
      · exact .inr ⟨rfl, rfl⟩
      · have := frame_nonempty hf2
        have := congrArg List.length h
        simp only [List.length_append, List.length_nil] at this
        omega

/-- RFC 9000 11, 12.4 and 19: no payload error, specific or generic, MUST or
MAY, applies to the client's payload. -/
theorem no_payload_error {bs : Bytes} (enc : FramesEnc [frame] bs) (e : TransportError) :
    ¬ PayloadErrorAllowed serverPacket serverRecv bs e := by
  rintro ⟨-, specified, perr, -⟩
  rcases perr with ⟨rfl, -⟩ | ⟨items, rest, parse, viol⟩
  · have := (frames_empty enc).mpr rfl
    cases this
  · rcases payload_readings enc parse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases viol with v | v | ⟨⟨-, nf⟩, -⟩
      · cases v
      · cases v
      · have whole := frames_parse enc
        rcases prefix_inv whole with ⟨h, -⟩ | ⟨f, m, e1, r, _, -, hbs, hf, -⟩
        · cases h
        · exact nf ⟨f, m, e1, r, hbs, hf⟩
    · rcases viol with v | v | ⟨⟨ne, -⟩, -⟩
      · cases v with
        | head v => exact no_stream_violation_any v
        | tail v => cases v
      · cases v with
        | head v => exact no_stream_violation_any v
        | tail v => cases v
      · exact ne rfl

/-- The server's only reading of the client's packet that opens: the
client's packet, with key generation 0, and the client's payload. -/
theorem only_reading (P : HpPrims) (first : Wire.Bytes) {p : Packet} {pt : PacketType}
    {full gen : Nat} {plain : Bytes}
    (d : Decoded (serverConn (wire P first)) P .aes128gcm (hpKeys first) (opens first) (wire P first)
      p pt full gen (some plain)) :
    p = packet first ∧ pt = .oneRtt ∧ full = 0 ∧ gen = 0 ∧ FramesEnc [frame] plain := by
  obtain ⟨bs, enc, d0⟩ := server_decodes P first
  obtain ⟨rfl, rfl, rfl, same⟩ := short_decoded_unique (wire_short P first) d0 d
  obtain ⟨-, -, -, -, -, -, -, -, ⟨⟨-, -, held⟩, phase, -⟩, -⟩ := d
  have g : gen = 0 := by
    have hg : gen ≤ 1 := held
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg with h | h
    · exact h
    · subst h
      simp [keyPhaseOf, packet, Packet.keyPhase] at phase
  subst g
  obtain rfl := Option.some.inj (same rfl)
  exact ⟨rfl, rfl, rfl, rfl, enc⟩

/-- RFC 9000 12.3, 12.4, 17.2, 17.3.1, 19; RFC 9001 6.2, 6.4, 6.6: the
server may not close the connection on the client's valid packet, with any
error code. -/
theorem may_not_close (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) (e : TransportError) :
    ¬ RecvAllowed (serverConn (wire P first)) gcm P .aes128gcm (hpKeys first) (opens first)
      serverRecv (some 0) (wire P first) (.close e) := by
  obtain ⟨bs, -, d0⟩ := server_decodes P first
  rintro ⟨-, -, -, -, -, specified, -, exact⟩
  rcases exact with ⟨_, ⟨_, ⟨v, hv⟩, _⟩, _⟩ | ⟨_, exceeded, _⟩ | ⟨_, _, p, pt, full, gen, plain, d, reset⟩ |
    ⟨_, _, p, pt, full, gen, plain, d, _, why⟩
  · rw [wire_longType] at hv
    cases hv
  · rcases exceeded with within | ⟨⟨_, _, none⟩, _⟩
    · exact within (by simp [IntegWithin, serverConn])
    · exact none ⟨_, _, _, _, _, d0⟩
  · obtain ⟨_, ⟨d', hd, _⟩, _⟩ := reset
    simp [serverConn] at hd
  · obtain ⟨rfl, rfl, rfl, rfl, enc⟩ := only_reading P first d
    rcases why with ⟨r, _⟩ | ⟨role, _⟩ | ⟨_, ⟨q, h, _, hq, _⟩, _⟩ | ⟨_, ⟨gt, _⟩, _⟩ | ⟨_, pti, _⟩ | perr
    · exact r rfl
    · cases role
    · simp [serverConn] at hq
    · exact absurd gt (by simp [serverConn])
    · cases pti
    · exact no_payload_error enc _ perr

/-- With `must_process`: of all the outcomes, the rules leave the server only
accepting the client's packet. -/
theorem only_accept (gcm : AesGcm128) (P : HpPrims) (first : Wire.Bytes) :
    let recv := RecvAllowed (serverConn (wire P first)) gcm P .aes128gcm (hpKeys first) (opens first)
      serverRecv (some 0) (wire P first)
    recv (.accept (packet first) 0 [frame]) ∧
      ¬ recv .discard ∧ ¬ recv .buffer ∧ ¬ recv .statelessReset ∧ ∀ e, ¬ recv (.close e) :=
  ⟨server_accepts gcm P first, (must_process gcm P first).1, (must_process gcm P first).2.1,
    (must_process gcm P first).2.2, may_not_close gcm P first⟩

#print axioms no_payload_error
#print axioms may_not_close
#print axioms only_accept

end QuicSpec.MayNotClose

import TcpLayer.Lemmas.Cookie.Admission
import TcpLayer.Lemmas.Cookie.NoKey

/-! # What a host with a cookie key answers a segment no row takes

RFC 4987 §3.6: a host may answer a <SYN> it keeps no record for with a SYN
cookie, and rebuild the connection from the <ACK> that completes the
handshake. `cookie_overflow` is what `take` does with a segment no row
takes, on a host with a cookie key.

`cookie_admission_rfc` states its answers on such a host, each exactly:

* the cookie <SYN,ACK> is queued (`Cookie`) exactly when the segment is a
  bare <SYN>, some row keeps the destination port for the destination
  address (`persistent_listener_slot`), the route leaves room for at least
  4 octets of MSS, the peer's MSS (its option, or the RFC 9293 default) has
  a bucket in the spec's table (`Cookie.bucket`), and the owed ring has
  room;
* `Untaken` exactly when all of that holds but the ring is full;
* the segment is held (`Dropped`, nothing sent) exactly when it is not a bare
  <SYN>, some row keeps the port, a cookie was sent under two epochs
  (`Cookie.epochMs`, 120 s) ago, its SYN, ACK and RST bits are ACK alone,
  and `validate` finds a cookie for SEG.SEQ-1 and SEG.ACK-1;
* otherwise it answers nothing and the host is unchanged: the CLOSED path
  runs.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerDispatch

open TcpEffect.Cookie TcpLayerCookieAdmission

variable {M Bf Rn Rw Ow : Type}

/-- RFC 4987 §3.6: on a host with a cookie key, `cookie_overflow` queues the
cookie <SYN,ACK> exactly when a bare <SYN> arrives for a kept port over a
route with room for an MSS, the peer's MSS has a bucket and the owed ring has
room; answers `Untaken` exactly when only the room is missing; holds the
segment exactly when it confirms a cookie sent under two epochs ago; and
otherwise answers nothing and keeps the host. -/
theorem cookie_admission_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (codec : cookie.CookieCodec) (keyed : s.cookies = some codec)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (now : U64) (mtu : U32) (a : Option Arrived) (s' : Tcp M Bf Rn Rw Ow)
    (run : cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (a, s')) :
    (a = some .Cookie ↔
      seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN) = arrive.SYN ∧
      (∃ at_, Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_)) ∧
      (∃ route, conn.device_mss network mtu = ok route ∧ 4#u64 ≤ route) ∧
      (TcpProtoSpec.Cookie.bucket
        (match (generalizing := false) network with | .V4 _ _ => TcpProtoSpec.IpVersion.v4 | .V6 _ _ => .v6)
        (core.option.Option.unwrap_or decoded.options.mss
          (match (generalizing := false) network with
           | .V4 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V4
           | .V6 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V6)).val).isSome = true ∧
      mapped_source network = ok false ∧
      ∃ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back) ∧
        s.owed_len < Slice.len places) ∧
    (a = some .Untaken ↔
      seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN) = arrive.SYN ∧
      (∃ at_, Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_)) ∧
      (∃ route, conn.device_mss network mtu = ok route ∧ 4#u64 ≤ route) ∧
      (TcpProtoSpec.Cookie.bucket
        (match (generalizing := false) network with | .V4 _ _ => TcpProtoSpec.IpVersion.v4 | .V6 _ _ => .v6)
        (core.option.Option.unwrap_or decoded.options.mss
          (match (generalizing := false) network with
           | .V4 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V4
           | .V6 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V6)).val).isSome = true ∧
      mapped_source network = ok false ∧
      ∃ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back) ∧
        Slice.len places ≤ s.owed_len) ∧
    (a = some .Dropped ↔
      (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN) ≠ arrive.SYN ∧
      (∃ at_, Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_)) ∧
      ∃ sentAt, s.cookie_sent_at = some sentAt ∧
        (core.num.U64.saturating_sub now sentAt).val < 2 * TcpProtoSpec.Cookie.epochMs ∧
        seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK ∧
        ∃ ends mss, ends_of network decoded.fields.source_port decoded.fields.destination_port =
            ok ends ∧
          (cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
            (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok (some mss) ∨
          cookie.CookieCodec.validate codec ends seg.seq
            (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok (some mss))) ∨
      (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN) = arrive.SYN ∧
      (∃ at_, Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_)) ∧
      mapped_source network = ok true)) ∧
    (a = none → s' = s) := by
  -- the spec's bucket of the peer's MSS is the native one
  have bucketEq : ∀ ends : conn.Ends,
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends →
      (bucketOf (tableOf ends.network) (peerMssOf network decoded)).isSome =
        (TcpProtoSpec.Cookie.bucket
          (match (generalizing := false) network with | .V4 _ _ => TcpProtoSpec.IpVersion.v4 | .V6 _ _ => .v6)
          (core.option.Option.unwrap_or decoded.options.mss
            (match (generalizing := false) network with
             | .V4 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V4
             | .V6 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V6)).val).isSome := by
    intro ends h
    rw [tableOf_ends h, bucket_isSome]
    cases network <;> rfl
  -- the fresh test in spec terms
  have freshEq : ∀ sentAt : U64,
      core.num.U64.saturating_sub now sentAt < 120000#u64 ↔
        (core.num.U64.saturating_sub now sentAt).val < 2 * TcpProtoSpec.Cookie.epochMs := by
    intro sentAt
    simp only [TcpProtoSpec.Cookie.epochMs, UScalar.lt_equiv]
    rfl
  -- what `ends_of` answers is a function of its arguments
  have endsSame : ∀ e e' : conn.Ends,
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok e →
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok e' →
      e = e' := by
    intro e e' h h'
    rw [h] at h'
    exact Library.ok_inj h'
  have slotSome : ∀ at_ : Usize,
      Tcp.persistent_listener_slot mem s network decoded.fields.destination_port = ok none →
      Tcp.persistent_listener_slot mem s network decoded.fields.destination_port = ok (some at_) →
      False := by
    intro at_ h h'
    rw [h] at h'
    cases Library.ok_inj h'
  have routeSame : ∀ r r' : U64, conn.device_mss network mtu = ok r →
      conn.device_mss network mtu = ok r' → r = r' := by
    intro r r' h h'
    rw [h] at h'
    exact Library.ok_inj h'
  cases (cookie_overflow_effect mem s network decoded seg now mtu (a, s')).mp run with
  | noKey noCodec =>
    rw [keyed] at noCodec; cases noCodec
  | unbound _ slot =>
    refine ⟨⟨fun h => (by cases h), fun ⟨_, ⟨at_, h⟩, _⟩ => (slotSome at_ slot h).elim⟩,
      ⟨fun h => (by cases h), fun ⟨_, ⟨at_, h⟩, _⟩ => (slotSome at_ slot h).elim⟩,
      ⟨fun h => (by cases h), fun h => by
        rcases h with ⟨_, ⟨at_, h⟩, _⟩ | ⟨_, ⟨at_, h⟩, _⟩ <;> exact (slotSome at_ slot h).elim⟩,
      fun _ => rfl⟩
  | @held codec' at_ ends mss isn keyed' slot endsOf notSyn cookie =>
    rw [keyed] at keyed'; cases keyed'
    obtain ⟨sentAt, sent, fresh, flags, m, validate⟩ :=
      (cookie_of_isSome mem keyed cookie).mp rfl
    refine ⟨⟨fun h => (by cases h), fun ⟨syn, _⟩ => (notSyn syn).elim⟩,
      ⟨fun h => (by cases h), fun ⟨syn, _⟩ => (notSyn syn).elim⟩,
      ⟨fun _ => Or.inl ⟨notSyn, ⟨at_, slot⟩, sentAt, sent, (freshEq sentAt).mp fresh, flags, ends, m,
        endsOf, validate⟩, fun _ => rfl⟩, fun h => (by cases h)⟩
  | @stray codec' at_ ends keyed' slot endsOf notSyn cookie =>
    rw [keyed] at keyed'; cases keyed'
    refine ⟨⟨fun h => (by cases h), fun ⟨syn, _⟩ => (notSyn syn).elim⟩,
      ⟨fun h => (by cases h), fun ⟨syn, _⟩ => (notSyn syn).elim⟩,
      ⟨fun h => (by cases h), fun h => ?_⟩, fun _ => rfl⟩
    rcases h with ⟨_, _, sentAt, sent, fresh, flags, ends', m, endsOf', validate⟩ | ⟨syn, _⟩
    · obtain rfl := endsSame ends ends' endsOf endsOf'
      have some_ := (cookie_of_isSome mem keyed cookie).mpr
        ⟨sentAt, sent, (freshEq sentAt).mpr fresh, flags, m, validate⟩
      cases some_
    · exact (notSyn syn).elim
  | @mapped codec' at_ ends keyed' slot endsOf syn isMapped =>
    refine ⟨⟨fun h => (by cases h), fun ⟨_, _, _, _, unmapped, _⟩ => by rw [isMapped] at unmapped; cases Library.ok_inj unmapped⟩,
      ⟨fun h => (by cases h), fun ⟨_, _, _, _, unmapped, _⟩ => by rw [isMapped] at unmapped; cases Library.ok_inj unmapped⟩,
      ⟨fun _ => Or.inr ⟨syn, ⟨at_, slot⟩, isMapped⟩, fun _ => rfl⟩, fun h => (by cases h)⟩
  | @noRoute codec' at_ ends route keyed' slot endsOf syn deviceMss small unmapped =>
    refine ⟨⟨fun h => (by cases h), fun ⟨_, _, ⟨r', h, big⟩, _⟩ => ?_⟩,
      ⟨fun h => (by cases h), fun ⟨_, _, ⟨r', h, big⟩, _⟩ => ?_⟩,
      ⟨fun h => (by cases h), fun h => by
        rcases h with ⟨notSyn, _⟩ | ⟨_, _, isMapped⟩
        · exact (notSyn syn).elim
        · rw [unmapped] at isMapped; cases Library.ok_inj isMapped⟩, fun _ => rfl⟩
    · obtain rfl := routeSame route r' deviceMss h
      exact absurd small (by scalar_tac)
    · obtain rfl := routeSame route r' deviceMss h
      exact absurd small (by scalar_tac)
  | @noBucket codec' at_ ends route keyed' slot endsOf syn deviceMss room synAck unmapped =>
    rw [keyed] at keyed'; cases keyed'
    have none_ := synAck_isSome synAck (advertised_ne_zero room)
    rw [bucketEq ends endsOf] at none_
    refine ⟨⟨fun h => (by cases h), fun ⟨_, _, _, bucket, _⟩ => ?_⟩,
      ⟨fun h => (by cases h), fun ⟨_, _, _, bucket, _⟩ => ?_⟩,
      ⟨fun h => (by cases h), fun h => by
        rcases h with ⟨notSyn, _⟩ | ⟨_, _, isMapped⟩
        · exact (notSyn syn).elim
        · rw [unmapped] at isMapped; cases Library.ok_inj isMapped⟩, fun _ => rfl⟩
    · rw [bucket] at none_; cases none_
    · rw [bucket] at none_; cases none_
  | @queued codec' at_ ends route reply _ s1 keyed' slot endsOf syn deviceMss room synAck _ queue unmapped =>
    rw [keyed] at keyed'; cases keyed'
    have some_ := synAck_isSome synAck (advertised_ne_zero room)
    rw [bucketEq ends endsOf] at some_
    cases (TcpEffect.queue_owed_effect mem s _ _).mp queue with
    | @queued places places1 back tail slot' len asMut hroom sum wrap write grow =>
      refine ⟨⟨fun _ => ⟨syn, ⟨at_, slot⟩, ⟨route, deviceMss, by scalar_tac⟩, some_.symm, unmapped,
          places, back, asMut, hroom⟩, fun _ => rfl⟩,
        ⟨fun h => (by cases h), fun ⟨_, _, _, _, _, places', back', asMut', full⟩ => ?_⟩,
        ⟨fun h => (by cases h), fun h => by
          rcases h with ⟨notSyn, _⟩ | ⟨_, _, isMapped⟩
          · exact (notSyn syn).elim
          · rw [unmapped] at isMapped; cases Library.ok_inj isMapped⟩, fun h => (by cases h)⟩
      obtain rfl := as_mut_same mem asMut asMut'
      exact absurd full (by scalar_tac)
  | @full codec' at_ ends route reply _ s1 keyed' slot endsOf syn deviceMss room synAck _ queue unmapped =>
    rw [keyed] at keyed'; cases keyed'
    have some_ := synAck_isSome synAck (advertised_ne_zero room)
    rw [bucketEq ends endsOf] at some_
    cases (TcpEffect.queue_owed_effect mem s _ _).mp queue with
    | @full places back asMut noRoom =>
      refine ⟨⟨fun h => (by cases h), fun ⟨_, _, _, _, _, places', back', asMut', hroom⟩ => ?_⟩,
        ⟨fun _ => ⟨syn, ⟨at_, slot⟩, ⟨route, deviceMss, by scalar_tac⟩, some_.symm, unmapped,
          places, back, asMut, noRoom⟩, fun _ => rfl⟩,
        ⟨fun h => (by cases h), fun h => by
          rcases h with ⟨notSyn, _⟩ | ⟨_, _, isMapped⟩
          · exact (notSyn syn).elim
          · rw [unmapped] at isMapped; cases Library.ok_inj isMapped⟩, fun h => (by cases h)⟩
      obtain rfl := as_mut_same mem asMut asMut'
      exact absurd hroom (by scalar_tac)

#print axioms cookie_admission_rfc

end TcpLayerDispatch

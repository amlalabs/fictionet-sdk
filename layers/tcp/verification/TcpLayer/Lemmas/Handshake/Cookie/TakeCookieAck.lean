import TcpLayer.Effect.Tcp.TakeWithMtu

/-! # The cookie confirmation route of `take_with_mtu`

At a nonzero device MTU `mtu`, once this host has sent a cookie SYN,ACK, a
segment of at least the fixed header without SYN whose flags are ACK without
RST goes to `take_cookie_ack`:

* `take_with_mtu_cookie_ack`: not marked CE, it is `take` on the host with
  `mtu` in `cookie_ack_mtu`, and the host `take` leaves gets `cookie_ack_mtu`
  back at 0 (the confirmation is seated at the device MTU, `confirmMtu`).
* `take_with_mtu_cookie_ack_ce`: marked CE, it is `take_general_with_mtu` at
  `mtu`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieTakeAck

variable {M Bf Rn Rw Ow : Type}

private theorem route {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now : U64) (mtu : U32) {b : U8}
    (nonzero : mtu ≠ 0#u32)
    (long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes)
    (flags : Slice.index_usize bytes 13#usize = ok b) (noSyn : b &&& arrive.SYN = 0#u8)
    (cookie : s.cookie_sent_at.isSome) :
    Tcp.take_with_mtu mem s network bytes syns ce now mtu =
      Tcp.take_cookie_ack mem s network bytes syns ce now mtu := by
  rw [TcpEffect.Tcp.take_with_mtu_eq]
  have notNone : core.option.Option.is_none s.cookie_sent_at = false := by
    cases h : s.cookie_sent_at
    · rw [h] at cookie; cases cookie
    · rfl
  simp only [nonzero, ↓reduceIte, ge_iff_le, long, flags, bind_ok, lift, noSyn, notNone,
    Bool.false_eq_true]

/-- An unmarked confirmation at a nonzero device MTU is `take` with the MTU in
`cookie_ack_mtu`, which is put back to 0. -/
theorem take_with_mtu_cookie_ack {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (now : U64) (mtu : U32) {b : U8}
    (nonzero : mtu ≠ 0#u32)
    (long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes)
    (flags : Slice.index_usize bytes 13#usize = ok b) (noSyn : b &&& arrive.SYN = 0#u8)
    (ack : (b &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK)
    (cookie : s.cookie_sent_at.isSome) :
    Tcp.take_with_mtu mem s network bytes syns false now mtu =
      (do
        let (arrived, s1) ← Tcp.take mem { s with cookie_ack_mtu := mtu } network bytes syns now
        ok (arrived, { s1 with cookie_ack_mtu := 0#u32 })) := by
  rw [route s network bytes syns false now mtu nonzero long flags noSyn cookie,
    TcpEffect.Tcp.take_cookie_ack_eq]
  simp only [nonzero, ↓reduceIte, flags, bind_ok, lift, ack, bne_self_eq_false,
    Bool.false_eq_true]

/-- A confirmation marked CE at a nonzero device MTU is the general path at
the MTU. -/
theorem take_with_mtu_cookie_ack_ce {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (now : U64) (mtu : U32) {b : U8}
    (nonzero : mtu ≠ 0#u32)
    (long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes)
    (flags : Slice.index_usize bytes 13#usize = ok b) (noSyn : b &&& arrive.SYN = 0#u8)
    (ack : (b &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK)
    (cookie : s.cookie_sent_at.isSome) :
    Tcp.take_with_mtu mem s network bytes syns true now mtu =
      Tcp.take_general_with_mtu mem s network bytes syns true now mtu := by
  rw [route s network bytes syns true now mtu nonzero long flags noSyn cookie,
    TcpEffect.Tcp.take_cookie_ack_eq]
  simp only [nonzero, ↓reduceIte, flags, bind_ok, lift, ack, bne_self_eq_false,
    Bool.false_eq_true]

end TcpLayerCookieTakeAck

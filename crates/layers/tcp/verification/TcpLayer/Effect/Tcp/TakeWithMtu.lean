import FictionetLayerTcp.Groups.Tcp_take_general_with_mtu
import TcpLayer.Lemmas.Scoreboard
import FictionetLayerTcp.Groups.Tcp_take_cookie_ack
import FictionetLayerTcp.Groups.Tcp_take_with_ce
import FictionetLayerTcp.Groups.Tcp_take_with_mtu

/-! # `Tcp::take_with_mtu`, the one place proofs read it

`take_with_mtu` takes a segment with the device MTU `mtu`. At `mtu = 0` it
is `take_with_ce`. Otherwise a segment of at least the fixed header without
SYN goes to `take_with_ce` while this host has sent no cookie, and to
`take_cookie_ack` once it has; a SYN, or a shorter segment, goes to
`take_general_with_mtu`.

`take_cookie_ack` takes a segment with ACK and without RST at a nonzero MTU
through `take` with the MTU in `cookie_ack_mtu`, so a cookie confirmation
gets the device MSS, and puts `cookie_ack_mtu` back to zero; marked CE, it goes
to `take_general_with_mtu`. Every other segment goes to `take_with_ce`.

`Tcp.take_with_mtu_eq` and `Tcp.take_cookie_ack_eq` state the calls as the
translation writes them; `Tcp.take_with_mtu_zero` says that at `mtu = 0` the
call is `take_with_ce`. They are the only proofs that unfold
`fictionet_layer_tcp.Tcp.take_with_mtu` and `Tcp.take_cookie_ack`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::take_with_mtu` as the translation writes it. -/
theorem Tcp.take_with_mtu_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8)
  (syns : Syns) (ce : Bool) (now : Std.U64) (mtu : Std.U32) :
    fictionet_layer_tcp.Tcp.take_with_mtu memoryMemoryInst self network bytes syns ce now mtu =
      ((do
      if mtu = 0#u32
      then Tcp.take_with_ce memoryMemoryInst self network bytes syns ce now
      else
        let i := Slice.len bytes
        if i >= fictionet_proto_tcp.segment.FIXED_LEN
        then
          let i1 ← Slice.index_usize bytes 13#usize
          let i2 ← lift (i1 &&& arrive.SYN)
          if i2 = 0#u8
          then
            let b := core.option.Option.is_none self.cookie_sent_at
            if b
            then Tcp.take_with_ce memoryMemoryInst self network bytes syns ce now
            else
              Tcp.take_cookie_ack memoryMemoryInst self network bytes syns ce now
                mtu
          else
            Tcp.take_general_with_mtu memoryMemoryInst self network bytes syns ce
              now mtu
        else
          Tcp.take_general_with_mtu memoryMemoryInst self network bytes syns ce now
            mtu
      ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
    Clause0_Owed))) := rfl

/-- `Tcp::take_cookie_ack` as the translation writes it. -/
theorem Tcp.take_cookie_ack_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8)
  (syns : Syns) (ce : Bool) (now : Std.U64) (mtu : Std.U32) :
    fictionet_layer_tcp.Tcp.take_cookie_ack memoryMemoryInst self network bytes syns ce now mtu =
      ((do
      if mtu = 0#u32
      then Tcp.take_with_ce memoryMemoryInst self network bytes syns ce now
      else
        let i ← Slice.index_usize bytes 13#usize
        let i1 ← lift (arrive.ACK ||| arrive.RST)
        let i2 ← lift (i &&& i1)
        if i2 != arrive.ACK
        then Tcp.take_with_ce memoryMemoryInst self network bytes syns ce now
        else
          if ce
          then
            Tcp.take_general_with_mtu memoryMemoryInst self network bytes syns ce
              now mtu
          else
            let (arrived, self1) ←
              Tcp.take memoryMemoryInst { self with cookie_ack_mtu := mtu } network
                bytes syns now
            ok (arrived, { self1 with cookie_ack_mtu := 0#u32 })
      ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
    Clause0_Owed))) := rfl

/-- At `mtu = 0`, `Tcp::take_with_mtu` is `take_with_ce`. -/
theorem Tcp.take_with_mtu_zero {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now : U64) :
    fictionet_layer_tcp.Tcp.take_with_mtu mem s network bytes syns ce now 0#u32 =
      Tcp.take_with_ce mem s network bytes syns ce now := by
  rw [Tcp.take_with_mtu_eq]
  rfl

/-- At `mtu = 0`, an unmarked `Tcp::take_with_mtu` is `take`. -/
theorem Tcp.take_with_mtu_zero_unmarked {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (now : U64) :
    fictionet_layer_tcp.Tcp.take_with_mtu mem s network bytes syns false now 0#u32 =
      Tcp.take mem s network bytes syns now := by
  rw [Tcp.take_with_mtu_zero]; rfl

/-- The routes of `Tcp::take_with_mtu`: a segment without SYN on a host that
sent no cookie SYN,ACK is taken as `take_with_ce` at every device MTU. -/
theorem Tcp.take_with_mtu_no_cookie {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now : U64) (mtu : U32) {b : U8}
    (long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes)
    (flags : Slice.index_usize bytes 13#usize = ok b) (noSyn : b &&& arrive.SYN = 0#u8)
    (noCookie : s.cookie_sent_at = none) :
    fictionet_layer_tcp.Tcp.take_with_mtu mem s network bytes syns ce now mtu =
      Tcp.take_with_ce mem s network bytes syns ce now := by
  rw [Tcp.take_with_mtu_eq]
  by_cases zero : mtu = 0#u32
  · simp only [zero, ↓reduceIte]
  · simp only [zero, ↓reduceIte, ge_iff_le, long, flags, bind_ok, lift, noSyn, noCookie,
      core.option.Option.is_none, Option.isNone_none]

/-- A segment without SYN whose flags are not ACK without RST, on a host that
sent a cookie SYN,ACK, is taken as `take_with_ce` at every device MTU. -/
theorem Tcp.take_with_mtu_cookie_not_ack {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now : U64) (mtu : U32) {b : U8}
    (long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes)
    (flags : Slice.index_usize bytes 13#usize = ok b) (noSyn : b &&& arrive.SYN = 0#u8)
    (notAck : (b &&& (arrive.ACK ||| arrive.RST)) ≠ arrive.ACK) :
    fictionet_layer_tcp.Tcp.take_with_mtu mem s network bytes syns ce now mtu =
      Tcp.take_with_ce mem s network bytes syns ce now := by
  rw [Tcp.take_with_mtu_eq]
  by_cases zero : mtu = 0#u32
  · simp only [zero, ↓reduceIte]
  · simp only [zero, ↓reduceIte, ge_iff_le, long, flags, bind_ok, lift, noSyn]
    split
    · rfl
    · rw [Tcp.take_cookie_ack_eq]
      simp only [zero, ↓reduceIte, flags, bind_ok, lift, bne_iff_ne, ne_eq, notAck,
        not_false_eq_true]

/-- A segment with SYN, or shorter than the fixed header, is taken by the
general path at the device MTU when the MTU is not 0. -/
theorem Tcp.take_with_mtu_general {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now : U64) (mtu : U32) (nonzero : mtu ≠ 0#u32)
    (synOrShort : ¬ fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes ∨
      ∃ b, Slice.index_usize bytes 13#usize = ok b ∧ b &&& arrive.SYN ≠ 0#u8) :
    fictionet_layer_tcp.Tcp.take_with_mtu mem s network bytes syns ce now mtu =
      Tcp.take_general_with_mtu mem s network bytes syns ce now mtu := by
  rw [Tcp.take_with_mtu_eq]
  simp only [nonzero, ↓reduceIte, ge_iff_le]
  rcases synOrShort with short | ⟨b, flags, syn⟩
  · simp only [short, ↓reduceIte]
  · split
    · simp only [flags, bind_ok, lift, syn, ↓reduceIte]
    · rfl

end TcpEffect

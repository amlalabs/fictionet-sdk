import FictionetLayerTcp.Groups.conn_MSS_V4
import Library
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Min64

/-! # `conn::device_mss`, the one place proofs read it

`device_mss` computes the advertised MSS from an IP packet's device MTU,
subtracting the fixed IP header (20 octets on IPv4, 40 on IPv6) and fixed
TCP header (20 octets), capped by `segment::max_segment_len`. A sentinel
`mtu = 0` yields the standalone defaults (`MSS_V4 = 1460`, `MSS_V6 = 1220`).

`device_mss_eq` states the call as `deviceMss`. It is the only proof that
unfolds `fictionet_layer_tcp.conn.device_mss`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The advertised MSS for `network` and device IP MTU `mtu` (`0` = standalone default). -/
def deviceMss (network : fictionet_proto_tcp.segment.Network) (mtu : U32) : U64 :=
  if mtu = 0#u32 then
    match network with
    | .V4 _ _ => conn.MSS_V4
    | .V6 _ _ => conn.MSS_V6
  else
    let ipHeader : U64 := match network with | .V4 _ _ => 20#u64 | .V6 _ _ => 40#u64
    let maxSeg : U64 := match network with | .V4 _ _ => 65515#u64 | .V6 _ _ => 65535#u64
    let seg := core.num.U64.saturating_sub (UScalar.cast .U64 mtu) ipHeader
    let cap := lesser seg maxSeg
    core.num.U64.saturating_sub cap 20#u64

/-- The natural-number value of `deviceMss`: standalone default when `mtu = 0`,
else `min (mtu - ipHeader) maxSeg - 20`. -/
def deviceMssNat (network : fictionet_proto_tcp.segment.Network) (mtu : Nat) : Nat :=
  if mtu = 0 then
    match network with | .V4 _ _ => 1460 | .V6 _ _ => 1220
  else
    let ipHeader := match network with | .V4 _ _ => 20 | .V6 _ _ => 40
    let maxSeg := match network with | .V4 _ _ => 65515 | .V6 _ _ => 65535
    min (mtu - ipHeader) maxSeg - 20

private theorem cast_u64_u32_val (x : U32) : (UScalar.cast .U64 x : U64).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := x.hBounds
  simp only [UScalarTy.numBits] at hx ⊢
  exact Nat.mod_eq_of_lt (by omega)

private theorem cast_u64_usize_val (x : Usize) : (UScalar.cast .U64 x : U64).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := x.hBounds
  have hlt : x.val < 2 ^ 64 := by
    cases System.Platform.numBits_eq with
    | inl h => simp only [UScalarTy.numBits, h] at hx; omega
    | inr h => simp only [UScalarTy.numBits, h] at hx; omega
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt hlt

/-- `conn::device_mss` always succeeds and returns `deviceMss network mtu`. -/
theorem device_mss_eq (network : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    conn.device_mss network mtu = ok (deviceMss network mtu) := by
  unfold conn.device_mss deviceMss
  cases network with
  | V4 s d =>
    simp only [bind_ok]
    by_cases h0 : mtu = 0#u32
    · simp [h0]
    · simp only [h0, ↓reduceIte, lift, fictionet_proto_tcp.segment.max_segment_len,
        fictionet_proto_tcp.segment.FIXED_LEN, bind_ok, min64_eq]
      have h1 : (UScalar.cast .U64 (65515#usize : Usize) : U64) = 65515#u64 := by
        apply UScalar.eq_of_val_eq
        rw [cast_u64_usize_val]
        rfl
      have h2 : (UScalar.cast .U64 (20#usize : Usize) : U64) = 20#u64 := by
        apply UScalar.eq_of_val_eq
        rw [cast_u64_usize_val]
        rfl
      rw [h1, h2]
      rfl
  | V6 s d =>
    simp only [bind_ok]
    by_cases h0 : mtu = 0#u32
    · simp [h0]
    · simp only [h0, ↓reduceIte, lift, fictionet_proto_tcp.segment.max_segment_len,
        fictionet_proto_tcp.segment.FIXED_LEN, bind_ok, min64_eq]
      have h1 : (UScalar.cast .U64 (65535#usize : Usize) : U64) = 65535#u64 := by
        apply UScalar.eq_of_val_eq
        rw [cast_u64_usize_val]
        rfl
      have h2 : (UScalar.cast .U64 (20#usize : Usize) : U64) = 20#u64 := by
        apply UScalar.eq_of_val_eq
        rw [cast_u64_usize_val]
        rfl
      rw [h1, h2]
      rfl

theorem deviceMss_zero (network : fictionet_proto_tcp.segment.Network) :
    deviceMss network 0#u32 = match network with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6 := by
  simp [deviceMss]

theorem deviceMss_zero_le_1460 (network : fictionet_proto_tcp.segment.Network) :
    (deviceMss network 0#u32).val + 20 ≤ 1480 := by
  rw [deviceMss_zero]
  cases network <;> simp [conn.MSS_V4_val, conn.MSS_V6_val]

theorem deviceMss_zero_gt_12 (network : fictionet_proto_tcp.segment.Network) :
    12 < (deviceMss network 0#u32).val := by
  rw [deviceMss_zero]
  cases network <;> simp [conn.MSS_V4_val, conn.MSS_V6_val]

theorem deviceMss_val (network : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    (deviceMss network mtu).val = deviceMssNat network mtu.val := by
  unfold deviceMss deviceMssNat
  by_cases h0 : mtu = 0#u32
  · subst h0
    cases network
    · exact conn.MSS_V4_val
    · exact conn.MSS_V6_val
  · have hv0 : mtu.val ≠ 0 := fun hv => h0 (UScalar.eq_of_val_eq hv)
    simp only [h0, hv0, ↓reduceIte]
    cases network <;>
      simp only [Library.u64_saturating_sub_val, lesser] <;>
      split_ifs with hlt <;>
      simp only [UScalar.lt_equiv, Library.u64_saturating_sub_val, cast_u64_u32_val] at hlt ⊢ <;>
      scalar_tac

/-- Every `deviceMss` value fits in a wire `u16` MSS option without truncation. -/
theorem deviceMss_lt_65536 (network : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    (deviceMss network mtu).val < 65536 := by
  rw [deviceMss_val]
  unfold deviceMssNat
  cases network <;> split <;> dsimp only <;> omega

/-- Valid-MTU room bound: when `mtu = 0` (standalone sentinel) or `mtu` exceeds
the fixed IP header + fixed TCP header + 12-octet Timestamps option (`53` for
IPv4, `73` for IPv6), `deviceMss` is strictly greater than 12. -/
theorem deviceMss_gt_12 (network : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (hvalid : mtu = 0#u32 ∨
      match network with
      | .V4 _ _ => 53 ≤ mtu.val
      | .V6 _ _ => 73 ≤ mtu.val) :
    12 < (deviceMss network mtu).val := by
  rw [deviceMss_val]
  unfold deviceMssNat
  rcases hvalid with rfl | hge
  · cases network <;> simp
  · by_cases h0 : mtu.val = 0
    · cases network <;> simp [h0]
    · simp only [h0, ↓reduceIte]
      cases network <;> dsimp only at hge ⊢ <;> omega

end TcpEffect

import AddressOctets
import DatagramsInterface.Effect.LeadingNone
import FictionetLayerTcp
import RfcFormTcpReading
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact

/-! # The fields of the datagram an owed reply asks for -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersReset

/-- Exact field projection of `send_of_owed o len` for any `len.val ≤ 4294967295`. -/
theorem send_of_owed_fields (o : Owed) (len : Usize) (hlen : len.val ≤ 4294967295)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (h : send_of_owed o len = ok rq) :
    tcpToAddr rq.source = (match o.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv) ∧
    tcpToAddr rq.destination = (match o.ends.network with
      | .V4 _ r => AddressesRoutes.Address.v4 r.bv
      | .V6 _ r => AddressesRoutes.Address.v6 r.bv) ∧
    rq.protocol = 6#u8 ∧
    rq.options.len = 0#u8 ∧
    rq.tos = o.tos ∧
    rq.hop_limit = o.hop_limit ∧
    rq.df_mode = .Want ∧
    rq.payload.val = len.val := by
  simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq] at h
  have hlen_ok : ∃ len32 : U32,
      fictionet_interface_datagrams.length len = ok len32 ∧ len32.val = len.val := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, bind_ok]
    have h32 : core.num.U32.MAX.val = 4294967295 := rfl
    have hlt_u32 : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [h32]; change 4294967295 < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    have hmax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val = 4294967295 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt_u32, h32]
    split
    · exfalso; rename_i hlt
      have hgt : (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val < len.val := hlt
      omega
    · refine ⟨UScalar.cast UScalarTy.U32 len, rfl, ?_⟩
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change len.val < 2 ^ 32; omega)
  obtain ⟨len32, hlen32, hlen32_v⟩ := hlen_ok
  cases hn : o.ends.network with
  | V4 l r =>
    rw [hn, TcpLayerHost.addresses_of_v4, bind_ok] at h
    simp only [uncurry_apply_pair, hlen32, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨tcpToAddr_v4_be l, tcpToAddr_v4_be r, by rewrite [PROTOCOL_eq]; rfl,
      DatagramsEffect.none_len, rfl, rfl, rfl, hlen32_v⟩
  | V6 l r =>
    rw [hn, TcpLayerHost.addresses_of_v6, bind_ok] at h
    simp only [uncurry_apply_pair, hlen32, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨tcpToAddr_v6_be l, tcpToAddr_v6_be r, by rewrite [PROTOCOL_eq]; rfl,
      DatagramsEffect.none_len, rfl, rfl, rfl, hlen32_v⟩

end TcpLayerTopTimersReset

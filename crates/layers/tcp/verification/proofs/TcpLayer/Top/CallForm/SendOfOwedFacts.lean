import AddressOctets
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import LayerDeferred
import TcpSegmentRfc.Constants

/-! # The send request for an owed reply

`send_of_owed_facts`: `send_of_owed` returns a request from the reply's local address to
its remote address, with protocol `6` and the reply's length as payload. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

theorem send_of_owed_facts (o : Owed) :
    ∃ rq, send_of_owed o (owedLen o) = ok rq ∧
      (toAddrN rq.source) = localAddrOf o.ends.network ∧
      (toAddrN rq.destination) = remoteAddrOf o.ends.network ∧
      rq.protocol = 6#u8 ∧
      rq.tos = o.tos ∧
      rq.payload.val = (owedLen o).val := by
  let p32 : U32 := if o.ts_present then 32#u32 else 20#u32
  have hp32_val : p32.val = (owedLen o).val := by
    cases hts : o.ts_present <;> simp [p32, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN_eq]
  have hlen : fictionet_interface_datagrams.length (owedLen o) = ok p32 := by
    unfold fictionet_interface_datagrams.length
    have h32 : (core.num.U32.MAX : U32).val = 4294967295 := by decide
    have hle40 : (owedLen o).val ≤ 40 := by
      cases hts : o.ts_present <;> simp [owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN_eq]
    have hle : ¬ (owedLen o) > UScalar.cast .Usize core.num.U32.MAX := by
      intro hgt
      have h1 : (UScalar.cast .Usize core.num.U32.MAX).val < (owedLen o).val := hgt
      have h2 : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
        rw [UScalar.cast_val_eq, h32]
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    simp only [lift, bind_ok, hle, ↓reduceIte, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hp32_val]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  cases hnet : o.ends.network with
  | V4 l r =>
    refine ⟨{ source := .V4 (core.num.U32.to_be_bytes l)
              destination := .V4 (core.num.U32.to_be_bytes r)
              protocol := PROTOCOL
              tos := o.tos
              hop_limit := o.hop_limit
              df_mode := .Want
              options := fictionet_interface_datagrams.Leading.NONE
              payload := p32
              receiver_limit := none
              initializing := false }, ?_, ?_, ?_, by simp [PROTOCOL_eq], rfl, hp32_val⟩
    · simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq]
      simp only [hnet, TcpLayerHost.addresses_of_v4, hlen, bind_ok, uncurry]
    · simp [localAddrOf, AddressOctets.u32_from_to]
    · simp [remoteAddrOf, AddressOctets.u32_from_to]
  | V6 l r =>
    refine ⟨{ source := .V6 (core.num.U128.to_be_bytes l)
              destination := .V6 (core.num.U128.to_be_bytes r)
              protocol := PROTOCOL
              tos := o.tos
              hop_limit := o.hop_limit
              df_mode := .Want
              options := fictionet_interface_datagrams.Leading.NONE
              payload := p32
              receiver_limit := none
              initializing := false }, ?_, ?_, ?_, by simp [PROTOCOL_eq], rfl, hp32_val⟩
    · simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq]
      simp only [hnet, TcpLayerHost.addresses_of_v6, hlen, bind_ok, uncurry]
    · simp [localAddrOf, AddressOctets.u128_from_to]
    · simp [remoteAddrOf, AddressOctets.u128_from_to]

end TcpLayerTop

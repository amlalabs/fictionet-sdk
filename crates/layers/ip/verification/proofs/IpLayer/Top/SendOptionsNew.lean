import DatagramsInterface.Effect.Options4Padded
import IpLayer.Top.OptionsSendable

/-! # `Ipv4Options::new`

It answers options with the octets it is given, padded, exactly when a datagram may carry them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip.Host.Whole DatagramsEffect IpLayerWire IpLayerOptions

set_option autoImplicit false

namespace IpLayer

theorem sendOptions_new (octets : Slice U8) : options4.SendOptions.new octets ⦃ r => match r with
    | .Ok options => options.count.len = options.options.len ∧
        options.options.octets.val.take options.options.len.val = padded octets.val ∧
        (padded octets.val).length = options.options.len.val ∧ octets.val.length ≤ 40 ∧
        OptionsSendable (wire (padded octets.val))
    | .Err .TooLong => 40 < octets.val.length
    | .Err .Invalid => octets.val.length ≤ 40 ∧ ¬ OptionsSendable (wire (padded octets.val))
    | .Err .NoRoomForTime => octets.val.length ≤ 40 ∧ ¬ OptionsSendable (wire (padded octets.val)) ∧
        TimeWithoutRoom (wire (padded octets.val)) ⦄ := by
  unfold options4.SendOptions.new
  obtain ⟨r, ran, answer⟩ := ok_of_spec (Options4.padded_spec octets)
  rw [ran, bind_ok]
  match r, answer with
  | none, long => simpa using long
  | some (held, count), ⟨short, counts, size, is⟩ =>
    have words := padded_length octets.val
    obtain ⟨s, ran, view⟩ := ok_of_spec (Options4.bytes_spec held (by omega))
    rw [is] at view
    simp only [uncurry_apply_pair, ran, bind_ok]
    obtain ⟨r, ran, answer⟩ := ok_of_spec (IpEffect.header_of_spec s (Array.repeat 4#usize 0#u8) 0#u64 (by rw [view]; scalar_tac))
    rw [ran, bind_ok]
    rw [view] at answer
    match r, answer with
    | .Ok _, ⟨_, ok, _, _, _, origin⟩ =>
      rw [WP.spec_ok]
      exact ⟨counts, is, size.symm, short, optionsSendable_of ok (origin.room ok) (by simp; omega) (by simp; omega)⟩
    | .Err .TooLong, long => omega
    | .Err .Invalid, ⟨_, bad⟩ =>
      rw [WP.spec_ok]
      exact ⟨short, fun sendable => bad (of_sendable sendable).2.1⟩
    | .Err .NoRoomForTime, ⟨_, ok, full⟩ =>
      rw [WP.spec_ok]
      exact ⟨short, fun sendable => (of_sendable sendable).2.2 full, full.time ok⟩

end IpLayer

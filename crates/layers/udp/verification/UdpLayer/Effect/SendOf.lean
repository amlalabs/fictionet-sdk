import FictionetLayerUdp.Groups.send_of
import DatagramsInterface.Effect.Length
import Library

/-! # Effect of `send_of`

What UDP asks of IP for a queued datagram: the addresses it is given, the
octet count of the UDP datagram, and the type of service, hop limit and
fragmentation choice of the queued entry. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `send_of` returns a request. -/
theorem send_of_returns (l r : fictionet_core.addresses.Address) (e : Entry) (len : Usize)
    (init : Bool) : ∃ req, send_of l r e len init = ok req := by
  obtain ⟨n, count, -⟩ := DatagramsEffect.length_val len
  unfold send_of
  cases e <;> simp [count]

/-- Every request names the addresses `send_of` was given. -/
theorem send_of_addresses {l r : fictionet_core.addresses.Address} {e : Entry} {len : Usize}
    {init : Bool} {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : send_of l r e len init = ok req) : req.source = l ∧ req.destination = r := by
  obtain ⟨n, count, -⟩ := DatagramsEffect.length_val len
  unfold send_of at run
  cases e <;> simp only [count, bind_ok, Result.ok.injEq] at run <;> subst run <;> exact ⟨rfl, rfl⟩

/-- The request for an entry queued to send: `len`'s octet count, whatever the
addresses and the entry's options. -/
theorem send_of_outbound (len : Usize) :
    ∃ n : U32, n.val = min len.val 4294967295 ∧
      ∀ (l r : fictionet_core.addresses.Address) (port : U16) (check : SourceCheck) (tos : U8)
        (hop : Option U8) (df : fictionet_interface_datagrams.DfMode) (init : Bool),
        send_of l r (.Outbound port check tos hop df) len init =
          ok { source := l, destination := r, protocol := PROTOCOL, tos := tos, hop_limit := hop,
               df_mode := df, options := (), payload := n, receiver_limit := none,
               initializing := init } := by
  obtain ⟨n, count, value⟩ := DatagramsEffect.length_val len
  refine ⟨n, value, fun l r port check tos hop df init => ?_⟩
  unfold send_of
  simp only [count, bind_ok]

/-- Every request `send_of` makes asks for no receiver limit and UDP's protocol number. -/
theorem send_of_fixed {l r : fictionet_core.addresses.Address} {e : Entry} {len : Usize}
    {init : Bool} {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : send_of l r e len init = ok req) :
    req.receiver_limit = none ∧ req.protocol = PROTOCOL := by
  obtain ⟨n, count, -⟩ := DatagramsEffect.length_val len
  unfold send_of at run
  cases e <;> simp only [count, bind_ok, Result.ok.injEq] at run <;> subst run <;>
    exact ⟨rfl, rfl⟩

/-- Every request asks IP for the octets of `len`, up to the largest `u32`. -/
theorem send_of_payload {l r : fictionet_core.addresses.Address} {e : Entry} {len : Usize}
    {init : Bool} {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : send_of l r e len init = ok req) : req.payload.val = min len.val 4294967295 := by
  obtain ⟨n, count, value⟩ := DatagramsEffect.length_val len
  unfold send_of at run
  cases e <;> simp only [count, bind_ok, Result.ok.injEq] at run <;> subst run <;> exact value

end UdpEffect

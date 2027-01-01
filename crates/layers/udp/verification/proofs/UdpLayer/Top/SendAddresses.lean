import FictionetLayerUdp.Groups.send_of
import DatagramsInterface.Effect.Length
import Library

/-! # The addresses UDP asks IP to send between -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Every request names the addresses `send_of` was given. -/
theorem send_of_addresses {l r : fictionet_core.addresses.Address} {e : Entry} {len : Usize}
    {init : Bool} {req : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (run : send_of l r e len init = ok req) : req.source = l ∧ req.destination = r := by
  obtain ⟨n, count, -⟩ := DatagramsEffect.length_val len
  unfold send_of at run
  cases e <;> simp only [count, bind_ok, Result.ok.injEq] at run <;> subst run <;> exact ⟨rfl, rfl⟩

end UdpEffect

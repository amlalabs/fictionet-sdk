import DatagramsInterface.Effect.Length
import FictionetLayerIp.Groups.Ip_max_sizes6
import IpLayer.Effect.Constants
import IpLayer.Effect.PayloadMax6
import Library

/-! # `Ip::max_sizes6`: the sizes for an IPv6 destination -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The IPv6 receive limit is the data one reassembly slot holds, or the payload the link carries whole
when that is more, at most 65,535 octets. The send limit is that payload, or less where the path of
`destination` has a smaller MTU on record. -/
theorem max_sizes6_native (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6) (view : Pmtu6View mem s.host entries)
    (destination : U128) :
    let count := s.host.path_mtu_entries.2.val
    let entry := slot (entries.val.take count) (destination.val % count)
    ∃ sizes : U32 × U32, Ip.max_sizes6 mem s destination = ok sizes ∧
      sizes.1.val = min (max s.reasm.data_max.val s.host.payload_max.2.val) 65535 ∧
      sizes.2.val = if holds6Spec entry s.host.now s.host.config.path_mtu_expiry_ms.2
        then min (entry.mtu.val - 40) s.host.payload_max.2.val
        else s.host.payload_max.2.val := by
  obtain ⟨send, sends, limit⟩ := payload_max6_native mem s.host entries view destination
  obtain ⟨reassembly, readData, data⟩ := DatagramsEffect.length_val s.reasm.data_max
  rcases payload : s.host.payload_max with ⟨other, link⟩
  have most : (UScalar.cast .U32 LENGTH_MAX : U32).val = 65535 := by
    rw [IpEffect.LENGTH_MAX_eq]
    exact (UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt (by decide))
  unfold Ip.max_sizes6
  rw [payload]
  simp only [Std.uncurry_apply_pair, readData, bind_ok, lift, sends]
  generalize (UScalar.cast .U32 LENGTH_MAX : U32) = cap at most
  split <;> simp only [bind_ok] <;> split <;> simp only [bind_ok] <;>
    exact ⟨_, rfl, by scalar_tac, by rw [limit, payload]⟩

end IpLayerPmtu

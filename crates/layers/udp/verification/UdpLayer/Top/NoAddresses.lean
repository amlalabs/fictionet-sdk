import UdpLayer.Effect.AnyGroup

/-! # The empty address lists a host starts with -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- `Addresses::NONE` reads as two lists with no group address in them, and `any_ip` off. -/
theorem no_addresses_read :
    ∃ lists, UdpEffect.ReadsAs
        (memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList (Array.Insts.CoreConvertAsRefSlice U32 4#usize)
          (Array.Insts.CoreConvertAsRefSlice U128 4#usize))
        memory.AddressesArrayU324ArrayU1284.NONE lists ∧
      UdpEffect.anyGroupOf lists = false ∧ lists.any_ip = false := by
  refine ⟨⟨memory.AddressesArrayU324ArrayU1284.NONE.v4.to_slice, memory.AddressesArrayU324ArrayU1284.NONE.v6.to_slice,
    false⟩, ⟨rfl, rfl, ?_⟩, ?_, rfl⟩
  · change memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
      (Array.Insts.CoreConvertAsRefSlice U32 4#usize) (Array.Insts.CoreConvertAsRefSlice U128 4#usize)
      memory.AddressesArrayU324ArrayU1284.NONE = ok false
    unfold memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
      memory.AddressesArrayU324ArrayU1284.NONE
    rfl
  · unfold UdpEffect.anyGroupOf memory.AddressesArrayU324ArrayU1284.NONE
    simp [Array.val_to_slice, Array.repeat_val, UdpEffect.isGroup4, UdpEffect.isGroup6]
    decide

end UdpLayerSim

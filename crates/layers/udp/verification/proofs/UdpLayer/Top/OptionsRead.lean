import UdpLayer.Effect.OptionsIn

/-! # The IP options of an arrival, as `rfc/udp` reads them -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerTop

/-- They are the options of the arrival that `rfc/udp` reads in `d`. -/
theorem options_in_spec (d : Datagram (Slice U8)) :
    ∃ o : Slice U8, UdpEffect.options_in d = ok o ∧ o.val.map (fun b => (⟨b.bv⟩ : UInt8)) = Udp.Host.udpOptionsOf d := by
  refine ⟨_, UdpEffect.options_in_eq d, ?_⟩
  rw [DatagramsInterface.withinSlice_val]
  simp only [CodecMeaning.usize_sat_sub_val, U8.cast_Usize_val_eq, U16.cast_Usize_val_eq, U32.cast_Usize_val_eq]
  unfold Udp.Host.udpOptionsOf
  dsimp only
  split <;> rfl

/-- The datagram of a header that no octet stands behind has none. -/
theorem options_none {d : Datagram (Slice U8)} (none_ : d.start.val - d.options_apart.val ≤ d.options_start.val) :
    Udp.Host.udpOptionsOf d = [] := by
  unfold Udp.Host.udpOptionsOf
  dsimp only
  split
  · simp [List.slice, Nat.sub_eq_zero_of_le none_, Udp.Host.udpOcts]
  · rfl

end UdpLayerTop

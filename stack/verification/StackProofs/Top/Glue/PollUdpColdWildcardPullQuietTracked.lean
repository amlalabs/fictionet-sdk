import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect
import StackProofs.Top.Glue.PollUdpColdWildcardPop

/-! # Whether a cold wildcard may go from the interface's address -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPullTracked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private theorem from_be_zero4 : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide

private theorem from_be_zero6 : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide

/-- Native `source_ok` on a family-zero source is the fallback check. -/
theorem coldWildcard_source_ok {fam : ColdWildcardFamily} {remote : addresses.Address}
    (family : coldWildcardFamilyMatches fam remote) (s4 : U32) (s6 : U128) :
    source_ok (coldWildcardZeroAddr fam) remote s4 s6 = ok (coldWildcardFallbackOk fam s4 s6) := by
  cases fam with
  | v4 =>
    obtain ⟨o, rfl, _⟩ := family
    unfold source_ok coldWildcardZeroAddr coldWildcardFallbackOk
    by_cases z : s4 = 0#u32 <;> simp [lift, from_be_zero4, UdpEffect.group4_eq, z]
  | v6 =>
    obtain ⟨o, rfl, _⟩ := family
    unfold source_ok coldWildcardZeroAddr coldWildcardFallbackOk
    by_cases z : s6 = 0#u128 <;> simp [lift, from_be_zero6, UdpEffect.group6_eq, z]

end ColdWildcardPullTracked

end StackGlue.Poll

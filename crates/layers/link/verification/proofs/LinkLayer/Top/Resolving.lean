import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Inv.State.Memory
import Library

/-! # Link's IPv6 resolution query names the next hop asked for, and leaves the link alone -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The query always answers. An address it answers is the request's own IPv6 next hop, and is not zero. -/
theorem resolving_v6_answers (s : lm.State) (request : fictionet_interface_packets.Frame U32) :
    ∃ answer,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
        ok (answer, s) ∧
      ∀ token, answer = some token → token ≠ 0#u128 ∧
        ∃ octets, request.next_hop = .V6 octets ∧ core.num.U128.from_be_bytes octets = token := by
  obtain ⟨answer, run, names⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨answer, run, fun token is => ?_⟩
  obtain ⟨octets, _, _, hop, _, _, _, _, _, _, same, nonzero⟩ := names token is
  exact ⟨nonzero, octets, hop, same⟩

/-- Querying an in-progress IPv6 resolution leaves the link unchanged. -/
theorem resolving_v6_same {s s' : lm.State} {request : fictionet_interface_packets.Frame U32}
    {answer : Option U128}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
      ok (answer, s')) :
    s' = s := by
  obtain ⟨_, read, _⟩ := resolving_v6_answers s request
  exact (Library.ok_pair_inj (run.symm.trans read)).2

end LinkLayerTop

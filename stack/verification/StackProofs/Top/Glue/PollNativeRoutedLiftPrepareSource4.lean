import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollNativeOrderedExpireSpec

/-! Native source selection for a routed IPv4 reply with exact ordered lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerSend IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Ordered static-route specification of `v4.source_for_error4` on `IpNativeRoutedInv`. -/
theorem native_v4_source_for_error4_ordered_routed {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst) :
    ∃ from_, v4.source_for_error4 (ipMem R MB) s.host dst src = ok from_ ∧
      IsLocal4 e4 from_ ∧
      (Host.next_hop4_for_at (ipMem R MB) s.host from_ src 0#u8 s.host.now = ok none →
        ∀ e ∈ e4, ∃ sel, OrderedRoute4Match r4 src.bv s.host.now.val sel ∧
          hop4WithStatic c e4 (redirOf s.host) sel e.address src 0#u8 = none) := by
  obtain ⟨from_, selected, run, localSource, _, ordered, allNone⟩ :=
    native_v4_source_for_error4_ordered_of_addr4_lookup hinv.addr4 dst src hloc_d
      (fun origin held => ipNativeRouted_next_hop4_at_ordered_lookup hinv origin src 0#u8 s.host.now
        (own_source4_of_held hinv.addr4 held))
  exact ⟨from_, run, localSource, fun noneForSource address member =>
    ⟨selected, ordered, allNone noneForSource address member⟩⟩

end StackGlue.Poll

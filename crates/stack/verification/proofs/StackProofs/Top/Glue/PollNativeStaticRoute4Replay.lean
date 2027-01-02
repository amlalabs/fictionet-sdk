import StackProofs.Top.Glue.PollEntryIpNativeMinMtu
import StackProofs.Top.Glue.PollEntryIpConfiguredState
import StackProofs.Top.Glue.PollEntryIpSettingEvents
import StackProofs.Top.Glue.PollEntryIpEvolvedState
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.Host.StaticRouteSelection
import StackProofs.Top.Glue.PollAnyIpSender4Native
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import IpLayer.Top.Routed.PathsHop

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerWire IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Under the native invariant, the exact IPv4 table-scan return satisfies
longest-prefix routing at the clock and destination passed to the scan.
The next-hop operation uses that same selection with Redirect precedence. -/
theorem ipNative_next_hop4_at_exact_static_lookup
    {s : StackDriven.IpState im} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {now : U64} {src dst : U32} {tos : U8} {selected hop : Option U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now = ok selected)
    (lookup : Host.next_hop4_for_at (ipMem im) s.host src dst tos now = ok hop) :
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (selected.map UScalar.bv) ∧
      hop = if (ipAdmissionView s.host).takes4 src && takenDirect4 e4 src dst then some dst
        else hop4Routed c e4 s.host.redirect4_router (redirOf s.host) selected src dst tos := by
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨gateway, actualTable, longest, spec⟩ := next_hop4_for_at_static_taken_spec
    (ipMem im) s.host addrs s.host.routes4.to_slice read bound rfl src dst tos now
    (inv.sender_reads.1.takes4_run src)
  obtain rfl := Library.ok_inj (actualTable.symm.trans table)
  rw [Array.val_to_slice] at longest
  replace longest := longest4_tried (ip := s) longest
  rw [inv.routes4_tried] at longest
  obtain ⟨result, ran, hopEq⟩ := ok_of_spec spec
  obtain rfl := Library.ok_inj (ran.symm.trans lookup)
  rw [inv.cfgEq, entries] at hopEq
  exact ⟨longest, hopEq⟩

#print axioms ipNative_next_hop4_at_exact_static_lookup
end StackGlue.Poll

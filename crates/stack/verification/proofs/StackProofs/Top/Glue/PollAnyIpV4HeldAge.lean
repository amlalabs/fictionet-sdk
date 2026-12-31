import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4GatherHelpers

/-! The model of a held IPv4 datagram can be aged to the host's clock: the datagram stays held. The
events of an address taken in name that clock. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {s : StackDriven.IpState im} {q : Whole.State}

theorem V4HeldRouted.age (held : V4HeldRouted c e4 e6 r4 r6 g4 g6 s q) (after : q.aged ≤ s.host.now.val) :
    ∃ keep4 keep6 qa, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age s.host.now.val keep4 keep6) qa ∧
      Nonempty (V4HeldRouted c e4 e6 r4 r6 g4 g6 s qa) ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := s.host.now.val } := by
  obtain ⟨free, released⟩ := reasm_release_spec (ipMem im) held.rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ held.k))) held.idx held.k held.heldInv
  have inv := held.invAfterRelease free released.inv released.count_eq released.data_max_eq released.holding_count
  obtain ⟨keep4, keep6, rest, step, agedInv, shape⟩ := inv.age_step s.host.now.val after (Nat.le_refl _)
  refine ⟨keep4, keep6,
    { q with pmtu4 := rest.pmtu4, paths := { q.paths with paths := rest.paths.paths }, aged := s.host.now.val },
    ?_, ⟨{ held with invAfterRelease := ?_ }⟩, rfl⟩
  · obtain ⟨dropped4, dropped6, same⟩ := step
    refine ⟨dropped4, dropped6, ?_⟩
    have pmtu := congrArg Whole.State.pmtu4 same
    have paths := congrArg Whole.State.paths same
    dsimp only at pmtu paths
    rw [pmtu, paths]
  · intro other otherInv count data holding
    rw [shape] at agedInv
    exact agedInv.with_reasm_eq other _ otherInv (count.trans released.count_eq.symm)
      (data.trans released.data_max_eq.symm)
      (by show other.holding = free.holding; rw [holding, released.holding_count, count, released.count_eq])
      agedInv.sound agedInv.v4Live agedInv.waits

#print axioms V4HeldRouted.age

end StackGlue.Poll

import StackProofs.Top.Glue.PollConfiguredBundlePacks
import LinkLayer.Lemmas.Arp.Hint.Entry
import LinkLayer.Lemmas.Arp.Hint.Header

/-! # Link's relation after `send_to` and `wrap_resolved`

The Stack resolves the destination with `send_to` and writes the header later
with `wrap_resolved`. Together they are one SEND of Link's `header` and `wrap`,
so a reached Link relation keeps its log and gains that SEND and its frame.
The packet may come from any transport. The two calls agree with `wrap` when
the neighbour hint matches its row (`LinkCoherent`), as in every reached Link
state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open Machines Machines.Calls
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Link's layer `wrap` is `wrap_resolved` when the state still resolves the
request to that address. -/
private theorem wrap_eq_resolved (link : StackDriven.LinkState) (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (mac : Std.Array U8 6#usize) (out : Slice U8)
    (medium : link.medium = .Ethernet)
    (chosen : Link.destination_for_send linkMem link rq.next_hop = ok (some mac, link)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap linkMem link now rq out =
      Link.wrap_resolved linkMem link now rq mac out := by
  have same : { link with medium := .Ethernet } = link := by rw [← medium]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp only [medium, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same, chosen]

/-- The relation after both native calls, with the packet taken from IP and the
frame, padded to 60 octets, handed to the device. -/
theorem LinkBundlePack.send_to_wrap_resolved {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E)
    {link planned next : StackDriven.LinkState} {log : List E} {history : List PollLinkEv}
    (rel : pack.Rel₁ link log history) (medium : link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent link)
    {rq : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    (sendTo : Link.send_to linkMem link rq = ok (.Now mac, planned))
    {now : U64} {framed wire : Slice U8} (room : 14 ≤ framed.length)
    (size : framed.length - 14 = rq.bytes.val)
    (wrap : Link.wrap_resolved linkMem planned now rq mac framed = ok (next, wire)) :
    ∃ es, pack.Rel₁ next (log ++ es) (history ++ [.above (.unit rq (framed.val.drop 14)),
        .down (.unit () (pad 60 wire.val))]) ∧
      pack.r₁.At (pack.r₁.clock log now) es ∧
      OnTime pack.r₁ log es (pack.r₁.clock log now) (pack.r₁.clock log now) ∧
      LinkLayerArp.LinkCoherent next := by
  have ready := LinkLayerArp.ethernet_send_to_prepared medium sendTo
  obtain ⟨header, chosen, same⟩ := LinkLayerArp.ethernet_header_destination coherent medium ready
  have first := (LinkEffect.send_to_header_now linkMem link planned rq HEADER MIN_FRAME mac ready).2
  obtain ⟨answer, prepared, ran, _, _, now_, _⟩ := pack.m₁.header rq rel
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem link rq = _ at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (first.symm.trans ran)
  have fourteen : HEADER.val = 14 := by simp [HEADER]
  have sixty : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  obtain ⟨_, _, wraps, _⟩ := now_ _ rfl
  obtain ⟨reached, out, es, wrapped, _, _, _, live, timed, ordered⟩ :=
    wraps now framed (by change HEADER.val ≤ _; omega)
      (by change framed.length - HEADER.val = _; rw [fourteen]; exact size)
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap linkMem planned now rq framed = _
    at wrapped
  rw [wrap_eq_resolved planned now rq mac framed same chosen, wrap] at wrapped
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj wrapped
  refine ⟨es, ?_, timed, ordered, ?_⟩
  · simpa only [fourteen, sixty] using live
  · obtain ⟨_, again, _, _, kept⟩ := LinkLayerArp.header_from_run_stable link rq coherent _
      ((LinkEffect.header_effect linkMem link rq _).mp (LinkEffect.header_answer_of_ok linkMem link planned rq _ first))
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (first.symm.trans again)
    exact LinkLayerArp.wrap_resolved_preserves_coherent kept wrap

#print axioms LinkBundlePack.send_to_wrap_resolved

end StackGlue.Poll

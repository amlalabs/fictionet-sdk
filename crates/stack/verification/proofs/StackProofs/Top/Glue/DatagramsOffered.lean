import StackProofs.Top.Glue.PollPublicPollJoinUdpPrepare
import UdpLayer.Top.Returns
import StackProofs.Top.Glue.PollPublicReachedSettingsRows
import UdpLayer.Effect.Resolved
import UdpLayer.Top.PutOffPulled

/-! # What UDP offers in a reached state

`PublicUdpReached.offers`: the table has a socket, UDP offers the oldest datagram of a row that is not put off, and it asks
IP for the source that the datagram names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_core.addresses fictionet_stack
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {ss : p.Sockets} {m : PublicModel p} {now : U64}

local notation "udpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

theorem PublicUdpReached.offers (reached : PublicUdpReached p ss m) (timed : Timed udpMem ss.udp.udp) {header host}
    (prepare : (udpLayer udpMem).prepare ss.udp.udp now = ok (some header, host)) :
    ss.udp.count ≠ 0#usize ∧ ∃ source destination tos, Offers udpMem now source destination tos host ∧
      header.requested.destination = destination ∧ header.requested.tos = tos ∧
      (∀ a : U32, source = .V4 (core.num.U32.to_be_bytes a) → a ≠ 0#u32 → header.requested.source = source) ∧
      ∀ a : U128, source = .V6 (core.num.U128.to_be_bytes a) → a ≠ 0#u128 → header.requested.source = source := by
  have laws := udpRowsOkOfLawful p.storage.udpLayer.rows
  obtain ⟨_, _, state, -⟩ := reached.aligned
  obtain ⟨-, -, -, -, -, -, state'⟩ := state.prepare_front laws prepare
  obtain ⟨m', source, initializing, offers, sourced, asked⟩ :=
    prepare_offers laws state'.body.reads timed prepare
  obtain ⟨from_, to_, octet⟩ := send_of_asks asked
  refine ⟨fun zero => ?_, _, _, _, offers, to_, octet, fun a named some_ => from_.trans ?_,
    fun a named some_ => from_.trans ?_⟩
  · obtain ⟨sock, _, _, _, _, row, view, next, -⟩ := offers.asks
    have table := reached.carrier.table
    have empty := ((prepare_aged p.storage.udpLayer.rows prepare).1.rows.txMonotone p.storage.udpLayer.rows).2 _ sock row fun old before =>
      table.physically_empty_of_zero_count zero _ old (udp_row_inside p.storage.udpLayer.rows table.rowCount before) before
    have none_ := view.len.symm.trans (congrArg _ empty)
    have below := (List.getElem?_eq_some_iff.1 next).1
    exact absurd (none_ ▸ below) (Nat.not_lt_zero _)
  · split at sourced
    · exact sourced
    · rw [named, UdpEffect.resolved_specified4 _ _ (by rwa [AddressOctets.u32_from_to])] at sourced
      exact (Library.ok_inj sourced).symm.trans named.symm
  · split at sourced
    · exact sourced
    · rw [named, UdpEffect.resolved_specified6 _ _ (by rwa [AddressOctets.u128_from_to])] at sourced
      exact (Library.ok_inj sourced).symm.trans named.symm

#print axioms PublicUdpReached.offers

end StackGlue.Poll

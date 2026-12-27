import StackProofs.Top.Glue.PollPublicPollJoinUdpPrepare
import StackProofs.Top.Glue.PollPublicPollJoinUdpReturns
import StackProofs.Top.Glue.PollPublicReachedSettingsRows
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill
import UdpLayer.Effect.Resolved
import UdpLayer.Top.PutOffPulled

/-! # What UDP offers in a reached state

`PublicUdpReached.offers`: the table has a socket, UDP offers the first datagram of a row that is not put off, and it asks
IP for the source that the datagram names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_core.addresses fictionet_stack
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {ss : p.Sockets} {m : PublicModel p} {now : U64}

local notation "udpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- While no error waits, no lookup of the first datagram of a row has failed. -/
private theorem failures_told {c₀ facts₀ n} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {l h q tagged entries lookups refusal}
    (state : PublicSourceState udpMem c₀ facts₀ n u l h q tagged entries lookups refusal) : FailuresTold udpMem u := by
  intro quiet i sock row busy failed
  have head := state.body.heads i sock (udp_row_inside p.storage.udpLayer.rows state.body.count row) row busy
  split at head
  · obtain ⟨hop, is⟩ := ColdWildcardLookup.native_failed (head.symm.trans failed)
    exact state.lookupSound quiet i hop is
  · obtain ⟨packet, first, matched⟩ := head
    have errors : q.res.udp.errors = [] := by
      have report := state.body.report
      unfold PublicSourceReport at report
      split at report
      · rwa [quiet] at report
      · exact report.2.2.1
    obtain ⟨entry, inside, is⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? first)
    split at is <;> cases is
    have none_ := state.slotSound quiet errors entry.2 (state.body.queueMap ▸ List.mem_map_of_mem inside)
    rw [failed] at matched
    generalize entry.2.resolution = resolution at matched none_
    cases matched
    cases none_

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
    prepare_offers laws state'.body.reads timed (failures_told state') prepare
  obtain ⟨from_, to_, octet⟩ := send_of_asks asked
  refine ⟨fun zero => ?_, _, _, _, offers, to_, octet, fun a named some_ => from_.trans ?_,
    fun a named some_ => from_.trans ?_⟩
  · obtain ⟨sock, row, -, -, _, _, _, _, view, -⟩ := offers.asks
    have table := reached.carrier.table
    have empty := (udp_prepare_txMonotone p.storage.udpLayer.rows ⟨_, table.rowCount⟩ prepare).2 _ sock row fun old before =>
      table.physically_empty_of_zero_count zero _ old (udp_row_inside p.storage.udpLayer.rows table.rowCount before) before
    exact absurd (view.len.symm.trans (congrArg _ empty)) (by simp)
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

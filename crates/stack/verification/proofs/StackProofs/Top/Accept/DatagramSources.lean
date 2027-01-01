import StackProofs.Top.Accept.UdpSendRefused
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEnds

/-! # Source addresses of accepted datagrams -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open UdpLayerSim UdpLayerTop UdpLayerRfc

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem}

/-- A public send queues a datagram from the family of its destination. Only one to 255.255.255.255 has no address of its
own: 0.0.0.0 "MUST NOT be sent, except as a source address as part of an initialization procedure" (RFC 1122 3.2.1.3 (a)). -/
def DatagramSources (items : List UdpItem) : Prop :=
  ∀ d ∈ acceptedIn items, isV6 d.source = isV6 d.to_.remote.address ∧
    (Unspecified d.source → d.to_.remote.address = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX))

/-- So it is for the oldest datagram that waits in a slot. -/
theorem DatagramSources.head {r : Records} (sources : DatagramSources r.udpLog) {slot : Usize} {x : Nat × Datagram}
    {others : List (Nat × Datagram)} (head : waiting r slot = x :: others) :
    isV6 x.2.source = isV6 x.2.to_.remote.address ∧
      (Unspecified x.2.source → x.2.to_.remote.address = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX)) := by
  have member : x ∈ waiting r slot := head.symm ▸ List.mem_cons_self
  obtain ⟨_, indexed, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  exact sources _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp indexed))

private theorem limited_of_unspecified {loc dst : addresses.Address} {check : SourceCheck} {bootstrap : Bootstrap}
    (goes : udpMayGo before.ifaceState.stack bootstrap dst (loc, check) = ok true)
    (zero : Unspecified loc) : dst = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX) := by
  rcases udpMayGo_held goes with plain | held
  · have boots := udpMayGo_boots goes plain
    cases bootstrap <;> cases loc <;> cases dst <;>
      simp only [bootSendOf, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at boots
    exact congrArg _ (AddressOctets.u32_from_be_bytes_inj _ _ (boots.2.trans (AddressOctets.u32_from_to _).symm))
  · simp [udpStackHolds, unspecified_iff.mp zero] at held

private theorem receipt_sources {table : p.UdpTable} {receipt : UdpPushReceipt before table} {sent : PublicUdpSend}
    (sends : receipt.Sends before sent) :
    isV6 (datagramOf sent).source = isV6 (datagramOf sent).to_.remote.address ∧ (Unspecified (datagramOf sent).source →
      (datagramOf sent).to_.remote.address = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX)) := by
  cases sends with
  | @slice handle data to_ _ slot row entry loc check ran input _ =>
    have found := input.source
    have family := (sameFamily_iff.mp (udpSplitEnds_source found).2.2.1)
    cases udpSockets_send_slice_call p.storage.udpLayer p.storage.udpEntries ran with
    | queued selected found' goes _ _ _ rows =>
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (input.rowOf.symm.trans selected.selected))
      cases Library.ok_inj (input.rowAt.symm.trans rows.read)
      obtain ⟨_, read, here⟩ := input.entryAt
      obtain ⟨_, read', here'⟩ := selected.read
      cases Library.ok_inj (read.symm.trans read')
      cases Option.some.inj (here.symm.trans here')
      cases Library.ok_inj (found.symm.trans (udpSendEnds_taken found'))
      exact ⟨family, limited_of_unspecified goes⟩
  | written _ _ _ _ found goes _ =>
    have family := sameFamily_iff.mp (udpSplitEnds_source (udpSendEnds_taken found)).2.2.1
    exact ⟨family, limited_of_unspecified goes⟩

private theorem ran_no_send (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem) :
    (PublicObservation.udps (udpRanSeen (p := p) run items)).sends = [] := by
  rw [(udpRan_seen_udp run items).2]
  exact publicLayerLog_sends items

private theorem accepted_sources {call : PublicCall p before after}
    (saw : call.Saw m next seen) (read : UdpItemsOf (PublicObservation.udps seen) items) :
    DatagramSources items := by
  unfold DatagramSources
  rw [read.accepted_eq]
  suffices shape : ∀ sent ∈ (PublicObservation.udps seen).sends, isV6 (datagramOf sent).source = isV6 (datagramOf sent).to_.remote.address ∧ (Unspecified (datagramOf sent).source →
      (datagramOf sent).to_.remote.address = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX)) by
    intro d inside
    obtain ⟨sent, member, rfl⟩ := List.mem_map.mp inside
    exact shape sent member
  intro sent inside
  cases saw with
  | nothing | receiveLimit => cases inside
  | tcp => rw [tcpRanSeen_udps] at inside; cases inside
  | taken _ _ _ gave tells => rw [(gave.transports tells.kept.transports).noSend] at inside; cases inside
  | poll _ _ _ _ _ kept => rw [kept.noSend] at inside; cases inside
  | udp _ _ record _ =>
    cases record <;> rw [UdpRecord.seen, ran_no_send] at inside <;> cases inside
  | setting _ _ _ _ named => rw [named.quiet.udpSilent.sends] at inside; cases inside
  | made _ _ _ _ made =>
    cases call with
    | bindUdp =>
      obtain ⟨_, _, _, _, _, _, copied, bind, rfl⟩ := made
      obtain ⟨_, run, more, rfl⟩ := bind.udpRan
      rw [PublicObservation.udps_append, PublicUdpLog.sends_append, ran_no_send, copied.2.2.2.2.2.2.sends] at inside
      cases inside
    | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
      cases answer with
      | Err => exact (made : False).elim
      | Ok result =>
        cases result
        obtain ⟨original, receipt, run, added, _, _, events, _, _, rfl⟩ := made
        rw [(udpSendSeen_udp (p := p) run added).2, events.sends] at inside
        obtain rfl := List.mem_singleton.mp inside
        exact receipt_sources receipt
    | _ => exact (made : False).elim

theorem DatagramSources.step {call : PublicCall p before after} {r : Records}
    (old : DatagramSources r.udpLog) (saw : call.Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) :
    DatagramSources (r.udpLog ++ items) := by
  intro d inside
  rw [acceptedIn, List.filterMap_append] at inside
  exact (List.mem_append.mp inside).elim (old d) (accepted_sources saw read d)

end StackAccept

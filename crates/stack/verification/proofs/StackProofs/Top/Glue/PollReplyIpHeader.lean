import StackProofs.Acceptance.OnMemory
import IpLayer.Top.HeaderReady
import IpLayer.Top.HeaderReplay6
import StackProofs.Top.Glue.PollNetworkMost
import StackProofs.Top.Glue.PollRoutesClock
import StackProofs.Top.Glue.PollReturnsUnitCarried
import StackProofs.Top.Glue.PollUntold

/-! # IP's answer when TCP reoffers a reply at the same poll clock -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m n : PublicModel p} {a b : stackOn! p.link p.R p.MB}

/-- Reoffering a short reply at the same route clock leaves IP's answer and its entire header the same. -/
theorem LowerAt.reoffer_short_reply
    (before : LowerAt m a) (after : LowerAt n b)
    (oldTime : IpRoutesNow a) (newTime : IpRoutesNow b) (clock : b.last_now = a.last_now)
    (hops : HopsKept a.ip b.ip) (tests : b.ip.host.six = a.ip.host.six)
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} (short : rq.payload.val ≤ 32)
    (source : match rq.destination with
      | .V4 _ => ∃ s, rq.source = .V4 s ∧ core.num.U32.from_be_bytes s ≠ 0#u32
      | .V6 _ => ∃ s, rq.source = .V6 s ∧ core.num.U128.from_be_bytes s ≠ 0#u128)
    {answer} (first : (ipTakes p.R p.MB).LayerInst.header a.ip rq = ok (answer, a.ip))
    (usable : ∀ why, answer ≠ .Never why) :
    (ipTakes p.R p.MB).LayerInst.header b.ip rq = ok (answer, b.ip) := by
  obtain ⟨_, _, _, _, _, _, oldAt⟩ := before.ip
  obtain ⟨cNew, _, _, _, _, _, newAt⟩ := after.ip
  obtain ⟨v, old⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨w, new, kept⟩ := hops v old
  have oldInv := oldAt.inv.routed
  have newInv := newAt.inv.routed
  have newClock := clock ▸ newTime.2
  have floor := newAt.mtu_eq_base ▸ ipNativeRoutedRuns_floor4 newAt.runsInit
  have first := (header_ready.mp first).1
  refine header_ready.mpr ⟨?_, rfl⟩
  cases answer with
  | Never why => exact (usable why rfl).elim
  | Later =>
    exact newInv.reoffer_later old new oldTime.2 newClock kept tests (oldInv.admission_reads old) first
  | Now hd =>
    obtain ⟨answer, read⟩ := ipNativeUnifiedRel_header_totality rq after.ip
    suffices answer = .Now hd by rwa [this] at read
    cases dest : rq.destination with
    | V4 d =>
      rw [dest] at source
      obtain ⟨s, src, named⟩ := source
      have atLeast : 68 ≤ cNew.mtu.val := by
        have ge := newInv.cfgOk.mtu_ge
        split at ge <;> omega
      have fits : rq.payload.val + 20 ≤ min cNew.mtu.val 552 := by omega
      cases held : v.holds4 (core.num.U32.from_be_bytes s) with
      | false =>
        exact oldInv.reoffer_taken4 newInv old new oldTime.2 newClock kept newAt.aged floor fits
          src dest named held first read
      | true =>
        exact oldInv.reoffer_held4 newInv old new oldTime.2 newClock kept newAt.aged floor fits
          src dest held first read
    | V6 d =>
      rw [dest] at source
      obtain ⟨s, src, named⟩ := source
      obtain ⟨address, holds⟩ := (oldInv.header_now_hop6 old src dest first).2 named
      have view : w.toIpAdmissionView = { v.toIpAdmissionView with
        stored := w.stored, config := { v.config with reassembly_timeout_ms := w.config.reassembly_timeout_ms } } := kept
      have same : w.addresses6 = v.addresses6 := by
        have same := congrArg IpAdmissionView.addresses6 view
        exact same
      have notEmpty : v.addresses6.held ≠ [] := by
        intro empty
        simp [IpAdmissionView.holds6, empty] at holds
      have atLeast := newInv.cfgOk.mtu_ge
      rw [← (newInv.reads6 new).2.1, same, ite_eq_right notEmpty] at atLeast
      exact oldInv.reoffer_ready6 newInv old new oldTime.2 newClock kept newAt.aged floor (by omega)
        src dest first read

#print axioms LowerAt.reoffer_short_reply

end StackGlue.Poll

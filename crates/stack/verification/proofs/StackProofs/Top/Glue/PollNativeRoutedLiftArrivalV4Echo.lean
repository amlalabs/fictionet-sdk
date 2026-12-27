import IpLayer.Top.Routed.Echo4
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeRouter4Hop
import StackProofs.Top.Glue.PollNativeRoutedArrivalV4Redirect
import StackProofs.Top.Glue.PollNativeRoutedLiftPrepareStages

/-! # A whole IPv4 Echo Request to an address of the host, held or taken in

The clock moves before the answer, so the host asks again whether it sends from the address. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native delivery of a validated Echo Request: it waits while a message is owed; or it is
answered from the address asked, to a first hop of the answer's own path; or the route that took
that address in has ended, and nothing is sent. -/
theorem native_v4_deliver_echo_routed
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8)
    (whole : Whole4 (wire p.val))
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link))
    (own : (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = true)
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) :
    let t := max now.val s.host.now.val
    ∃ host state pre host',
      ((s.host.icmp.count.val ≤ s.host.icmp.len.val ∧
          RoutedArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state pre) ∨
        (s.host.icmp.len.val < s.host.icmp.count.val ∧ host = s.host ∧ state = q ∧ pre = [])) ∧
      v4.deliver (ipMem R MB) s.host now h { cast := .Ours, link := link } p = ok (.Done, host') ∧
      ((host' = host ∧ host.icmp.count.val ≤ host.icmp.len.val ∧ LeftOwed (ipMem R MB) s.host now) ∨
        ∃ host1, host1.now.val = t ∧ host1.ident4 = host.ident4 ∧ host'.now = host1.now ∧ redirOf host' = redirOf host ∧
          IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host1 } state ∧
          ((host' = host1 ∧ (ipAdmissionView host1).sends4 h.destination = false) ∨
          ∃ action owe,
            Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
                (selectRoute4 r4 h.source host1.now) none) (takenFor4 host1 (wire p.val))) ipChoices state
              (.icmp4 t (wire p.val) (castOf link) .none action owe) { state with owed := state.owed ++ owe } ∧
            IpLayerId4.IdsOwe c state.owed (IpLayerId4.hostIds host) owe (IpLayerId4.hostIds host') ∧
            IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with owed := state.owed ++ owe } ∧
            RoutedOwe4 (hostTaking4 c e4 e6 g4 g6 host1 (wire p.val)) r4 r6 state.paths t owe)) := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, -⟩ := info
  unfold hostTaking4 at addressed own
  rw [hinv.takenFor4_eq info.source_eq info.destination_eq] at addressed own
  -- The answer of a host with room for it: the one that came, or the settled one.
  have answered {host : StackHost R MB} {state : Whole.State}
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host } state)
      (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf host) state.paths) (room : host.icmp.len.val < host.icmp.count.val)
      (lower : s.host.now.val ≤ host.now.val) (upper : host.now.val ≤ max now.val s.host.now.val) :
      ∃ host', v4.deliver (ipMem R MB) host now h { cast := .Ours, link := link } p = ok (.Done, host') ∧
        ∃ host1, host1.now.val = max now.val s.host.now.val ∧ host1.ident4 = host.ident4 ∧ host'.now = host1.now ∧
          redirOf host' = redirOf host ∧
          IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host1 } state ∧
          ((host' = host1 ∧ (ipAdmissionView host1).sends4 h.destination = false) ∨
          ∃ action owe,
            Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
                (selectRoute4 r4 h.source host1.now) none) (takenFor4 host1 (wire p.val))) ipChoices state
              (.icmp4 (max now.val s.host.now.val) (wire p.val) (castOf link) .none action owe)
              { state with owed := state.owed ++ owe } ∧
            IpLayerId4.IdsOwe c state.owed (IpLayerId4.hostIds host) owe (IpLayerId4.hostIds host') ∧
            IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with owed := state.owed ++ owe } ∧
            RoutedOwe4 (hostTaking4 c e4 e6 g4 g6 host1 (wire p.val)) r4 r6 state.paths (max now.val s.host.now.val) owe) := by
    obtain ⟨host1, host', run, clock, limits, same, kept, redirect, after, outcome⟩ :=
      inv.routed.deliver_echo4 fresh now taken icmp whole checks long kind room addressed own
    have time : max (callNow now).val host.now.val = max now.val s.host.now.val := by rw [normalized]; omega
    dsimp only at clock outcome
    rw [time] at clock outcome
    have after : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host1 } state :=
      .of_routed after (by rw [limits]; exact inv.six.held_assigned)
    refine ⟨host', run, host1, clock, same, by rw [kept], by rw [kept]; exact redirect, after, ?_⟩
    have sends := Library.ok_inj
      ((after.routed.reads.sends4_run h.destination).symm.trans (after.reading.1.sends4_run h.destination))
    unfold hostTaking4
    rw [← sends, after.takenFor4_eq info.source_eq info.destination_eq]
    refine outcome.imp_right fun ⟨action, owe, step, ids, left, first⟩ => ⟨action, owe, step, ids, .of_routed left ?_, first⟩
    rw [kept, limits]; exact inv.six.held_assigned
  by_cases full : s.host.icmp.count.val ≤ s.host.icmp.len.val
  · obtain ⟨host, state, pre, settled⟩ := native_settle_owed_for_routed_arrival hinv now normalized aged
    have run := deliver_echo4_full taken icmp checks long kind link full settled.run
    by_cases left : host.icmp.count.val ≤ host.icmp.len.val
    · have some_ : 0 < host.icmp.count.val := settled.inv.owed.count_pos
      exact ⟨host, state, pre, host, .inl ⟨full, settled⟩, by rw [run, ite_eq_left left],
        .inl ⟨rfl, left, settled.left (by omega)⟩⟩
    · obtain ⟨host', answer, rest⟩ := answered settled.inv (by
        unfold NoStaleRoute4 at *
        rw [settled.keepsRedirect, settled.keepsRoutes]
        exact hns) (Nat.not_le.mp left) settled.clock_ge settled.clock_le
      exact ⟨host, state, pre, host', .inl ⟨full, settled⟩, by rw [run, ite_eq_right left, answer], .inr rest⟩
  · obtain ⟨host', answer, rest⟩ := answered hinv hns (Nat.not_le.mp full) le_rfl (Nat.le_max_right _ _)
    exact ⟨s.host, q, [], host', .inr ⟨Nat.not_le.mp full, rfl, rfl, rfl⟩, answer, .inr rest⟩

end StackGlue.Poll

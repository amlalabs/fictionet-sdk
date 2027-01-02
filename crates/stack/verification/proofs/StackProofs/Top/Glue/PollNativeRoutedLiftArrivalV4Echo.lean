import IpLayer.Top.Routed.Echo4
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeRouter4Hop

/-! # A whole IPv4 Echo Request to an address of the host, held or taken in

The clock moves before the answer, so the host asks again whether it sends from the address. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A validated Echo Request to `asked`, which arrived at the host `before`, is answered, unless its reply is too long, from the address
asked, to a first hop of the answer's own path; or the route that took that address in has ended, and nothing is sent.
The path estimates are aged to the call first. -/
theorem native_v4_deliver_echo_routed
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {before : StackHost im} {q0 : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (arrived : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := before } q0)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8)
    (whole : Whole4 (wire p.val))
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 before (wire p.val)) (wire p.val) (castOf link))
    (own : (hostTaking4 c e4 e6 g4 g6 before (wire p.val)).local4 (destination4 (wire p.val)) = true)
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) {asked : StackHost im} {len : Usize}
    (reply : len.val = 20 + (payload4 (wire p.val)).length) (goes : EchoTaken (ipMem im) asked s q now len) :
    let t := max (callNow now).val s.host.now.val
    ∃ host1 host' keep4 keep6 qa, v4.deliver (ipMem im) asked now h { cast := .Ours, link } p = ok (.Done, host') ∧
      host1.now.val = t ∧ host1.ident4 = s.host.ident4 ∧ host'.now = host1.now ∧ redirOf host' = redirOf s.host ∧
      (∀ cfg ch, Whole.Step cfg ch q (.age t keep4 keep6) qa) ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := t } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host1 } qa ∧
      ((host' = host1 ∧ (ipAdmissionView host1).sends4 h.destination = false) ∨
        ∃ action owe,
          Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
              (selectRoute4 r4 h.source host1.now) none) (takenFor4 host1 (wire p.val))) ipChoices qa
            (.icmp4 t (wire p.val) (castOf link) .none action owe) { qa with owed := qa.owed ++ owe } ∧
          IpLayerId4.IdsOwe c qa.owed (IpLayerId4.hostIds host1) owe (IpLayerId4.hostIds host') ∧
          IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { qa with owed := qa.owed ++ owe } ∧
          RoutedOwe4 (hostOf c e4 e6 g4 g6) (takenFor4 host1 (wire p.val)) r4 r6 qa.paths t owe) := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, -⟩ := info
  unfold hostTaking4 at addressed own
  rw [arrived.takenFor4_eq info.source_eq info.destination_eq] at addressed own
  obtain ⟨host1, host', keep4, keep6, qa, run, clock, ages, shape, limits, same, kept, redirect, after, outcome⟩ :=
    hinv.routed.deliver_echo4 hns now taken icmp whole checks long kind reply goes addressed own
  have after : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host1 } qa :=
    .of_routed after (by rw [limits, show qa.six = q.six by rw [shape]]; exact hinv.six.held_assigned)
  refine ⟨host1, host', keep4, keep6, qa, run, clock,
      same, by rw [kept], by rw [kept]; exact redirect, ages, shape, after, ?_⟩
  have sends := Library.ok_inj
    ((after.routed.reads.sends4_run h.destination).symm.trans (after.reading.1.sends4_run h.destination))
  rw [← sends, after.takenFor4_eq info.source_eq info.destination_eq]
  refine outcome.imp_right fun ⟨action, owe, step, ids, left, first⟩ => ⟨action, owe, step, ids, .of_routed left ?_,
      first⟩
  rw [kept]
  exact after.six.held_assigned

end StackGlue.Poll

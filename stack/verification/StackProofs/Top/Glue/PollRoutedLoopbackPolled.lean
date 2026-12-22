import StackProofs.Top.Glue.PollRoutedLoopbackHops
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Effect.Tx.PrepareIp
import IpLayer.Top.LaterClock

/-! # Routed bare-IP loopback: the polled interface

With routes installed, every poll's lower drain runs `Ip.prepare`, whose route
branch calls `Host.set_now`: the IP clock moves to `callNow last_now` and
nothing else changes. On that polled host the native route lookup and
`Host.next_hop4_for_at` follow the ordered match of the installed rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem ipPrepare prepare_ip_empty)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- The routed loopback interface after its first poll: the IP clock is at
`callNow last_now` and nothing else has moved. -/
abbrev routedPolled (s : iface.InterfaceOf R0 MB0) : iface.InterfaceOf R0 MB0 :=
  { s with stack := { s.stack with ip := { s.stack.ip with
    host := { s.stack.ip.host with now := Machines.callNow s.stack.last_now } } } }

private theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  simp [U64.max, U64.numBits]; rfl

private theorem call_now_idem (t : U64) :
    Machines.callNow (Machines.callNow t) = Machines.callNow t := by
  apply UScalar.eq_of_val_eq
  simp only [Machines.callNow_val]
  omega

private theorem call_now_below (t : U64) : ¬ (Machines.callNow t ≥ core.num.U64.MAX) := by
  intro ge
  have v : core.num.U64.MAX.val ≤ (Machines.callNow t).val := ge
  rw [Machines.callNow_val, u64_max_val] at v
  have : 0 < U64.max := by simp [U64.max, U64.numBits]
  omega

/-- With both route caches unbounded and the clock not ahead of the call, `Host.set_now` moves only
the clock, to the call's time. -/
private theorem routed_set_now (h : StackHost R0 MB0) (t : U64)
    (until4 : h.last4_until = core.num.U64.MAX) (until6 : h.last6_until = core.num.U64.MAX)
    (clock : h.now.val ≤ (Machines.callNow t).val) :
    Host.set_now (ipMem R0 MB0) h (Machines.callNow t) = ok { h with now := Machines.callNow t } := by
  have c4 : ¬ (Machines.callNow t ≥ h.last4_until) := by rw [until4]; exact call_now_below t
  have c6 : ¬ (Machines.callNow t ≥ h.last6_until) := by rw [until6]; exact call_now_below t
  unfold Host.set_now
  rw [Machines.call_time_eq, call_now_idem, Std.bind_ok, IpLayerHost.later_clock_of_le clock, Std.bind_ok]
  simp only [c4, c6, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]

/-- On the routed loopback, the native `Ip.prepare` takes the installed-route
branch, sets the host clock and has nothing to send. -/
private theorem routed_ip_prepare (st : Stack R0 MB0) (r0 r1 : routes.Route4)
    (ready : RoutedLoopbackReady r0 r1 st) :
    ipPrepare R0 MB0 st.ip st.last_now =
      ok (none, { st.ip with host := { st.ip.host with now := Machines.callNow st.last_now } }) := by
  let now := Machines.callNow st.last_now
  let h' : StackHost R0 MB0 := { st.ip.host with now := now }
  have want :
      (if st.ip.host.want_wake != core.num.U64.MAX then do
        let eff ← if now > st.ip.host.now then ok now else ok st.ip.host.now
        if st.ip.host.want_wake = 0#u64 then
          let limit ← core.num.U64.MAX - 1#u64
          if eff < limit then eff + 1#u64 else ok limit
        else if st.ip.host.want_wake ≤ eff then ok core.num.U64.MAX else ok st.ip.host.want_wake
      else ok st.ip.host.want_wake) = ok st.ip.host.want_wake := by
    simp [ready.resolution]
  have routesOn : ((st.ip.host.routes4_len ||| st.ip.host.routes6_len) != 0#usize) = true := by
    rw [ready.routes4Len, ready.routes6Len]; decide
  have routes :
      (if (st.ip.host.routes4_len ||| st.ip.host.routes6_len) != 0#usize then
        Host.set_now (ipMem R0 MB0) st.ip.host now else ok st.ip.host) = ok h' := by
    simp only [routesOn, ↓reduceIte]
    exact routed_set_now st.ip.host st.last_now ready.last4Until ready.last6Until ready.ipClock
  have ident : (st.ip.host.ident4_wake != 0#u64) = false := by simp [ready.identRetry]
  have icmpOff : (st.ip.host.icmp.len != 0#usize) = false := by simp [ready.icmpEmpty]
  have reasmOff : (st.ip.reasm.earliest != core.num.U64.MAX) = false := by simp [ready.reassembly]
  have front : icmp.Icmp.front (ipMem R0 MB0) h'.icmp = ok none := by
    unfold icmp.Icmp.front
    simp [h', ready.icmpEmpty]
  unfold ipPrepare Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, Std.bind_ok, want, Std.bind_ok]
  simp only [lift, bind_ok]
  rw [routes, Std.bind_ok]
  simp only [h', ident, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  have n4 := ready.noPmtu4
  have n6 := ready.noPmtu6
  simp (disch := simp only [n4, n6]) only [IpLayerPmtu.path_mtu_clock_idle, Std.bind_ok, bind_ok]
  simp only [icmpOff, reasmOff, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [front]
  simp only [Std.bind_ok]
  rfl

/-- The lower drain of the routed loopback's first poll: one native step that
prepares IP, sets its clock and sends nothing. -/
theorem routed_loopback_lower_drain (s : iface.InterfaceOf R0 MB0) (r0 r1 : routes.Route4)
    (ready : RoutedLoopbackReady r0 r1 s.stack) (stamp : time.Instant)
    (dev : BareIpLoopbackState) (changed : Bool) :
    iface.egress.InterfaceOf.lower_drain bareIpLoopbackDevice s stamp dev changed =
      ok (true, routedPolled s, dev, changed) := by
  have linkRead : tx.Stack.needs_link_drain s.stack = ok false := by
    unfold tx.Stack.needs_link_drain
    simp [ready.linkOwed, not_le_of_gt ready.linkLater]
  have advanced : fictionet_layer_link.Link.advance linkMem s.stack.link s.stack.last_now = ok s.stack.link := by
    rw [LinkEffect.advance_eq]
    have clock : LinkEffect.advancedNow s.stack.link.now s.stack.last_now = s.stack.link.now := by
      simp [LinkEffect.advancedNow, not_lt_of_ge ready.linkClock]
    have unchanged : LinkEffect.advancedLink s.stack.link s.stack.last_now = s.stack.link := by
      unfold LinkEffect.advancedLink
      rw [clock]
    rw [unchanged]
  have retry : Host.identification_retry_due (ipMem R0 MB0) s.stack.ip.host s.stack.last_now = ok false := by
    unfold Host.identification_retry_due
    simp [ready.identRetry]
  have ipRead : tx.Stack.needs_ip_drain s.stack = ok true := by
    unfold tx.Stack.needs_ip_drain
    have combine : (((0#usize : Usize) ||| 2#usize) ||| 0#usize) = 2#usize := by decide
    have twoOn : ((2#usize : Usize) != 0#usize) = true := by decide
    have wake : reasm.Reassembly.wake (ipMem R0 MB0) s.stack.ip.reasm = ok s.stack.ip.reasm.earliest := rfl
    simp [wake, retry, ready.icmpEmpty, ready.routes4Len, ready.routes6Len, combine, twoOn, lift]
  have ipStep : tx.Stack.prepare_ip s.stack = ok (none, (routedPolled s).stack) :=
    prepare_ip_empty s.stack _ (routed_ip_prepare s.stack r0 r1 ready)
  have lower : tx.Stack.prepare_lower s.stack = ok (none, (routedPolled s).stack) := by
    unfold tx.Stack.prepare_lower
    simp only [linkRead, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, advanced, ipRead,
      tx.Stack.prepare_lower_ip, ipStep, Std.uncurry_apply_pair]
  have step : iface.egress.InterfaceOf.lower_step bareIpLoopbackDevice s.stack stamp dev =
      ok (.Nothing, (routedPolled s).stack, dev) := by
    simp only [iface.egress.InterfaceOf.lower_step, lower, Std.bind_ok, Std.uncurry_apply_pair]
  exact lower_drain_of_run (ifaceState := s) (LowerDrain.idle (changed := changed) step)

/-- The native hop readback on a polled host: the ordered table match, the
native `routes.lookup4` result and `fictionet_layer_ip.Host.next_hop4_for_at` for the peer and for
the off-table probe. -/
def RoutedHops (rows : List routes.Route4) (hop : U32) (host : StackHost R0 MB0) : Prop :=
  OrderedRoute4Match rows routedPeer4.bv host.now.val (some hop) ∧
  routes.lookup4 host.routes4.to_slice host.routes4_len routedPeer4 host.now = ok (some hop) ∧
  fictionet_layer_ip.Host.next_hop4_for_at (ipMem R0 MB0) host bareIpLoopbackCidr.address routedPeer4 0#u8 host.now =
    ok (some hop) ∧
  fictionet_layer_ip.Host.next_hop4_for_at (ipMem R0 MB0) host bareIpLoopbackCidr.address routedOffTable4 0#u8 host.now =
    ok (some routedDefault4) ∧
  hop ≠ 0#u32

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip FictionetSpec.Ip.Host

theorem routed_loopback_now_lt (s : iface.InterfaceOf R0 MB0) :
    (routedPolled s).stack.ip.host.now.val < 18446744073709551615 := by
  show (Machines.callNow s.stack.last_now).val < _
  rw [Machines.callNow_val]
  have : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  omega

/-- On the polled routed host, the native table scan returns the ordered
match of the two installed rows, and the native next hop is the selection
rule applied to the loopback address, the default gateway and that match. -/
theorem routed_loopback_next_hop (r0 r1 : routes.Route4) (s : iface.InterfaceOf R0 MB0)
    (ready : RoutedLoopbackReady r0 r1 s.stack) (dst : U32) (sel : Option U32)
    (ordered : OrderedRoute4Match [r0, r1] dst.bv (routedPolled s).stack.ip.host.now.val sel) :
    routes.lookup4 (routedPolled s).stack.ip.host.routes4.to_slice (routedPolled s).stack.ip.host.routes4_len
        dst (routedPolled s).stack.ip.host.now = ok sel ∧
    Host.next_hop4_for_at (ipMem R0 MB0) (routedPolled s).stack.ip.host bareIpLoopbackCidr.address dst 0#u8
        (routedPolled s).stack.ip.host.now =
      ok (hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none sel bareIpLoopbackCidr.address dst 0#u8) := by
  have table : (routedPolled s).stack.ip.host.routes4.to_slice.val.take
      (routedPolled s).stack.ip.host.routes4_len.val = [r0, r1] := by
    simp only [Array.val_to_slice, ready.routes4Len]
    exact ready.routes4
  have lookup := lookup4_eq_of_orderedRoute4Match _ _ dst _ (by rw [table]; exact ordered)
  obtain ⟨sel', run, _, spec⟩ := next_hop4_for_at_static_lookup_spec (ipMem R0 MB0)
    (routedPolled s).stack.ip.host (routedPolled s).stack.ip.host.v4.to_slice
    (routedPolled s).stack.ip.host.routes4.to_slice rfl (by simp [ready.v4Len]) rfl
    bareIpLoopbackCidr.address dst 0#u8 (routedPolled s).stack.ip.host.now
    (.of_off _ (by rw [show (routedPolled s).stack.ip.host.config = routedHopConfig from ready.config]; rfl) _)
  obtain rfl : sel' = sel := Library.ok_inj (run.symm.trans lookup)
  obtain ⟨hop, hopRun, hopEq⟩ := Library.ok_of_spec spec
  have addrs : (routedPolled s).stack.ip.host.v4.to_slice.val.take (routedPolled s).stack.ip.host.v4_len.val =
      [bareIpLoopbackCidr] := by
    have head := ready.v4Head
    simp only [Array.val_to_slice, ready.v4Len]
    generalize s.stack.ip.host.v4.val = l at head ⊢
    cases l with
    | nil => cases head
    | cons c rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at head
      subst head
      simp
  have redir : redirOf (routedPolled s).stack.ip.host = none := by simp [redirOf, ready.noRedirect]
  have config : (routedPolled s).stack.ip.host.config = routedHopConfig := ready.config
  refine ⟨lookup, ?_⟩
  rw [hopRun, hopEq, addrs, redir, config]

end Hops

end StackGlue.Poll

import FictionetStack.Groups.Upper
import FictionetStack
import LinkLayer.Effect.DeferredNow
import LinkLayer.Effect.WakeDeferred
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.U64
import IpLayer.Effect.Ip.Wake
import IpLayer.Step.DropTo
import IpLayer.Step.Send
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Ingress.DeliverLinkUpNotice
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Stack.LowerWake
import StackProofs.Effect.Stack.NextPollMs
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.DrainNotice

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

private theorem drain_link_up_loop_true {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64) :
    Stack.drain_link_up_loop UpperInst l ip upper now true = ok (l, ip, upper) := by
  rw [StackEffect.drain_link_up_loop_eq]
  simp

private theorem drain_link_up_loop_step_nothing {U : Type} (UpperInst : Upper U)
    (l l1 : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Nothing, l1)) :
    Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l1, ip, upper) := by
  rw [StackEffect.drain_link_up_loop_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, hpull, Std.bind_ok]
  exact drain_link_up_loop_true UpperInst l1 ip upper now

/-- With nothing owed up and neither the discovery timer nor the ARP timer
due, the drain pulls nothing and leaves the link and IP as they are. -/
theorem drain_link_up_empty_before_due {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (hzero : l.owed_up_len = 0#usize) (hnow : now.val < l.due.val) (harp : now.val < l.arp_due.val) :
    Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l, ip, upper) := by
  have hlt : now < l.due := hnow
  have hlt2 : now < l.arp_due := harp
  have hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Nothing, l) := by
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hzero, hlt, hlt2, decide_true, Bool.and_self, ↓reduceIte]
  exact drain_link_up_loop_step_nothing UpperInst l l ip upper now hpull

/-- A pull that hands a notice up, which IP takes, and the upper layer told
that the lower one moved, is one step of the drain. -/
theorem drain_link_up_loop_step_up_to {U : Type} (UpperInst : Upper U)
    (l l1 : LinkLayerState.ArrayLink) (ip ip1 : StackIp R MB) (upper upper1 : U)
    (now : U64) (rec : fictionet_interface_packets.ToIp (Slice U8))
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Up rec, l1))
    (receipt : deliver_link_up_notice ip now rec = ok (true, ip1))
    (told : UpperInst.unblocked upper = ok upper1) :
    Stack.drain_link_up_loop UpperInst l ip upper now false =
      Stack.drain_link_up_loop UpperInst l1 ip1 upper1 now false := by
  conv_lhs => rw [StackEffect.drain_link_up_loop_eq]
  simp [hpull, receipt, told, massert]

/-- A pull before both deadlines advances the physical FIFO by one entry,
retaining the outbound queue, timers, and ND state. -/
theorem pull_owed_up_before_due_with_order (l : LinkLayerState.ArrayLink) (now : U64) (n : Nat)
    (hlen : l.owed_up_len.val = n + 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val) :
    ∃ (item : fictionet_layer_link.OwedUp) (l2 : LinkLayerState.ArrayLink),
      Std.Array.index_usize l.owed_up l.owed_up_start = ok item ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        LinkLayerState.Mem l now = ok (.Up (LinkLayerState.queuedNotice item), l2) ∧
      l2.owed_up = l.owed_up ∧ l2.owed_up_start.val < 32 ∧ l2.owed_up_len.val = n ∧
      l2.now.val < l2.due.val ∧ l2.now.val < l2.arp_due.val ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      l2.due = l.due ∧ l2.arp_due = l.arp_due ∧ l2.nd = l.nd ∧
      LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (n + 1) 32 =
        item :: LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val n 32 := by
  have hlength : l.owed_up.val.length = 32 := l.owed_up.property
  have hindex : l.owed_up_start.val < l.owed_up.val.length := by simpa only [hlength] using hstart
  obtain ⟨item, head, value⟩ := ok_of_spec
    (Std.Array.index_usize_spec l.owed_up l.owed_up_start hindex)
  have ndQuiet : max now.val l.now.val < l.due.val := by omega
  obtain ⟨nextStart, nextLength, run, next, shorter⟩ :=
    LinkLayerState.pull_queued_notice_before_due l now item head (by omega) hstart
      (callTime_max_lt ndQuiet) (callTime_max_lt harp)
  let t : U64 := if LinkLayerState.callNow now > l.now then LinkLayerState.callNow now else l.now
  let l2 := { l with now := t, owed_up_start := nextStart, owed_up_len := nextLength }
  have clock : t.val = max (min now.val (U64.max - 1)) l.now.val := by
    dsimp only [t]; rw [LinkLayerState.advance_now_val]; omega
  refine ⟨item, l2, head, run, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · change nextStart.val < 32
    rw [next]
    omega
  · change nextLength.val = n
    omega
  · change t.val < l.due.val
    rw [clock]
    exact callTime_max_lt ndQuiet
  · change t.val < l.arp_due.val
    rw [clock]
    exact callTime_max_lt harp
  · rw [LinkLayerState.ringElems_pop _ _ n 32 (by decide)]
    congr 1
    · rw [Nat.mod_eq_of_lt hstart]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hindex,
        Option.getD_some] using value.symm
    · change _ = LinkLayerState.ringElems l.owed_up.val nextStart.val n 32
      rw [next]

private def keepQueuedNotice (item : fictionet_layer_link.OwedUp) : StackBoundary.Frame → Bool :=
  match item with
  | .Unreachable hop => IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
  | .Unreachable4 hop => IpLayerDropTo.Keep (.V4 (core.num.U32.to_be_bytes hop))
  | _ => fun _ => true

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- The actual next queued unreachable notice advances the native drain
and filters that next hop from the ordered IP FIFO. -/
theorem drain_link_up_unreachable_before_due {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper upper1 : U) (now : U64) (n : Nat) (hop : U128)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (hlen : l.owed_up_len.val = n + 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val)
    (hhead : Std.Array.index_usize l.owed_up l.owed_up_start = ok (.Unreachable hop))
    (told : UpperInst.unblocked upper = ok upper1) :
    let keep := IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
    ∃ l2 ip2, Stack.drain_link_up_loop UpperInst l ip upper now false =
        Stack.drain_link_up_loop UpperInst l2 ip2 upper1 now false ∧
      l2.owed_up_len.val = n ∧ l2.owed_up_start.val < 32 ∧ l2.owed_up = l.owed_up ∧
      l2.now.val < l2.due.val ∧ l2.due = l.due ∧ l2.arp_due = l.arp_due ∧ l2.nd = l.nd ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      ip2.host.now = ip.host.now ∧
      IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip2 { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  intro keep
  obtain ⟨item, l2, hitem, hpull, hup, hst, hlen2, hclock, _, holen, ho, host, hdue, harp, hnd, _⟩ :=
    pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harp
  rw [hhead] at hitem
  have he : item = .Unreachable hop := (Result.ok_injective hitem).symm
  subst item
  obtain ⟨ip2, hdelivery, hipclock, hinv2, hsurvives⟩ :=
    deliver_link_up_notice_unreachable_filter ip now
      { next_hop := .V6 (core.num.U128.to_be_bytes hop),
        packet := fictionet_layer_link.EMPTY_PACKET.to_slice } hinv
  have step := drain_link_up_loop_step_up_to UpperInst l l2 ip ip2 upper upper1 now _ hpull hdelivery told
  exact ⟨l2, ip2, step, hlen2, hst, hup, hclock, hdue, harp, hnd, holen, ho, host,
    hipclock, hinv2, hsurvives⟩

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- A one-notice drain completes with the actual ordered next-hop filter. -/
theorem drain_link_up_single_unreachable {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper upper1 : U) (now : U64) (hop : U128)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6}
    {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (hlen : l.owed_up_len.val = 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val)
    (hhead : Std.Array.index_usize l.owed_up l.owed_up_start = ok (.Unreachable hop))
    (told : UpperInst.unblocked upper = ok upper1) :
    let keep := IpLayerDropTo.Keep (.V6 (core.num.U128.to_be_bytes hop))
    ∃ l2 ip2, Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l2, ip2, upper1) ∧
      l2.owed_up_len = 0#usize ∧ l2.owed_up_start.val < 32 ∧ l2.owed_up = l.owed_up ∧
      l2.now.val < l2.due.val ∧ l2.due = l.due ∧ l2.arp_due = l.arp_due ∧ l2.nd = l.nd ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      ip2.host.now = ip.host.now ∧
      IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip2 { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  intro keep
  obtain ⟨l2, ip2, hstep, hlen2, hst, hup, hclock, hdue, harp, hnd,
    holen, ho, host, hipclock, hinv2, hsurvives⟩ :=
      drain_link_up_unreachable_before_due UpperInst l ip upper upper1 now 0 hop hinv hlen hstart hlnow hnow harp
        hhead told
  have hzero : l2.owed_up_len = 0#usize := by scalar_tac
  refine ⟨l2, ip2, ?_, hzero, hst, hup, hclock, hdue, harp, hnd,
    holen, ho, host, hipclock, hinv2, hsurvives⟩
  rw [hstep, drain_link_up_empty_before_due UpperInst l2 ip2 upper1 now hzero (by rw [hdue]; exact hnow)
    (by rw [harp]; omega)]

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
private def queuedLinkMtu (mtu : Nat) (current : Option Nat) (item : fictionet_layer_link.OwedUp) : Option Nat :=
  match item with
  | .Parameters p => linkMtuAfter mtu current (RfcFormIpReading.ipLinkParametersOf p)
  | _ => current

/-- A queued link notice IP takes without changing its IPv6 addresses or
router: an unreachable notice, or a parameter notice naming the router IP
has. An address report can assign or withdraw an address, and IP's
invariant holds its addresses fixed. -/
def KeepsSix (router : U128) : fictionet_layer_link.OwedUp → Prop
  | .Parameters p => p.router = router
  | .Address _ => False
  | .Unreachable _ => True
  | .Unreachable4 _ => True

/-- A step that keeps IP's host and reassembly keeps its invariant. -/
private theorem ipInv_of_host_reasm {ip ip' : StackIp R MB} {c : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32}
    {g6 : List U128} {q : FictionetSpec.Ip.Host.Whole.State}
    (inv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (host : ip'.host = ip.host) (reasm : ip'.reasm = ip.reasm) :
    IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip' q := by
  rcases ip with ⟨h, r, d, t⟩
  rcases ip' with ⟨h', r', d', t'⟩
  simp only at host reasm
  subst host reasm
  exact ⟨{ inv.toIpInv0 with pmax := inv.pmax.frame rfl rfl rfl }, inv.holdNone⟩

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
private theorem deliver_queued_link_notice_filter
    (ip : StackIp R MB) (now : U64) (item : fictionet_layer_link.OwedUp)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (hinv : IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q)
    (keeps : KeepsSix ip.host.six.router item) :
    ∃ ip', deliver_link_up_notice ip now (LinkLayerState.queuedNotice item) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧ ip'.host.six = ip.host.six ∧
      IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip'
        { q with
          owed := q.owed.filter (keepQueuedNotice item)
          linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 item } := by
  cases item with
  | Address r => exact keeps.elim
  | Parameters params =>
    have same : params.router = ip.host.six.router := keeps
    obtain ⟨host, q', run, clock, step, inv⟩ := IpLayerSend.link_parameters_inv _ c e4 e6 g4 g6 ip q hinv params
    obtain ⟨host2, run2, -, -, -, six2⟩ := link_parameters_frame ip.host params
    have hh : host2 = host := by
      rw [run] at run2
      exact (Library.ok_inj run2).symm
    subst hh
    have observed : q' = { q with linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 (.Parameters params) } := by
      simpa only [Whole.Step, IpLayerHost.hostOf_mtu6, queuedLinkMtu] using step
    obtain ⟨ip2, run3, host3, reasm3⟩ := lower_progress_frame { ip with host := host2 }
    have hr : params.router = ({ ip with host := host2 } : StackIp R MB).host.six.router := by
      change params.router = host2.six.router
      rw [six2]
      exact same
    refine ⟨ip2, ?_, by rw [host3]; exact clock, by rw [host3]; exact six2, ?_⟩
    · change deliver_link_up_notice ip now (.Parameters params) = _
      rw [deliver_parameters_eq, run2, bind_ok, hr, router6_same, bind_ok, run3, bind_ok]
    · rw [observed] at inv
      simpa only [keepQueuedNotice, List.filter_true] using ipInv_of_host_reasm inv host3 reasm3
  | Unreachable hop =>
    obtain ⟨ip1, run1, clock1, inv1⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv
      (.V6 (core.num.U128.to_be_bytes hop))
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2]; exact clock1, by rw [host2]; exact unreachable_six ip ip1 _ run1,
      ipInv_of_host_reasm inv1 host2 reasm2⟩
    change deliver_link_up_notice ip now (.Unreachable _) = _
    rw [deliver_unreachable_eq]
    exact (by rw [run1, bind_ok, run2, bind_ok])
  | Unreachable4 hop =>
    obtain ⟨ip1, run1, clock1, inv1⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv
      (.V4 (core.num.U32.to_be_bytes hop))
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, by rw [host2]; exact clock1, by rw [host2]; exact unreachable_six ip ip1 _ run1,
      ipInv_of_host_reasm inv1 host2 reasm2⟩
    change deliver_link_up_notice ip now (.Unreachable _) = _
    rw [deliver_unreachable_eq]
    exact (by rw [run1, bind_ok, run2, bind_ok])

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- Before both deadlines, the actual FIFO applies the per-hop drop filters
and the IPv6 link MTU updates in queue order, telling the upper layer after
each notice. The queue holds unreachable notices and parameter notices
naming IP's router (`KeepsSix`). -/
theorem drain_link_up_filter_before_due {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (q : Whole.State) (upper : U) (now : U64),
      IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip q →
      (∀ item ∈ LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32,
        KeepsSix ip.host.six.router item) →
      l.owed_up_len.val = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → max now.val l.now.val < l.arp_due.val →
      let notices := LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val n 32
      let keep := fun entry => notices.all (fun item => keepQueuedNotice item entry)
      ∃ l' ip' upper', Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.now.val < l'.due.val ∧
        l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
        l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = l.nd ∧
        ip'.host.now = ip.host.now ∧
        IpLayerSend.IpInv (StackEffect.stackMem R MB) c e4 e6 g4 g6 ip'
          { q with
            owed := q.owed.filter keep
            linkMtu6 := notices.foldl (queuedLinkMtu c.mtu.val) q.linkMtu6 } ∧
        (∀ entry rest, q.owed = entry :: rest → keep entry = true →
          q.owed.filter keep = entry :: rest.filter keep) := by
  intro n
  induction n with
  | zero =>
    intro l ip q upper now hinv _ hlen _ hlnow hnow harpQuiet notices keep
    have hzero : l.owed_up_len = 0#usize := by scalar_tac
    refine ⟨l, ip, upper, ?_, hzero, hlnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact drain_link_up_empty_before_due UpperInst l ip upper now hzero hnow (by omega)
    · simpa only [keep, notices, LinkLayerState.ringElems_zero, List.all_nil, List.filter_true,
        List.foldl_nil] using hinv
    · intro entry rest he hk
      rw [he]
      simp only [List.filter_cons, hk, ↓reduceIte]
  | succ n ih =>
    intro l ip q upper now hinv hkeeps hlen hstart hlnow hnow harpQuiet notices keep
    obtain ⟨item, l2, _, hpull, _, hst, hlen2, hclock, hAclock, holen, ho, host, hdue, harp, hnd, hring⟩ :=
      pull_owed_up_before_due_with_order l now n hlen hstart hlnow hnow harpQuiet
    have hnotices0 : LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (n + 1) 32 =
        item :: LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val n 32 := hring
    obtain ⟨ip2, hdelivery, hipclock, hsix2, hinv2⟩ := deliver_queued_link_notice_filter ip now item hinv
      (hkeeps item (by rw [hnotices0]; exact List.mem_cons_self))
    let mid := { q with
      owed := q.owed.filter (keepQueuedNotice item)
      linkMtu6 := queuedLinkMtu c.mtu.val q.linkMtu6 item }
    have nextQuiet : max now.val l2.now.val < l2.arp_due.val := by
      have requested : now.val < l2.arp_due.val := by rw [harp]; omega
      omega
    obtain ⟨upper1, told⟩ := hupper upper
    obtain ⟨l', ip', upper', htail, hzero, hclock', holen', ho', host', hdue', harp', hnd',
      hipclock', hinv', -⟩ := ih l2 ip2 mid upper1 now
        hinv2 (fun x hx => by rw [hsix2]; exact hkeeps x (by rw [hnotices0]; exact List.mem_cons_of_mem _ hx))
        hlen2 hst hclock (by rw [hdue]; exact hnow) nextQuiet
    let tail := LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val n 32
    have hnotices : notices = item :: tail := hring
    have hkeep : ∀ entry, keep entry = (keepQueuedNotice item entry && tail.all
        (fun notice => keepQueuedNotice notice entry)) := by
      intro entry
      change notices.all _ = _
      rw [hnotices]
      rfl
    have hfilters : mid.owed.filter (fun entry => tail.all
        (fun notice => keepQueuedNotice notice entry)) = q.owed.filter keep := by
      change (q.owed.filter _).filter _ = _
      rw [List.filter_filter]
      congr 1
      funext entry
      rw [hkeep]
      exact Bool.and_comm _ _
    have hmtu : tail.foldl (queuedLinkMtu c.mtu.val) mid.linkMtu6 =
        notices.foldl (queuedLinkMtu c.mtu.val) q.linkMtu6 := by
      rw [hnotices]
      rfl
    change IpLayerSend.IpInv _ c e4 e6 g4 g6 ip'
      { mid with
        owed := mid.owed.filter (fun entry => tail.all
          (fun notice => keepQueuedNotice notice entry))
        linkMtu6 := tail.foldl (queuedLinkMtu c.mtu.val) mid.linkMtu6 } at hinv'
    rw [hfilters, hmtu] at hinv'
    refine ⟨l', ip', upper', ?_, hzero, hclock', holen'.trans holen, ho'.trans ho, host'.trans host,
      hdue'.trans hdue, harp'.trans harp, hnd'.trans hnd, hipclock'.trans hipclock, hinv', ?_⟩
    · rw [drain_link_up_loop_step_up_to UpperInst l l2 ip ip2 upper upper1 now _ hpull hdelivery told, htail]
    · intro entry rest he hk
      rw [he]
      simp only [List.filter_cons, hk, ↓reduceIte]

private def pendingLinkDrain (s : LinkLayerState.ArrayLink) : Nat :=
  s.owed_up_len.val + LinkLayerState.pendingArpCount s

open fictionet_layer_link LinkLayerState in
private theorem fail_due_arp_at_capacity (s : ArrayLink) (now : U64)
    (full : 32 ≤ s.owed_up_len.val) :
    Link.fail_due_arp Mem s now = ok s := by
  have count : Link.neighbours_len Mem s = ok 8#usize := by
    unfold Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  have refuse (row : Neighbour) : Link.queue_up Mem s (.Unreachable4 row.address) 32#usize = ok (false, s) := by
    unfold Link.queue_up
    have noRoom : ¬ s.owed_up_len < 32#usize := by scalar_tac
    rw [ite_eq_right noRoom]
  have scan : ∀ fuel (index : Usize), 8 - index.val = fuel →
      Link.fail_due_arp_loop Mem s now index = ok s := by
    intro fuel
    induction fuel with
    | zero =>
      intro index remaining
      have out : ¬ index < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right out]
    | succ fuel ih =>
      intro index remaining
      have inArena : index < 8#usize := by scalar_tac
      obtain ⟨row, read, _⟩ := ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index (by
        simp [Slice.length, Array.val_to_slice, s.neighbours.property, Nat.lt_of_sub_pos (by omega : 0 < 8 - index.val)]))
      obtain ⟨next, add, value⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      rw [Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_left inArena]
      simp only [array_as_ref_eq, read, Std.bind_ok]
      have nextVal : next.val = index.val + 1 := value
      have tail := ih next (by omega)
      cases row.kept with
      | Empty | Resolved => simp [add, tail, Std.bind_ok]
      | Unresolved =>
        have elapsed : spaced row.asked now = ok (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ now.val)) := by
          unfold spaced
          exact when_elapsed_spec _ _ _
        by_cases attempts : row.sent = ARP_ATTEMPTS
        · cases due : (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ now.val)) <;>
            simp [attempts, elapsed, due, LinkLayerState.up_capacity_spec, refuse, add, tail, Std.bind_ok]
        · simp [attempts, add, tail, Std.bind_ok]
  exact scan 8 0#usize rfl

open fictionet_layer_link LinkLayerState in
private theorem arp_scan_drain_frame {now : U64} {start : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now start s final failed) :
    final = { s with neighbours := final.neighbours, owed_up := final.owed_up, owed_up_len := final.owed_up_len } ∧
      s.owed_up_len.val ≤ final.owed_up_len.val ∧ pendingLinkDrain final = pendingLinkDrain s := by
  induction scan with
  | done => exact ⟨rfl, Nat.le_refl _, rfl⟩
  | skip _ _ _ ih => exact ih
  | @expire _ before after final row _ step _ ih =>
    obtain ⟨frame, length, balance⟩ := ih
    have stepBalance : pendingLinkDrain after = pendingLinkDrain before := by
      obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp step.entry
      let cooled := { row with kept := .Empty, «until» := core.num.U64.saturating_add now before.unreachable_ms, want := .No }
      have count := LinkLayerNdCore.countP_set isPendingArp before.neighbours.val _ cooled bound
      rw [read] at count
      have rowPending := step.due.1
      have rows := step.neighbours
      change after.neighbours.val = before.neighbours.val.set _ cooled at rows
      rw [← rows] at count
      simp [isPendingArp, rowPending, cooled] at count
      unfold pendingLinkDrain pendingArpCount
      have added := step.length
      omega
    refine ⟨?_, by have increase := step.length; omega, balance.trans stepBalance⟩
    conv_lhs => rw [frame, step.fields]

open fictionet_layer_link LinkLayerState in
private theorem read_arp_before_drain (s : ArrayLink) (start : s.owed_up_start.val < 32) :
    ∃ next,
      (if s.now ≥ s.arp_due then Link.fail_due_arp Mem s s.now else ok s) = ok next ∧
      next = { s with neighbours := next.neighbours, owed_up := next.owed_up, owed_up_len := next.owed_up_len } ∧
      s.owed_up_len.val ≤ next.owed_up_len.val ∧ pendingLinkDrain next = pendingLinkDrain s := by
  by_cases due : s.now ≥ s.arp_due
  · rw [ite_eq_left due]
    by_cases full : 32 ≤ s.owed_up_len.val
    · exact ⟨s, fail_due_arp_at_capacity s s.now full, rfl, Nat.le_refl _, rfl⟩
    · obtain ⟨next, failed, run, scan⟩ := fail_due_arp_read s s.now start (by omega)
      exact ⟨next, run, arp_scan_drain_frame scan⟩
  · rw [ite_eq_right due]
    exact ⟨s, rfl, rfl, Nat.le_refl _, rfl⟩

open fictionet_layer_link LinkLayerState in
private theorem pull_for_drain_before_nd (l : ArrayLink) (now : U64)
    (nonempty : 0 < l.owed_up_len.val) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val) :
    ∃ item next,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem l now = ok (.Up (queuedNotice item), next) ∧
      pendingLinkDrain next < pendingLinkDrain l ∧ next.owed_up_start.val < 32 ∧
      next.now.val < next.due.val ∧ next.due = l.due ∧ next.arp_due = l.arp_due ∧
      next.owed_len = l.owed_len ∧ next.owed = l.owed ∧ next.owed_start = l.owed_start ∧ next.nd = l.nd := by
  let advanced := { l with now := if LinkLayerState.callNow now > l.now then LinkLayerState.callNow now else l.now }
  have ndQuiet : advanced.now.val < advanced.due.val := by
    dsimp only [advanced]; rw [LinkLayerState.advance_now_val]; omega
  have notNdDue : ¬ advanced.now ≥ advanced.due := by scalar_tac
  obtain ⟨after, arpRun, frame, length, balance⟩ := read_arp_before_drain advanced hstart
  have afterStart : after.owed_up_start.val < 32 := by rw [frame]; exact hstart
  have afterNonempty : 0 < after.owed_up_len.val := by
    change l.owed_up_len.val ≤ after.owed_up_len.val at length
    omega
  have firstNotZero : l.owed_up_len ≠ 0#usize := by intro eq; rw [eq] at nonempty; scalar_tac
  have laterNotZero : after.owed_up_len ≠ 0#usize := by intro eq; rw [eq] at afterNonempty; scalar_tac
  have entries : after.owed_up.val.length = 32 := after.owed_up.property
  obtain ⟨item, head, _⟩ := ok_of_spec (Slice.index_usize_spec after.owed_up.to_slice after.owed_up_start
    (by simpa only [Slice.length, Array.val_to_slice, entries] using afterStart))
  have capacityPositive : 0 < (32#usize : Usize).val := by decide
  have capacityBound : (32#usize : Usize).val ≤ Usize.max := by
    have bound := (32#usize : Usize).hBounds
    rw [Usize.max_def, Usize.numBits_def]
    omega
  obtain ⟨nextStart, advance, advanceVal⟩ := after_spec after.owed_up_start 32#usize afterStart capacityBound
  obtain ⟨nextLength, shorten, shortenVal⟩ := ok_of_spec
    (Usize.sub_spec (x := after.owed_up_len) (y := 1#usize) afterNonempty)
  let next := { after with owed_up_start := nextStart, owed_up_len := nextLength }
  have run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem l now = ok (.Up (queuedNotice item), next) := by
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [firstNotZero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only
    rw [ite_eq_right notNdDue, Std.bind_ok]
    dsimp only
    rw [arpRun, Std.bind_ok]
    have empty : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
    cases item <;> simp [laterNotZero, head, LinkLayerState.up_capacity_spec, advance, shorten, empty,
      queuedNotice, next, lift, Std.bind_ok]
  have smaller : pendingLinkDrain next < pendingLinkDrain l := by
    change after.owed_up_len.val + pendingArpCount after = l.owed_up_len.val + pendingArpCount l at balance
    change nextLength.val + pendingArpCount after < l.owed_up_len.val + pendingArpCount l
    have nextLengthVal : nextLength.val = after.owed_up_len.val - 1 := shortenVal.1
    omega
  have start : next.owed_up_start.val < 32 := by
    change nextStart.val < 32
    rw [advanceVal]
    exact Nat.mod_lt _ capacityPositive
  refine ⟨item, next, run, smaller, start, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change after.now.val < after.due.val
    rw [frame]
    exact ndQuiet
  all_goals dsimp only [next]; rw [frame]

open fictionet_layer_link LinkLayerState in
/-- An accepted native notice leaves the IP clock's wake inputs intact when
its transmit queue starts empty and it has at most eight IPv6 addresses. -/
private theorem deliver_notice_quiet (ip : StackIp R MB) (now : U64) (item : OwedUp)
    (empty : ip.host.icmp.len = 0#usize) (six : ip.host.six.len.val ≤ 8) :
    ∃ next, deliver_link_up_notice ip now (queuedNotice item) = ok (true, next) ∧
      next.reasm = ip.reasm ∧ next.host.icmp.len = 0#usize ∧
      next.host.want_wake = ip.host.want_wake ∧ next.host.ident4_wake = ip.host.ident4_wake ∧
      next.host.six.len = ip.host.six.len := by
  obtain ⟨next, run, q⟩ := deliver_quiet ip now (queuedNotice item)
    (by intro input; cases item <;> simp [queuedNotice]) empty six
  exact ⟨next, run, q.reasm, by rw [q.icmp]; exact empty, q.want, q.ident, q.sixLen⟩

private theorem drain_link_up_loop_spec {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u') :
    ∀ (n : Nat) (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64),
      ip.host.icmp.len = 0#usize → pendingLinkDrain l = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val →
      ip.host.six.len.val ≤ 8 → now.val < l.arp_due.val →
      ∃ l' ip' upper', Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧
        l'.owed_start = l.owed_start ∧ l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = l.nd ∧
        ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake ∧
        ip'.host.ident4_wake = ip.host.ident4_wake ∧ l'.now.val < l'.due.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l ip upper now empty count hstart hlnow hnow six arpQuiet
    by_cases noNotice : l.owed_up_len = 0#usize
    · exact ⟨l, ip, upper, drain_link_up_empty_before_due UpperInst l ip upper now noNotice hnow arpQuiet,
        noNotice, rfl, rfl, rfl, rfl, rfl, rfl, rfl, empty, rfl, rfl, hlnow⟩
    · have hasNotice : 0 < l.owed_up_len.val := by scalar_tac
      obtain ⟨item, next, pull, smaller, pastStart, beforeDue, due, arp, downLength, down, downStart, nd⟩ :=
        pull_for_drain_before_nd l now hasNotice hstart hlnow hnow
      obtain ⟨mid, accept, reasm, midEmpty, wake, ident, midSix⟩ := deliver_notice_quiet ip now item empty six
      have fewer : pendingLinkDrain next < n := by omega
      obtain ⟨upper1, told⟩ := hupper upper
      obtain ⟨l', ip', upper', tail, noUp, lo, frames, start, nextDue, nextArp, nextNd, nextReasm,
        nextEmpty, nextWake, nextIdent, nextNow⟩ := ih (pendingLinkDrain next) fewer next mid upper1
          now midEmpty rfl pastStart beforeDue (by rw [due]; exact hnow) (by rw [midSix]; exact six)
          (by rw [arp]; exact arpQuiet)
      refine ⟨l', ip', upper', ?_, noUp, lo.trans downLength, frames.trans down, start.trans downStart,
        nextDue.trans due, nextArp.trans arp, nextNd.trans nd, nextReasm.trans reasm, nextEmpty, nextWake.trans wake,
        nextIdent.trans ident, nextNow⟩
      rw [drain_link_up_loop_step_up_to UpperInst l next ip mid upper upper1 now _ pull accept told, tail]

private theorem u64_le_max (x : U64) : x.val ≤ core.num.U64.MAX.val := by
  have hmax : core.num.U64.MAX = 18446744073709551615#u64 := rfl
  rw [hmax]
  scalar_tac

/-- Draining `Link`'s `owed_up` queue empties `owed_up_len`, refreshes
    `link_due = min(link.due, link.arp_due)`, preserves the host's RFC 4861
    §6.3.2 link parameters (`Link.Nd.Host.Variables.parameters`), and leaves
    `Stack.next_poll_ms` after `last_now` exactly when the independent IPv4
    identification wake is after `last_now`, if a poll is scheduled. The
    upper layer is told after each notice, and its `unblocked` answers. -/
theorem drain_link_up_quiescent_rfc {U : Type} (UpperInst : Upper U) (upper : U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u') (s : Stack R MB)
    (hstart : s.link.owed_up_start.val < 16)
    (hlnow : s.link.now.val < s.link.due.val)
    (hnow : s.last_now.val < s.link.due.val)
    (harp : s.last_now.val < s.link.arp_due.val)
    (howed : s.link.owed_len = 0#usize)
    (hicmp : s.ip.host.icmp.len = 0#usize)
    (hreasm : s.ip.reasm.earliest = core.num.U64.MAX)
    (hwant : s.ip.host.want_wake = core.num.U64.MAX)
    (hsix : s.ip.host.six.len.val ≤ 8) :
    ∃ s' upper', Stack.drain_link_up UpperInst s upper = ok (s', upper') ∧
      s'.link.owed_up_len = 0#usize ∧
      s'.link_due.val = min s'.link.due.val s'.link.arp_due.val ∧
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ ∧
      (∀ w, Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some w) →
        (s'.last_now.val < w.val ↔
          s'.last_now.val < (if s.ip.host.ident4_wake.val = 0 then U64.max
            else min s.ip.host.ident4_wake.val (U64.max - 1)))) := by
  obtain ⟨l', ip', upper', hl', hup0, holen, _, _, hdue, harp_eq, hnd_eq, reasm, ipQuiet, want, ident, lnow⟩ :=
    drain_link_up_loop_spec UpperInst hupper (pendingLinkDrain s.link) s.link s.ip upper s.last_now
      hicmp rfl (by omega) hlnow hnow hsix harp
  let ld := if l'.due < l'.arp_due then l'.due else l'.arp_due
  let s' : Stack R MB := { s with link := l', ip := ip', link_due := ld }
  have hsync : Stack.sync_link_due { s with link := l', ip := ip' } = ok s' := by
    rw [StackEffect.sync_link_due_eq]
    by_cases hlt : l'.due < l'.arp_due <;> simp [s', ld, hlt]
  have hld_val : s'.link_due.val = min s'.link.due.val s'.link.arp_due.val := by
    dsimp [s', ld]
    by_cases hlt : l'.due < l'.arp_due
    · have : l'.due.val < l'.arp_due.val := hlt
      simp [hlt]; omega
    · have : ¬ (l'.due.val < l'.arp_due.val) := hlt
      simp [hlt]; omega
  have hdrain : Stack.drain_link_up UpperInst s upper = ok (s', upper') := by
    unfold Stack.drain_link_up
    rw [hl']
    simp only [Std.bind_ok, Std.uncurry_apply_pair, hsync]
  -- The link's wake: its first timer, or after a deferral at its time the
  -- next time; either way after the stack's clock.
  obtain ⟨lw, hlw, hlw_gt⟩ : ∃ lw : U64,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s'.link = ok lw ∧ s'.last_now.val < lw.val := by
    have hlo0 : s'.link.owed_len = 0#usize := by dsimp [s']; rw [holen]; exact howed
    have hup0' : s'.link.owed_up_len = 0#usize := hup0
    have hnowlt : s'.link.now.val < s'.link.due.val := lnow
    have hduemax : s'.link.due.val ≤ U64.max := by scalar_tac
    have hlast_arp : s'.last_now.val < s'.link.arp_due.val := by
      show s.last_now.val < l'.arp_due.val
      rw [harp_eq]; exact harp
    have hlast_due : s'.last_now.val < s'.link.due.val := by
      show s.last_now.val < l'.due.val
      rw [hdue]; exact hnow
    obtain ⟨wd, hwd, hrun⟩ := LinkEffect.wake_deferred_effect fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s'.link
    have hnoup : ¬ s'.link.owed_up_len > 0#usize := by rw [hup0']; decide
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    simp only [hup0', hlo0, show ¬ (0#usize > 0#usize) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, LinkEffect.deferred_now_eq,
      Std.bind_ok]
    by_cases hlt : s'.link.arp_due < s'.link.due
    · simp only [hlt, ↓reduceIte, Std.bind_ok]
      by_cases hle : s'.link.arp_due ≤ s'.link.now
      · have hlev : s'.link.arp_due.val ≤ s'.link.now.val := hle
        by_cases hd : LinkEffect.deferredAt s'.link.deferred s'.link.now = true
        · simp only [hle, hd, ↓reduceIte, hwd]
          refine ⟨wd, rfl, ?_⟩
          cases hrun with
          | up h => exact absurd h hnoup
          | next _ _ hwv => omega
          | timer _ hno => exact absurd (Or.inr (Or.inl hle)) hno
        · simp only [hle, hd, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, hlast_arp⟩
      · simp only [hle, ↓reduceIte]
        exact ⟨_, rfl, hlast_arp⟩
    · simp only [hlt, ↓reduceIte, Std.bind_ok]
      by_cases hle : s'.link.due ≤ s'.link.now
      · have hlev : s'.link.due.val ≤ s'.link.now.val := hle
        omega
      · simp only [hle, ↓reduceIte]
        exact ⟨_, rfl, hlast_due⟩
  -- With no ICMP message owed, IP's wake does not read its retry state.
  obtain ⟨iw, iwRun0, iwEffect⟩ :=
    IpEffect.ip_wake_effect (StackEffect.stackMem R MB) { s'.ip with retry := none } rfl
  have iwRun : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      (StackEffect.stackMem R MB) s'.ip = ok iw := by
    rw [← iwRun0]
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake _ ip' =
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake _
        { ip' with retry := none }
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
    simp [ipQuiet]
  have iwVal : iw.val = IpEffect.identificationWake s.ip.host.ident4_wake := by
    have empty : s'.ip.host.icmp.len.val = 0 := congrArg UScalar.val ipQuiet
    have iwBound : IpEffect.identificationWake s.ip.host.ident4_wake ≤ U64.max := by
      simp only [IpEffect.identificationWake]
      split <;> omega
    have hmax := LinkLayerState.u64_max_val
    have heq := iwEffect.quiet empty
    change iw.val = min (IpEffect.identificationWake ip'.host.ident4_wake)
      (min ip'.host.want_wake.val ip'.reasm.earliest.val) at heq
    rw [ident, want, reasm, hwant, hreasm, hmax, Nat.min_self, Nat.min_eq_left iwBound] at heq
    exact heq
  let lower : U64 := if lw < iw then lw else iw
  have lowerVal : lower.val = min lw.val iw.val := by
    dsimp only [lower]
    split <;> scalar_tac
  have hlower : Stack.lower_wake s' = ok lower := by
    rw [StackEffect.lower_wake_eq, hlw, Std.bind_ok, iwRun, Std.bind_ok]
    dsimp only [lower]
    by_cases hlt : lw < iw <;> simp [hlt]
  have lowerMinMax : (if lower < core.num.U64.MAX then ok lower else ok core.num.U64.MAX) =
      (ok lower : Result U64) := by
    by_cases hlt : lower < core.num.U64.MAX
    · simp [hlt]
    · have hle := u64_le_max lower
      have hmax : lower = core.num.U64.MAX := UScalar.eq_of_val_eq (by
        have hnot : ¬ (lower.val < core.num.U64.MAX.val) := hlt
        omega)
      simp [hmax]
  have hparams :
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ := by
    dsimp [s']
    rw [hnd_eq]
  refine ⟨s', upper', hdrain, hup0, hld_val, hparams, ?_⟩
  intro w hnext
  rw [StackEffect.next_poll_ms_eq, StackEffect.clamped_now_eq] at hnext
  have hnot_self : ¬ (s'.last_now < s'.last_now) := by scalar_tac
  simp only [hnot_self, ↓reduceIte, Std.bind_ok, hlower] at hnext
  rw [lowerMinMax] at hnext
  simp only [Std.bind_ok] at hnext
  change s'.last_now.val < w.val ↔
    s'.last_now.val < IpEffect.identificationWake s.ip.host.ident4_wake
  rw [← iwVal]
  by_cases hmax : lower = core.num.U64.MAX
  · simp [hmax] at hnext
  · by_cases elapsed : lower < s'.last_now
    · simp only [hmax, elapsed, ↓reduceIte, ok.injEq, Option.some.injEq] at hnext
      have early : lower.val < s'.last_now.val := elapsed
      rw [← hnext]
      omega
    · simp only [hmax, elapsed, ↓reduceIte, ok.injEq, Option.some.injEq] at hnext
      rw [← hnext]
      omega

end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect

variable {R MB : Usize}

theorem drain_link_up_eq {U : Type} (UpperInst : Upper U) (self : Stack R MB) (upper : U) :
    Stack.drain_link_up UpperInst self upper = (do
  let (l, i, upper1) ←
    Stack.drain_link_up_loop UpperInst self.link self.ip upper self.last_now
      false
  let self1 ← Stack.sync_link_due { self with link := l, ip := i }
  ok (self1, upper1)
  ) := by
  rfl

end StackEffect

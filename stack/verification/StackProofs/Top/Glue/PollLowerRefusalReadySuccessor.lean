import StackProofs.Top.Glue.PollLowerRefusalBranchLeaves
import StackProofs.Top.Glue.PollLowerRefusalEthernetWitness
import StackProofs.Top.Glue.PollLowerPrepare

/-! Post-refusal lower preparation analysis:
1. Bare IP exclusion of the refused-IP-head arm under the exact sub-1280 IPv6
   qualification (`1280 ≤ link.device_mtu.val ∨ ∃ a, req.next_hop = .V4 a`) and
   MTU fit (`req.bytes.val ≤ (linkMtuFor link req.next_hop).val`).
2. Exact sufficient quietness condition (`NetworkPrepareQuiet after`) after a
   refused IP head when the ICMP queue has a single entry (`ip.host.icmp.len = 1`)
   and Link and non-head IP timers are settled.
3. Necessary queue-depth lower bound (`2 ≤ ip.host.icmp.len.val`) under settled
   reassembly for a refused IP head to leave a ready successor at the same tick.
4. Exact branch dichotomy for the post-refusal stack state `after`.
5. Concrete verified native Ethernet state witness (imported from
   `PollLowerRefusalEthernetWitness`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (chainPrepare ipLayer linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-! ## Section 1: Bare IP refusal exclusion in `prepare_lower` -/

/-- On a bare IP link whose device MTU supports the destination address family
(`1280 ≤ device_mtu` or IPv4) and whose effective link MTU fits the packet,
`Link.header` immediately accepts the packet with a zero-length header and
leaves the Link state unchanged. -/
theorem bareIp_header_now_of_fits
    {link : StackDriven.LinkState} {req : fictionet_interface_packets.Frame U32}
    (bare : link.medium = .Ip)
    (familyOk : 1280 ≤ link.device_mtu.val ∨ ∃ a, req.next_hop = .V4 a)
    (fits : req.bytes.val ≤ (linkMtuFor link req.next_hop).val) :
    linkTakes.LayerInst.header link req =
      ok (.Now { len := 0#usize, requested := (), least := 0#usize }, link) := by
  have hSup : fictionet_layer_link.Link.supports_family linkMem link req.next_hop = ok true := by
    rw [link_supports_family_eq]
    cases hHop : req.next_hop with
    | V4 _ => rfl
    | V6 a =>
      have hGe : 1280 ≤ link.device_mtu.val := by
        rcases familyOk with h1280 | ⟨b, hb⟩
        · exact h1280
        · rw [hHop] at hb; cases hb
      have hNotLt : ¬ (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU) := by
        intro hlt
        unfold fictionet_layer_link.nd.MIN_LINK_MTU at hlt
        have hv : link.device_mtu.val < (1280#u32 : U32).val := hlt
        have h1280v : (1280#u32 : U32).val = 1280 := rfl
        omega
      simp [hNotLt]
  have hFits : fictionet_layer_link.Link.fits_mtu linkMem link req = ok true := by
    rw [link_fits_mtu_eq]
    have hLe : req.bytes ≤ linkMtuFor link req.next_hop := fits
    simp [hLe]
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem link req = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    fictionet_layer_link.Link.prepare_header fictionet_layer_link.Link.decide
  rw [hSup, Std.bind_ok, ite_eq_left rfl, hFits, Std.bind_ok, ite_eq_left rfl, bare]
  simp only [Std.bind_ok, ↓reduceIte, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true]

private theorem needs_ip_drain_true_of_offer {s : Stack R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {ip : StackDriven.IpState R MB}
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip)) :
    tx.Stack.needs_ip_drain s = ok true := by
  have hTotal : ∃ b, tx.Stack.needs_ip_drain s = ok b := by
    rw [StackEffect.Tx.needs_ip_drain_eq]
    obtain ⟨ident, hIdent, -⟩ :=
      IpEffect.identification_wake_effect (StackEffect.stackMem R MB) s.ip.host
    dsimp only [StackEffect.stackMem] at hIdent
    unfold fictionet_layer_ip.reasm.Reassembly.wake
    simp only [Std.bind_ok, hIdent]
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hTotal
  cases b with
  | true => exact hb
  | false =>
    have hSkip := ip_prepare_when_stack_skips s hb ipClock
    rw [prepared] at hSkip
    obtain ⟨_, _, hEq⟩ := Library.bind_ok_inv hSkip.symm
    cases Library.ok_inj hEq

private theorem prepare_lower_after_idle_link {s : Stack R MB} {l : StackDriven.LinkState}
    (ready : LowerStackReady s)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, l)) :
    let s1 : Stack R MB :=
      { s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due }
    tx.Stack.prepare_lower s = (do
      let b ← tx.Stack.needs_ip_drain s1
      if b then tx.Stack.prepare_lower_ip s1
      else
        let h ← Host.path_mtu_clock (ipMem R MB) s1.ip.host s1.last_now
        ok (none, { s1 with ip := { s1.ip with host := h } })) := by
  dsimp only
  unfold tx.Stack.prepare_lower
  by_cases hDrain : ((s.link.owed_len > 0#usize) || (s.last_now >= s.link_due)) = true
  · have hNeeds : tx.Stack.needs_link_drain s = ok true := by
      unfold tx.Stack.needs_link_drain; rw [hDrain]
    rw [hNeeds, Std.bind_ok, ite_eq_left rfl]
    unfold tx.Stack.prepare_lower_link tx.Stack.prepare_link
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem s.link s.last_now = _ at idle
    rw [idle, Std.bind_ok, uncurry_apply_pair]
    by_cases hEarlier : l.due < l.arp_due <;>
      simp only [Stack.sync_link_due, hEarlier, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  · have hNeeds : tx.Stack.needs_link_drain s = ok false := by
      unfold tx.Stack.needs_link_drain; rw [Bool.eq_false_iff.mpr hDrain]
    rw [hNeeds, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hSkip := StackDriven.Prepare.link_prepare_when_stack_skips s hNeeds ready.linkDue ready.linkClock
    rw [idle, Result.ok.injEq, Prod.mk.injEq] at hSkip
    have hL : l = LinkEffect.advancedLink s.link s.last_now := hSkip.2
    have hAdv : fictionet_layer_link.Link.advance linkMem s.link s.last_now = ok l := by
      rw [hL, LinkEffect.advance_eq]
    have hDueEq : (if l.due < l.arp_due then l.due else l.arp_due) = s.link_due := by
      rw [hL]
      apply UScalar.eq_of_val_eq
      rw [ready.linkDue]
      by_cases h : s.link.due < s.link.arp_due
      · have hVal : s.link.due.val < s.link.arp_due.val := h
        simp [LinkEffect.advancedLink, h, Nat.min_eq_left (Nat.le_of_lt hVal)]
      · have hVal : ¬ (s.link.due.val < s.link.arp_due.val) := h
        simp [LinkEffect.advancedLink, h, Nat.min_eq_right (Nat.le_of_not_lt hVal)]
    change fictionet_layer_link.Link.advance linkMem s.link s.last_now >>= _ = _
    rw [hAdv, bind_tc_eq, Std.bind_ok, hDueEq]

/-- Reusable bare IP exclusion of the refused-IP-head arm in `prepare_lower`.
Preserves the exact sub-1280 IPv6 qualification (`1280 ≤ link.device_mtu.val ∨
∃ a, unit.requested.next_hop = .V4 a`) together with `fits_mtu`: under these
conditions `Link.header` can never return `.Never`, and both `prepare_lower`
and `chainPrepare` immediately offer the IP packet instead of taking the
refused-head exit. -/
theorem bareIp_prepare_lower_refused_head_excluded
    (s : Stack R MB) {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (ready : LowerStackReady s)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (bare : link.medium = .Ip)
    (familyOk : 1280 ≤ link.device_mtu.val ∨ ∃ a, unit.requested.next_hop = .V4 a)
    (fits : unit.requested.bytes.val ≤ (linkMtuFor link unit.requested.next_hop).val) :
    (∀ why link', linkTakes.LayerInst.header link unit.requested ≠ ok (.Never why, link')) ∧
    tx.Stack.prepare_lower s =
      ok (some (.Ip { link_len := 0#usize, total := unit.len, frame_len := unit.len,
                      request := unit.requested }),
          { s with link := link, ip := ip,
                   link_due := if link.due < link.arp_due then link.due else link.arp_due }) ∧
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (some { len := unit.len, requested := (), least := 0#usize },
          ⟨link, ip, .Upper 0#usize unit.requested unit.len⟩) := by
  have hNever := bareIp_header_never_excluded bare familyOk fits
  have hNow := bareIp_header_now_of_fits bare familyOk fits
  have hAdd : 0#usize + unit.len = ok unit.len := by
    obtain ⟨z, hz, hzv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := 0#usize) (y := unit.len) (by scalar_tac))
    have hEq : z = unit.len := UScalar.eq_of_val_eq (by
      have h0 : (0#usize : Usize).val = 0 := rfl; omega)
    rwa [hEq] at hz
  have hNotLt0 : ¬ (unit.len < 0#usize) := by
    intro hlt; have hv : unit.len.val < (0#usize : Usize).val := hlt
    have h0 : (0#usize : Usize).val = 0 := rfl; omega
  have hChain :
      chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
        ok (some { len := unit.len, requested := (), least := 0#usize },
            ⟨link, ip, .Upper 0#usize unit.requested unit.len⟩) := by
    have hOffer := chainPrepare_offer_of_ip_ready s pending idle prepared hNow hAdd
    simpa only [hNotLt0, ↓reduceIte] using hOffer
  have hFast :
      tx.Stack.prepare_lower s =
        ok (some (.Ip { link_len := 0#usize, total := unit.len, frame_len := unit.len,
                        request := unit.requested }),
            { s with link := link, ip := ip,
                     link_due := if link.due < link.arp_due then link.due else link.arp_due }) := by
    let s1 : Stack R MB :=
      { s with link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
    have hDue : tx.Stack.needs_ip_drain s1 = ok true :=
      needs_ip_drain_true_of_offer ready.ipClock prepared
    rw [prepare_lower_after_idle_link ready idle]
    dsimp only [s1] at hDue
    rw [hDue, Std.bind_ok, ite_eq_left rfl]
    unfold tx.Stack.prepare_lower_ip
    rw [StackEffect.Tx.prepare_ip_eq]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem link unit.requested = _ at hNow
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.ip s.last_now = _ at prepared
    by_cases hCached : link.due < link.arp_due <;>
      simp only [StackEffect.Tx.ipPrepare, StackEffect.Tx.linkHeader, prepared, hNow, hAdd,
        hNotLt0, hCached, ↓reduceIte, Stack.sync_link_due, bind_ok, Std.bind_ok, uncurry_apply_pair]
  exact ⟨hNever, hFast, hChain⟩

/-! ## Section 2: Single-entry quietness, two-entry necessity, and post-refusal dichotomy -/

/-- Exact sufficient quietness condition after a refused IP head: when the
refused head was the sole queued ICMP message (`ip.host.icmp.len = 1`), Link
stays at a fixed point after the second prepare, and the non-head IP timers are
already settled at `s.last_now`, the returned stack satisfies
`IpPrepareQuietAt` and `NetworkPrepareQuiet`. -/
theorem refused_head_single_entry_networkPrepareQuiet
    (s : Stack R MB)
    {link linkNext : StackDriven.LinkState} {ip ipNext : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (ready : LowerStackReady s)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (refusal : linkTakes.LayerInst.header link unit.requested = ok (.Never why, link))
    (discarded : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (idleAfterRefusal : linkTakes.LayerInst.prepare link s.last_now = ok (none, linkNext))
    (linkFixed : linkTakes.LayerInst.prepare linkNext s.last_now = ok (none, linkNext))
    (single : ip.host.icmp.len = 1#usize)
    (wantFuture : ip.host.want_wake = core.num.U64.MAX ∨
      (Machines.callNow s.last_now < ip.host.want_wake ∧ ip.host.now < ip.host.want_wake))
    (routeClock : (ip.host.routes4_len ||| ip.host.routes6_len) ≠ 0#usize →
      Host.set_now (ipMem R MB) ip.host (Machines.callNow s.last_now) = ok ip.host)
    (identFuture : ip.host.ident4_wake = 0#u64 ∨
      (Machines.callNow s.last_now < ip.host.ident4_wake ∧ ip.host.now < ip.host.ident4_wake))
    (pathClock : Host.path_mtu_clock (ipMem R MB) ip.host (Machines.callNow s.last_now) = ok ip.host)
    (reassemblyFuture : ip.reasm.earliest = core.num.U64.MAX ∨
      (Machines.callNow s.last_now < ip.reasm.earliest ∧ ip.host.now < ip.reasm.earliest)) :
    let after : Stack R MB :=
      { s with link := linkNext, ip := ipNext,
               link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }
    tx.Stack.prepare_lower s = ok (none, after) ∧
      IpPrepareQuietAt after.ip after.last_now ∧
      NetworkPrepareQuiet after := by
  dsimp only
  have hRef := (prepare_lower_ip_refused_any s link linkNext ip ipNext unit why none .Nothing
    ready.linkDue ready.linkClock ready.ipClock idle prepared refusal discarded idleAfterRefusal).1
  obtain ⟨hQuietIp, hIpPrep⟩ := ip_unsent_single_entry_ipPrepareQuietAt discarded single
    wantFuture routeClock identFuture pathClock reassemblyFuture
  exact ⟨hRef, hQuietIp, NetworkPrepareQuiet.of_fixed_points linkFixed hIpPrep⟩

/-- Necessary queue-depth lower bound for a retained ready successor after a
refused IP head: under settled reassembly, if the popped IP state still offers
a packet at the same tick, the pre-pop IP queue held at least two entries and
the returned stack retains at least one queued entry. -/
theorem refused_head_ready_successor_requires_two_entries
    (s : Stack R MB)
    {link linkNext : StackDriven.LinkState} {ip ipNext ipReady : StackDriven.IpState R MB}
    {unit next : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (ready : LowerStackReady s)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (refusal : linkTakes.LayerInst.header link unit.requested = ok (.Never why, link))
    (discarded : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (idleAfterRefusal : linkTakes.LayerInst.prepare link s.last_now = ok (none, linkNext))
    (reasmFut : ip.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow s.last_now) ip.host.now < ip.reasm.earliest)
    (nextOffer : (ipLayer R MB).prepare ipNext s.last_now = ok (some next, ipReady)) :
    let after : Stack R MB :=
      { s with link := linkNext, ip := ipNext,
               link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }
    tx.Stack.prepare_lower s = ok (none, after) ∧
      2 ≤ ip.host.icmp.len.val ∧
      1 ≤ after.ip.host.icmp.len.val := by
  dsimp only
  have hRef := (prepare_lower_ip_refused_any s link linkNext ip ipNext unit why none .Nothing
    ready.linkDue ready.linkClock ready.ipClock idle prepared refusal discarded idleAfterRefusal).1
  have hGe2 := ip_unsent_ready_successor_requires_two_entries prepared discarded reasmFut nextOffer
  have hPop := ip_unsent_pop_frame discarded
  have hPos : 0 < ip.host.icmp.len.val := by omega
  have hDec := hPop.2.2.2.2.2.2.1 hPos
  exact ⟨hRef, hGe2, by omega⟩

/-- Exact classification of the post-refusal stack state `after` once Link has
returned to a fixed-point idle state at `after.last_now`. -/
inductive RefusedHeadPostOutcome (after : Stack R MB) : Prop where
  | quiet (hQuiet : NetworkPrepareQuiet after)
  | ipStateMovedNoOffer (ipReady : StackDriven.IpState R MB)
      (hPrep : (ipLayer R MB).prepare after.ip after.last_now = ok (none, ipReady))
      (hMoved : ipReady ≠ after.ip)
  | readySuccessor
      (next : layer.Header (fictionet_interface_packets.Frame U32))
      (ipReady : StackDriven.IpState R MB)
      (headed : StackDriven.LinkState)
      (header : layer.Header fictionet_interface_frames.Device)
      (total : Usize)
      (hOffer : (ipLayer R MB).prepare after.ip after.last_now = ok (some next, ipReady))
      (hReady : linkTakes.LayerInst.header after.link next.requested = ok (.Now header, headed))
      (hSize : header.len + next.len = ok total)
      (hNotQuiet : ¬ NetworkPrepareQuiet after)
  | successorNotReady
      (next : layer.Header (fictionet_interface_packets.Frame U32))
      (ipReady : StackDriven.IpState R MB)
      (hOffer : (ipLayer R MB).prepare after.ip after.last_now = ok (some next, ipReady))
      (hNotReady : ∀ headed header total,
        linkTakes.LayerInst.header after.link next.requested = ok (.Now header, headed) →
        header.len + next.len ≠ ok total)

/-- Exhaustive branch classification of `after` after `prepare_lower_ip_refused_any`
returns `none` with a fixed-point idle Link and an evaluated next IP prepare. -/
theorem refused_head_after_dichotomy
    (s : Stack R MB)
    {link linkNext : StackDriven.LinkState} {ip ipNext ipReady : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    {nextOpt : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (ready : LowerStackReady s)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (refusal : linkTakes.LayerInst.header link unit.requested = ok (.Never why, link))
    (discarded : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (idleAfterRefusal : linkTakes.LayerInst.prepare link s.last_now = ok (none, linkNext))
    (linkFixed : linkTakes.LayerInst.prepare linkNext s.last_now = ok (none, linkNext))
    (nextIpPrep : (ipLayer R MB).prepare ipNext s.last_now = ok (nextOpt, ipReady)) :
    let after : Stack R MB :=
      { s with link := linkNext, ip := ipNext,
               link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }
    tx.Stack.prepare_lower s = ok (none, after) ∧ RefusedHeadPostOutcome after := by
  dsimp only
  let after : Stack R MB :=
    { s with link := linkNext, ip := ipNext,
             link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }
  have hRef : tx.Stack.prepare_lower s = ok (none, after) :=
    (prepare_lower_ip_refused_any s link linkNext ip ipNext unit why none .Nothing
      ready.linkDue ready.linkClock ready.ipClock idle prepared refusal discarded idleAfterRefusal).1
  refine ⟨hRef, ?_⟩
  cases nextOpt with
  | none =>
    by_cases hEq : ipReady = ipNext
    · subst hEq
      exact .quiet (NetworkPrepareQuiet.of_fixed_points linkFixed nextIpPrep)
    · exact .ipStateMovedNoOffer ipReady nextIpPrep hEq
  | some next =>
    by_cases hHasReady : ∃ headed header total,
        linkTakes.LayerInst.header linkNext next.requested = ok (.Now header, headed) ∧
        header.len + next.len = ok total
    · obtain ⟨headed, header, total, hReady, hSize⟩ := hHasReady
      exact .readySuccessor next ipReady headed header total nextIpPrep hReady hSize
        (not_networkPrepareQuiet_of_ip_ready (s := after) linkFixed nextIpPrep hReady hSize)
    · refine .successorNotReady next ipReady nextIpPrep ?_
      intro headed header total hReady hSize
      exact hHasReady ⟨headed, header, total, hReady, hSize⟩

end StackGlue.Poll

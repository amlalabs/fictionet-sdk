import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Driven.PrepareLower
import StackProofs.Effect.Tx.NeedsIpDrain
import StackProofs.Effect.Tx.PrepareLowerIdle
import StackProofs.Effect.Tx.PrepareLowerRetry
import Library

/-! Uniform lower preparation against the Link/IP chain and the four-layer join. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (linkTakes ipLayer chainPrepare ifacePrepare)
open StackEffect.Tx (linkMem ipMem)

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-! ## Uniform `prepare_lower` against `chainPrepare` and `ifacePrepare` -/

private theorem request_header_least_zero (l l' : StackDriven.LinkState)
    (header : layer.Header fictionet_interface_frames.Device)
    (run : fictionet_layer_link.Link.request_header linkMem l = ok (some header, l')) :
    header.least = 0#usize := by
  unfold fictionet_layer_link.Link.request_header at run
  split at run
  · cases Library.ok_inj run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run <;> cases Library.ok_inj run
    · have h := Library.ok_inj run
      injection h with hOpt _
      injection hOpt with hEq
      rw [← hEq]

/-- Every frame offered by `Link.prepare` carries `least = 0`. -/
theorem link_prepare_least_zero (l l' : StackDriven.LinkState) (now : U64)
    (header : layer.Header fictionet_interface_frames.Device)
    (prepared : linkTakes.LayerInst.prepare l now = ok (some header, l')) :
    header.least = 0#usize := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    linkMem l now = _ at prepared
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at prepared
  obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
  obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
  obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
  split at prepared
  · split at prepared
    · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      split at prepared
      · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        split at prepared
        · cases Library.ok_inj prepared
        · have h := Library.ok_inj prepared
          injection h with hOpt _
          injection hOpt with hEq
          rw [← hEq]
      · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        split at prepared
        · cases Library.ok_inj prepared
        · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
          split at prepared
          · cases Library.ok_inj prepared
          · exact request_header_least_zero _ _ header prepared
    · split at prepared
      · cases Library.ok_inj prepared
      · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        split at prepared
        · cases Library.ok_inj prepared
        · exact request_header_least_zero _ _ header prepared
  · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
    split at prepared
    · cases Library.ok_inj prepared
    · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      have h := Library.ok_inj prepared
      injection h with hOpt _
      injection hOpt with hEq
      rw [← hEq]

private theorem call_time_idem (now : U64) :
    Machines.callNow (Machines.callNow now) = Machines.callNow now := by
  apply UScalar.eq_of_val_eq
  rw [Machines.callNow_val, Machines.callNow_val]
  omega

private theorem path_mtu_clock_callNow (host : fictionet_layer_ip.Host (IpArena R MB)
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
    (Std.Array fictionet_layer_ip.icmp.Message 4#usize) (Std.Array U8 MB)
    (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) :
    fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) host (Machines.callNow now) =
      fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) host now := by
  rw [IpLayerPmtu.path_mtu_clock_eq, IpLayerPmtu.path_mtu_clock_eq]
  split
  · unfold fictionet_layer_ip.Host.tick
    rw [Machines.call_time_eq, Machines.call_time_eq, call_time_idem]
  · rfl

/-- Whenever `needs_ip_drain` is `false` and IP's clock is no later than the
stack's, full IP preparation offers nothing and updates only the path MTU
clock, with no settled-clock or infinite-reassembly restriction. -/
theorem ip_prepare_when_stack_skips (s : Stack R MB)
    (ipIdle : tx.Stack.needs_ip_drain s = ok false)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val) :
    (ipLayer R MB).prepare s.ip s.last_now = (do
      let h ← fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now
      ok (none, { s.ip with host := h })) := by
  unfold tx.Stack.needs_ip_drain at ipIdle
  simp only [lift,
    fictionet_layer_ip.reasm.Reassembly.wake, Std.bind_ok, Result.ok.injEq,
    Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at ipIdle
  obtain ⟨⟨hQueued, hReasm⟩, hWant⟩ := ipIdle
  have hOrBits := congrArg UScalar.val hQueued
  simp only [UScalar.val_or] at hOrBits
  have hIcmpZero : s.ip.host.icmp.len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp hOrBits).1).1
  have hR4Zero : s.ip.host.routes4_len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp hOrBits).1).2
  have hR6Zero : s.ip.host.routes6_len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp hOrBits).2
  have hRoutesZero : s.ip.host.routes4_len ||| s.ip.host.routes6_len = 0#usize := by
    rw [hR4Zero, hR6Zero]; decide
  have hNow1Le : (Machines.callNow s.last_now).val ≤ s.last_now.val := by
    rw [Machines.callNow_val]; exact Nat.min_le_left _ _
  have hWantGt : s.last_now.val < s.ip.host.want_wake.val := by
    change ¬ (s.ip.host.want_wake.val ≤ s.last_now.val) at hWant; omega
  have hWantResult :
      (if s.ip.host.want_wake != core.num.U64.MAX then do
        let eff ← if Machines.callNow s.last_now > s.ip.host.now then ok (Machines.callNow s.last_now)
          else ok s.ip.host.now
        if s.ip.host.want_wake = 0#u64 then
          let limit ← core.num.U64.MAX - 1#u64
          if eff < limit then eff + 1#u64 else ok limit
        else if s.ip.host.want_wake ≤ eff then ok core.num.U64.MAX else ok s.ip.host.want_wake
      else ok s.ip.host.want_wake) = ok s.ip.host.want_wake := by
    by_cases hMax : s.ip.host.want_wake = core.num.U64.MAX
    · simp [hMax]
    · have hNeMax : (s.ip.host.want_wake != core.num.U64.MAX) = true := by simp [hMax]
      have hNz : s.ip.host.want_wake ≠ 0#u64 := by
        intro h0
        have h0v : s.ip.host.want_wake.val = 0 := by rw [h0]; rfl
        omega
      rw [ite_eq_left hNeMax]
      by_cases hGt : Machines.callNow s.last_now > s.ip.host.now
      · rw [ite_eq_left hGt, Std.bind_ok, ite_eq_right hNz]
        have hNotLe : ¬ (s.ip.host.want_wake ≤ Machines.callNow s.last_now) := by
          change ¬ (s.ip.host.want_wake.val ≤ (Machines.callNow s.last_now).val); omega
        rw [ite_eq_right hNotLe]
      · rw [ite_eq_right hGt, Std.bind_ok, ite_eq_right hNz]
        have hNotLe : ¬ (s.ip.host.want_wake ≤ s.ip.host.now) := by
          change ¬ (s.ip.host.want_wake.val ≤ s.ip.host.now.val); omega
        rw [ite_eq_right hNotLe]
  obtain ⟨h1, hClkRun, hClkNow, hClkIcmp⟩ :
      ∃ h1, fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now = ok h1 ∧
        h1.now.val ≤ s.last_now.val ∧ h1.icmp.len = 0#usize := by
    rw [IpLayerPmtu.path_mtu_clock_eq]
    by_cases hAct : s.ip.host.has_pmtu4 || s.ip.host.has_pmtu6
    · obtain ⟨eff, h1, hTick⟩ := IpLayerHost.host_tick_val (ipMem R MB) s.ip.host s.last_now
      refine ⟨h1, by simp [hAct, hTick.run], ?_, ?_⟩
      · rw [hTick.host_eq]; dsimp only
        rw [hTick.eff_val]; omega
      · rw [hTick.host_eq]; exact hIcmpZero
    · exact ⟨s.ip.host, by simp [hAct], ipClock, hIcmpZero⟩
  have hReasmGt : s.last_now.val < s.ip.reasm.earliest.val := by
    change ¬ (s.ip.reasm.earliest.val ≤ s.last_now.val) at hReasm; omega
  have hReasmSkip :
      (if s.ip.reasm.earliest != core.num.U64.MAX then do
        let eff ← if Machines.callNow s.last_now > h1.now then ok (Machines.callNow s.last_now)
          else ok h1.now
        let i20 ← fictionet_layer_ip.reasm.Reassembly.wake (ipMem R MB) s.ip.reasm
        if i20 ≤ eff then fictionet_layer_ip.Ip.expire (ipMem R MB) { s.ip with host := h1 } eff
        else ok { s.ip with host := h1 }
      else ok { s.ip with host := h1 }) = ok { s.ip with host := h1 } := by
    by_cases hMax : s.ip.reasm.earliest = core.num.U64.MAX
    · simp [hMax]
    · have hNeMax : (s.ip.reasm.earliest != core.num.U64.MAX) = true := by simp [hMax]
      rw [ite_eq_left hNeMax]
      unfold fictionet_layer_ip.reasm.Reassembly.wake
      by_cases hGt : Machines.callNow s.last_now > h1.now
      · rw [ite_eq_left hGt, Std.bind_ok, Std.bind_ok]
        have hNotLe : ¬ (s.ip.reasm.earliest ≤ Machines.callNow s.last_now) := by
          change ¬ (s.ip.reasm.earliest.val ≤ (Machines.callNow s.last_now).val); omega
        rw [ite_eq_right hNotLe]
      · rw [ite_eq_right hGt, Std.bind_ok, Std.bind_ok]
        have hNotLe : ¬ (s.ip.reasm.earliest ≤ h1.now) := by
          change ¬ (s.ip.reasm.earliest.val ≤ h1.now.val); omega
        rw [ite_eq_right hNotLe]
  have hNoMsg : fictionet_layer_ip.icmp.Icmp.front (ipMem R MB) h1.icmp = ok none := by
    simp [fictionet_layer_ip.icmp.Icmp.front, hClkIcmp]
  rw [hClkRun, Std.bind_ok]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s.ip s.last_now = ok (none, { s.ip with host := h1 })
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, Std.bind_ok, hWantResult, Std.bind_ok]
  simp only [lift, hRoutesZero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  change (fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host (Machines.callNow s.last_now) >>= _) = _
  rw [path_mtu_clock_callNow, hClkRun, bind_tc_eq, Std.bind_ok]
  simp only [hClkIcmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [hReasmSkip, Std.bind_ok, hNoMsg, Std.bind_ok]

private theorem link_due_eq_min {s : Stack R MB}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val) :
    (if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due) = s.link_due := by
  apply UScalar.eq_of_val_eq
  rw [cache]
  by_cases h : s.link.due < s.link.arp_due
  · have hVal : s.link.due.val < s.link.arp_due.val := h
    simp [h, Nat.min_eq_left (Nat.le_of_lt hVal)]
  · have hVal : ¬ (s.link.due.val < s.link.arp_due.val) := h
    simp [h, Nat.min_eq_right (Nat.le_of_not_lt hVal)]

private theorem needs_link_drain_of_offer {s : Stack R MB}
    {header : layer.Header fictionet_interface_frames.Device} {l : StackDriven.LinkState}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (prepared : linkTakes.LayerInst.prepare s.link s.last_now = ok (some header, l)) :
    tx.Stack.needs_link_drain s = ok true := by
  unfold tx.Stack.needs_link_drain
  by_cases h : ((s.link.owed_len > 0#usize) || (s.last_now >= s.link_due)) = true
  · rw [h]
  · have hFalse : tx.Stack.needs_link_drain s = ok false := by
      unfold tx.Stack.needs_link_drain
      rw [Bool.eq_false_iff.mpr h]
    have hSkip := StackDriven.Prepare.link_prepare_when_stack_skips s hFalse cache linkClock
    rw [prepared, Result.ok.injEq, Prod.mk.injEq] at hSkip
    cases hSkip.1

private theorem needs_ip_drain_total (s : Stack R MB) :
    ∃ b, tx.Stack.needs_ip_drain s = ok b := by
  rw [StackEffect.Tx.needs_ip_drain_eq]
  unfold fictionet_layer_ip.reasm.Reassembly.wake
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem needs_ip_drain_of_offer {s : Stack R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {ip : StackDriven.IpState R MB}
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip)) :
    tx.Stack.needs_ip_drain s = ok true := by
  obtain ⟨b, hDrain⟩ := needs_ip_drain_total s
  cases b with
  | true => exact hDrain
  | false =>
    have hSkip := ip_prepare_when_stack_skips s hDrain ipClock
    rw [prepared] at hSkip
    obtain ⟨h, _, hEq⟩ := Library.bind_ok_inv hSkip.symm
    cases Library.ok_inj hEq

private theorem prepare_lower_after_link_none {s : Stack R MB}
    {l : StackDriven.LinkState}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, l)) :
    let s1 : Stack R MB :=
      { s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due }
    tx.Stack.prepare_lower s = (do
      let b ← tx.Stack.needs_ip_drain s1
      if b then tx.Stack.prepare_lower_ip s1
      else
        let h ← fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s1.ip.host s1.last_now
        ok (none, { s1 with ip := { s1.ip with host := h } })) := by
  dsimp only
  unfold tx.Stack.prepare_lower
  by_cases hDrain : ((s.link.owed_len > 0#usize) || (s.last_now >= s.link_due)) = true
  · have hNeeds : tx.Stack.needs_link_drain s = ok true := by
      unfold tx.Stack.needs_link_drain; rw [hDrain]
    rw [hNeeds, Std.bind_ok]
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_link tx.Stack.prepare_link
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem s.link s.last_now = _ at idle
    rw [idle, Std.bind_ok, uncurry_apply_pair]
    by_cases hEarlier : l.due < l.arp_due <;>
      simp only [Stack.sync_link_due, hEarlier, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  · have hNeeds : tx.Stack.needs_link_drain s = ok false := by
      unfold tx.Stack.needs_link_drain
      rw [Bool.eq_false_iff.mpr hDrain]
    rw [hNeeds, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hSkip := StackDriven.Prepare.link_prepare_when_stack_skips s hNeeds cache linkClock
    rw [idle, Result.ok.injEq, Prod.mk.injEq] at hSkip
    have hL : l = LinkEffect.advancedLink s.link s.last_now := hSkip.2
    have hAdv : fictionet_layer_link.Link.advance linkMem s.link s.last_now = ok l := by
      rw [hL, LinkEffect.advance_eq]
    have hDueEq : (if l.due < l.arp_due then l.due else l.arp_due) = s.link_due := by
      rw [hL]; exact link_due_eq_min cache
    change fictionet_layer_link.Link.advance linkMem s.link s.last_now >>= _ = _
    rw [hAdv, bind_tc_eq, Std.bind_ok]
    rw [hDueEq]

/-- The native joined prepare replaces its previous reservation in every
branch. It only reads the Link state, IP state, and tick. -/
theorem chainPrepare_pending_irrel (s : Stack R MB)
    (pending other : layer.Pending (fictionet_interface_packets.Frame U32)) :
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      chainPrepare R MB ⟨s.link, s.ip, other⟩ s.last_now := by
  unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
    layer.prepare_through layer.prepare_lower
  rfl

/-- Read the exact quiet lower receipt on the native stack independent of
the cursor's prior reservation. -/
def NetworkPrepareQuiet (s : Stack R MB) : Prop :=
  ∃ pending, chainPrepare R MB ⟨s.link, s.ip, .Nothing⟩ s.last_now = ok (none, ⟨s.link, s.ip, pending⟩)

theorem networkPrepareQuiet_iff (s : Stack R MB)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32)) :
    NetworkPrepareQuiet s ↔
      ∃ after, chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now = ok (none, ⟨s.link, s.ip, after⟩) := by
  unfold NetworkPrepareQuiet
  rw [chainPrepare_pending_irrel s pending .Nothing]

/-- Uniform idle lower preparation: covers both `needs_link_drain` and
`needs_ip_drain` branches without settled-clock or infinite-reassembly
restrictions. -/
theorem prepare_lower_both_idle (s : Stack R MB)
    (l : StackDriven.LinkState) (ip : StackDriven.IpState R MB)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (linkIdle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, l))
    (ipIdle : (ipLayer R MB).prepare s.ip s.last_now = ok (none, ip)) :
    tx.Stack.prepare_lower s =
      ok (none, { s with link := l, ip := ip, link_due := if l.due < l.arp_due then l.due else l.arp_due }) ∧
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (none, ⟨l, ip, .Nothing⟩) := by
  constructor
  · rw [prepare_lower_after_link_none cache linkClock linkIdle]
    let s1 : Stack R MB :=
      { s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due }
    obtain ⟨b, hNeeds⟩ := needs_ip_drain_total s1
    rw [hNeeds, Std.bind_ok]
    cases b with
    | true =>
      simp only [↓reduceIte]
      unfold tx.Stack.prepare_lower_ip
      rw [StackEffect.Tx.prepare_ip_empty s1 ip ipIdle]
      simp only [bind_ok, Std.bind_ok, uncurry_apply_pair]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hIpSkip := ip_prepare_when_stack_skips s1 hNeeds ipClock
      change (ipLayer R MB).prepare s.ip s.last_now = _ at hIpSkip
      rw [ipIdle] at hIpSkip
      obtain ⟨h, hClk, hEq⟩ := Library.bind_ok_inv hIpSkip.symm
      have hIpEq : { s.ip with host := h } = ip := (Prod.mk.inj (Library.ok_inj hEq)).2
      rw [hClk, Std.bind_ok]
      change ok (none, { s1 with ip := { s.ip with host := h } }) = _
      rw [hIpEq]
  · unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [linkIdle, Std.bind_ok, uncurry_apply_pair]
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.ip s.last_now = _ at ipIdle
    simp [ipIdle]

/-- Link-ready preparation lifted to `ifacePrepare` and `Poll.Related`,
discharging `needs_link_drain = true` and `header.least = 0` automatically. -/
theorem prepare_lower_iface_link_ready
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (header : layer.Header fictionet_interface_frames.Device) (l : StackDriven.LinkState)
    (related : Related s socketSet control joined)
    (cache : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (linkClock : s.stack.link.now.val ≤ s.stack.last_now.val)
    (prepared : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (some header, l)) :
    let nextStack : Stack R MB :=
      { s.stack with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due }
    let joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
      ⟨⟨l, s.stack.ip, .Lower⟩, joined.upper, .Lower⟩
    tx.Stack.prepare_lower s.stack =
      ok (some (.Link { len := header.len, frame_len := header.len }), nextStack) ∧
    ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, joined') ∧
    Related { s with stack := nextStack } socketSet
      { control with networkPending := .Lower, transportPending := .Lower } joined' := by
  have hDrain := needs_link_drain_of_offer cache linkClock prepared
  have hLeast := link_prepare_least_zero s.stack.link l s.stack.last_now header prepared
  have hFits : ¬ (header.len < header.least) := by
    rw [hLeast]; intro h; have : header.len.val < 0 := h; omega
  obtain ⟨hFast, hIface⟩ := StackDriven.Prepare.iface_link_ready tcp udp s.stack
    socketSet.tcp.host socketSet.udp.udp control.holder control.networkPending control.transportPending
    header l hDrain prepared hFits
  refine ⟨hFast, ?_, ?_⟩
  · rw [related]
    exact hIface
  · have hIp : joined.lower.upper = s.stack.ip := by rw [related]; rfl
    simpa only [hIp] using Related.frame related
      (fun j => ⟨⟨l, j.lower.upper, .Lower⟩, j.upper, .Lower⟩) rfl

/-- A ready IP offer is the next combined frame when Link has no own frame. -/
theorem chainPrepare_offer_of_ip_ready
    (s : Stack R MB) (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    {l headed : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {header : layer.Header fictionet_interface_frames.Device} {total : Usize}
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, l))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header l unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total) :
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (some { header with len := if total < header.least then header.least else total, least := 0#usize },
        ⟨headed, ip, .Upper header.len unit.requested total⟩) := by
  unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [idle, Std.bind_ok, uncurry_apply_pair]
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem l unit.requested = _ at resolved
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s.ip s.last_now = _ at prepared
  by_cases pad : total < header.least <;>
    simp only [prepared, resolved, added, pad, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]

/-- A ready IP offer under an idle Link rules out an exact quiet prepare. -/
theorem not_networkPrepareQuiet_of_ip_ready
    {s : Stack R MB} {l headed : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {header : layer.Header fictionet_interface_frames.Device} {total : Usize}
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, l))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header l unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total) :
    ¬ NetworkPrepareQuiet s := by
  rintro ⟨_, quiet⟩
  have offer := chainPrepare_offer_of_ip_ready s .Nothing idle prepared resolved added
  rw [quiet] at offer
  cases (Library.ok_pair_inj offer).1

/-- IP-ready preparation lifted to `ifacePrepare` and `Poll.Related`, covering
both `needs_link_drain = true` and `needs_link_drain = false`. -/
theorem prepare_lower_iface_ip_ready
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (header : layer.Header fictionet_interface_frames.Device)
    (l headed : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (total : Usize)
    (related : Related s socketSet control joined)
    (cache : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (linkClock : s.stack.link.now.val ≤ s.stack.last_now.val)
    (ipClock : s.stack.ip.host.now.val ≤ s.stack.last_now.val)
    (idle : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, l))
    (prepared : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header l unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total) :
    let frameLen := if total < header.least then header.least else total
    let plan : tx.IpOnlyPlan :=
      { link_len := header.len, total, frame_len := frameLen, request := unit.requested }
    let nextStack : Stack R MB :=
      { s.stack with link := headed, ip := ip, link_due := if headed.due < headed.arp_due then headed.due else headed.arp_due }
    let joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
      ⟨⟨headed, ip, .Upper header.len unit.requested total⟩, joined.upper, .Lower⟩
    tx.Stack.prepare_lower s.stack = ok (some (.Ip plan), nextStack) ∧
    ifacePrepare tcp udp R MB joined s.stack.last_now =
      ok (some { header with len := frameLen, least := 0#usize }, joined') ∧
    Related { s with stack := nextStack } socketSet
      { control with networkPending := .Upper header.len unit.requested total, transportPending := .Lower } joined' ∧
    chainPrepare R MB joined.lower s.stack.last_now =
      ok (some { header with len := frameLen, least := 0#usize }, joined'.lower) := by
  dsimp only
  let frameLen := if total < header.least then header.least else total
  let plan : tx.IpOnlyPlan :=
    { link_len := header.len, total, frame_len := frameLen, request := unit.requested }
  let s1 : Stack R MB :=
    { s.stack with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due }
  have hDue : tx.Stack.needs_ip_drain s1 = ok true := needs_ip_drain_of_offer ipClock prepared
  have hFast :
      tx.Stack.prepare_lower s.stack =
        ok (some (tx.LowerStep.Ip plan),
            { s.stack with link := headed, ip := ip, link_due := if headed.due < headed.arp_due then headed.due else headed.arp_due }) := by
    rw [prepare_lower_after_link_none cache linkClock idle]
    dsimp only [s1] at hDue
    rw [hDue, Std.bind_ok]
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_ip
    rw [StackEffect.Tx.prepare_ip_eq]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem l unit.requested = _ at resolved
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.stack.ip s.stack.last_now = _ at prepared
    by_cases hPad : total < header.least <;> by_cases hCached : headed.due < headed.arp_due <;>
      simp only [plan, frameLen, StackEffect.Tx.ipPrepare, StackEffect.Tx.linkHeader, prepared,
        resolved, added, hPad, hCached, ↓reduceIte, Stack.sync_link_due, bind_ok, Std.bind_ok,
        uncurry_apply_pair]
  have hChain :
      chainPrepare R MB ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
        ok (some { header with len := frameLen, least := 0#usize },
            ⟨headed, ip, .Upper header.len unit.requested total⟩) :=
    chainPrepare_offer_of_ip_ready s.stack control.networkPending idle prepared resolved added
  have hIface := StackDriven.Prepare.prepare_network_first tcp udp R MB _ _
    (joinedView s socketSet control).upper control.transportPending _ _ hChain
  refine ⟨hFast, ?_, ?_, ?_⟩
  · rw [related]
    exact hIface
  · refine Related.frame related
      (fun j => ⟨⟨headed, ip, .Upper header.len unit.requested total⟩, j.upper, .Lower⟩) rfl
  · rw [related]
    exact hChain

private def mkLinkOffer (header : layer.Header fictionet_interface_frames.Device) : tx.LowerStep :=
  .Link { len := header.len,
          frame_len := if header.len < header.least then header.least else header.len }

/-- A quiet second prepare may replace a wait for lower progress by the
finite wake reported by Link. An offered frame keeps the original retry. -/
def lowerRetryAfterPrepare (next : Option (layer.Header fictionet_interface_frames.Device))
    (retry : layer.Retry) (now wake : U64) : layer.Retry :=
  match retry, next with
  | .OnLowerProgress, none =>
    if wake > now then
      if wake != core.num.U64.MAX then .At wake else .OnLowerProgress
    else .OnLowerProgress
  | _, _ => retry

/-- IP refusal in `prepare_lower` vs `chainPrepare`, covering both
`needs_link_drain = true` and `needs_link_drain = false`. -/
theorem prepare_lower_ip_refused_any (s : Stack R MB)
    (link linkNext : StackDriven.LinkState) (ip ipNext : StackDriven.IpState R MB)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (why : fictionet_interface_datagrams.SendRefusal)
    (next : Option (layer.Header fictionet_interface_frames.Device))
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (empty : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header link unit.requested = ok (.Never why, link))
    (refused : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (second : linkTakes.LayerInst.prepare link s.last_now = ok (next, linkNext)) :
    tx.Stack.prepare_lower s =
      ok (next.map mkLinkOffer,
          { s with link := linkNext, ip := ipNext, link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }) ∧
    chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (next, ⟨linkNext, ipNext, next.elim .Nothing (fun _ => .Lower)⟩) := by
  let s1 : Stack R MB :=
    { s with link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have hDue : tx.Stack.needs_ip_drain s1 = ok true := needs_ip_drain_of_offer ipClock prepared
  constructor
  · rw [prepare_lower_after_link_none cache linkClock empty]
    dsimp only [s1] at hDue
    rw [hDue, Std.bind_ok]
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_ip
    change (do let (o, self1) ← tx.Stack.prepare_ip s1; _) = _
    rw [StackEffect.Tx.prepare_ip_never s1 ip ipNext unit why prepared resolved refused]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem link s.last_now = _ at second
    by_cases hEarlier : link.due < link.arp_due <;>
      simp only [s1, Stack.sync_link_due, hEarlier, ↓reduceIte, bind_tc_eq, Std.bind_assoc,
        Std.bind_ok, uncurry_apply_pair, tx.Stack.prepare_link, second]
    all_goals
      by_cases hNext : linkNext.due < linkNext.arp_due <;>
        cases next <;> simp [mkLinkOffer, hNext] <;> split <;> simp_all
  · unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem s.link s.last_now = _ at empty
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem link s.last_now = _ at second
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem link unit.requested = _ at resolved
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem R MB) s.ip s.last_now = _ at prepared
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (ipMem R MB) ip s.last_now why = _ at refused
    cases next <;>
      simp only [empty, prepared, resolved, refused, second, layer.prepare_lower,
        Std.bind_ok, uncurry_apply_pair] <;> rfl

/-- When IP drops a refused head and the second Link prepare is idle,
the lower prepare ends immediately. If the retained IP state has a
sendable offer at the same tick, the returned stack is still due. -/
theorem prepare_lower_idle_of_refused_head_with_ready_successor
    (s : Stack R MB)
    {link linkNext linkReady headed : StackDriven.LinkState} {ip ipNext ipReady : StackDriven.IpState R MB}
    {unit next : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    {header : layer.Header fictionet_interface_frames.Device} {total : Usize}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (idle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (refusal : linkTakes.LayerInst.header link unit.requested = ok (.Never why, link))
    (discarded : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (idleAfterRefusal : linkTakes.LayerInst.prepare link s.last_now = ok (none, linkNext))
    (idleAgain : linkTakes.LayerInst.prepare linkNext s.last_now = ok (none, linkReady))
    (nextOffer : (ipLayer R MB).prepare ipNext s.last_now = ok (some next, ipReady))
    (nextReady : linkTakes.LayerInst.header linkReady next.requested = ok (.Now header, headed))
    (size : header.len + next.len = ok total) :
    ∃ after, tx.Stack.prepare_lower s = ok (none, after) ∧ ¬ NetworkPrepareQuiet after := by
  let after :=
    { s with link := linkNext, ip := ipNext, link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }
  exact ⟨after,
    (prepare_lower_ip_refused_any s link linkNext ip ipNext unit why none .Nothing
      cache linkClock ipClock idle prepared refusal discarded idleAfterRefusal).1,
    not_networkPrepareQuiet_of_ip_ready (s := after) idleAgain nextOffer nextReady size⟩

/-- Read the actual ask from a lower prepare whose IP offer needs a next hop. -/
theorem prepare_lower_ip_ask_of_run {s out : Stack R MB}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)} {plan : Option tx.LowerStep}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (empty : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header link unit.requested = ok (.Later, link))
    (ran : tx.Stack.prepare_lower s = ok (plan, out)) :
    ∃ asked retry, StackEffect.Tx.askRetry
      { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
      unit.requested = ok (asked, some retry) := by
  let s1 : Stack R MB :=
    { s with link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have due : tx.Stack.needs_ip_drain s1 = ok true := needs_ip_drain_of_offer ipClock prepared
  dsimp only [s1] at due
  rw [prepare_lower_after_link_none cache linkClock empty, due, Std.bind_ok] at ran
  simp only [↓reduceIte] at ran
  unfold tx.Stack.prepare_lower_ip at ran
  obtain ⟨⟨_, _⟩, runIp, _⟩ := Library.bind_ok_inv ran
  rw [StackEffect.Tx.prepare_ip_eq] at runIp
  change StackEffect.Tx.ipPrepare R MB s.ip s.last_now = _ at prepared
  change StackEffect.Tx.linkHeader link unit.requested = _ at resolved
  simp only [prepared, resolved, Std.bind_ok, Std.bind_assoc, uncurry_apply_pair] at runIp
  obtain ⟨⟨asked, retry⟩, ask, _⟩ := Library.bind_ok_inv runIp
  have run := StackEffect.Tx.askRetry_ran ask
  have someRetry : ∃ r, retry = some r := by
    rcases run with ⟨waiting, requested, _⟩ | ⟨_, off⟩
    · exact StackDriven.Prepare.link_retry_some s1 unit.requested requested
    · exact ⟨.OnLowerProgress, off⟩
  obtain ⟨r, rfl⟩ := someRetry
  exact ⟨asked, r, ask⟩

/-- An IP deferral has a matching chain step when Link was asked. A lookup put
off records IP's deferral and keeps the Link state before the second prepare. -/
theorem prepare_lower_ip_deferred_any (s : Stack R MB)
    (link linkNext : StackDriven.LinkState) (asked : Stack R MB) (ip ipNext : StackDriven.IpState R MB)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (next : Option (layer.Header fictionet_interface_frames.Device))
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (retry : layer.Retry) (wake : U64)
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (empty : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : linkTakes.LayerInst.header link unit.requested = ok (.Later, link))
    (wait : StackEffect.Tx.askRetry
      { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
      unit.requested = ok (asked, some retry))
    (token : Option U128)
    (resolving : linkTakes.LayerInst.resolving_v6 asked.link unit.requested = ok (token, asked.link))
    (second : linkTakes.LayerInst.prepare asked.link s.last_now = ok (next, linkNext))
    (wakes : linkTakes.LayerInst.wake linkNext = ok wake)
    (deferred : (ipLayer R MB).deferred_for ip s.last_now (lowerRetryAfterPrepare next retry s.last_now wake) = ok ipNext) :
    tx.Stack.prepare_lower s =
      ok (next.map mkLinkOffer,
        { asked with
          link := linkNext, ip := ipNext
          link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }) ∧
    ((linkTakes.LayerInst.want_retry link s.last_now unit.requested = ok (some retry, asked.link) ∧
      asked = { s with
        link := asked.link, ip := ip
        link_due := if link.due < link.arp_due then link.due else link.arp_due } ∧
      chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now =
        ok (next, ⟨linkNext, ipNext, next.elim .Nothing (fun _ => .Lower)⟩)) ∨
    (asked = { s with
       link := link, ip := ip, lookups := .PutOff
       link_due := if link.due < link.arp_due then link.due else link.arp_due } ∧
      retry = .OnLowerProgress)) := by
  let s1 : Stack R MB :=
    { s with link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have hDue : tx.Stack.needs_ip_drain s1 = ok true := needs_ip_drain_of_offer ipClock prepared
  have askedRun := StackEffect.Tx.askRetry_ran wait
  have ⟨clock, offered⟩ : asked.last_now = s.last_now ∧ asked.ip = ip := by
    rcases askedRun with ⟨_, _, written⟩ | ⟨written, _⟩ <;> rw [written] <;> exact ⟨rfl, rfl⟩
  constructor
  · rw [prepare_lower_after_link_none cache linkClock empty]
    dsimp only [s1] at hDue
    rw [hDue, Std.bind_ok]
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_ip
    change (do let (o, self1) ← tx.Stack.prepare_ip s1; _) = _
    rw [StackEffect.Tx.prepare_ip_later s1 ip unit asked (some retry) prepared resolved wait]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      linkMem asked.link s.last_now = _ at second
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      linkMem linkNext = _ at wakes
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) ip s.last_now (lowerRetryAfterPrepare next retry s.last_now wake) = _ at deferred
    by_cases hEarlier : asked.link.due < asked.link.arp_due <;>
      simp only [Stack.sync_link_due, hEarlier, ↓reduceIte, bind_tc_eq, Std.bind_assoc,
        Std.bind_ok, uncurry_apply_pair, tx.Stack.prepare_link, clock, offered, second]
    all_goals
      by_cases hNext : linkNext.due < linkNext.arp_due <;>
        cases next <;> cases retry <;>
        simp [mkLinkOffer, hNext, lowerRetryAfterPrepare, core.option.Option.is_none, wakes] at deferred ⊢
    all_goals
      first
      | simp [deferred]
      | split <;> (try split) <;> simp_all [ipMem]
  · rcases askedRun with ⟨waiting, requested, wrote⟩ | ⟨wrote, hRetry⟩
    · have hLink : asked.link = waiting := by rw [wrote]
      refine .inl ⟨by simpa only [hLink] using requested, ?_, ?_⟩
      · rw [wrote]
      rw [hLink] at second resolving
      unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        linkMem s.link s.last_now = _ at empty
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        linkMem waiting s.last_now = _ at second
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        linkMem link unit.requested = _ at resolved
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
        linkMem link s.last_now unit.requested = _ at requested
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        linkMem linkNext = _ at wakes
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (ipMem R MB) s.ip s.last_now = _ at prepared
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
        (ipMem R MB) ip s.last_now (lowerRetryAfterPrepare next retry s.last_now wake) = _ at deferred
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
        linkMem waiting unit.requested = _ at resolving
      cases token <;> cases next <;> cases retry <;>
        simp [empty, prepared, resolved, requested, second, layer.prepare_lower,
          Std.bind_ok, uncurry_apply_pair, lowerRetryAfterPrepare, core.option.Option.is_none, wakes,
          resolving, layer.Layer.waiting_for_v6.default] at deferred ⊢
      all_goals
        first
        | simp [deferred]
        | split <;> (try split) <;> simp_all [ipMem]
    · exact .inr ⟨wrote, (Option.some.inj hRetry)⟩

/-- Lift any `chainPrepare` Link offer (including after IP refusal or deferral)
to `ifacePrepare` and `Poll.Related`. -/
theorem prepare_lower_lift_link_offer
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB) (nextStack : Stack R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (header : layer.Header fictionet_interface_frames.Device)
    (related : Related s socketSet control joined)
    (turnSame : nextStack.turn = s.stack.turn)
    (chain : chainPrepare R MB ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (some header, ⟨nextStack.link, nextStack.ip, .Lower⟩)) :
    let joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
      ⟨⟨nextStack.link, nextStack.ip, .Lower⟩, joined.upper, .Lower⟩
    ifacePrepare tcp udp R MB joined s.stack.last_now = ok (some header, joined') ∧
    Related { s with stack := nextStack } socketSet
      { control with networkPending := .Lower, transportPending := .Lower } joined' := by
  have hIface := StackDriven.Prepare.prepare_network_first tcp udp R MB _ _
    (joinedView s socketSet control).upper control.transportPending _ _ chain
  refine ⟨?_, ?_⟩
  · rw [related]
    exact hIface
  · refine Related.frame related
      (fun j => ⟨⟨nextStack.link, nextStack.ip, .Lower⟩, j.upper, .Lower⟩) ?_
    simp [joinedView, turnSame]


#print axioms link_prepare_least_zero
#print axioms ip_prepare_when_stack_skips
#print axioms chainPrepare_pending_irrel
#print axioms networkPrepareQuiet_iff
#print axioms prepare_lower_both_idle
#print axioms prepare_lower_iface_link_ready
#print axioms chainPrepare_offer_of_ip_ready
#print axioms not_networkPrepareQuiet_of_ip_ready
#print axioms prepare_lower_iface_ip_ready
#print axioms prepare_lower_ip_refused_any
#print axioms prepare_lower_idle_of_refused_head_with_ready_successor
#print axioms prepare_lower_ip_deferred_any
#print axioms prepare_lower_lift_link_offer

end StackGlue.Poll

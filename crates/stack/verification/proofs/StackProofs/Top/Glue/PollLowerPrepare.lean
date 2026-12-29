import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.PreparedReady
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

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (ipLayer chainPrepare)
open StackEffect.Tx (ipMem)

variable {R MB : Usize}

/-! ## `prepare_lower` against `chainPrepare` -/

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
theorem ip_prepare_when_stack_skips (s : stackOn! lm R MB)
    (ipIdle : tx.Stack.needs_ip_drain lm.mem s = ok false)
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

private theorem link_due_eq_min {s : stackOn! lm R MB}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val) :
    (if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due) = s.link_due := by
  apply UScalar.eq_of_val_eq
  rw [cache]
  by_cases h : s.link.due < s.link.arp_due
  · have hVal : s.link.due.val < s.link.arp_due.val := h
    simp [h, Nat.min_eq_left (Nat.le_of_lt hVal)]
  · have hVal : ¬ (s.link.due.val < s.link.arp_due.val) := h
    simp [h, Nat.min_eq_right (Nat.le_of_not_lt hVal)]

private theorem needs_ip_drain_total (s : stackOn! lm R MB) :
    ∃ b, tx.Stack.needs_ip_drain lm.mem s = ok b := by
  rw [StackEffect.Tx.needs_ip_drain_eq]
  unfold fictionet_layer_ip.reasm.Reassembly.wake
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem needs_ip_drain_of_offer {s : stackOn! lm R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {ip : StackDriven.IpState R MB}
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip)) :
    tx.Stack.needs_ip_drain lm.mem s = ok true := by
  obtain ⟨b, hDrain⟩ := needs_ip_drain_total s
  cases b with
  | true => exact hDrain
  | false =>
    have hSkip := ip_prepare_when_stack_skips s hDrain ipClock
    rw [prepared] at hSkip
    obtain ⟨h, _, hEq⟩ := Library.bind_ok_inv hSkip.symm
    cases Library.ok_inj hEq

private theorem prepare_lower_after_link_none {s : stackOn! lm R MB}
    {l : lm.State}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (idle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, l)) :
    let s1 : stackOn! lm R MB :=
      { s with link := l, link_due := if l.due < l.arp_due then l.due else l.arp_due }
    tx.Stack.prepare_lower lm.mem s = (do
      let b ← tx.Stack.needs_ip_drain lm.mem s1
      if b then tx.Stack.prepare_lower_ip lm.mem s1
      else
        let h ← fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s1.ip.host s1.last_now
        ok (none, { s1 with ip := { s1.ip with host := h } })) := by
  dsimp only
  unfold tx.Stack.prepare_lower
  by_cases hDrain : ((s.link.owed_len > 0#usize) || (s.last_now >= s.link_due)) = true
  · have hNeeds : tx.Stack.needs_link_drain lm.mem s = ok true := by
      unfold tx.Stack.needs_link_drain; rw [hDrain]
    rw [hNeeds, Std.bind_ok]
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_link tx.Stack.prepare_link
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem s.link s.last_now = _ at idle
    rw [idle, Std.bind_ok, uncurry_apply_pair]
    by_cases hEarlier : l.due < l.arp_due <;>
      simp only [Stack.sync_link_due, hEarlier, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  · have hNeeds : tx.Stack.needs_link_drain lm.mem s = ok false := by
      unfold tx.Stack.needs_link_drain
      rw [Bool.eq_false_iff.mpr hDrain]
    rw [hNeeds, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hSkip := StackDriven.Prepare.link_prepare_when_stack_skips s hNeeds cache linkClock
    rw [idle, Result.ok.injEq, Prod.mk.injEq] at hSkip
    have hL : l = LinkEffect.advancedLink s.link s.last_now := hSkip.2
    have hAdv : fictionet_layer_link.Link.advance lm.mem s.link s.last_now = ok l := by
      rw [hL, LinkEffect.advance_eq]
    have hDueEq : (if l.due < l.arp_due then l.due else l.arp_due) = s.link_due := by
      rw [hL]; exact link_due_eq_min cache
    change fictionet_layer_link.Link.advance lm.mem s.link s.last_now >>= _ = _
    rw [hAdv, bind_tc_eq, Std.bind_ok]
    rw [hDueEq]

/-- The native joined prepare replaces its previous reservation in every
branch. It only reads the Link state, IP state, and tick. -/
theorem chainPrepare_pending_irrel (s : stackOn! lm R MB)
    (pending other : layer.Pending (fictionet_interface_packets.Frame U32)) :
    chainPrepare lm R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      chainPrepare lm R MB ⟨s.link, s.ip, other⟩ s.last_now := by
  unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
    layer.prepare_through layer.prepare_lower
  rfl

/-- Read the exact quiet lower receipt on the native stack independent of
the cursor's prior reservation. -/
def NetworkPrepareQuiet (s : stackOn! lm R MB) : Prop :=
  ∃ pending, chainPrepare lm R MB ⟨s.link, s.ip, .Nothing⟩ s.last_now = ok (none, ⟨s.link, s.ip, pending⟩)

theorem networkPrepareQuiet_iff (s : stackOn! lm R MB)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32)) :
    NetworkPrepareQuiet s ↔
      ∃ after, chainPrepare lm R MB ⟨s.link, s.ip, pending⟩ s.last_now = ok (none, ⟨s.link, s.ip, after⟩) := by
  unfold NetworkPrepareQuiet
  rw [chainPrepare_pending_irrel s pending .Nothing]

/-- A ready IP offer is the next combined frame when Link has no own frame. -/
theorem chainPrepare_offer_of_ip_ready
    (s : stackOn! lm R MB) (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    {l headed : lm.State} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {header : layer.Header fictionet_interface_frames.Device} {total : Usize}
    (idle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, l))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : lm.takes.LayerInst.header l unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total) :
    chainPrepare lm R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (some { header with len := if total < header.least then header.least else total, least := 0#usize },
        ⟨headed, ip, .Upper header.len unit.requested total⟩) := by
  unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [idle, Std.bind_ok, uncurry_apply_pair]
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    lm.mem l unit.requested = _ at resolved
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s.ip s.last_now = _ at prepared
  by_cases pad : total < header.least <;>
    simp only [prepared, resolved, added, pad, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]

/-- A ready IP offer under an idle Link rules out an exact quiet prepare. -/
theorem not_networkPrepareQuiet_of_ip_ready
    {s : stackOn! lm R MB} {l headed : lm.State} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    {header : layer.Header fictionet_interface_frames.Device} {total : Usize}
    (idle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, l))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : lm.takes.LayerInst.header l unit.requested = ok (.Now header, headed))
    (added : header.len + unit.len = ok total) :
    ¬ NetworkPrepareQuiet s := by
  rintro ⟨_, quiet⟩
  have offer := chainPrepare_offer_of_ip_ready s .Nothing idle prepared resolved added
  rw [quiet] at offer
  cases (Library.ok_pair_inj offer).1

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
theorem prepare_lower_ip_refused_any (s : stackOn! lm R MB)
    (link linkNext : lm.State) (ip ipNext : StackDriven.IpState R MB)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (why : fictionet_interface_datagrams.SendRefusal)
    (next : Option (layer.Header fictionet_interface_frames.Device))
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (empty : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : lm.takes.LayerInst.header link unit.requested = ok (.Never why, link))
    (refused : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (second : lm.takes.LayerInst.prepare link s.last_now = ok (next, linkNext)) :
    tx.Stack.prepare_lower lm.mem s =
      ok (next.map mkLinkOffer,
          { s with link := linkNext, ip := ipNext, link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }) ∧
    chainPrepare lm R MB ⟨s.link, s.ip, pending⟩ s.last_now =
      ok (next, ⟨linkNext, ipNext, next.elim .Nothing (fun _ => .Lower)⟩) := by
  let s1 : stackOn! lm R MB :=
    { s with link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have hDue : tx.Stack.needs_ip_drain lm.mem s1 = ok true := needs_ip_drain_of_offer ipClock prepared
  constructor
  · rw [prepare_lower_after_link_none cache linkClock empty]
    dsimp only [s1] at hDue
    rw [hDue, Std.bind_ok]
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_ip
    change (do let (o, self1) ← tx.Stack.prepare_ip lm.mem s1; _) = _
    rw [StackEffect.Tx.prepare_ip_never s1 ip ipNext unit why prepared resolved refused]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem link s.last_now = _ at second
    by_cases hEarlier : link.due < link.arp_due <;>
      simp only [s1, Stack.sync_link_due, hEarlier, ↓reduceIte, bind_tc_eq, Std.bind_assoc,
        Std.bind_ok, uncurry_apply_pair, tx.Stack.prepare_link, second]
    all_goals
      by_cases hNext : linkNext.due < linkNext.arp_due <;>
        cases next <;> simp [mkLinkOffer, hNext] <;> split <;> simp_all
  · unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem s.link s.last_now = _ at empty
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem link s.last_now = _ at second
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      lm.mem link unit.requested = _ at resolved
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
    (s : stackOn! lm R MB)
    {link linkNext linkReady headed : lm.State} {ip ipNext ipReady : StackDriven.IpState R MB}
    {unit next : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    {header : layer.Header fictionet_interface_frames.Device} {total : Usize}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (idle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (refusal : lm.takes.LayerInst.header link unit.requested = ok (.Never why, link))
    (discarded : (ipLayer R MB).unsent ip s.last_now why = ok ipNext)
    (idleAfterRefusal : lm.takes.LayerInst.prepare link s.last_now = ok (none, linkNext))
    (idleAgain : lm.takes.LayerInst.prepare linkNext s.last_now = ok (none, linkReady))
    (nextOffer : (ipLayer R MB).prepare ipNext s.last_now = ok (some next, ipReady))
    (nextReady : lm.takes.LayerInst.header linkReady next.requested = ok (.Now header, headed))
    (size : header.len + next.len = ok total) :
    ∃ after, tx.Stack.prepare_lower lm.mem s = ok (none, after) ∧ ¬ NetworkPrepareQuiet after := by
  let after :=
    { s with link := linkNext, ip := ipNext, link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }
  exact ⟨after,
    (prepare_lower_ip_refused_any s link linkNext ip ipNext unit why none .Nothing
      cache linkClock ipClock idle prepared refusal discarded idleAfterRefusal).1,
    not_networkPrepareQuiet_of_ip_ready (s := after) idleAgain nextOffer nextReady size⟩

/-- Read the actual ask from a lower prepare whose IP offer needs a next hop. -/
theorem prepare_lower_ip_ask_of_run {s out : stackOn! lm R MB}
    {link : lm.State} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)} {plan : Option tx.LowerStep}
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (empty : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : lm.takes.LayerInst.header link unit.requested = ok (.Later, link))
    (ran : tx.Stack.prepare_lower lm.mem s = ok (plan, out)) :
    ∃ asked retry, StackEffect.Tx.askRetry
      { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
      unit.requested = ok (asked, some retry) := by
  let s1 : stackOn! lm R MB :=
    { s with link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have due : tx.Stack.needs_ip_drain lm.mem s1 = ok true := needs_ip_drain_of_offer ipClock prepared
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
theorem prepare_lower_ip_deferred_any (s : stackOn! lm R MB)
    (link linkNext : lm.State) (asked : stackOn! lm R MB) (ip ipNext : StackDriven.IpState R MB)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (next : Option (layer.Header fictionet_interface_frames.Device))
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (retry : layer.Retry) (wake : U64)
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : s.link.now.val ≤ s.last_now.val)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val)
    (empty : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip))
    (resolved : lm.takes.LayerInst.header link unit.requested = ok (.Later, link))
    (wait : StackEffect.Tx.askRetry
      { s with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
      unit.requested = ok (asked, some retry))
    (token : Option U128)
    (resolving : lm.takes.LayerInst.resolving_v6 asked.link unit.requested = ok (token, asked.link))
    (second : lm.takes.LayerInst.prepare asked.link s.last_now = ok (next, linkNext))
    (wakes : lm.takes.LayerInst.wake linkNext = ok wake)
    (deferred : (ipLayer R MB).deferred_for ip s.last_now (lowerRetryAfterPrepare next retry s.last_now wake) = ok ipNext) :
    tx.Stack.prepare_lower lm.mem s =
      ok (next.map mkLinkOffer,
        { asked with
          link := linkNext, ip := ipNext
          link_due := if linkNext.due < linkNext.arp_due then linkNext.due else linkNext.arp_due }) ∧
    ((lm.takes.LayerInst.want_retry link s.last_now unit.requested = ok (some retry, asked.link) ∧
      asked = { s with
        link := asked.link, ip := ip
        link_due := if link.due < link.arp_due then link.due else link.arp_due } ∧
      chainPrepare lm R MB ⟨s.link, s.ip, pending⟩ s.last_now =
        ok (next, ⟨linkNext, ipNext, next.elim .Nothing (fun _ => .Lower)⟩)) ∨
    (asked = { s with
       link := link, ip := ip, lookups := .PutOff
       link_due := if link.due < link.arp_due then link.due else link.arp_due } ∧
      retry = .OnLowerProgress)) := by
  let s1 : stackOn! lm R MB :=
    { s with link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have hDue : tx.Stack.needs_ip_drain lm.mem s1 = ok true := needs_ip_drain_of_offer ipClock prepared
  have askedRun := StackEffect.Tx.askRetry_ran wait
  have ⟨clock, offered⟩ : asked.last_now = s.last_now ∧ asked.ip = ip := by
    rcases askedRun with ⟨_, _, written⟩ | ⟨written, _⟩ <;> rw [written] <;> exact ⟨rfl, rfl⟩
  constructor
  · rw [prepare_lower_after_link_none cache linkClock empty]
    dsimp only [s1] at hDue
    rw [hDue, Std.bind_ok]
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_ip
    change (do let (o, self1) ← tx.Stack.prepare_ip lm.mem s1; _) = _
    rw [StackEffect.Tx.prepare_ip_later s1 ip unit asked (some retry) prepared resolved wait]
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem asked.link s.last_now = _ at second
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      lm.mem linkNext = _ at wakes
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
        lm.mem s.link s.last_now = _ at empty
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        lm.mem waiting s.last_now = _ at second
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem link unit.requested = _ at resolved
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
        lm.mem link s.last_now unit.requested = _ at requested
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        lm.mem linkNext = _ at wakes
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (ipMem R MB) s.ip s.last_now = _ at prepared
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
        (ipMem R MB) ip s.last_now (lowerRetryAfterPrepare next retry s.last_now wake) = _ at deferred
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
        lm.mem waiting unit.requested = _ at resolving
      cases token <;> cases next <;> cases retry <;>
        simp [empty, prepared, resolved, requested, second, layer.prepare_lower,
          Std.bind_ok, uncurry_apply_pair, lowerRetryAfterPrepare, core.option.Option.is_none, wakes,
          resolving, layer.Layer.waiting_for_v6.default] at deferred ⊢
      all_goals
        first
        | simp [deferred]
        | split <;> (try split) <;> simp_all [ipMem]
    · exact .inr ⟨wrote, (Option.some.inj hRetry)⟩

#print axioms ip_prepare_when_stack_skips
#print axioms chainPrepare_pending_irrel
#print axioms networkPrepareQuiet_iff
#print axioms chainPrepare_offer_of_ip_ready
#print axioms not_networkPrepareQuiet_of_ip_ready
#print axioms prepare_lower_ip_refused_any
#print axioms prepare_lower_idle_of_refused_head_with_ready_successor
#print axioms prepare_lower_ip_deferred_any
end StackGlue.Poll

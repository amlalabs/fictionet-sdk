import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Effect.Tx.NeedsIpDrain
import StackProofs.Effect.Stack.SyncLinkDue

/-! # The choice of the next lower frame returns

Link is asked first, then IP, and Link again when it cannot send IP's packet yet, or ever. Each of
the calls returns from the state the one before it leaves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : FictionetSpec.Ip.Host.Whole.Six} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

private theorem due_returns (s : Stack R MB) : ∃ s', Stack.sync_link_due s = ok s' ∧
    s' = { s with link_due := s'.link_due } := by
  rw [StackEffect.sync_link_due_eq]
  split <;> exact ⟨_, rfl, rfl⟩

/-- Link's own preparation, with the cached deadline. -/
theorem prepare_link_returns {s : Stack R MB} {ll lh} (live : pack.Rel₁ s.link ll lh) :
    ∃ plan mid ll', tx.Stack.prepare_link s = ok (plan, mid) ∧ pack.Rel₁ mid.link ll' lh ∧
      mid = { s with link := mid.link, link_due := mid.link_due } := by
  obtain ⟨next, link, es, run, live', _⟩ := pack.m₁.prepare s.last_now live
  obtain ⟨mid, due, shape⟩ := due_returns { s with link }
  have linkIs : mid.link = link := by rw [shape]
  have whole : mid = { s with link := mid.link, link_due := mid.link_due } := by rw [linkIs]; exact shape
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
    s.link s.last_now = _ at run
  unfold tx.Stack.prepare_link
  simp only [run, Std.bind_ok, uncurry_apply_pair, due]
  cases next with
  | none => exact ⟨none, mid, _, rfl, by rw [linkIs]; exact live', whole⟩
  | some hd =>
    dsimp only
    split <;> exact ⟨_, mid, _, rfl, by rw [linkIs]; exact live', whole⟩

/-- The header Link puts before a packet is at most the Ethernet header. -/
private theorem link_header_short {link headed : StackDriven.LinkState} {rq : fictionet_interface_packets.Frame U32}
    {hd : layer.Header fictionet_interface_frames.Device} (run : linkTakes.LayerInst.header link rq = ok (.Now hd, headed)) :
    hd.len.val ≤ 14 := by
  have read := LinkEffect.header_answer_of_ok StackEffect.Tx.linkMem link headed rq (.Now hd) run
  cases (LinkEffect.header_effect StackEffect.Tx.linkMem link rq (.Now hd)).mp read with
  | bare _ _ _ => simp
  | v4 _ _ _ four => cases four; simp [LinkEffect.resolvedHeader, fictionet_layer_link.HEADER]
  | v6 _ _ _ _ sixth => cases sixth; simp [LinkEffect.resolvedHeader, fictionet_layer_link.HEADER]

/-- `want_retry` is `want`, and the deadline read after it. -/
private theorem want_retry_returns {link waiting : StackDriven.LinkState} {now wake : U64}
    {rq : fictionet_interface_packets.Frame U32} (want : linkTakes.LayerInst.want link now rq = ok waiting)
    (wakes : linkTakes.LayerInst.wake waiting = ok wake) :
    ∃ retry, linkTakes.LayerInst.want_retry link now rq = ok (some retry, waiting) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want _ link now rq = _ at want
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake _ waiting = _ at wakes
  change ∃ retry, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry _ link now rq = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
  rw [want, Std.bind_ok, wakes, Std.bind_ok]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- IP keeps the time to try again. -/
private theorem deferred_for_returns {ip : StackDriven.IpState R MB} {l h} {now : U64} (retry : layer.Retry)
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor ip l h) :
    ∃ held, (ipTakes R MB).LayerInst.deferred_for ip now retry = ok held := by
  obtain ⟨held, _, plain, _, rel, _⟩ := ipNativeUnifiedRel_prepared_deferred now live
  obtain ⟨c, e4', e6, r4, r6, st, at_⟩ := rel
  obtain ⟨front, read, _⟩ := IpLayerQueue.front_spec (StackEffect.Tx.ipMem R MB) held.host.icmp st.q.owed at_.inv.shadowRouted.owed
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (StackEffect.Tx.ipMem R MB) ip now = _ at plain
  change ∃ held, fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (StackEffect.Tx.ipMem R MB) ip now retry = _
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
  erw [plain]
  rw [Std.bind_ok]
  erw [read]
  rw [Std.bind_ok]
  cases front <;> exact ⟨_, rfl⟩

/-- IP's packet, with the header Link puts before it, or what Link has instead. -/
theorem prepare_lower_ip_returns (ipMtu : cfg.mtu.val = mtu.val) {s : Stack R MB} {ll lh il ih}
    (linkLive : pack.Rel₁ s.link ll lh) (ipLive : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.ip il ih)
    (clock : s.ip.host.now.val ≤ callTime s.last_now) : ∃ plan mid, tx.Stack.prepare_lower_ip s = ok (plan, mid) := by
  have spec := ipNativeUnifiedRel_admittedClockSpec (R := R) (MB := MB) cfg e4 g4 g6 six ctor mtu ipMtu
  obtain ⟨unit, ip, es, ipRun, ipNext, _, some_, _⟩ := spec.prepareAt s.last_now ipLive clock
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
    s.ip s.last_now = _ at ipRun
  unfold tx.Stack.prepare_lower_ip tx.Stack.prepare_ip
  simp only [ipRun, Std.bind_ok, uncurry_apply_pair]
  cases unit with
  | none => exact ⟨none, { s with ip }, by simp only [Std.bind_ok, uncurry_apply_pair]⟩
  | some unit =>
    obtain ⟨short, _, _, _, drops, _⟩ := some_ unit rfl
    obtain ⟨sending, headed, header, headedLive, _⟩ := pack.m₁.header unit.requested linkLive
    have headerRun := header
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s.link unit.requested = _ at headerRun
    simp only [headerRun, Std.bind_ok, uncurry_apply_pair]
    cases sending with
    | Now hd =>
      have small := link_header_short header
      have bound : unit.len.val ≤ 65535 := short
      obtain ⟨total, added, _⟩ := Library.ok_of_spec (Usize.add_spec (x := hd.len) (y := unit.len) (by scalar_tac))
      obtain ⟨mid, due, _⟩ := due_returns { s with link := headed, ip }
      simp only [added, Std.bind_ok]
      split <;> simp only [Std.bind_ok, uncurry_apply_pair, due] <;> exact ⟨_, _, rfl⟩
    | Never why =>
      obtain ⟨dropped, _, unsent, _⟩ := drops why
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        ip s.last_now why = _ at unsent
      obtain ⟨mid, due, shape⟩ := due_returns { s with link := headed, ip := dropped }
      obtain ⟨plan, last, _, again, _⟩ := prepare_link_returns (s := mid) (by rw [shape]; exact headedLive)
      simp only [unsent, Std.bind_ok, uncurry_apply_pair, due, again]
      cases plan <;> exact ⟨_, _, rfl⟩
    | Later =>
      obtain ⟨waiting, _, want, waitingLive, _⟩ := pack.m₁.want s.last_now unit.requested headedLive
      obtain ⟨wake, wakes, _⟩ := pack.m₁.wake waitingLive
      obtain ⟨retry, retries⟩ := want_retry_returns want wakes
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        headed s.last_now unit.requested = _ at retries
      obtain ⟨mid, due, shape⟩ := due_returns { s with link := waiting, ip }
      obtain ⟨plan, last, _, again, lastLive, lastShape⟩ := prepare_link_returns (s := mid) (by rw [shape]; exact waitingLive)
      have lastIp : last.ip = ip := by rw [lastShape, shape]
      have held : ∀ r, ∃ kept, fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          last.ip last.last_now r = ok kept := fun r => deferred_for_returns r (lastIp ▸ ipNext)
      obtain ⟨linkWake, linkWakes, _⟩ := pack.m₁.wake lastLive
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        last.link = _ at linkWakes
      simp only [retries, Std.bind_ok, uncurry_apply_pair, due, again]
      cases plan <;> cases retry <;> simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, linkWakes]
      all_goals repeat' first | split | simp only [Std.bind_ok, uncurry_apply_pair]
      all_goals
        rw [Classical.choose_spec (held _)]
        simp only [Std.bind_ok]
        exact ⟨_, _, rfl⟩

private theorem needs_ip_returns (s : Stack R MB) : ∃ b, tx.Stack.needs_ip_drain s = ok b := by
  have retry := StackEffect.Tx.identification_retry_due_eq s
  change fictionet_layer_ip.Host.identification_retry_due
    (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
    s.ip.host s.last_now = _ at retry
  unfold tx.Stack.needs_ip_drain
  rw [retry, Std.bind_ok]
  split
  · exact ⟨_, rfl⟩
  · simp only [lift, fictionet_layer_ip.reasm.Reassembly.wake, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- IP is asked, or its clock alone moves. -/
private theorem prepare_after_link_returns (ipMtu : cfg.mtu.val = mtu.val) {s : Stack R MB} {ll lh il ih}
    (linkLive : pack.Rel₁ s.link ll lh) (ipLive : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.ip il ih)
    (clock : s.ip.host.now.val ≤ callTime s.last_now) {b : Bool} (needs : tx.Stack.needs_ip_drain s = ok b) :
    ∃ plan mid, (if b then tx.Stack.prepare_lower_ip s else do
      let h ← fictionet_layer_ip.Host.path_mtu_clock
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip.host s.last_now
      ok (none, { s with ip := { s.ip with host := h } })) = ok (plan, mid) := by
  cases b with
  | true => exact prepare_lower_ip_returns ipMtu linkLive ipLive clock
  | false =>
    have spec := ipNativeUnifiedRel_admittedClockSpec (R := R) (MB := MB) cfg e4 g4 g6 six ctor mtu ipMtu
    obtain ⟨_, _, _, ran, _⟩ := spec.prepareAt s.last_now ipLive clock
    have skips := ip_prepare_when_stack_skips s needs (clock.trans (Nat.min_le_left _ _))
    obtain ⟨host, clocked, _⟩ := Library.bind_ok_inv (skips.symm.trans ran)
    change fictionet_layer_ip.Host.path_mtu_clock
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.ip.host s.last_now = _ at clocked
    simp only [Bool.false_eq_true, ↓reduceIte, clocked, Std.bind_ok]
    exact ⟨_, _, rfl⟩

/-- **The next lower frame, or none, is chosen** from a Link and an IP at their histories. -/
theorem prepare_lower_returns (ipMtu : cfg.mtu.val = mtu.val) {s : Stack R MB} {ll lh il ih} (ready : LowerStackReady s)
    (linkLive : pack.Rel₁ s.link ll lh) (ipLive : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.ip il ih)
    (clock : s.ip.host.now.val ≤ callTime s.last_now) : ∃ plan mid, tx.Stack.prepare_lower s = ok (plan, mid) := by
  obtain ⟨b, first⟩ : ∃ b, tx.Stack.needs_link_drain s = ok b := ⟨_, rfl⟩
  unfold tx.Stack.prepare_lower
  rw [first, Std.bind_ok]
  cases b with
  | true =>
    simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_link
    obtain ⟨plan, mid, _, prepared, midLive, shape⟩ := prepare_link_returns linkLive
    simp only [prepared, Std.bind_ok, uncurry_apply_pair]
    cases plan with
    | some plan => exact ⟨_, _, rfl⟩
    | none =>
      obtain ⟨needs, asks⟩ := needs_ip_returns mid
      simp only [asks, Std.bind_ok]
      have ipIs : mid.ip = s.ip := by rw [shape]
      have nowIs : mid.last_now = s.last_now := by rw [shape]
      exact prepare_after_link_returns ipMtu midLive (ipIs ▸ ipLive) (by rw [ipIs, nowIs]; exact clock) asks
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, LinkEffect.advance_eq, Std.bind_ok]
    obtain ⟨_, _, _, ran, idleLive, _⟩ := pack.m₁.prepare s.last_now linkLive
    have skips := StackDriven.Prepare.link_prepare_when_stack_skips s first ready.linkDue ready.linkClock
    cases Library.ok_inj (skips.symm.trans ran)
    obtain ⟨needs, asks⟩ := needs_ip_returns { s with link := LinkEffect.advancedLink s.link s.last_now }
    simp only [asks, Std.bind_ok]
    exact prepare_after_link_returns (s := { s with link := LinkEffect.advancedLink s.link s.last_now }) ipMtu idleLive
      ipLive clock asks

#print axioms prepare_lower_returns
#print axioms prepare_link_returns
#print axioms prepare_lower_ip_returns

end StackGlue.Poll

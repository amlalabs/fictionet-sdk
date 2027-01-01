import LinkLayer.Top.ReceiveLimit
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerLimit
import StackProofs.Top.Glue.PollReturnsLowerWrite
import StackProofs.Top.Glue.PollReturnsSteps

/-! # One lower step returns

The frame is chosen, the device is asked for room once, and the frame is written into what it
lends. Its length is at most the one the device is said to take. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

open LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {Holds : D → Prop} {most : Nat}

private theorem zeros (n : Usize) : ∃ out : Slice U8, out.length = n.val :=
  ⟨Slice.from (List.replicate n.val 0#u8) (by rw [List.length_replicate]; scalar_tac),
    by rw [Slice.length, Slice.from_val, List.length_replicate]⟩

/-- The request for room. -/
theorem DeviceSends.lent (sends : DeviceSends driver Holds most) {dev : D} (holds : Holds dev) (now : fictionet_core.Time)
    {len : Usize} (fits : len.val ≤ most) : ∃ room back, iface.egress.lent driver dev now len = ok (room, back) ∧
      (room = none → Holds (back none)) ∧
      ∀ buffer, room = some buffer → len.val ≤ buffer.length ∧ ∀ written : Slice U8, written.length = buffer.length →
        ∃ next, driver.send (back (some written)) = ok next ∧ Holds next := by
  obtain ⟨raw, back, ask, refused, given⟩ := sends.transmit now holds fits
  unfold iface.egress.lent
  simp only [ask, Std.bind_ok, uncurry_apply_pair]
  cases raw with
  | none => exact ⟨none, _, rfl, fun _ => refused (.inl rfl), fun _ some_ => by cases some_⟩
  | some buffer =>
    dsimp only
    split
    · rename_i enough
      exact ⟨some buffer, _, rfl, fun none_ => (by cases none_), fun _ same => by
        cases same; exact ⟨enough, given buffer rfl enough⟩⟩
    · rename_i short
      exact ⟨none, _, rfl, fun _ => refused (.inr ⟨buffer, rfl, Nat.lt_of_not_le short⟩), fun _ some_ => by cases some_⟩

/-- A frame that is chosen is sent, or the device has no room. -/
theorem lower_send_returns (sends : DeviceSends driver Holds most) {dev : D} (holds : Holds dev) (now : fictionet_core.Time)
    {s : stackOn! lm im} {plan : tx.LowerStep} {len : Usize} (length : tx.LowerStep.frame_len plan = ok len)
    (fits : len.val ≤ most) (writes : ∀ room : Slice U8, len.val ≤ room.length →
      ∃ out bytes, tx.Stack.emit_lower lm.mem im.mem s plan room = ok (out, bytes) ∧ bytes.length = room.length) :
    ∃ went out dev', iface.egress.InterfaceOf.lower_send lm.mem im.mem driver s now dev plan = ok (went, out, dev') ∧ Holds dev' := by
  obtain ⟨room, back, ask, refused, given⟩ := sends.lent holds now fits
  unfold iface.egress.InterfaceOf.lower_send
  simp only [length, ask, Std.bind_ok, uncurry_apply_pair]
  cases room with
  | none => exact ⟨_, _, _, rfl, refused rfl⟩
  | some buffer =>
    obtain ⟨enough, sent⟩ := given buffer rfl
    obtain ⟨out, bytes, wrote, same⟩ := writes buffer enough
    obtain ⟨next, send, holds'⟩ := sent bytes same
    exact ⟨.Sent, out, next, by simp only [wrote, send, Std.bind_ok, uncurry_apply_pair], holds'⟩

section Chosen

variable {E : Type} {linkBase : lm.State} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

/-- What bare IP has beside its relation: Link writes no frame of its own there, puts nothing before a
packet, and refuses one longer than the MTU. -/
structure BareLinkFacts (pack : LinkBundlePack linkBase mtu E) (medium : fictionet_layer_link.Medium) : Prop where
  silent : medium = .Ip → ∀ {link ll lh now hd next}, pack.Rel₁ link ll lh →
    lm.takes.LayerInst.prepare link now = ok (some hd, next) → False
  plain : medium = .Ip → ∀ {link ll lh rq hd next}, pack.Rel₁ link ll lh →
    lm.takes.LayerInst.header link rq = ok (.Now hd, next) → hd.len.val = 0 ∧ hd.least.val = 0 ∧ rq.bytes.val ≤ mtu.val

/-- What is known of a chosen frame: its length, and that it is written. -/
def LowerWritable (mtu : U32) (medium : fictionet_layer_link.Medium) (s : stackOn! lm im) (plan : tx.LowerStep) : Prop :=
  ∃ len, tx.LowerStep.frame_len plan = ok len ∧ len.val ≤ _root_.Link.Calls.linkMaxFrameFor mtu ∧
    (medium = .Ip → len.val ≤ mtu.val) ∧ ∀ room : Slice U8, len.val ≤ room.length →
      ∃ out bytes, tx.Stack.emit_lower lm.mem im.mem s plan room = ok (out, bytes) ∧ bytes.length = room.length

variable {medium : fictionet_layer_link.Medium}

/-- A frame Link prepared. -/
private theorem link_writable (bare : BareLinkFacts pack medium) {s mid : stackOn! lm im} {link : lm.State} {ll lh}
    {next : Option (layer.Header fictionet_interface_frames.Device)} (live : pack.Rel₁ link ll lh)
    (nowIs : mid.last_now = s.last_now) (run : lm.takes.LayerInst.prepare link s.last_now = ok (next, mid.link)) :
    ∀ plan, next.map (fun hd => tx.LowerStep.Link { len := hd.len, frame_len := hd.len }) = some plan →
      LowerWritable mtu medium mid plan := by
  intro plan chosen
  cases next with
  | none => cases chosen
  | some hd =>
    cases chosen
    obtain ⟨_, _, _, ran, _, _, some_, _⟩ := pack.m₁.prepare s.last_now live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    obtain ⟨_, sized, _, emits, _⟩ := some_ hd rfl
    refine ⟨hd.len, rfl, sized, fun ip => (bare.silent ip live run).elim, fun room enough => ?_⟩
    refine emit_link_returns enough fun out size => ?_
    obtain ⟨link, wire, _, emit, _⟩ := emits out size
    exact ⟨link, wire, by rw [nowIs]; exact emit⟩

/-- **Every frame that is chosen can be written.** -/
theorem chosen_writable (bare : BareLinkFacts pack medium) (ipMtu : cfg.mtu.val = mtu.val) {s mid : stackOn! lm im}
    {ll lh il ih} (ready : LowerStackReady s) (linkLive : pack.Rel₁ s.link ll lh)
    (ipLive : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.ip il ih) (clock : s.ip.host.now.val ≤ callTime s.last_now)
    {plan : tx.LowerStep} (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (some plan, mid)) : LowerWritable mtu medium mid plan := by
  obtain ⟨⟨_, _, prepared⟩, shape⟩ := coldWildcardLowerPrepared_of_run ready run
  have nowIs : mid.last_now = s.last_now := by rw [shape]
  have idle : ∀ {link}, lm.takes.LayerInst.prepare s.link s.last_now = ok (none, link) → ∃ ll', pack.Rel₁ link ll' lh := by
    intro link idle
    obtain ⟨_, _, es, ran, live, _⟩ := pack.m₁.prepare s.last_now linkLive
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran.symm.trans idle)
    exact ⟨_, live⟩
  have heads : ∀ {link ll headed o} (rq : fictionet_interface_packets.Frame U32), pack.Rel₁ link ll lh →
      lm.takes.LayerInst.header link rq = ok (o, headed) → pack.Rel₁ headed ll lh := by
    intro link ll headed o rq live run
    obtain ⟨_, _, ran, live', _⟩ := pack.m₁.header rq live
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    exact live'
  generalize chosen : some plan = offer at prepared
  cases prepared with
  | idle => cases chosen
  | link linkReady => exact link_writable (next := some _) bare linkLive nowIs linkReady _ chosen.symm
  | refused linkIdle _ never _ again =>
    obtain ⟨_, live⟩ := idle linkIdle
    exact link_writable bare (heads _ live never) nowIs again _ chosen.symm
  | @deferred _ _ after _ _ _ _ _ linkIdle _ later wanted again =>
    obtain ⟨_, live⟩ := idle linkIdle
    have waiting : ∃ lw, pack.Rel₁ after lw lh := by
      rcases wanted with wanted | ⟨rfl, -⟩
      · obtain ⟨_, _, want, waiting, _⟩ := pack.m₁.want s.last_now _ (heads _ live later)
        cases Library.ok_inj (want.symm.trans (LinkLayerTop.want_of_want_retry _ wanted))
        exact ⟨_, waiting⟩
      · exact ⟨_, heads _ live later⟩
    obtain ⟨_, waiting⟩ := waiting
    exact link_writable bare waiting nowIs again _ chosen.symm
  | @ip link unit hd total linkIdle ipReady resolved size =>
    cases chosen
    obtain ⟨_, live⟩ := idle linkIdle
    have spec := ipNativeUnifiedRel_admittedClockSpec (im := im) cfg e4 g4 g6 six ctor mtu ipMtu
    obtain ⟨_, _, _, ipRan, _, _, ipSome, _⟩ := spec.prepareAt s.last_now ipLive clock
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipRan.symm.trans ipReady)
    obtain ⟨_, whole, _, emits, _⟩ := ipSome unit rfl
    obtain ⟨_, _, ran, headedLive, _, now_, _⟩ := pack.m₁.header unit.requested live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans resolved)
    obtain ⟨_, _, wraps, _⟩ := now_ hd rfl
    change unit.len.val = unit.requested.bytes.val at whole
    have wrapped : ∀ out : Slice U8, out.length = total.val → ∃ link wire,
        lm.takes.LayerInst.wrap mid.link s.last_now unit.requested out = ok (link, wire) ∧
          max hd.least.val total.val ≤ _root_.Link.Calls.linkMaxFrameFor mtu := by
      intro out length
      obtain ⟨link, wire, _, wrap, same, _, sized, _⟩ := wraps s.last_now out (by omega) (by
        change out.length - hd.len.val = unit.requested.bytes.val; omega)
      refine ⟨link, wire, wrap, ?_⟩
      change (pad hd.least.val wire.val).length ≤ _ at sized
      rw [pad_length] at sized
      change wire.val.length = out.length at same
      omega
    have frame : (if total < hd.least then hd.least else total).val = max hd.least.val total.val := by
      split
      · rename_i less; have : total.val < hd.least.val := less; omega
      · rename_i more; have : ¬ total.val < hd.least.val := more; omega
    refine ⟨_, rfl, ?_, fun ip => ?_, fun room enough => ?_⟩
    · obtain ⟨_, _, _, bound⟩ := wrapped (zeros total).choose (zeros total).choose_spec
      rw [frame]; exact bound
    · obtain ⟨none_, least, small⟩ := bare.plain ip live resolved
      rw [frame]; omega
    · refine emit_ip_returns (by dsimp only; omega) (by dsimp only; rw [frame]; omega) enough (fun out length => ?_) fun out length => ?_
      · obtain ⟨ip, packet, _, emit, _⟩ := emits out (by dsimp only at length; omega)
        exact ⟨ip, packet, by rw [nowIs]; exact emit⟩
      · obtain ⟨link, wire, wrap, _⟩ := wrapped out length
        exact ⟨link, wire, by rw [nowIs]; exact wrap⟩

end Chosen

/-- The facts of bare IP, from the Link of the profile. -/
private theorem bare_link_facts {p : PublicProfile} (b : PublicBase p) : BareLinkFacts b.link b.medium where
  silent ip _ _ _ _ _ _ live run := by
    rw [b.linkRel, ip] at live
    obtain ⟨⟨_, body⟩, -⟩ := live
    cases (Library.ok_pair_inj ((LinkLayerBareIp.bare_prepare_none body.inv _).symm.trans run)).1
  plain ip link _ _ rq hd next live run := by
    rw [b.linkRel, ip] at live
    have bareMedium : link.medium = .Ip := live.1.medium_eq
    obtain ⟨⟨_, body⟩, -⟩ := live
    have read := LinkEffect.header_answer_of_ok p.link.mem link next rq (.Now hd) run
    have wide : link.device_mtu.val = b.mtu.val := by rw [← b.linkMtu]; exact body.inv.device_mtu_eq.1.symm
    cases (LinkEffect.header_effect p.link.mem link rq (.Now hd)).mp read with
    | bare _ fits _ =>
      refine ⟨rfl, rfl, ?_⟩
      have small : rq.bytes.val ≤ (LinkEffect.sendMtu link rq.next_hop).val := Nat.le_of_not_lt fits
      have same : (LinkEffect.sendMtu link rq.next_hop).val = link.device_mtu.val := by
        unfold LinkEffect.sendMtu
        cases rq.next_hop with
        | V4 _ => rfl
        | V6 _ => exact congrArg UScalar.val body.inv.s_mtu
      omega
    | v4 _ ethernet => rw [bareMedium] at ethernet; cases ethernet
    | v6 _ _ ethernet => rw [bareMedium] at ethernet; cases ethernet

/-- **One lower step returns from any reached state**, and the device stands as before. -/
theorem PublicReached.lower_step_returns {p : PublicProfile} {before : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {Holds : p.D → Prop} (sends : DeviceSends p.driver Holds m.base.frameMost)
    (holds : Holds before.dev) (now : fictionet_core.Time) : ∃ went stack dev,
      iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver before.ifaceState.stack now before.dev = ok (went, stack, dev) ∧
      Holds dev := by
  have ready : LowerStackReady (unlimitedStack before.ifaceState.stack) :=
    ⟨reached.lower.ready.linkDue, reached.lower.ready.linkClock, reached.lower.ready.ipClock⟩
  have aligned : ∀ {s : stackOn! p.link p.ip} {ll lh il ih}, LowerStackReady s → m.base.link.Rel₁ s.link ll lh →
      IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart s.ip il ih →
      s.ip.host.now.val ≤ callTime s.last_now →
      (∀ {header link}, p.link.takes.LayerInst.prepare s.link s.last_now = ok (header, link) →
        LinkLayerTop.LinkCalled .DEFAULT False link) → ∃ went stack dev,
        iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s now before.dev = ok (went, stack, dev) ∧ Holds dev := by
    intro s ll lh il ih ready linkLive ipLive clock called
    obtain ⟨plan, mid, prepared⟩ := prepare_lower_returns m.base.ipMtu ready linkLive ipLive clock called
    unfold iface.egress.InterfaceOf.lower_step
    simp only [prepared, Std.bind_ok, uncurry_apply_pair]
    cases plan with
    | none => exact ⟨_, _, _, rfl, holds⟩
    | some plan =>
      obtain ⟨len, length, bound, bare, writes⟩ := chosen_writable (bare_link_facts m.base) m.base.ipMtu ready linkLive ipLive
        clock prepared
      refine lower_send_returns sends holds now length ?_ writes
      unfold PublicBase.frameMost
      split
      · rename_i ip; exact bare ip
      · exact bound
  have called : LinkLayerTop.LinkCalled .DEFAULT False (unlimitedStack before.ifaceState.stack).link :=
    reached.lower.called.set_receive_limit (LinkLayerTop.set_receive_limit_eq p.link.mem _ _)
  have free : ∃ went stack dev, iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver (unlimitedStack before.ifaceState.stack) now
      before.dev = ok (went, stack, dev) ∧ Holds dev := by
    rcases reached.lower.lower with staged | there
    · have media := m.base.linkClock.atTarget_fields staged.link
      have time := m.base.linkClock.atTarget_clock staged.link
      have late := callNow_eq_of_le_max_instant_ms reached.lower.maxTime
      obtain ⟨went, stack, dev, ran, kept⟩ := aligned
        (s := { unlimitedStack before.ifaceState.stack with
          link := m.base.linkClock.atTarget (unlimitedStack before.ifaceState.stack).link m.linkTarget })
        ⟨by rw [media.2.1, media.2.2.1]; exact ready.linkDue, by
          rw [time]; have := staged.targetTime; rw [late.2] at this; exact this, ready.ipClock⟩
        (m.base.linkClock.at_target staged.link) staged.ip staged.clock fun ran =>
          called.prepare ((m.base.linkClock.prepare_bridge staged.link staged.targetTime).trans ran)
      refine ⟨went, stack, dev, ?_, kept⟩
      unfold iface.egress.InterfaceOf.lower_step at ran ⊢
      rw [m.base.linkClock.prepare_lower_bridge staged.link staged.targetTime]
      exact ran
    · exact aligned ready there.link there.ip there.clock called.prepare
  obtain ⟨_, _, _, ran, kept⟩ := free
  have same := LowerLimit.lower_step_free p.driver before.ifaceState.stack core.num.Usize.MAX now before.dev
  change iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver (unlimitedStack before.ifaceState.stack) now before.dev = _ at same
  obtain ⟨⟨went, stack, dev⟩, own, rest⟩ := Library.bind_ok_inv (same.symm.trans ran)
  have devs : dev = _ := congrArg (fun r => r.2.2) (Library.ok_inj rest)
  exact ⟨went, stack, dev, own, devs ▸ kept⟩

#print axioms chosen_writable
#print axioms PublicReached.lower_step_returns
#print axioms DeviceSends.lent
#print axioms lower_send_returns

end StackGlue.Poll

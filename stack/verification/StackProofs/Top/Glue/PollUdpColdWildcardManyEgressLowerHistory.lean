import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerState
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareCall

/-! # Link's and IP's relations through one lower preparation and its frame -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : FictionetSpec.Ip.Host.Whole.Six}
variable {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

/-- The state part of `want_retry` is `want`. -/
private theorem want_of_want_retry {link waiting : StackDriven.LinkState} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {retry : Option layer.Retry}
    (run : linkTakes.LayerInst.want_retry link now rq = ok (retry, waiting)) :
    linkTakes.LayerInst.want link now rq = ok waiting := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
    _ link now rq = _ at run
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at run
  obtain ⟨next, want, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  have same : next = waiting := by
    split at run
    · split at run <;> exact (Library.ok_pair_inj run).2
    · exact (Library.ok_pair_inj run).2
  rw [← same]
  exact want

/-- IP's deferral fields are outside its history. -/
private theorem ip_rel_of_retry {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s l h) (tick : U64)
    (retry : Option (addresses.Address × layer.Retry)) :
    IpNativeUnifiedRel cfg e4 g4 g6 six ctor { s with deferred_at := tick, retry } l h := by
  obtain ⟨c, e4', e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4', e6, r4, r6, st, { atSt with inv := atSt.inv.with_retry tick retry }⟩

private theorem ip_lower_progress_rel {s next : StackDriven.IpState R MB} {l : List IpNativeRoutedEv}
    {h : List IpEv} (rel : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s l h)
    (run : (ipTakes R MB).LayerInst.lower_progress s = ok next) :
    IpNativeUnifiedRel cfg e4 g4 g6 six ctor next l h := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) s with same | cleared
  · cases Library.ok_inj (same.symm.trans run)
    exact rel
  · cases Library.ok_inj (cleared.symm.trans run)
    exact ip_rel_of_retry rel _ _

/-- `deferred_for` is `deferred` with the retry kept beside it. -/
private theorem ip_deferred_for_rel {s held next : StackDriven.IpState R MB} {now : U64} {retry : layer.Retry}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (plain : (ipTakes R MB).LayerInst.deferred s now = ok held)
    (rel : IpNativeUnifiedRel cfg e4 g4 g6 six ctor held l h)
    (run : (ipTakes R MB).LayerInst.deferred_for s now retry = ok next) :
    IpNativeUnifiedRel cfg e4 g4 g6 six ctor next l h := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    _ s now retry = _ at run
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at run
  obtain ⟨held', first, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (plain.symm.trans first)
  obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
  cases front with
  | none => cases Library.ok_inj run; exact rel
  | some unit => cases Library.ok_inj run; exact ip_rel_of_retry rel _ _

/-- A Link frame: what its preparation promised about writing it. -/
private def LinkFrameWrites (pack : LinkBundlePack linkBase mtu E) (g : List E) (now : U64)
    (link : StackDriven.LinkState) (h : List PollLinkEv)
    (next : Option (layer.Header fictionet_interface_frames.Device)) : Prop :=
  ∀ hd, next = some hd → ∀ (body wire : Slice U8) (out : StackDriven.LinkState), body.length = hd.len.val →
    linkTakes.LayerInst.emit link now body = ok (out, wire) →
    Within pack.Rel₁ pack.r₁ g now out (h ++ [.down (.unit () wire.val)]) ∧ wire.length = hd.len.val

private theorem link_prepare_within {g : List E} {now : U64} {link out : StackDriven.LinkState}
    {h : List PollLinkEv} {next : Option (layer.Header fictionet_interface_frames.Device)}
    (rel : Within pack.Rel₁ pack.r₁ g now link h)
    (run : linkTakes.LayerInst.prepare link now = ok (next, out)) :
    Within pack.Rel₁ pack.r₁ g now out h ∧ LinkFrameWrites pack g now out h next := by
  obtain ⟨l, rel, stamped⟩ := rel
  obtain ⟨next, out, es, actual, reached, timed, some_, none_⟩ := pack.m₁.prepare now rel
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans run)
  have grown : Stamped pack.r₁ g now (l ++ es) := by
    cases next with
    | none => exact stamped.grow_quiet timed (none_ rfl).1
    | some hd => exact stamped.grow timed (some_ hd rfl).2.2.1
  refine ⟨⟨_, reached, grown⟩, ?_⟩
  rintro hd rfl body wire out' size emitted
  obtain ⟨_, _, es', actual, wireLen, live, at', onTime⟩ := (some_ hd rfl).2.2.2.1 body size
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans emitted)
  exact ⟨Within.grow grown live at' onTime, wireLen⟩

/-- What a preparation leaves for the frame it planned. -/
def ColdWildcardLowerPlanWrites (pack : LinkBundlePack linkBase mtu E)
    (cfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : FictionetSpec.Ip.Host.Whole.Six)
    (ctor : FictionetSpec.Ip.Host.Whole.State → Prop)
    (ll : List E) (il : List IpNativeRoutedEv) (now : U64) (mid : Stack R MB)
    (lh : List PollLinkEv) (ih : List IpEv) : Option tx.LowerStep → Prop
  | none => True
  | some (.Link plan) => ∀ (body wire : Slice U8) (out : StackDriven.LinkState), body.length = plan.len.val →
      linkTakes.LayerInst.emit mid.link now body = ok (out, wire) →
      Within pack.Rel₁ pack.r₁ ll now out (lh ++ [.down (.unit () wire.val)]) ∧ wire.length = plan.len.val
  | some (.Ip plan) => ∀ (body packet framed wire : Slice U8) (head : List U8)
      (ip : StackDriven.IpState R MB) (link : StackDriven.LinkState),
      body.length = plan.total.val - plan.link_len.val → head.length = plan.link_len.val →
      (ipTakes R MB).LayerInst.emit mid.ip now body = ok (ip, packet) →
      framed.val = head ++ packet.val →
      linkTakes.LayerInst.wrap mid.link now plan.request framed = ok (link, wire) →
      Within (IpNativeUnifiedRel cfg e4 g4 g6 six ctor) (ipNativeRoutedRfc cfg e4 g4 g6 six)
          il now ip (ih ++ [.down (.unit plan.request packet.val)]) ∧
        Within pack.Rel₁ pack.r₁ ll now link (lh ++ [.above (.unit plan.request packet.val),
          .down (.unit () (wire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8))]) ∧
        wire.length = framed.length ∧ wire.val.drop plan.link_len.val = packet.val

/-- IP's plan puts the Link header, the packet and the padding in this order. -/
theorem ColdWildcardLowerPrepared.ip_plan_ordered {s mid : Stack R MB} {plan : tx.IpOnlyPlan}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid (some (.Ip plan)) linkCrossed ipCrossed) :
    plan.link_len.val ≤ plan.total.val ∧ plan.total.val ≤ plan.frame_len.val := by
  generalize planned : some (tx.LowerStep.Ip plan) = step at prepared
  cases prepared with
  | idle | link => cases planned
  | @refused _ _ _ _ _ next | @deferred _ _ _ _ _ _ _ next => cases next <;> cases planned
  | @ip _ _ hd total _ _ _ size =>
    cases planned
    refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    split
    · rename_i short; exact Nat.le_of_lt short
    · exact le_refl _

/-- The two relations after one preparation, and what writing the planned
frame then gives. -/
theorem ColdWildcardLowerPrepared.histories {s mid : Stack R MB} {plan : Option tx.LowerStep}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed)
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s ll lh il ih) :
    Within pack.Rel₁ pack.r₁ ll s.last_now mid.link (lh ++ linkCrossed) ∧
      Within (IpNativeUnifiedRel cfg e4 g4 g6 six ctor) (ipNativeRoutedRfc cfg e4 g4 g6 six)
        il s.last_now mid.ip (ih ++ ipCrossed) ∧
      ColdWildcardLowerPlanWrites pack cfg e4 g4 g6 six ctor ll il s.last_now mid (lh ++ linkCrossed) (ih ++ ipCrossed) plan := by
  have startLink : Within pack.Rel₁ pack.r₁ ll s.last_now s.link lh := Within.start lower.link
  have startIp : Within (IpNativeUnifiedRel cfg e4 g4 g6 six ctor) (ipNativeRoutedRfc cfg e4 g4 g6 six)
      il s.last_now s.ip ih := Within.start lower.ip
  have linkPlan : ∀ {next : Option (layer.Header fictionet_interface_frames.Device)} {lh' ih'},
      LinkFrameWrites pack ll s.last_now mid.link lh' next →
      ColdWildcardLowerPlanWrites pack cfg e4 g4 g6 six ctor ll il s.last_now mid lh' ih'
        (next.map fun hd => .Link { len := hd.len, frame_len := hd.len }) := by
    intro next lh' ih' writes
    cases next with
    | none => trivial
    | some hd => exact writes hd rfl
  obtain ⟨_, _, es, ipRun, ipReached, ipAt, ipSome, ipNone⟩ :=
    ipNativeUnifiedRel_prepareAt s.last_now lower.ip lower.clock
  cases prepared with
  | idle linkIdle ipIdle =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipRun.symm.trans ipIdle)
    obtain ⟨link, _⟩ := link_prepare_within startLink linkIdle
    exact ⟨by simpa using link,
      by rw [List.append_nil]; exact ⟨_, ipReached, (Stamped.refl _ _).grow_quiet ipAt (ipNone rfl).1⟩,
      trivial⟩
  | @link hd linkReady ipSame =>
    obtain ⟨link, writes⟩ := link_prepare_within startLink linkReady
    rw [List.append_nil, List.append_nil, ipSame]
    exact ⟨link, startIp, linkPlan (next := some hd) writes⟩
  | @ip _ unit hd total linkIdle ipReady resolved size =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipRun.symm.trans ipReady)
    obtain ⟨⟨l, linkRel, stamped⟩, _⟩ := link_prepare_within startLink linkIdle
    obtain ⟨_, bytes, ipTime, ipEmit, _, _⟩ := ipSome unit rfl
    have ipGrown := (Stamped.refl (r := ipNativeRoutedRfc cfg e4 g4 g6 six) il s.last_now).grow ipAt ipTime
    obtain ⟨_, _, headerRun, headed, _, linkNow, _⟩ := pack.m₁.header unit.requested linkRel
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (headerRun.symm.trans resolved)
    rw [List.append_nil, List.append_nil]
    refine ⟨⟨_, headed, stamped⟩, ⟨_, ipReached, ipGrown⟩, ?_⟩
    intro body packet framed wire head ip link bodyLen headLen emitted framedIs wrapped
    dsimp only at bodyLen headLen framedIs wrapped ⊢
    obtain ⟨ip, packet, _, actual, packetLen, live, at', onTime⟩ := ipEmit body (by omega)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans emitted)
    have framedLen : framed.length = hd.len.val + unit.len.val := by
      change packet.val.length = _ at packetLen
      rw [Slice.length, framedIs, List.length_append, headLen, packetLen]
    have behind : framed.val.drop hd.len.val = packet.val := by
      rw [framedIs, List.drop_left' headLen]
    obtain ⟨link, wire, es', actual, wireLen, kept, _, live', at'', onTime'⟩ :=
      (linkNow hd rfl).2.2.1 s.last_now framed (by omega)
        (by change framed.length - hd.len.val = _; omega)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (actual.symm.trans wrapped)
    refine ⟨Within.grow ipGrown live at' onTime, ?_, wireLen, by rw [kept, behind]⟩
    rw [behind] at live'
    have padded : pad hd.least.val wire.val = wire.val ++
        List.replicate ((if total < hd.least then hd.least else total).val - total.val) 0#u8 := by
      have len : wire.val.length = total.val := by
        change wire.length = _; omega
      unfold pad
      rw [len]
      congr 2
      split
      · rfl
      · rename_i notShort
        have : ¬ total.val < hd.least.val := notShort
        omega
    rw [padded] at live'
    exact Within.grow stamped live' at'' onTime'
  | @refused _ _ _ unit why next linkIdle ipReady never dropped again =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipRun.symm.trans ipReady)
    obtain ⟨⟨l, linkRel, stamped⟩, _⟩ := link_prepare_within startLink linkIdle
    obtain ⟨_, _, ipTime, _, ipUnsent, _⟩ := ipSome unit rfl
    have ipGrown := (Stamped.refl (r := ipNativeRoutedRfc cfg e4 g4 g6 six) il s.last_now).grow ipAt ipTime
    obtain ⟨_, _, headerRun, _, _, _, _, linkNever⟩ := pack.m₁.header unit.requested linkRel
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (headerRun.symm.trans never)
    obtain ⟨es', live, at', onTime⟩ := linkNever why rfl s.last_now
    obtain ⟨link, writes⟩ := link_prepare_within (Within.grow stamped live at' onTime) again
    obtain ⟨_, _, actual, ipLive, ipAt', ipTime'⟩ := ipUnsent why
    cases Library.ok_inj (actual.symm.trans dropped)
    exact ⟨link, Within.grow ipGrown ipLive ipAt' ipTime', linkPlan writes⟩
  | @deferred _ _ _ _ unit _ _ next linkIdle ipReady later wanted again kept =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ipRun.symm.trans ipReady)
    obtain ⟨⟨l, linkRel, stamped⟩, _⟩ := link_prepare_within startLink linkIdle
    obtain ⟨_, _, ipTime, _, _, _, _, plain, ⟨held, _⟩, ipAt', ipTime'⟩ := ipSome unit rfl
    have ipGrown := (Stamped.refl (r := ipNativeRoutedRfc cfg e4 g4 g6 six) il s.last_now).grow ipAt ipTime
    obtain ⟨_, _, headerRun, headed, _, _, _, _⟩ := pack.m₁.header unit.requested linkRel
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (headerRun.symm.trans later)
    obtain ⟨_, _, actual, live, at', onTime⟩ := pack.m₁.want s.last_now unit.requested headed
    cases Library.ok_inj (actual.symm.trans (want_of_want_retry wanted))
    obtain ⟨link, writes⟩ := link_prepare_within (Within.grow stamped live at' onTime) again
    rw [List.append_nil]
    exact ⟨link, Within.grow ipGrown (ip_deferred_for_rel plain held kept) ipAt' ipTime', linkPlan writes⟩

/-- The two relations on the stack a lower step returned, from the native
calls it made. -/
theorem ColdWildcardLowerCrossed.histories {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev dev' : D} {went : iface.Went}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now s out dev dev' went linkCrossed ipCrossed frames)
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s ll lh il ih) :
    Within pack.Rel₁ pack.r₁ ll s.last_now out.link (lh ++ linkCrossed) ∧
      Within (IpNativeUnifiedRel cfg e4 g4 g6 six ctor) (ipNativeRoutedRfc cfg e4 g4 g6 six)
        il s.last_now out.ip (ih ++ ipCrossed) := by
  cases crossed with
  | nothing prepared | full prepared =>
    obtain ⟨link, ip, _⟩ := prepared.histories lower
    exact ⟨link, ip⟩
  | @link _ _ _ len buf _ body wire _ _ prepared _ enough part emitted _ progress =>
    obtain ⟨_, ⟨_, ip, stamped⟩, writes⟩ := prepared.histories lower
    have bodyLen : body.length = len.val := by
      change len.val ≤ buf.val.length at enough
      rw [Slice.length, part, List.length_take]; omega
    rw [← List.append_assoc]
    exact ⟨(writes body wire out.link bodyLen emitted).1, ⟨_, ip_lower_progress_rel ip progress, stamped⟩⟩
  | @ip _ plan buf _ body packet framed wire _ _ prepared _ enough part emitted framedIs wrapped =>
    obtain ⟨_, _, writes⟩ := prepared.histories lower
    obtain ⟨ordered, fits⟩ := prepared.ip_plan_ordered
    change plan.frame_len.val ≤ buf.val.length at enough
    obtain ⟨ip, link, _⟩ := writes body packet framed wire (buf.val.take plan.link_len.val) out.ip out.link
      (by rw [Slice.length, part, List.length_drop, List.length_take]; omega)
      (by rw [List.length_take]; omega) emitted framedIs wrapped
    exact ⟨by simpa using link, by simpa using ip⟩

#print axioms ColdWildcardLowerPrepared.ip_plan_ordered
#print axioms ColdWildcardLowerPrepared.histories
#print axioms ColdWildcardLowerCrossed.histories

end StackGlue.Poll

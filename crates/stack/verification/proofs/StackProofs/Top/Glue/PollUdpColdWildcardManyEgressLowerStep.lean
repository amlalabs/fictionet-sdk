import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerHistory

/-! # One native lower step on the reached Link and IP state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {now : fictionet_core.Time}
variable {E : Type} {linkBase : lm.State} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix}
variable {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

/-- Link's plan has no padding: Link writes its own frames whole. -/
private theorem ColdWildcardLowerPrepared.link_plan_unpadded {s mid : stackOn! lm im} {plan : tx.LinkPlan}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid (some (.Link plan)) linkCrossed ipCrossed) :
    plan = { len := plan.len, frame_len := plan.len } := by
  generalize planned : some (tx.LowerStep.Link plan) = step at prepared
  cases prepared with
  | idle | ip => cases planned
  | link => cases planned; rfl
  | @refused _ _ _ _ _ next | @deferred _ _ _ _ _ _ _ next => cases next <;> cases planned; rfl

/-- IP's plan comes with nothing else crossed. -/
private theorem ColdWildcardLowerPrepared.ip_plan_crossed {s mid : stackOn! lm im} {plan : tx.IpOnlyPlan}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid (some (.Ip plan)) linkCrossed ipCrossed) :
    linkCrossed = [] ∧ ipCrossed = [] := by
  generalize planned : some (tx.LowerStep.Ip plan) = step at prepared
  cases prepared with
  | idle | link => cases planned
  | ip => exact ⟨rfl, rfl⟩
  | @refused _ _ _ _ _ next | @deferred _ _ _ _ _ _ _ next => cases next <;> cases planned

/-- The native calls and the octets of one returned lower step. -/
theorem coldWildcardLowerCrossed_of_run {before after : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor before ll lh il ih)
    (ready : LowerStackReady before)
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver before now dev = ok (went, after, dev')) :
    (∃ lhe ihe frames, ColdWildcardLowerCrossed driver now before after dev dev' went lhe ihe frames) ∧
      after = { before with
        link := after.link, ip := after.ip, link_due := after.link_due, lookups := after.lookups, own_last := after.own_last,
        sent := after.sent } := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, mid⟩, prepareRun, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨lhe, ihe, prepared⟩, shape⟩ := coldWildcardLowerPrepared_of_run ready prepareRun
  have midShape : mid = { before with
      link := mid.link, ip := mid.ip, link_due := mid.link_due, lookups := mid.lookups, own_last := mid.own_last,
      sent := mid.sent } := by
    rw [congrArg (·.own_last) shape, congrArg (·.sent) shape]; exact shape
  cases plan with
  | none =>
    cases Library.ok_inj run
    exact ⟨⟨_, _, _, .nothing prepared⟩, midShape⟩
  | some plan =>
    change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver mid now dev plan = _ at run
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨len, length, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨buffer, done⟩, asked, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases transmit_receipt_of_lent asked with
    | denied transmit unavailable =>
      cases Library.ok_inj run
      exact ⟨⟨_, _, _, .full prepared length transmit unavailable⟩, midShape⟩
    | @granted buf _ transmit enough =>
      obtain ⟨⟨out, bytes⟩, emitted, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, send, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, _, writes⟩ := prepared.histories lower
      have midNow : mid.last_now = before.last_now := congrArg (·.last_now) midShape
      have whole {link ip due} (shape : out = { mid with link := link, ip := ip, link_due := due }) :
          ({ out with own_last := true, sent := true } : stackOn! lm im) = { before with
            link := out.link, ip := out.ip, link_due := out.link_due, lookups := out.lookups, own_last := true,
            sent := true } := by
        rw [shape]
        exact congrArg (fun x : stackOn! lm im => { x with link := link, ip := ip, link_due := due, own_last := true, sent := true }) midShape
      cases plan with
      | Link plan =>
        have unpadded := prepared.link_plan_unpadded
        obtain ⟨n, frameLen⟩ := plan
        have frameIs : frameLen = n := congrArg (·.frame_len) unpadded
        have lenIs : frameLen = len := Library.ok_inj length
        subst lenIs
        subst frameIs
        obtain ⟨body, wire, part, wrote, progress, written, shape⟩ := emit_link_written enough emitted
        rw [midNow] at wrote
        have bodyLen : body.length = frameLen.val := by
          change frameLen.val ≤ buf.val.length at enough
          rw [Slice.length, part, List.length_take]; omega
        have wireLen := (writes body wire out.link bodyLen wrote).2
        exact ⟨⟨_, _, _, .link prepared transmit enough part wrote wireLen progress (written wireLen) send
          (congrArg (·.lookups) shape)⟩, whole shape⟩
      | Ip plan =>
        cases Library.ok_inj length
        obtain ⟨rfl, rfl⟩ := prepared.ip_plan_crossed
        obtain ⟨ordered, fits⟩ := prepared.ip_plan_ordered
        obtain ⟨body, packet, framed, wire, part, wrote, packetLen, framedIs, wrapped, written, shape⟩ :=
          emit_ip_written ordered fits enough emitted
        rw [midNow] at wrote wrapped
        have room : plan.frame_len.val ≤ buf.val.length := enough
        obtain ⟨_, _, wireLen, carries⟩ := writes body packet framed wire (buf.val.take plan.link_len.val)
          out.ip out.link (by rw [Slice.length, part, List.length_drop, List.length_take]; omega)
          (by rw [List.length_take]; omega) wrote framedIs wrapped
        have total : wire.length = plan.total.val := by
          change packet.val.length = _ at packetLen
          rw [wireLen, Slice.length, framedIs, List.length_append, List.length_take]; omega
        exact ⟨⟨_, _, _, .ip prepared transmit enough part wrote framedIs wrapped total carries
          (written wireLen) send (congrArg (·.lookups) shape)⟩, whole shape⟩

/-- One returned lower step, whatever it answered and however long the
device's buffer is. -/
theorem coldWildcardMany_lower_step_of_run {before after : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor before ll lh il ih)
    (ready : LowerStackReady before)
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver before now dev = ok (went, after, dev')) :
    ∃ le lhe ie ihe frames,
      ColdWildcardLowerCrossed driver now before after dev dev' went lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe := by
  obtain ⟨⟨lhe, ihe, frames, crossed⟩, shape⟩ := coldWildcardLowerCrossed_of_run lower ready run
  obtain ⟨⟨_, link, le, rfl, linkAt, linkOnTime⟩, ⟨_, ip, ie, rfl, ipAt, ipOnTime⟩⟩ := crossed.histories lower
  obtain ⟨readyAfter, lastNow⟩ := lower_step_keeps_ready run ready
  rw [lower.ip.clock lower.clock] at ipAt ipOnTime
  exact ⟨le, lhe, ie, ihe, frames, crossed,
    { lower := ⟨link, ip, Nat.le_min.mpr ⟨readyAfter.ipClock, Nat.le_sub_one_of_lt ip.now_below_max⟩⟩
      linkAt, linkOnTime, ipAt, ipOnTime, stack := shape, ready := readyAfter }⟩

#print axioms coldWildcardLowerCrossed_of_run
#print axioms coldWildcardMany_lower_step_of_run

end StackGlue.Poll

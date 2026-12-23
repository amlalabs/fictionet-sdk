import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNativeOwedExpireSlots
import StackProofs.Top.Glue.PollPublicRouteLifecycleIpArrive
import IpLayer.Top.SetNow

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets
open IpLayerHost IpLayerTop Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Host fields used to establish cache readiness when static IPv6 routes
remain installed across an arrival. -/
private def ArrivalClock (tick : U64) (host : StackIpHost R MB) : Prop :=
  host.now = tick ∧ (host.last6.2.2 = none ∨ host.now.val < host.last6_until.val)

private theorem ArrivalClock.of_fields {tick : U64} {h out : StackIpHost R MB}
    (ready : ArrivalClock tick h) (clock : out.now = h.now)
    (cached : out.last6 = h.last6) (deadline : out.last6_until = h.last6_until) :
    ArrivalClock tick out := by
  unfold ArrivalClock at *
  rwa [clock, cached, deadline]

private theorem ArrivalClock.of_owed {tick : U64} {h out : StackIpHost R MB}
    {call : Result (StackIpHost R MB)}
    (ready : ArrivalClock tick h)
    (effect : call = Std.bind call (fun r => ok (withOwed h (hostOwed r))))
    (ran : call = ok out) : ArrivalClock tick out := by
  rw [ran, Std.bind_ok, ok.injEq] at effect
  exact ready.of_fields (congrArg (·.now) effect)
    (congrArg (·.last6) effect) (congrArg (·.last6_until) effect)

private theorem ArrivalClock.set_now {tick : U64} {h out : StackIpHost R MB}
    (bounded : tick.val < U64.max) (ready : ArrivalClock tick h)
    (ran : Host.set_now (ipMem R MB) h tick = ok out) :
    ArrivalClock tick out := by
  rw [set_now_route_cache_eq_of_le (ipMem R MB) h tick (by rw [callNow_of_lt bounded, ready.1]),
    callNow_of_lt bounded] at ran
  obtain rfl := (Library.ok_inj ran).symm
  unfold ArrivalClock
  refine ⟨rfl, ?_⟩
  by_cases due : h.last6_until ≤ tick
  · left; simp [due]
  · right
    have before : tick.val < h.last6_until.val := by scalar_tac
    simpa only [due, ite_false] using before

private theorem ArrivalClock.tick {atTick : U64} {h out : StackIpHost R MB} {reported : U64}
    (ready : ArrivalClock atTick h) (bounded : atTick.val < U64.max)
    (ran : Host.tick (ipMem R MB) h atTick = ok (reported, out)) :
    reported = atTick ∧ ArrivalClock atTick out := by
  have ceiling : callTime atTick ≤ h.now.val := by
    rw [callTime_eq_val_of_lt_max bounded, ready.1]
  rw [ipNative_host_tick_at_settled_clock h atTick ceiling] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran.symm
  exact ⟨ready.1, ready⟩

private theorem ArrivalClock.settle_owed {tick : U64} {h out : StackIpHost R MB}
    (ready : ArrivalClock tick h) (bounded : tick.val < U64.max)
    (ran : Host.settle_owed (ipMem R MB) h tick = ok out) :
    ArrivalClock tick out := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  iterate 3 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, h1⟩, ranTick, ran⟩ := Library.bind_ok_inv ran
    have h1Ready := (ArrivalClock.tick (by exact ready) bounded ranTick).2
    cases Library.ok_inj ran
    exact h1Ready
  · cases Library.ok_inj ran; exact ready

private theorem ArrivalClock.apply6 {tick now : U64} {s next : StackDriven.IpState R MB}
    (ready : ArrivalClock tick s.host) (ran : Ip.apply6 (ipMem R MB) s now = ok next) :
    ArrivalClock tick next.host := by
  have equalNow := ip_apply6_keeps_now ran
  unfold Ip.apply6 at ran
  iterate 3 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, revalidate, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  refine ⟨equalNow.trans ready.1, Or.inl ?_⟩
  split at revalidate
  · unfold Host.revalidate_owed at revalidate
    iterate 2 obtain ⟨_, -, revalidate⟩ := Library.bind_ok_inv revalidate
    cases Library.ok_inj revalidate; rfl
  · cases Library.ok_inj revalidate; rfl

private theorem ArrivalClock.lower_progress {tick : U64} {s next : StackDriven.IpState R MB}
    (ready : ArrivalClock tick s.host) (ran : (StackDriven.Prepare.ipLayer R MB).lower_progress s = ok next) :
    ArrivalClock tick next.host := by
  dsimp only [StackDriven.Prepare.ipLayer] at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at ran
    cases Library.ok_inj ran; exact ready
  · cases Library.ok_inj ran; exact ready

private theorem ArrivalClock.parameters {tick : U64} {h out : StackIpHost R MB}
    {l : LinkParameters} (ready : ArrivalClock tick h)
    (ran : Host.link_parameters (ipMem R MB) h l = ok out) :
    ArrivalClock tick out := by
  unfold Host.link_parameters at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · iterate 3 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ready
  · cases Library.ok_inj ran; exact ready

private theorem ArrivalClock.address6 {tick now : U64} {s next : StackDriven.IpState R MB}
    {rep} (ready : ArrivalClock tick s.host)
    (ran : Ip.address6 (ipMem R MB) s now rep = ok next) :
    ArrivalClock tick next.host := by
  unfold Ip.address6 at ran
  cases rep <;> (
    obtain ⟨⟨_, _, _, _, _, _, _, changed⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases changed with
    | true => exact ArrivalClock.apply6 (by exact ready) ran
    | false => cases Library.ok_inj ran; exact ready)

private theorem ArrivalClock.unreachable {tick : U64} {s next : StackDriven.IpState R MB}
    {hop resolution} (ready : ArrivalClock tick s.host)
    (ran : Ip.unreachable (ipMem R MB) s hop resolution = ok next) :
    ArrivalClock tick next.host := by
  unfold Ip.unreachable at ran
  iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> (cases Library.ok_inj ran; exact ready)

private theorem ArrivalClock.router6 {tick now : U64} {s next : StackDriven.IpState R MB}
    {report} (ready : ArrivalClock tick s.host)
    (ran : Ip.router6 (ipMem R MB) s now report = ok next) :
    ArrivalClock tick next.host := by
  unfold Ip.router6 at ran
  split at ran
  · exact ArrivalClock.apply6 (by exact ready) ran
  · cases Library.ok_inj ran; exact ready

private theorem if_eq_ok_cases {α : Type _} {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = ok r) : t = ok r ∨ e = ok r := by
  by_cases hc : c
  · left; simp only [hc, ↓reduceIte] at h; exact h
  · right; simp only [hc, ↓reduceIte] at h; exact h

private theorem v4_echo_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {hdr : fictionet_proto_ip.ipv4.Header}
    {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (ready : ArrivalClock tick h)
    (he : fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p = ok h') : ArrivalClock tick h' := by
  have hEq : fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p =
      Std.bind (fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v4.echo
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact ready.of_owed hEq he

private theorem v4_handle_redirect_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {sender : U32} {msg : Slice U8}
    (ready : ArrivalClock tick h)
    (hr : fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg = ok h') : ArrivalClock tick h' := by
  have hEq : fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg =
      Std.bind (fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg)
        (fun r => ok { r with now := h.now, last6 := h.last6, last6_until := h.last6_until }) := by
    unfold fictionet_layer_ip.v4.handle_redirect
    frame_steps
  rw [hr, Std.bind_ok, ok.injEq] at hEq
  exact ready.of_fields (congrArg (·.now) hEq)
    (congrArg (·.last6) hEq) (congrArg (·.last6_until) hEq)

private theorem v6_echo_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (ready : ArrivalClock tick h)
    (he : fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p = ok h') : ArrivalClock tick h' := by
  have hEq : fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p =
      Std.bind (fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.echo
    frame_steps closing (IpLayerTop.v6_send_owed _ _ _ _ _ _)
  exact ready.of_owed hEq he

private theorem v6_echo_whole_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {p : Slice U8}
    (ready : ArrivalClock tick h)
    (he : fictionet_layer_ip.v6.echo_whole (ipMem R MB) h pkt at_ p = ok h') : ArrivalClock tick h' := by
  unfold fictionet_layer_ip.v6.echo_whole at he
  obtain ⟨o, -, he⟩ := Library.bind_ok_inv he
  cases o with
  | none => cases Library.ok_inj he; exact ready
  | some m =>
    cases m with
    | V6EchoRequest _ _ =>
      obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
      cases b with
      | true => cases Library.ok_inj he; exact ready
      | false => exact v6_echo_arrival_clock ready he
    | _ => cases Library.ok_inj he; exact ready

private theorem v6_parameter_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {prob : fictionet_layer_ip.v6.Problem}
    (ready : ArrivalClock tick h)
    (hp : fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob = ok h') : ArrivalClock tick h' := by
  have hEq : fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob =
      Std.bind (fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.parameter
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact ready.of_owed hEq hp

private theorem v4_timed_out_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ready : ArrivalClock tick h)
    (ht : fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : ArrivalClock tick h' := by
  have hEq : fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (fictionet_layer_ip.v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact ready.of_owed hEq ht

private theorem v6_timed_out_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ready : ArrivalClock tick h)
    (ht : fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : ArrivalClock tick h' := by
  have hEq : fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (fictionet_layer_ip.v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact ready.of_owed hEq ht

private theorem ip_end_slot_arrival_clock {tick : U64}
    {ip ip' : StackEffect.StackIp R MB} {at_ : Usize}
    (he : fictionet_layer_ip.Ip.end_slot (ipMem R MB) ip at_ tick = ok ip')
    (ready : ArrivalClock tick ip.host) (bounded : tick.val < U64.max) :
    ArrivalClock tick ip'.host := by
  unfold fictionet_layer_ip.Ip.end_slot at he
  obtain ⟨now1, hct, he⟩ := Library.bind_ok_inv he
  rw [call_time_eq, callNow_of_lt bounded] at hct
  have timeEq := Library.ok_inj hct
  subst now1
  obtain ⟨moved, pick, he⟩ := Library.bind_ok_inv he
  rw [ready.1] at pick
  cases Library.ok_inj ((IpLayerHost.later_clock_of_ge (le_refl _)).symm.trans pick)
  have atTick : ArrivalClock tick { ip.host with now := tick } :=
    ready.of_fields ready.1.symm rfl rfl
  obtain ⟨slot, -, he⟩ := Library.bind_ok_inv he
  obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
  obtain ⟨h1, hh1, he⟩ := Library.bind_ok_inv he
  obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
  cases Library.ok_inj he
  rcases if_eq_ok_cases hh1 with hh1 | hh1
  · cases hver : slot.key.version with
    | V4 => simp only [hver] at hh1; exact v4_timed_out_arrival_clock atTick hh1
    | V6 => simp only [hver] at hh1; exact v6_timed_out_arrival_clock atTick hh1
  · cases Library.ok_inj hh1; exact atTick

private theorem ip_expire_key_arrival_clock {tick : U64}
    {ip ip' : StackEffect.StackIp R MB} {key : fictionet_layer_ip.reasm.Key}
    (he : fictionet_layer_ip.Ip.expire_key (ipMem R MB) ip key tick = ok ip')
    (ready : ArrivalClock tick ip.host) (bounded : tick.val < U64.max) :
    ArrivalClock tick ip'.host := by
  unfold fictionet_layer_ip.Ip.expire_key at he
  obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
  split at he
  · obtain ⟨clock, time, steps⟩ := native_ip_expire_slots he
    rw [call_time_eq, callNow_of_lt bounded] at time
    cases Library.ok_inj time
    exact steps.keeps (P := fun ip => ArrivalClock tick ip.host)
      (fun _ ended held => ip_end_slot_arrival_clock ended held bounded) ready
  · obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
    cases b with
    | false => cases Library.ok_inj he; exact ready
    | true => exact ip_end_slot_arrival_clock he ready bounded

private theorem v4_reassembled_arrival_clock {tick : U64}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (ready : ArrivalClock tick ip.host)
    (hr : fictionet_layer_ip.v4.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    ArrivalClock tick ip'.host := by
  unfold fictionet_layer_ip.v4.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2; exact ready
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; exact ready
    · obtain ⟨o1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      cases o1 with
      | none => cases Library.ok_inj hh1; exact ready
      | some _ =>
        dsimp only at hh1
        rcases if_eq_ok_cases hh1 with hh1 | hh1
        · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨b2, -, hh1⟩ := Library.bind_ok_inv hh1
          cases b2 with
          | true => cases Library.ok_inj hh1; exact ready
          | false =>
            iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
            rcases if_eq_ok_cases hh1 with hh1 | hh1
            · iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
              rcases if_eq_ok_cases hh1 with hh1 | hh1
              · iterate 6 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
                exact v4_echo_arrival_clock ready hh1
              · rcases if_eq_ok_cases hh1 with hh1 | hh1
                · exact v4_handle_redirect_arrival_clock ready hh1
                · cases Library.ok_inj hh1; exact ready
            · cases Library.ok_inj hh1; exact ready
        · cases Library.ok_inj hh1; exact ready

private theorem v6_reassembled_arrival_clock {tick : U64}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (ready : ArrivalClock tick ip.host)
    (hr : fictionet_layer_ip.v6.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    ArrivalClock tick ip'.host := by
  unfold fictionet_layer_ip.v6.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2; exact ready
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; exact ready
    · obtain ⟨r1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      cases r1 with
      | Ok hdec =>
        cases htail : hdec.tail with
        | Upper _ _ =>
          simp only [htail] at hh1
          split at hh1
          · exact v6_echo_whole_arrival_clock ready hh1
          · cases Library.ok_inj hh1; exact ready
        | Ipsec _ _ | NoNext _ | Fragment _ =>
          simp only [htail] at hh1; cases Library.ok_inj hh1; exact ready
      | Err _ =>
        obtain ⟨o1, -, hh1⟩ := Library.bind_ok_inv hh1
        cases o1 with
        | none => cases Library.ok_inj hh1; exact ready
        | some _ => exact v6_parameter_arrival_clock ready hh1

private theorem v6_icmp_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB} {now : U64} {frags : Bool} {d : Slice U8} {a}
    (ready : ArrivalClock tick h)
    (hi : fictionet_layer_ip.v6.icmp (ipMem R MB) h now frags d = ok (a, h')) :
    ArrivalClock tick h' := by
  unfold fictionet_layer_ip.v6.icmp at hi
  obtain ⟨r, -, hi⟩ := Library.bind_ok_inv hi
  cases r with
  | Err _ => cases (Library.ok_pair_inj hi).2; exact ready
  | Ok pkt =>
    cases htail : pkt.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      simp only [htail] at hi; cases (Library.ok_pair_inj hi).2; exact ready
    | Upper _ _ =>
      simp only [htail] at hi
      obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
      cases o with
      | none => cases (Library.ok_pair_inj hi).2; exact ready
      | some msg =>
        cases msg with
        | V6EchoRequest _ _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | true => cases (Library.ok_pair_inj hi).2; exact ready
          | false =>
            obtain ⟨h1, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact v6_echo_arrival_clock ready hecho
        | V6PacketTooBig _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; exact ready
          | true =>
            obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact ready
            · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
              cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact ready)
        | _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; exact ready
          | true =>
            obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact ready)

private theorem v4_fragment_arrival_clock {tick : U64}
    {ip ip' : StackEffect.StackIp R MB}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {a}
    (hf : fictionet_layer_ip.v4.fragment (ipMem R MB) ip tick link p = ok (a, ip'))
    (ready : ArrivalClock tick ip.host) (bounded : tick.val < U64.max) :
    ArrivalClock tick ip'.host := by
  unfold fictionet_layer_ip.v4.fragment at hf
  obtain ⟨o, -, hf⟩ := Library.bind_ok_inv hf
  cases o with
  | none => cases (Library.ok_pair_inj hf).2; exact ready
  | some _ =>
    iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
    rcases if_eq_ok_cases hf with hf | hf
    · cases (Library.ok_pair_inj hf).2; exact ready
    · rcases if_eq_ok_cases hf with hf | hf
      · cases (Library.ok_pair_inj hf).2; exact ready
      · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
        rcases if_eq_ok_cases hf with hf | hf
        · cases (Library.ok_pair_inj hf).2; exact ready
        · obtain ⟨eff, heff, hf⟩ := Library.bind_ok_inv hf
          have timeEq : eff = tick := by
            rcases if_eq_ok_cases heff with heff | heff
            · exact (Library.ok_inj heff).symm
            · exact (Library.ok_inj heff).symm.trans ready.1
          subst eff
          iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
          obtain ⟨ip1, hexp, hf⟩ := Library.bind_ok_inv hf
          have afterExpire := ip_expire_key_arrival_clock hexp ready bounded
          have updated : ArrivalClock tick { ip1.host with now := tick } :=
            afterExpire.of_fields afterExpire.1.symm rfl rfl
          obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
          simp only [Std.uncurry_apply_pair] at hf
          rcases if_eq_ok_cases hf with hf | hf
          · cases (Library.ok_pair_inj hf).2; exact updated
          · obtain ⟨⟨b1, _⟩, -, hf⟩ := Library.bind_ok_inv hf
            simp only [Std.uncurry_apply_pair] at hf
            cases b1 with
            | false =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              cases (Library.ok_pair_inj hf).2; exact updated
            | true =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              obtain ⟨⟨b2, _⟩, -, hf⟩ := Library.bind_ok_inv hf
              simp only [Std.uncurry_apply_pair] at hf
              cases b2 with
              | false =>
                obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                cases (Library.ok_pair_inj hf).2; exact updated
              | true =>
                obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                simp only [Std.uncurry_apply_pair] at hf
                obtain ⟨b3, -, hf⟩ := Library.bind_ok_inv hf
                cases b3 with
                | true =>
                  obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                  cases (Library.ok_pair_inj hf).2; exact updated
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hf
                  rcases if_eq_ok_cases hf with hf | hf
                  · iterate 2 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_eq_ok_cases hf with hf | hf
                    · iterate 2 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      iterate 2 (obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf; simp only [Std.uncurry_apply_pair] at hf)
                      obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                      simp only [Std.uncurry_apply_pair] at hf
                      iterate 3 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_eq_ok_cases hf with hf | hf
                      · exact v4_reassembled_arrival_clock (by exact updated) hf
                      · cases (Library.ok_pair_inj hf).2; exact updated
                    · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_eq_ok_cases hf with hf | hf
                      · exact v4_reassembled_arrival_clock (by exact updated) hf
                      · cases (Library.ok_pair_inj hf).2; exact updated
                  · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_eq_ok_cases hf with hf | hf
                    · exact v4_reassembled_arrival_clock (by exact updated) hf
                    · cases (Library.ok_pair_inj hf).2; exact updated

private theorem v6_gather_arrival_clock {tick : U64}
    {ip ip' : StackEffect.StackIp R MB}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {pkt : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {a}
    (hg : fictionet_layer_ip.v6.gather (ipMem R MB) ip tick cast p pkt at_f = ok (a, ip'))
    (ready : ArrivalClock tick ip.host) (bounded : tick.val < U64.max) :
    ArrivalClock tick ip'.host := by
  unfold fictionet_layer_ip.v6.gather at hg
  obtain ⟨o, -, hg⟩ := Library.bind_ok_inv hg
  cases o with
  | none => cases (Library.ok_pair_inj hg).2; exact ready
  | some _ =>
    iterate 5 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
    rcases if_eq_ok_cases hg with hg | hg
    · cases (Library.ok_pair_inj hg).2; exact ready
    · rcases if_eq_ok_cases hg with hg | hg
      · cases (Library.ok_pair_inj hg).2; exact ready
      · rcases if_eq_ok_cases hg with hg | hg
        · cases (Library.ok_pair_inj hg).2; exact ready
        · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
          rcases if_eq_ok_cases hg with hg | hg
          · cases (Library.ok_pair_inj hg).2; exact ready
          · obtain ⟨eff, heff, hg⟩ := Library.bind_ok_inv hg
            have timeEq : eff = tick := by
              rcases if_eq_ok_cases heff with heff | heff
              · exact (Library.ok_inj heff).symm
              · exact (Library.ok_inj heff).symm.trans ready.1
            subst eff
            obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨ip1, hexp, hg⟩ := Library.bind_ok_inv hg
            have afterExpire := ip_expire_key_arrival_clock hexp ready bounded
            have updated : ArrivalClock tick { ip1.host with now := tick } :=
              afterExpire.of_fields afterExpire.1.symm rfl rfl
            obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
            simp only [Std.uncurry_apply_pair] at hg
            rcases if_eq_ok_cases hg with hg | hg
            · cases (Library.ok_pair_inj hg).2; exact updated
            · obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
              simp only [Std.uncurry_apply_pair] at hg
              obtain ⟨b1, -, hg⟩ := Library.bind_ok_inv hg
              cases b1 with
              | true =>
                obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                cases (Library.ok_pair_inj hg).2; exact updated
              | false =>
                obtain ⟨⟨b2, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                simp only [Std.uncurry_apply_pair] at hg
                cases b2 with
                | false =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  cases (Library.ok_pair_inj hg).2; exact updated
                | true =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  obtain ⟨⟨b3, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                  simp only [Std.uncurry_apply_pair] at hg
                  cases b3 with
                  | false =>
                    obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                    cases (Library.ok_pair_inj hg).2; exact updated
                  | true =>
                    simp only [↓reduceIte] at hg
                    rcases if_eq_ok_cases hg with hg | hg
                    · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_eq_ok_cases hg with hg | hg
                      · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        iterate 3 (obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg; simp only [Std.uncurry_apply_pair] at hg)
                        iterate 3 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_eq_ok_cases hg with hg | hg
                        · exact v6_reassembled_arrival_clock (by exact updated) hg
                        · cases (Library.ok_pair_inj hg).2; exact updated
                      · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_eq_ok_cases hg with hg | hg
                        · exact v6_reassembled_arrival_clock (by exact updated) hg
                        · cases (Library.ok_pair_inj hg).2; exact updated
                    · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_eq_ok_cases hg with hg | hg
                      · exact v6_reassembled_arrival_clock (by exact updated) hg
                      · cases (Library.ok_pair_inj hg).2; exact updated

private theorem v4_icmp_arrival_clock {tick : U64}
    {h h' : StackIpHost R MB}
    {arr : fictionet_layer_ip.v4.Arrived} {d : Slice U8} {a}
    (hi : fictionet_layer_ip.v4.icmp (ipMem R MB) h tick arr d = ok (a, h'))
    (ready : ArrivalClock tick h) (bounded : tick.val < U64.max) :
    ArrivalClock tick h' := by
  have setIfRouted : ∀ {h0 out : StackIpHost R MB},
      ArrivalClock tick h0 →
      (if h0.routes4_len != 0#usize then Host.set_now (ipMem R MB) h0 tick else ok h0) =
        ok out → ArrivalClock tick out := by
    intro h0 out readyAt ran
    split at ran
    · exact ArrivalClock.set_now bounded readyAt ran
    · cases Library.ok_inj ran; exact readyAt
  unfold fictionet_layer_ip.v4.icmp at hi
  obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
  cases o with
  | none => cases (Library.ok_pair_inj hi).2; exact ready
  | some _ =>
    iterate 2 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
    split at hi
    · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
      simp only [Std.uncurry_apply_pair] at hi
      obtain ⟨hn1, hh1⟩ := ready.tick bounded ht
      subst now1
      split at hi
      · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
        cases (Library.ok_pair_inj hi).2; exact ArrivalClock.set_now bounded hh1 hs
      · cases (Library.ok_pair_inj hi).2; exact hh1
    · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
      split at hi
      · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
        split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1le := ready.settle_owed bounded hset
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1le
            · obtain ⟨⟨now1, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              obtain ⟨hn1, hh2⟩ := h1le.tick bounded ht
              subst now1
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hecho, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact v4_echo_arrival_clock (setIfRouted hh2 hh3) hecho
          · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            obtain ⟨hn1, hh1⟩ := ready.tick bounded ht
            subst now1
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact v4_echo_arrival_clock (setIfRouted hh1 hh2) hecho
        · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          obtain ⟨hn1, hh1⟩ := ready.tick bounded ht
          subst now1
          split at hi
          · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2; exact ArrivalClock.set_now bounded hh1 hs
          · cases (Library.ok_pair_inj hi).2; exact hh1
      · split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1le := ready.settle_owed bounded hset
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1le
            · obtain ⟨⟨now1, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              obtain ⟨hn1, hh2⟩ := h1le.tick bounded ht
              subst now1
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hred, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact v4_handle_redirect_arrival_clock (setIfRouted hh2 hh3) hred
          · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            obtain ⟨hn1, hh1⟩ := ready.tick bounded ht
            subst now1
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hred, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact v4_handle_redirect_arrival_clock (setIfRouted hh1 hh2) hred
        · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          obtain ⟨hn1, hh1⟩ := ready.tick bounded ht
          subst now1
          obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
          have h2le := setIfRouted hh1 hh2
          split at hi
          · cases (Library.ok_pair_inj hi).2; exact h2le
          · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact h2le)

private theorem ip_arrive_arrival_clock {tick : U64}
    {ip ip' : StackEffect.StackIp R MB}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes R MB).arrive ip tick below = ok (a, ip'))
    (ready : ArrivalClock tick ip.host) (bounded : tick.val < U64.max) :
    ArrivalClock tick ip'.host := by
  dsimp only [StackDriven.Prepare.ipTakes] at ha
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at ha
  obtain ⟨now1, hct, ha⟩ := Library.bind_ok_inv ha
  rw [call_time_eq, callNow_of_lt bounded] at hct
  have timeEq := Library.ok_inj hct
  subst now1
  cases below with
  | Packet ii =>
    cases ii with
    | Ipv4 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1Ready : ArrivalClock tick h1 := by
        split at hh1
        · exact ArrivalClock.set_now bounded ready hh1
        · cases Library.ok_inj hh1; exact ready
      unfold fictionet_layer_ip.v4.arrive at ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1Ready
      | some _ =>
        obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | true =>
          obtain ⟨⟨_, b1⟩, -, ha⟩ := Library.bind_ok_inv ha
          simp only [Std.uncurry_apply_pair] at ha
          cases b1 with
          | true =>
            obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2; exact h1Ready
          | false => cases (Library.ok_pair_inj ha).2; exact h1Ready
        | false =>
          obtain ⟨frag, -, ha⟩ := Library.bind_ok_inv ha
          cases frag with
          | true => exact v4_fragment_arrival_clock ha h1Ready bounded
          | false =>
            obtain ⟨⟨_, h1⟩, hdel, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2
            unfold fictionet_layer_ip.v4.deliver at hdel
            split at hdel
            · exact v4_icmp_arrival_clock hdel h1Ready bounded
            · iterate 2 obtain ⟨_, -, hdel⟩ := Library.bind_ok_inv hdel
              cases (Library.ok_pair_inj hdel).2; exact h1Ready
    | Ipv6 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1Ready : ArrivalClock tick h1 := by
        split at hh1
        · exact ArrivalClock.set_now bounded ready hh1
        · cases Library.ok_inj hh1; exact ready
      obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      unfold fictionet_layer_ip.v6.arrive at ha
      obtain ⟨dec, -, ha⟩ := Library.bind_ok_inv ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1Ready
      | some _ =>
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | false => cases (Library.ok_pair_inj ha).2; exact h1Ready
        | true =>
          obtain ⟨b1, -, ha⟩ := Library.bind_ok_inv ha
          cases b1 with
          | false => cases (Library.ok_pair_inj ha).2; exact h1Ready
          | true =>
            cases dec with
            | Ok pkt =>
              have hdel : ∀ {h2 : StackIpHost R MB} {link d a'},
                  fictionet_layer_ip.v6.deliver (ipMem R MB) h1 tick pkt link false d = ok (a', h2) →
                  ArrivalClock tick h2 := by
                intro h2 link d a' hd
                unfold fictionet_layer_ip.v6.deliver at hd
                cases htail : pkt.tail with
                | Ipsec _ _ | NoNext _ | Fragment _ =>
                  simp only [htail] at hd; cases (Library.ok_pair_inj hd).2; exact h1Ready
                | Upper _ _ =>
                  simp only [htail] at hd
                  obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                  rcases if_eq_ok_cases hd with hd | hd
                  · cases (Library.ok_pair_inj hd).2; exact h1Ready
                  · rcases if_eq_ok_cases hd with hd | hd
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      rcases if_eq_ok_cases hd with hd | hd
                      · obtain ⟨h3, hset, hd⟩ := Library.bind_ok_inv hd
                        have h3Ready := h1Ready.settle_owed bounded hset
                        rcases if_eq_ok_cases hd with hd | hd
                        · cases (Library.ok_pair_inj hd).2; exact h3Ready
                        · obtain ⟨⟨reported, h4⟩, ht, hd⟩ := Library.bind_ok_inv hd
                          simp only [Std.uncurry_apply_pair] at hd
                          obtain ⟨reportEq, arrived⟩ := h3Ready.tick bounded ht
                          subst reported
                          exact v6_icmp_arrival_clock arrived hd
                      · obtain ⟨⟨reported, h3⟩, ht, hd⟩ := Library.bind_ok_inv hd
                        simp only [Std.uncurry_apply_pair] at hd
                        obtain ⟨reportEq, arrived⟩ := h1Ready.tick bounded ht
                        subst reported
                        exact v6_icmp_arrival_clock arrived hd
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      cases (Library.ok_pair_inj hd).2; exact h1Ready
              cases htail : pkt.tail with
              | Upper _ _ | Ipsec _ _ | NoNext _ =>
                simp only [htail] at ha
                obtain ⟨⟨_, h2⟩, hd, ha⟩ := Library.bind_ok_inv ha
                cases (Library.ok_pair_inj ha).2; exact hdel hd
              | Fragment _ =>
                simp only [htail] at ha
                exact v6_gather_arrival_clock ha h1Ready bounded
            | Err _ =>
              obtain ⟨o1, -, ha⟩ := Library.bind_ok_inv ha
              cases o1 with
              | none => cases (Library.ok_pair_inj ha).2; exact h1Ready
              | some _ =>
                dsimp only at ha
                rcases if_eq_ok_cases ha with ha | ha
                · obtain ⟨h2, hset, ha⟩ := Library.bind_ok_inv ha
                  have h2Ready := h1Ready.settle_owed bounded hset
                  rcases if_eq_ok_cases ha with ha | ha
                  · cases (Library.ok_pair_inj ha).2; exact h2Ready
                  · obtain ⟨⟨_, h3⟩, ht, ha⟩ := Library.bind_ok_inv ha
                    simp only [Std.uncurry_apply_pair] at ha
                    obtain ⟨h4, hp, ha⟩ := Library.bind_ok_inv ha
                    cases (Library.ok_pair_inj ha).2
                    exact v6_parameter_arrival_clock (h2Ready.tick bounded ht).2 hp
                · obtain ⟨⟨_, h2⟩, ht, ha⟩ := Library.bind_ok_inv ha
                  simp only [Std.uncurry_apply_pair] at ha
                  obtain ⟨h3, hp, ha⟩ := Library.bind_ok_inv ha
                  cases (Library.ok_pair_inj ha).2
                  exact v6_parameter_arrival_clock (h1Ready.tick bounded ht).2 hp
    | Failure _ => cases (Library.ok_pair_inj ha).2; exact ready
  | Address _ =>
    obtain ⟨_, applied, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨_, progressed, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    exact (ready.address6 applied).lower_progress progressed
  | Unreachable _ =>
    obtain ⟨_, rejected, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨_, progressed, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    exact (ready.unreachable rejected).lower_progress progressed
  | Parameters _ =>
    obtain ⟨_, limits, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨_, routed, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨_, progressed, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    exact (ArrivalClock.router6 (by exact ready.parameters limits) routed).lower_progress progressed

/-- At the reached poll tick, native IP arrivals preserve the clock ceiling
and keep the IPv6 cache ready whenever live IPv6 routes remain installed. -/
theorem IpEgressClockReadyAt.of_arrive {tick : U64} {s next : StackDriven.IpState R MB}
    {below : ToIp (Slice U8)} {answer}
    (ready : IpEgressClockReadyAt tick s) (bounded : tick.val < U64.max)
    (ran : (ipTakes R MB).arrive s tick below = ok (answer, next)) :
    IpEgressClockReadyAt tick next := by
  have timeEq := callTime_eq_val_of_lt_max bounded
  have sameRoutes := (ip_arrive_keeps_installed_routes ran).liveRoutes6_eq
  have atTick (nonempty : liveRoutes6 next ≠ []) : ArrivalClock tick next.host := by
    have priorNonempty : liveRoutes6 s ≠ [] := sameRoutes ▸ nonempty
    have nowEq := UScalar.eq_of_val_eq ((ready.settled priorNonempty).trans timeEq)
    exact ip_arrive_arrival_clock ran ⟨nowEq, ready.fresh priorNonempty⟩ bounded
  refine ⟨timeEq.symm ▸ ip_arrive_clock_le ran (timeEq ▸ ready.ceiling) le_rfl, ?_, ?_⟩
  · intro nonempty
    rw [(atTick nonempty).1, timeEq]
  · intro nonempty
    exact (atTick nonempty).2

#print axioms IpEgressClockReadyAt.of_arrive

end StackGlue.Poll

import AddressOctets
import FictionetStack
import CallTime
import IpLayer.Effect.AddressReport
import IpLayer.Effect.Host.Add6
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Top.Routes.PassDefault
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Step.DropTo
import StackProofs.Lemmas.EffectSupport

/-! # What IP keeps when the drain hands it a link notice

`drain_link_up` gives IP every notice the link queued (`deliver_link_up_notice`).
An address report or a parameter notice naming a new router makes IP rebuild
its IPv6 addresses (`Ip.apply6`); an unreachable notice drops the ICMP
messages owed to that hop and, when its router was silent, passes over the
default route through it. With no ICMP message owed and an IPv6
configuration of at most eight addresses, every one of them succeeds and
keeps IP's reassembly, its ICMP queue, its wake times and the length of its
IPv6 configuration (`KeepsQuiet`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory}

/-- The IP host as the stack holds it. -/
abbrev StackHost (im : IpMemory) :=
  Host im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) im.Reassembly im.Messages
    im.MessageBytes (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- What a quiet delivery keeps: IP's reassembly, its ICMP queue, its wake
times and the length of its IPv6 configuration. -/
structure KeepsQuiet (ip ip' : StackIp im) : Prop where
  reasm : ip'.reasm = ip.reasm
  icmp : ip'.host.icmp = ip.host.icmp
  reports : ip'.host.reports = ip.host.reports
  want : ip'.host.want_wake = ip.host.want_wake
  sixLen : ip'.host.six.len = ip.host.six.len

theorem KeepsQuiet.refl (ip : StackIp im) : KeepsQuiet ip ip := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem KeepsQuiet.trans {a b c : StackIp im} (h1 : KeepsQuiet a b) (h2 : KeepsQuiet b c) :
    KeepsQuiet a c :=
  ⟨h2.reasm.trans h1.reasm, h2.icmp.trans h1.icmp, h2.reports.trans h1.reports,
    h2.want.trans h1.want, h2.sixLen.trans h1.sixLen⟩

/-- Telling IP the lower layer moved changes only its retry state. -/
theorem lower_progress_frame (ip : StackIp im) :
    ∃ ip', Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
      (StackEffect.stackMem im) ip = ok ip' ∧ ip'.host = ip.host ∧ ip'.reasm = ip.reasm := by
  rcases ip with ⟨host, reasm, deferred, retry⟩
  rcases retry with _ | ⟨hop, kind⟩
  · simp [Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress]
  · cases kind
    · simp [Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress]
    · simp [Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress,
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked]

/-- Adding an IPv6 address changes only the address arena and its count. -/
theorem add6_shape (h : StackHost im) (cidr : Cidr6) :
    ∃ b v l, Host.add6 (StackEffect.stackMem im) h cidr = ok (b, { h with v6 := v, v6_len := l }) := by
  rw [IpEffect.add6_eq]
  obtain ⟨valid, hv, -⟩ := ok_of_spec (IpLayerHost.addrs_valid_spec (StackEffect.stackMem im)
    (Array.to_slice (Std.Array.empty Cidr4)) (Array.to_slice (Array.make 1#usize [cidr])))
  rw [hv, bind_ok]
  cases valid
  · exact ⟨false, h.v6, h.v6_len, rfl⟩
  · simp only [↓reduceIte]
    obtain ⟨⟨places, back⟩, hmut, _, hlen, -⟩ :=
      ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec h.v6)
    rw [hmut, bind_ok]
    simp only [Std.uncurry_apply_pair]
    split
    · exact ⟨false, back places, h.v6_len, rfl⟩
    · rename_i full
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at full
      have hlt : h.v6_len.val < places.length := by
        have := full.1
        simp only [Slice.len] at this
        scalar_tac
      obtain ⟨upd, hupd, -⟩ := ok_of_spec (Slice.update_spec places h.v6_len cidr hlt)
      obtain ⟨cnt, hcnt, -⟩ := ok_of_spec (Usize.add_spec (x := h.v6_len) (y := 1#usize) (by scalar_tac))
      rw [hupd, bind_ok, hcnt, bind_ok]
      exact ⟨true, back upd, cnt, rfl⟩

/-- The fields `Host.hold6_loop` answers, read from a host. -/
abbrev hold6Fields (h : StackHost im) :=
  (h.config, h.v4, h.v4_len, h.v6, h.v6_len, h.last4, h.last6, h.limit, h.limit4, h.icmp,
    h.payload_max, h.routes4_len, h.routes6_len, h.default4, h.default6, h.now, h.last4_until, h.last6_until, h.routes4,
    h.routes6, h.want_wake, h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_set,
    h.redirect4_gw, h.redirect4_router, h.groups4_len, h.groups6_len, h.groups4, h.groups6, h.reports, h.pmtu6, h.path_mtu_entries,
    h.has_pmtu4, h.has_pmtu6, h.ident4, h.ident6, h.link_mtu6, h.six.addresses, h.six.len,
    h.six.assigned, h.six.deprecated, h.six.refused, h.six.duplicate, h.six.gateway, h.six.router, h.six.changes, h.acquiring4,
    h.pmtu4, h.address_limits, h.route_limits)

/-- `Host.hold6_loop` adds the assigned addresses of the asked deprecation and
changes nothing else. -/
theorem hold6_loop_frame (deprecated : Bool) :
    ∀ (fuel : Nat) (h : StackHost im) (i : Usize), h.six.len.val ≤ 8 → h.six.len.val - i.val = fuel →
      ∃ v l, Host.hold6_loop (StackEffect.stackMem im) h deprecated i =
        ok (hold6Fields { h with v6 := v, v6_len := l }) := by
  intro fuel
  induction fuel with
  | zero =>
    intro h i _ rest
    rw [Host.hold6_loop]
    have done : ¬ i < h.six.len := by scalar_tac
    rw [ite_eq_right done]
    exact ⟨h.v6, h.v6_len, rfl⟩
  | succ fuel ih =>
    intro h i small rest
    rw [Host.hold6_loop]
    have more : i < h.six.len := by scalar_tac
    rw [ite_eq_left more]
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec h.six.assigned i (by scalar_tac))
    obtain ⟨d, hd, -⟩ := ok_of_spec (Array.index_usize_spec h.six.deprecated i (by scalar_tac))
    obtain ⟨next, hnext, hnextVal⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hb, bind_ok, hd, bind_ok]
    have step : ∃ v l, (if b && (d = deprecated) then (do
        let c ← Array.index_usize h.six.addresses i
        let (_, host2) ← Host.add6 (StackEffect.stackMem im) h c
        ok host2) else ok h) = ok { h with v6 := v, v6_len := l } := by
      by_cases hit : (b && (d = deprecated)) = true
      · obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec h.six.addresses i (by scalar_tac))
        obtain ⟨added, v, l, hadd⟩ := add6_shape h c
        exact ⟨v, l, by simp only [hit, ↓reduceIte, hc, bind_ok, hadd]; rfl⟩
      · exact ⟨h.v6, h.v6_len, by simp only [hit, Bool.false_eq_true, ↓reduceIte]⟩
    obtain ⟨v1, l1, hstep⟩ := step
    rw [hstep, bind_ok, hnext, bind_ok]
    obtain ⟨v, l, hrest⟩ := ih { h with v6 := v1, v6_len := l1 } next small (by
      change h.six.len.val - next.val = fuel
      scalar_tac)
    exact ⟨v, l, hrest⟩

/-- `Host.hold6` adds addresses and changes nothing else. -/
theorem hold6_frame (h : StackHost im) (deprecated : Bool) (small : h.six.len.val ≤ 8) :
    ∃ v l, Host.hold6 (StackEffect.stackMem im) h deprecated = ok { h with v6 := v, v6_len := l } := by
  obtain ⟨v, l, run⟩ := hold6_loop_frame deprecated (h.six.len.val - (0#usize : Usize).val) h 0#usize
    small rfl
  exact ⟨v, l, by unfold Host.hold6; rw [run, bind_ok]; rfl⟩

/-- With no ICMP message owed, `Ip.apply6` keeps IP quiet. -/
theorem apply6_quiet (ip : StackIp im) (now : U64)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', Ip.apply6 (StackEffect.stackMem im) ip now = ok ip' ∧ KeepsQuiet ip ip' := by
  obtain ⟨v1, l1, run1⟩ := hold6_frame { ip.host with v6_len := 0#usize } false hsix
  obtain ⟨v2, l2, run2⟩ := hold6_frame { { ip.host with v6_len := 0#usize } with v6 := v1, v6_len := l1 }
    true hsix
  obtain ⟨H, hH, run2⟩ : ∃ H : StackHost im,
      H = { { { ip.host with v6_len := 0#usize } with v6 := v1, v6_len := l1 } with v6 := v2, v6_len := l2 } ∧
      Host.hold6 (StackEffect.stackMem im)
        { { ip.host with v6_len := 0#usize } with v6 := v1, v6_len := l1 } true = ok H := ⟨_, rfl, run2⟩
  have hi : H.icmp = ip.host.icmp := by rw [hH]
  unfold Ip.apply6
  rw [run1, bind_ok, run2, bind_ok]
  simp only [hi, hicmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  have hr : H.reports = ip.host.reports := by rw [hH]
  have hw : H.want_wake = ip.host.want_wake := by rw [hH]
  have hs : H.six.len = ip.host.six.len := by rw [hH]
  split <;> simp only [bind_ok] <;> exact ⟨_, rfl, rfl, rfl, hr, hw, hs⟩

/-- With no ICMP message owed, an address report keeps IP quiet. -/
theorem address6_quiet (ip : StackIp im) (now : U64) (r : fictionet_interface_packets.AddressReport)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', Ip.address6 (StackEffect.stackMem im) ip now r = ok ip' ∧ KeepsQuiet ip ip' := by
  obtain ⟨six1, ch, done⟩ := IpLayerSix.address6_report (StackEffect.stackMem im) ip now r hsix
  rw [done.run]
  cases ch
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl, done.len⟩
  · obtain ⟨ip', run, kept⟩ := apply6_quiet { ip with host := { ip.host with six := six1 } } now hicmp
      (by rw [done.len]; exact hsix)
    exact ⟨ip', run, kept.reasm, kept.icmp, kept.reports, kept.want, kept.sixLen.trans done.len⟩

/-- With no ICMP message owed, a router notice keeps IP quiet. -/
theorem router6_quiet (ip : StackIp im) (now : U64) (router : U128)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', Ip.router6 (StackEffect.stackMem im) ip now router = ok ip' ∧ KeepsQuiet ip ip' := by
  unfold Ip.router6
  split
  · obtain ⟨ip', run', q⟩ := apply6_quiet
      { ip with host := { ip.host with six := { ip.host.six with router } } } now hicmp hsix
    exact ⟨ip', run', q.reasm, q.icmp, q.reports, q.want, q.sixLen⟩
  · exact ⟨ip, rfl, KeepsQuiet.refl ip⟩

/-- The same router leaves IP as it is. -/
theorem router6_same (ip : StackIp im) (now : U64) :
    Ip.router6 (StackEffect.stackMem im) ip now ip.host.six.router = ok ip := by
  unfold Ip.router6
  simp

private theorem payload_limits_exists (mtu : Usize) :
    ∃ sizes, payload_limits mtu = ok sizes := by
  have length (n : Usize) : ∃ bytes, fictionet_interface_datagrams.length n = ok bytes := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  have select (a b : Usize) : (if a < b then ok a else ok b) = ok (if a < b then a else b) := by
    split <;> rfl
  have max4 : (65535#usize - 20#usize : Result Usize) = ok 65515#usize := by
    obtain ⟨below, run, value⟩ := ok_of_spec
      (Usize.sub_spec (x := 65535#usize) (y := 20#usize) (by scalar_tac))
    have : below = 65515#usize := by scalar_tac
    rwa [this] at run
  unfold payload_limits LENGTH_MAX v4.HEADER v6.HEADER
    fictionet_proto_ip.ipv4.HEADER_MIN fictionet_proto_ip.ipv6.HEADER
  simp only [lift, Std.bind_ok, max4]
  rw [select, Std.bind_ok]
  obtain ⟨four, hfour⟩ := length _
  rw [hfour, Std.bind_ok, select, Std.bind_ok]
  obtain ⟨six, hsix⟩ := length _
  rw [hsix, Std.bind_ok]
  exact ⟨(four, six), rfl⟩

/-- A parameter notice changes only IP's payload limits and its IPv6 link MTU. -/
theorem link_parameters_frame (h : StackHost im) (p : fictionet_interface_packets.LinkParameters) :
    ∃ host, Host.link_parameters (StackEffect.stackMem im) h p = ok host ∧
      host.icmp = h.icmp ∧ host.reports = h.reports ∧ host.want_wake = h.want_wake ∧
      host.six = h.six := by
  unfold Host.link_parameters
  simp only [lift, Std.bind_ok]
  by_cases valid : (UScalar.cast .Usize p.link_mtu : Usize) ≥ v6.MTU_MIN
  · rw [ite_eq_left valid]
    let cap : U32 := if p.link_mtu > (UScalar.cast .U32 h.config.mtu : U32)
      then UScalar.cast .U32 h.config.mtu else p.link_mtu
    have capRead : (if p.link_mtu > (UScalar.cast .U32 h.config.mtu : U32)
        then ok (UScalar.cast .U32 h.config.mtu) else ok p.link_mtu) = ok cap := by
      unfold cap
      split <;> rfl
    rw [capRead, Std.bind_ok]
    let mtu : Usize := if cap = 0#u32 then h.config.mtu else UScalar.cast .Usize cap
    have mtuRead : Host.mtu6 (StackEffect.stackMem im) { h with link_mtu6 := cap } = ok mtu := by
      unfold Host.mtu6 mtu
      split <;> rfl
    rw [mtuRead, Std.bind_ok]
    obtain ⟨⟨_, six⟩, hsize⟩ := payload_limits_exists mtu
    rw [hsize, Std.bind_ok]
    exact ⟨{ h with payload_max := (h.payload_max.1, six), link_mtu6 := cap }, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right valid]
    exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩

/-- With no ICMP message owed, IP gives the hop up and nothing else. -/
theorem unreachable_empty (ip : StackIp im) (hop : fictionet_core.addresses.Address)
    (hicmp : ip.host.icmp.len = 0#usize) :
    Ip.unreachable (StackEffect.stackMem im) ip hop = ok (IpLayerDropTo.gaveUp ip hop) := by
  refine IpLayerDropTo.unreachable_run ?_
  unfold icmp.Icmp.drop_to
  rw [icmp.Icmp.drop_to_loop]
  simp [hicmp]
  rw [← hicmp]

/-- IP's `arrive` of a link notice, as `deliver_link_up_notice` makes it. -/
theorem deliver_address_eq (ip : StackIp im) (now : U64) (r : fictionet_interface_packets.AddressReport) :
    deliver_link_up_notice im.mem ip now (.Address r) = (do
      let ip1 ← Ip.address6 (StackEffect.stackMem im) ip (Machines.callNow now) r
      let ip2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
        (StackEffect.stackMem im) ip1
      ok (true, ip2)) := by
  simp [deliver_link_up_notice,
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, StackEffect.stackMem]

theorem deliver_parameters_eq (ip : StackIp im) (now : U64) (p : fictionet_interface_packets.LinkParameters) :
    deliver_link_up_notice im.mem ip now (.Parameters p) = (do
      let host ← Host.link_parameters (StackEffect.stackMem im) ip.host p
      let ip1 ← Ip.router6 (StackEffect.stackMem im) { ip with host } (Machines.callNow now) p.router
      let ip2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
        (StackEffect.stackMem im) ip1
      ok (true, ip2)) := by
  simp [deliver_link_up_notice,
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, StackEffect.stackMem]

theorem deliver_unreachable_eq (ip : StackIp im) (now : U64)
    (u : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    deliver_link_up_notice im.mem ip now (.Unreachable u) = (do
      let given ← Ip.unreachable (StackEffect.stackMem im) ip u.next_hop
      let left ← IpEffect.afterSilence (StackEffect.stackMem im) (u.reason matches .NoAnswer) now u.next_hop given
      let ip1 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
        (StackEffect.stackMem im) left
      ok (true, ip1)) := by
  cases hr : u.reason <;>
    simp [hr, deliver_link_up_notice, IpEffect.afterSilence,
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive,
      Machines.call_time_eq, StackEffect.stackMem]

/-- What IP does besides for a silent router keeps it quiet. -/
theorem after_silence_quiet (ip : StackIp im) (silent : Bool) (now : U64) (hop : fictionet_core.addresses.Address) :
    ∃ ip', IpEffect.afterSilence (StackEffect.stackMem im) silent now hop ip = ok ip' ∧ KeepsQuiet ip ip' := by
  unfold IpEffect.afterSilence
  cases silent
  · exact ⟨ip, rfl, .refl ip⟩
  have timed := IpLayerHost.set_now_route_cache_eq (StackEffect.stackMem im) ip.host (Machines.callNow now)
  obtain ⟨host, run, passed⟩ := IpLayerTop.set_now_pass_default (ip := ip) rfl rfl timed hop
  refine ⟨{ ip with host }, by rw [ite_eq_left rfl, timed, Std.bind_ok, run], rfl, ?_, ?_, ?_, ?_⟩ <;> rw [passed.host]

/-- A step that keeps the host and the reassembly keeps IP quiet. -/
private theorem keepsQuiet_of_host {ip ip' : StackIp im} (host : ip'.host = ip.host)
    (reasm : ip'.reasm = ip.reasm) : KeepsQuiet ip ip' :=
  ⟨reasm, by rw [host], by rw [host], by rw [host], by rw [host]⟩

/-- **With no ICMP message owed and at most eight configured IPv6 addresses,
IP takes every link notice and stays quiet.** -/
theorem deliver_quiet (ip : StackIp im) (now : U64) (record : fictionet_interface_packets.ToIp (Slice U8))
    (notPacket : ∀ input, record ≠ .Packet input)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', deliver_link_up_notice im.mem ip now record = ok (true, ip') ∧ KeepsQuiet ip ip' := by
  cases record with
  | Packet input => exact absurd rfl (notPacket input)
  | Address r =>
    obtain ⟨ip1, run1, q1⟩ := address6_quiet ip (Machines.callNow now) r hicmp hsix
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, q1.trans (keepsQuiet_of_host host2 reasm2)⟩
    rw [deliver_address_eq, run1, bind_ok, run2, bind_ok]
  | Parameters p =>
    obtain ⟨host, run0, icmpEq, reportsEq, wantEq, sixEq⟩ := link_parameters_frame ip.host p
    have q0 : KeepsQuiet ip { ip with host } := ⟨rfl, icmpEq, reportsEq, wantEq, by
      change host.six.len = ip.host.six.len
      rw [sixEq]⟩
    obtain ⟨ip1, run1, q1⟩ := router6_quiet { ip with host } (Machines.callNow now) p.router
      (by rw [q0.icmp]; exact hicmp) (by rw [q0.sixLen]; exact hsix)
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, (q0.trans q1).trans (keepsQuiet_of_host host2 reasm2)⟩
    rw [deliver_parameters_eq, run0, bind_ok, run1, bind_ok, run2, bind_ok]
  | Unreachable u =>
    have given : KeepsQuiet ip (IpLayerDropTo.gaveUp ip u.next_hop) := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨left, passes, quiet⟩ :=
      after_silence_quiet (IpLayerDropTo.gaveUp ip u.next_hop) (u.reason matches .NoAnswer) now u.next_hop
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame left
    refine ⟨ip2, ?_, (given.trans quiet).trans (keepsQuiet_of_host host2 reasm2)⟩
    rw [deliver_unreachable_eq, unreachable_empty ip u.next_hop hicmp, bind_ok, passes, bind_ok, run2, bind_ok]

end StackDifftest

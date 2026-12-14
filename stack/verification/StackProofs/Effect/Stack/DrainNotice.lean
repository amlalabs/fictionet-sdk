import FictionetStack
import CallTime
import IpLayer.Effect.Host.Add6
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Lemmas.Host.HostJoinGroup6
import StackProofs.Lemmas.EffectSupport

/-! # What IP keeps when the drain hands it a link notice

`drain_link_up` gives IP every notice the link queued (`deliver_link_up_notice`).
An address report or a parameter notice naming a new router makes IP rebuild
its IPv6 addresses (`Ip.apply6`); an unreachable notice drops the ICMP
messages owed to that hop. With no ICMP message owed and an IPv6
configuration of at most eight addresses, every one of them succeeds and
keeps IP's reassembly, its ICMP queue, its wake times and the length of its
IPv6 configuration (`KeepsQuiet`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- The IP host as the stack holds it. -/
abbrev StackHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 2#usize)
    (Array U8 MB) (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- What a quiet delivery keeps: IP's reassembly, its ICMP queue, its wake
times and the length of its IPv6 configuration. -/
structure KeepsQuiet (ip ip' : StackIp R MB) : Prop where
  reasm : ip'.reasm = ip.reasm
  icmp : ip'.host.icmp = ip.host.icmp
  want : ip'.host.want_wake = ip.host.want_wake
  ident : ip'.host.ident4_wake = ip.host.ident4_wake
  sixLen : ip'.host.six.len = ip.host.six.len

theorem KeepsQuiet.refl (ip : StackIp R MB) : KeepsQuiet ip ip := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem KeepsQuiet.trans {a b c : StackIp R MB} (h1 : KeepsQuiet a b) (h2 : KeepsQuiet b c) :
    KeepsQuiet a c :=
  ⟨h2.reasm.trans h1.reasm, h2.icmp.trans h1.icmp, h2.want.trans h1.want, h2.ident.trans h1.ident,
    h2.sixLen.trans h1.sixLen⟩

/-- Telling IP the lower layer moved changes only its retry state. -/
theorem lower_progress_frame (ip : StackIp R MB) :
    ∃ ip', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (StackEffect.stackMem R MB) ip = ok ip' ∧ ip'.host = ip.host ∧ ip'.reasm = ip.reasm := by
  rcases ip with ⟨host, reasm, deferred, retry⟩
  rcases retry with _ | ⟨hop, kind⟩
  · simp [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress]
  · cases kind
    · simp [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress]
    · simp [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress,
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked]

/-- Adding an IPv6 address changes only the address arena and its count. -/
theorem add6_shape (h : StackHost R MB) (cidr : Cidr6) :
    ∃ b v l, Host.add6 (StackEffect.stackMem R MB) h cidr = ok (b, { h with v6 := v, v6_len := l }) := by
  rw [IpEffect.add6_eq]
  obtain ⟨valid, hv, -⟩ := ok_of_spec (IpLayerHost.addrs_valid_spec (StackEffect.stackMem R MB)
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
abbrev hold6Fields (h : StackHost R MB) :=
  (h.config, h.v4, h.v4_len, h.v6, h.v6_len, h.last4, h.last6, h.limit, h.limit4, h.icmp,
    h.payload_max, h.routes4_len, h.routes6_len, h.now, h.last4_until, h.last6_until, h.routes4,
    h.routes6, h.want_wake, h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_set,
    h.redirect4_gw, h.groups4_len, h.groups6_len, h.groups4, h.groups6, h.pmtu6, h.path_mtu_entries,
    h.has_pmtu4, h.has_pmtu6, h.ident4, h.ident4_wake, h.link_mtu6, h.six.addresses, h.six.len,
    h.six.assigned, h.six.deprecated, h.six.gateway, h.six.router, h.six.changes, h.acquiring4,
    h.pmtu4, h.address_limits, h.route_limits)

/-- `Host.hold6_loop` adds the assigned addresses of the asked deprecation and
changes nothing else. -/
theorem hold6_loop_frame (deprecated : Bool) :
    ∀ (fuel : Nat) (h : StackHost R MB) (i : Usize), h.six.len.val ≤ 8 → h.six.len.val - i.val = fuel →
      ∃ v l, Host.hold6_loop (StackEffect.stackMem R MB) h deprecated i =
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
        let (_, host2) ← Host.add6 (StackEffect.stackMem R MB) h c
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
theorem hold6_frame (h : StackHost R MB) (deprecated : Bool) (small : h.six.len.val ≤ 8) :
    ∃ v l, Host.hold6 (StackEffect.stackMem R MB) h deprecated = ok { h with v6 := v, v6_len := l } := by
  obtain ⟨v, l, run⟩ := hold6_loop_frame deprecated (h.six.len.val - (0#usize : Usize).val) h 0#usize
    small rfl
  exact ⟨v, l, by unfold Host.hold6; rw [run, bind_ok]; rfl⟩

/-- With no ICMP message owed, `Ip.apply6` keeps IP quiet. -/
theorem apply6_quiet (ip : StackIp R MB) (now : U64)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', Ip.apply6 (StackEffect.stackMem R MB) ip now = ok ip' ∧ KeepsQuiet ip ip' := by
  obtain ⟨v1, l1, run1⟩ := hold6_frame { ip.host with v6_len := 0#usize } false hsix
  obtain ⟨v2, l2, run2⟩ := hold6_frame { { ip.host with v6_len := 0#usize } with v6 := v1, v6_len := l1 }
    true hsix
  obtain ⟨H, hH, run2⟩ : ∃ H : StackHost R MB,
      H = { { { ip.host with v6_len := 0#usize } with v6 := v1, v6_len := l1 } with v6 := v2, v6_len := l2 } ∧
      Host.hold6 (StackEffect.stackMem R MB)
        { { ip.host with v6_len := 0#usize } with v6 := v1, v6_len := l1 } true = ok H := ⟨_, rfl, run2⟩
  have hi : H.icmp = ip.host.icmp := by rw [hH]
  unfold Ip.apply6
  rw [run1, bind_ok, run2, bind_ok]
  simp only [hi, hicmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  have hw : H.want_wake = ip.host.want_wake := by rw [hH]
  have hid : H.ident4_wake = ip.host.ident4_wake := by rw [hH]
  have hs : H.six.len = ip.host.six.len := by rw [hH]
  split <;> simp only [bind_ok] <;> exact ⟨_, rfl, rfl, rfl, hw, hid, hs⟩

/-- `Ip.address6`'s first scan marks the reported address assigned and keeps
the rest of the IPv6 configuration. -/
theorem address6_loop0_frame (a : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) (i : Usize), six.len.val ≤ 8 →
      six.len.val - i.val = fuel →
      ∃ asg ch, Ip.address6_loop0 a six changed i =
        ok (six.addresses, six.len, asg, six.deprecated, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.address6_loop0]
    rw [ite_eq_right (by scalar_tac)]
    exact ⟨six.assigned, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.address6_loop0]
    rw [ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextVal⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i true (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- `Ip.address6`'s second scan marks the reported address unassigned and
keeps the rest of the IPv6 configuration. -/
theorem address6_loop1_frame (a : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) (i : Usize), six.len.val ≤ 8 →
      six.len.val - i.val = fuel →
      ∃ asg ch, Ip.address6_loop1 a six changed i =
        ok (six.addresses, six.len, asg, six.deprecated, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.address6_loop1]
    rw [ite_eq_right (by scalar_tac)]
    exact ⟨six.assigned, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.address6_loop1]
    rw [ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextVal⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- `Ip.address6`'s third scan marks the invalid address unassigned and keeps
the rest of the IPv6 configuration. -/
theorem address6_loop2_frame (a : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) (i : Usize), six.len.val ≤ 8 →
      six.len.val - i.val = fuel →
      ∃ asg ch, Ip.address6_loop2 a six changed i =
        ok (six.addresses, six.len, asg, six.deprecated, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.address6_loop2]
    rw [ite_eq_right (by scalar_tac)]
    exact ⟨six.assigned, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.address6_loop2]
    rw [ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextVal⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- `Ip.deprecate6`'s scan marks the reported address deprecated or preferred
and keeps the rest of the IPv6 configuration. -/
theorem deprecate6_loop_frame (a : U128) (deprecated : Bool) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) (i : Usize), six.len.val ≤ 8 →
      six.len.val - i.val = fuel →
      ∃ dep ch, Ip.deprecate6_loop a deprecated six changed i =
        ok (six.addresses, six.len, six.assigned, dep, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.deprecate6_loop]
    rw [ite_eq_right (by scalar_tac)]
    exact ⟨six.deprecated, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.deprecate6_loop]
    rw [ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.deprecated i (by scalar_tac))
    obtain ⟨next, hnext, hnextVal⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.deprecated i deprecated (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with deprecated := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- With no ICMP message owed, a deprecation or preference report keeps IP quiet. -/
theorem deprecate6_quiet (ip : StackIp R MB) (now : U64) (a : U128) (deprecated : Bool)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', Ip.deprecate6 (StackEffect.stackMem R MB) ip now a deprecated = ok ip' ∧ KeepsQuiet ip ip' := by
  obtain ⟨dep, ch, run⟩ := deprecate6_loop_frame a deprecated _ ip.host.six false 0#usize hsix rfl
  simp only [Ip.deprecate6]
  rw [run, bind_ok]
  cases ch
  · exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨ip', run', q⟩ := apply6_quiet
      { ip with host := { ip.host with six := { ip.host.six with deprecated := dep } } } now hicmp hsix
    exact ⟨ip', run', q.reasm, q.icmp, q.want, q.ident, q.sixLen⟩

/-- With no ICMP message owed, an address report keeps IP quiet. -/
theorem address6_quiet (ip : StackIp R MB) (now : U64) (r : fictionet_interface_packets.AddressReport)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', Ip.address6 (StackEffect.stackMem R MB) ip now r = ok ip' ∧ KeepsQuiet ip ip' := by
  cases r with
  | Assigned a =>
    obtain ⟨asg, ch, run⟩ := address6_loop0_frame a _ ip.host.six false 0#usize hsix rfl
    simp only [Ip.address6]
    rw [run, bind_ok]
    cases ch
    · exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨ip', run', q⟩ := apply6_quiet
        { ip with host := { ip.host with six := { ip.host.six with assigned := asg } } } now hicmp hsix
      exact ⟨ip', run', q.reasm, q.icmp, q.want, q.ident, q.sixLen⟩
  | Duplicate a _ =>
    obtain ⟨asg, ch, run⟩ := address6_loop1_frame a _ ip.host.six false 0#usize hsix rfl
    simp only [Ip.address6]
    rw [run, bind_ok]
    cases ch
    · exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨ip', run', q⟩ := apply6_quiet
        { ip with host := { ip.host with six := { ip.host.six with assigned := asg } } } now hicmp hsix
      exact ⟨ip', run', q.reasm, q.icmp, q.want, q.ident, q.sixLen⟩
  | Deprecated a => exact deprecate6_quiet ip now a true hicmp hsix
  | Preferred a => exact deprecate6_quiet ip now a false hicmp hsix
  | Invalid a =>
    obtain ⟨asg, ch, run⟩ := address6_loop2_frame a _ ip.host.six false 0#usize hsix rfl
    simp only [Ip.address6]
    rw [run, bind_ok]
    cases ch
    · exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨ip', run', q⟩ := apply6_quiet
        { ip with host := { ip.host with six := { ip.host.six with assigned := asg } } } now hicmp hsix
      exact ⟨ip', run', q.reasm, q.icmp, q.want, q.ident, q.sixLen⟩

/-- With no ICMP message owed, a router notice keeps IP quiet. -/
theorem router6_quiet (ip : StackIp R MB) (now : U64) (router : U128)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', Ip.router6 (StackEffect.stackMem R MB) ip now router = ok ip' ∧ KeepsQuiet ip ip' := by
  unfold Ip.router6
  split
  · obtain ⟨ip', run', q⟩ := apply6_quiet
      { ip with host := { ip.host with six := { ip.host.six with router } } } now hicmp hsix
    exact ⟨ip', run', q.reasm, q.icmp, q.want, q.ident, q.sixLen⟩
  · exact ⟨ip, rfl, KeepsQuiet.refl ip⟩

/-- The same router leaves IP as it is. -/
theorem router6_same (ip : StackIp R MB) (now : U64) :
    Ip.router6 (StackEffect.stackMem R MB) ip now ip.host.six.router = ok ip := by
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
theorem link_parameters_frame (h : StackHost R MB) (p : fictionet_interface_packets.LinkParameters) :
    ∃ host, Host.link_parameters (StackEffect.stackMem R MB) h p = ok host ∧
      host.icmp = h.icmp ∧ host.want_wake = h.want_wake ∧
      host.ident4_wake = h.ident4_wake ∧ host.six = h.six := by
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
    have mtuRead : Host.mtu6 (StackEffect.stackMem R MB) { h with link_mtu6 := cap } = ok mtu := by
      unfold Host.mtu6 mtu
      split <;> rfl
    rw [mtuRead, Std.bind_ok]
    obtain ⟨⟨_, six⟩, hsize⟩ := payload_limits_exists mtu
    rw [hsize, Std.bind_ok]
    exact ⟨{ h with payload_max := (h.payload_max.1, six), link_mtu6 := cap }, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right valid]
    exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩

/-- With no ICMP message owed, a failure changes only the IPv6 handoff field. -/
theorem unreachable_empty (ip : StackIp R MB) (hop : fictionet_core.addresses.Address)
    (resolution : U64) (hicmp : ip.host.icmp.len = 0#usize) :
    Ip.unreachable (StackEffect.stackMem R MB) ip hop resolution =
      ok { ip with failed_v6 := match (generalizing := false) hop with
        | .V4 _ => ip.failed_v6
        | .V6 _ => resolution } := by
  have hloop : icmp.Icmp.drop_to_loop (StackEffect.stackMem R MB) ip.host.icmp hop 0#usize 0#usize =
      ok (ip.host.icmp.queue, ip.host.icmp.bytes, ip.host.icmp.count, ip.host.icmp.size,
        ip.host.icmp.start, ip.host.icmp.len) := by
    rw [icmp.Icmp.drop_to_loop]
    simp [hicmp]
  unfold Ip.unreachable icmp.Icmp.drop_to
  rw [hloop]
  cases hop <;> simp [Std.bind_ok, Std.uncurry_apply_pair]

/-- Dropping the messages owed to a hop keeps IP's IPv6 configuration. -/
theorem unreachable_six (ip ip' : StackIp R MB) (hop : fictionet_core.addresses.Address)
    (resolution : U64)
    (run : Ip.unreachable (StackEffect.stackMem R MB) ip hop resolution = ok ip') :
    ip'.host.six = ip.host.six := by
  unfold Ip.unreachable at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases hop <;> simp only [Std.bind_ok, ↓reduceIte] at run <;> rw [← Library.ok_inj run]

/-- IP's `arrive` of a link notice, as `deliver_link_up_notice` makes it. -/
theorem deliver_address_eq (ip : StackIp R MB) (now : U64) (r : fictionet_interface_packets.AddressReport) :
    deliver_link_up_notice ip now (.Address r) = (do
      let ip1 ← Ip.address6 (StackEffect.stackMem R MB) ip (Machines.callNow now) r
      let ip2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (StackEffect.stackMem R MB) ip1
      ok (true, ip2)) := by
  simp [deliver_link_up_notice,
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, StackEffect.stackMem]

theorem deliver_parameters_eq (ip : StackIp R MB) (now : U64) (p : fictionet_interface_packets.LinkParameters) :
    deliver_link_up_notice ip now (.Parameters p) = (do
      let host ← Host.link_parameters (StackEffect.stackMem R MB) ip.host p
      let ip1 ← Ip.router6 (StackEffect.stackMem R MB) { ip with host } (Machines.callNow now) p.router
      let ip2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (StackEffect.stackMem R MB) ip1
      ok (true, ip2)) := by
  simp [deliver_link_up_notice,
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, StackEffect.stackMem]

theorem deliver_unreachable_eq (ip : StackIp R MB) (now : U64)
    (u : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    deliver_link_up_notice ip now (.Unreachable u) = (do
      let ip1 ← Ip.unreachable (StackEffect.stackMem R MB) ip u.next_hop u.resolution
      let ip2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (StackEffect.stackMem R MB) ip1
      ok (true, ip2)) := by
  simp [deliver_link_up_notice,
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, StackEffect.stackMem]

/-- A step that keeps the host and the reassembly keeps IP quiet. -/
private theorem keepsQuiet_of_host {ip ip' : StackIp R MB} (host : ip'.host = ip.host)
    (reasm : ip'.reasm = ip.reasm) : KeepsQuiet ip ip' :=
  ⟨reasm, by rw [host], by rw [host], by rw [host], by rw [host]⟩

/-- **With no ICMP message owed and at most eight configured IPv6 addresses,
IP takes every link notice and stays quiet.** -/
theorem deliver_quiet (ip : StackIp R MB) (now : U64) (record : fictionet_interface_packets.ToIp (Slice U8))
    (notPacket : ∀ input, record ≠ .Packet input)
    (hicmp : ip.host.icmp.len = 0#usize) (hsix : ip.host.six.len.val ≤ 8) :
    ∃ ip', deliver_link_up_notice ip now record = ok (true, ip') ∧ KeepsQuiet ip ip' := by
  cases record with
  | Packet input => exact absurd rfl (notPacket input)
  | Address r =>
    obtain ⟨ip1, run1, q1⟩ := address6_quiet ip (Machines.callNow now) r hicmp hsix
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, q1.trans (keepsQuiet_of_host host2 reasm2)⟩
    rw [deliver_address_eq, run1, bind_ok, run2, bind_ok]
  | Parameters p =>
    obtain ⟨host, run0, icmpEq, wantEq, identEq, sixEq⟩ := link_parameters_frame ip.host p
    have q0 : KeepsQuiet ip { ip with host } := ⟨rfl, icmpEq, wantEq, identEq, by
      change host.six.len = ip.host.six.len
      rw [sixEq]⟩
    obtain ⟨ip1, run1, q1⟩ := router6_quiet { ip with host } (Machines.callNow now) p.router
      (by rw [q0.icmp]; exact hicmp) (by rw [q0.sixLen]; exact hsix)
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, (q0.trans q1).trans (keepsQuiet_of_host host2 reasm2)⟩
    rw [deliver_parameters_eq, run0, bind_ok, run1, bind_ok, run2, bind_ok]
  | Unreachable u =>
    let ip1 := { ip with failed_v6 := match u.next_hop with
      | .V4 _ => ip.failed_v6
      | .V6 _ => u.resolution }
    obtain ⟨ip2, run2, host2, reasm2⟩ := lower_progress_frame ip1
    refine ⟨ip2, ?_, keepsQuiet_of_host host2 reasm2⟩
    rw [deliver_unreachable_eq, unreachable_empty ip u.next_hop u.resolution hicmp, bind_ok]
    rw [run2, bind_ok]

/-- The token of an IPv6 unreachable notice is in the IP slot after delivery. -/
theorem deliver_unreachable_v6_slot (ip : StackIp R MB) (now : U64)
    (hop : U128) (token : U64) (delivered : StackIp R MB)
    (run : deliver_link_up_notice ip now (.Unreachable {
      next_hop := .V6 (core.num.U128.to_be_bytes hop)
      resolution := token
      packet := fictionet_layer_link.EMPTY_PACKET.to_slice }) = ok (true, delivered)) : delivered.failed_v6 = token := by
  rw [deliver_unreachable_eq] at run
  obtain ⟨mid, unreachable, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, progress, run⟩ := Library.bind_ok_inv run
  have same : next = delivered := congrArg Prod.snd (Library.ok_inj run)
  subst next
  have slot : mid.failed_v6 = token := by
    unfold Ip.unreachable at unreachable
    obtain ⟨_, _, unreachable⟩ := Library.bind_ok_inv unreachable
    simp only [Std.bind_ok, ↓reduceIte] at unreachable
    exact (congrArg Ip.failed_v6 (Library.ok_inj unreachable)).symm
  rcases IpEffect.ip_lower_progress_effect (StackEffect.stackMem R MB) mid with unchanged | cleared
  · rw [unchanged] at progress
    exact (congrArg Ip.failed_v6 (Library.ok_inj progress)).symm.trans slot
  · rw [cleared] at progress
    exact (congrArg Ip.failed_v6 (Library.ok_inj progress)).symm.trans slot

end StackDifftest

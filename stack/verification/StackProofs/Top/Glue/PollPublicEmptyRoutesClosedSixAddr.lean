import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixEmit

/-! # Native IPv6 address-table and ICMP/echo helper leaves for `SameSixFit` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

theorem if_ok_split_six {α : Type _} {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = ok r) : t = ok r ∨ e = ok r := by
  by_cases hc : c
  · left; simp only [hc, ↓reduceIte] at h; exact h
  · right; simp only [hc, ↓reduceIte] at h; exact h

theorem address6_loop0_keeps_len {addr : U128} {six : Configured6}
    {chg : Bool} {at_ : Usize} {res}
    (h : Ip.address6_loop0 addr six chg at_ = ok res) :
    res.2.1 = six.len := by
  revert six chg at_ res h
  apply Ip.address6_loop0.fixpoint_induct addr
    (motive := fun f => ∀ six chg at_ res, f six chg at_ = ok res → res.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six chg at_ res h
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        have hr := ih _ _ _ res h; exact hr
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        exact ih _ _ _ res h
    · cases Library.ok_inj h; rfl

theorem address6_loop1_keeps_len {addr : U128} {six : Configured6}
    {chg : Bool} {at_ : Usize} {res}
    (h : Ip.address6_loop1 addr six chg at_ = ok res) :
    res.2.1 = six.len := by
  revert six chg at_ res h
  apply Ip.address6_loop1.fixpoint_induct addr
    (motive := fun f => ∀ six chg at_ res, f six chg at_ = ok res → res.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six chg at_ res h
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        have hr := ih _ _ _ res h; exact hr
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        exact ih _ _ _ res h
    · cases Library.ok_inj h; rfl

theorem address6_loop2_keeps_len {addr : U128} {six : Configured6}
    {chg : Bool} {at_ : Usize} {res}
    (h : Ip.address6_loop2 addr six chg at_ = ok res) :
    res.2.1 = six.len := by
  revert six chg at_ res h
  apply Ip.address6_loop2.fixpoint_induct addr
    (motive := fun f => ∀ six chg at_ res, f six chg at_ = ok res → res.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six chg at_ res h
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        have hr := ih _ _ _ res h; exact hr
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        exact ih _ _ _ res h
    · cases Library.ok_inj h; rfl

theorem deprecate6_loop_keeps_len {addr : U128} {dep : Bool} {six : Configured6}
    {chg : Bool} {at_ : Usize} {res}
    (h : Ip.deprecate6_loop addr dep six chg at_ = ok res) :
    res.2.1 = six.len := by
  revert six chg at_ res h
  apply Ip.deprecate6_loop.fixpoint_induct addr dep
    (motive := fun f => ∀ six chg at_ res, f six chg at_ = ok res → res.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six chg at_ res h
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        have hr := ih _ _ _ res h; exact hr
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        exact ih _ _ _ res h
    · cases Library.ok_inj h; rfl

theorem ip_deprecate6_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {addr : U128} {dep : Bool}
    (hd : Ip.deprecate6 (ipMem R MB) ip now addr dep = ok ip') :
    SameSixFit ip.host ip'.host := by
  unfold Ip.deprecate6 at hd
  obtain ⟨⟨a, len1, a1, a2, i1, i2, i3, chg⟩, hloop, hd⟩ := Library.bind_ok_inv hd
  simp only [Std.uncurry_apply_pair] at hd
  have hLen : len1 = ip.host.six.len := deprecate6_loop_keeps_len hloop
  cases chg with
  | true =>
    have hA := ip_apply6_keeps_six_fit hd
    exact ⟨hA.1.trans hLen, hA.2.1, hA.2.2⟩
  | false =>
    cases Library.ok_inj hd
    exact ⟨hLen, rfl, rfl, rfl⟩

theorem v4_echo_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {hdr : fictionet_proto_ip.ipv4.Header}
    {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : v4.echo (ipMem R MB) h hdr req p = ok h') : SameSixFit h h' := by
  have hEq : v4.echo (ipMem R MB) h hdr req p =
      Std.bind (v4.echo (ipMem R MB) h hdr req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v4.echo
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_six_fit hEq he

theorem v4_handle_redirect_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {sender : U32} {msg : Slice U8}
    (hr : v4.handle_redirect (ipMem R MB) h sender msg = ok h') : SameSixFit h h' := by
  have hEq : v4.handle_redirect (ipMem R MB) h sender msg =
      Std.bind (v4.handle_redirect (ipMem R MB) h sender msg)
        (fun r => ok { r with
          six := h.six, address_limits := h.address_limits, route_limits := h.route_limits, config := h.config
          groups4 := h.groups4, groups4_len := h.groups4_len, groups6 := h.groups6, groups6_len := h.groups6_len }) := by
    unfold v4.handle_redirect
    frame_steps
  rw [hr, Std.bind_ok, ok.injEq] at hEq
  exact ⟨congrArg (·.six.len) hEq, (congrArg tableLimits hEq :), congrArg (·.config.mtu) hEq,
    (congrArg programSet hEq :)⟩

theorem v6_echo_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : v6.echo (ipMem R MB) h pkt at_ req p = ok h') : SameSixFit h h' := by
  have hEq : v6.echo (ipMem R MB) h pkt at_ req p =
      Std.bind (v6.echo (ipMem R MB) h pkt at_ req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.echo
    frame_steps closing (IpLayerTop.v6_send_owed _ _ _ _ _ _)
  exact owed_only_keeps_six_fit hEq he

theorem v6_echo_whole_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {p : Slice U8}
    (he : v6.echo_whole (ipMem R MB) h pkt at_ p = ok h') : SameSixFit h h' := by
  unfold v6.echo_whole at he
  obtain ⟨o, -, he⟩ := Library.bind_ok_inv he
  cases o with
  | none => cases Library.ok_inj he; exact SameSixFit.refl _
  | some m =>
    cases m with
    | V6EchoRequest _ _ =>
      obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
      cases b with
      | true => cases Library.ok_inj he; exact SameSixFit.refl _
      | false => exact v6_echo_keeps_six_fit he
    | _ => cases Library.ok_inj he; exact SameSixFit.refl _

theorem v6_parameter_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {prob : v6.Problem}
    (hp : v6.parameter (ipMem R MB) h now cast p prob = ok h') : SameSixFit h h' := by
  have hEq : v6.parameter (ipMem R MB) h now cast p prob =
      Std.bind (v6.parameter (ipMem R MB) h now cast p prob)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.parameter
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_six_fit hEq hp


end StackGlue.Poll

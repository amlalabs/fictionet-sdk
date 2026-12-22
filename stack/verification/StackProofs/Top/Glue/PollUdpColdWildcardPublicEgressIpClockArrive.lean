import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClockKept
import FictionetLayerIp.Groups.cast6
import FictionetLayerIp.Groups.v4_Host_acquired4_loop
import FictionetLayerIp.Groups.v6_solicited_node
import FictionetLayerIp.Groups.v4_arrive
import FictionetLayerIp.Groups.v6_arrive
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_f4d41eff4a1c01bb

/-! # The last IPv6 route through one native IP arrival

Any packet or link notice keeps the static IPv6 routes, and keeps the last
route used or empties it. `PollEntryIpArriveClockLeaves` follows the same paths
for the clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {kept : StackIpHost R MB}

private theorem if_eq_ok_cases {α : Type _} {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = ok r) : t = ok r ∨ e = ok r := by
  by_cases hc : c
  · left; simp only [hc, ↓reduceIte] at h; exact h
  · right; simp only [hc, ↓reduceIte] at h; exact h

private theorem v4_echo_keeps_route6
    {h h' : StackIpHost R MB} {hdr : fictionet_proto_ip.ipv4.Header}
    {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p = ok h') : route6Part h' = route6Part h := by
  have hEq : fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p =
      Std.bind (fictionet_layer_ip.v4.echo (ipMem R MB) h hdr req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v4.echo
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_keeps_route6 hEq he

private theorem v4_handle_redirect_keeps_route6
    {h h' : StackIpHost R MB} {sender : U32} {msg : Slice U8}
    (hr : fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg = ok h') : route6Part h' = route6Part h := by
  have hEq : fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg =
      Std.bind (fictionet_layer_ip.v4.handle_redirect (ipMem R MB) h sender msg)
        (fun r => ok { r with routes6 := h.routes6, routes6_len := h.routes6_len, last6 := h.last6, last6_until := h.last6_until }) := by
    unfold fictionet_layer_ip.v4.handle_redirect
    frame_steps
  rw [hr, Std.bind_ok, ok.injEq] at hEq
  have same := congrArg route6Part hEq
  exact same

private theorem v6_echo_keeps_route6
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p = ok h') : route6Part h' = route6Part h := by
  have hEq : fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p =
      Std.bind (fictionet_layer_ip.v6.echo (ipMem R MB) h pkt at_ req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.echo
    frame_steps closing (IpLayerTop.v6_send_owed _ _ _ _ _ _)
  exact owed_only_keeps_route6 hEq he

private theorem v6_echo_whole_keeps_route6
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {p : Slice U8}
    (he : fictionet_layer_ip.v6.echo_whole (ipMem R MB) h pkt at_ p = ok h') : route6Part h' = route6Part h := by
  unfold fictionet_layer_ip.v6.echo_whole at he
  obtain ⟨o, -, he⟩ := Library.bind_ok_inv he
  cases o with
  | none => cases Library.ok_inj he; rfl
  | some m =>
    cases m with
    | V6EchoRequest _ _ =>
      obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
      cases b with
      | true => cases Library.ok_inj he; rfl
      | false => exact v6_echo_keeps_route6 he
    | _ => cases Library.ok_inj he; rfl

private theorem v6_parameter_keeps_route6
    {h h' : StackIpHost R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {prob : fictionet_layer_ip.v6.Problem}
    (hp : fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob = ok h') : route6Part h' = route6Part h := by
  have hEq : fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob =
      Std.bind (fictionet_layer_ip.v6.parameter (ipMem R MB) h now cast p prob)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold fictionet_layer_ip.v6.parameter
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_keeps_route6 hEq hp

private theorem ip_expire_key_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {key : fictionet_layer_ip.reasm.Key} {now : U64}
    (he : fictionet_layer_ip.Ip.expire_key (ipMem R MB) ip key now = ok ip')
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  unfold fictionet_layer_ip.Ip.expire_key at he
  obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
  split at he
  · obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
    cases b with
    | false => cases Library.ok_inj he; exact hcur
    | true =>
      unfold fictionet_layer_ip.Ip.end_slot at he
      obtain ⟨now1, hct, he⟩ := Library.bind_ok_inv he
      obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
      obtain ⟨slot, -, he⟩ := Library.bind_ok_inv he
      obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
      obtain ⟨h1, hh1, he⟩ := Library.bind_ok_inv he
      obtain ⟨_, -, he⟩ := Library.bind_ok_inv he
      cases Library.ok_inj he
      rcases if_eq_ok_cases hh1 with hh1 | hh1
      · cases hver : slot.key.version with
        | V4 => simp only [hver] at hh1; exact .of_same (v4_timed_out_keeps_route6 hh1) hcur
        | V6 => simp only [hver] at hh1; exact .of_same (v6_timed_out_keeps_route6 hh1) hcur
      · cases Library.ok_inj hh1; exact hcur
  · cases Library.ok_inj he; exact hcur

private theorem v4_reassembled_keeps_route6
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (hr : fictionet_layer_ip.v4.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    route6Part ip'.host = route6Part ip.host := by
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
    cases (Library.ok_pair_inj hr).2; rfl
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; rfl
    · obtain ⟨o1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      cases o1 with
      | none => cases Library.ok_inj hh1; rfl
      | some _ =>
        dsimp only at hh1
        rcases if_eq_ok_cases hh1 with hh1 | hh1
        · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨b2, -, hh1⟩ := Library.bind_ok_inv hh1
          cases b2 with
          | true => cases Library.ok_inj hh1; rfl
          | false =>
            iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
            rcases if_eq_ok_cases hh1 with hh1 | hh1
            · iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
              rcases if_eq_ok_cases hh1 with hh1 | hh1
              · iterate 6 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
                exact v4_echo_keeps_route6 hh1
              · rcases if_eq_ok_cases hh1 with hh1 | hh1
                · exact v4_handle_redirect_keeps_route6 hh1
                · cases Library.ok_inj hh1; rfl
            · cases Library.ok_inj hh1; rfl
        · cases Library.ok_inj hh1; rfl

private theorem v6_reassembled_keeps_route6
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (hr : fictionet_layer_ip.v6.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    route6Part ip'.host = route6Part ip.host := by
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
    cases (Library.ok_pair_inj hr).2; rfl
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; rfl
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
          · exact v6_echo_whole_keeps_route6 hh1
          · cases Library.ok_inj hh1; rfl
        | Ipsec _ _ | NoNext _ | Fragment _ =>
          simp only [htail] at hh1; cases Library.ok_inj hh1; rfl
      | Err _ =>
        obtain ⟨o1, -, hh1⟩ := Library.bind_ok_inv hh1
        cases o1 with
        | none => cases Library.ok_inj hh1; rfl
        | some _ => exact v6_parameter_keeps_route6 hh1

private theorem v4_icmp_route6Kept
    {h h' : StackIpHost R MB} {now : U64}
    {arr : fictionet_layer_ip.v4.Arrived} {d : Slice U8} {a}
    (hi : fictionet_layer_ip.v4.icmp (ipMem R MB) h now arr d = ok (a, h'))
    (hcur : Route6Kept kept h) :
    Route6Kept kept h' := by
  have htickOpt : ∀ {h0 h2 : StackIpHost R MB} {now1 : U64},
      Route6Kept kept h0 →
      (if h0.routes4_len != 0#usize then fictionet_layer_ip.Host.set_now (ipMem R MB) h0 now1 else ok h0) =
        ok h2 → Route6Kept kept h2 := by
    intro h0 h2 now1 h0le hrun
    split at hrun
    · exact host_set_now_route6Kept hrun h0le
    · cases Library.ok_inj hrun; exact h0le
  unfold fictionet_layer_ip.v4.icmp at hi
  obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
  cases o with
  | none => cases (Library.ok_pair_inj hi).2; exact hcur
  | some _ =>
    iterate 2 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
    split at hi
    · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
      simp only [Std.uncurry_apply_pair] at hi
      have hh1 := host_tick_route6Kept ht hcur
      split at hi
      · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
        cases (Library.ok_pair_inj hi).2; exact host_set_now_route6Kept hs hh1
      · cases (Library.ok_pair_inj hi).2; exact hh1
    · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
      split at hi
      · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
        split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1le := host_settle_owed_route6Kept hset hcur
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1le
            · obtain ⟨⟨now1, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              have hh2 := host_tick_route6Kept ht h1le
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hecho, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact .of_same (v4_echo_keeps_route6 hecho) (htickOpt hh2 hh3)
          · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            have hh1 := host_tick_route6Kept ht hcur
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact .of_same (v4_echo_keeps_route6 hecho) (htickOpt hh1 hh2)
        · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          have hh1 := host_tick_route6Kept ht hcur
          split at hi
          · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2; exact host_set_now_route6Kept hs hh1
          · cases (Library.ok_pair_inj hi).2; exact hh1
      · split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1le := host_settle_owed_route6Kept hset hcur
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1le
            · obtain ⟨⟨now1, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              have hh2 := host_tick_route6Kept ht h1le
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hred, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact .of_same (v4_handle_redirect_keeps_route6 hred) (htickOpt hh2 hh3)
          · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            have hh1 := host_tick_route6Kept ht hcur
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hred, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact .of_same (v4_handle_redirect_keeps_route6 hred) (htickOpt hh1 hh2)
        · obtain ⟨⟨now1, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          have hh1 := host_tick_route6Kept ht hcur
          obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
          have h2le := htickOpt hh1 hh2
          split at hi
          · cases (Library.ok_pair_inj hi).2; exact h2le
          · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact h2le)

private theorem v6_icmp_keeps_route6
    {h h' : StackIpHost R MB} {now : U64} {frags : Bool} {d : Slice U8} {a}
    (hi : fictionet_layer_ip.v6.icmp (ipMem R MB) h now frags d = ok (a, h')) :
    route6Part h' = route6Part h := by
  unfold fictionet_layer_ip.v6.icmp at hi
  obtain ⟨r, -, hi⟩ := Library.bind_ok_inv hi
  cases r with
  | Err _ => cases (Library.ok_pair_inj hi).2; rfl
  | Ok pkt =>
    cases htail : pkt.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      simp only [htail] at hi; cases (Library.ok_pair_inj hi).2; rfl
    | Upper _ _ =>
      simp only [htail] at hi
      obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
      cases o with
      | none => cases (Library.ok_pair_inj hi).2; rfl
      | some msg =>
        cases msg with
        | V6EchoRequest _ _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | true => cases (Library.ok_pair_inj hi).2; rfl
          | false =>
            obtain ⟨h1, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact v6_echo_keeps_route6 hecho
        | V6PacketTooBig _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; rfl
          | true =>
            obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            split at hi
            · cases (Library.ok_pair_inj hi).2; rfl
            · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
              cases o1 <;> (cases (Library.ok_pair_inj hi).2; rfl)
        | _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; rfl
          | true =>
            obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; rfl)

private theorem v4_fragment_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {a}
    (hf : fictionet_layer_ip.v4.fragment (ipMem R MB) ip now link p = ok (a, ip'))
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  unfold fictionet_layer_ip.v4.fragment at hf
  obtain ⟨o, -, hf⟩ := Library.bind_ok_inv hf
  cases o with
  | none => cases (Library.ok_pair_inj hf).2; exact hcur
  | some _ =>
    iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
    rcases if_eq_ok_cases hf with hf | hf
    · cases (Library.ok_pair_inj hf).2; exact hcur
    · rcases if_eq_ok_cases hf with hf | hf
      · cases (Library.ok_pair_inj hf).2; exact hcur
      · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
        rcases if_eq_ok_cases hf with hf | hf
        · cases (Library.ok_pair_inj hf).2; exact hcur
        · obtain ⟨eff, heff, hf⟩ := Library.bind_ok_inv hf
          iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
          obtain ⟨ip1, hexp, hf⟩ := Library.bind_ok_inv hf
          have h1le := ip_expire_key_route6Kept hexp hcur
          obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
          simp only [Std.uncurry_apply_pair] at hf
          rcases if_eq_ok_cases hf with hf | hf
          · cases (Library.ok_pair_inj hf).2; exact h1le
          · obtain ⟨⟨b1, _⟩, -, hf⟩ := Library.bind_ok_inv hf
            simp only [Std.uncurry_apply_pair] at hf
            cases b1 with
            | false =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              cases (Library.ok_pair_inj hf).2; exact h1le
            | true =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              obtain ⟨⟨b2, _⟩, -, hf⟩ := Library.bind_ok_inv hf
              simp only [Std.uncurry_apply_pair] at hf
              cases b2 with
              | false =>
                obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                cases (Library.ok_pair_inj hf).2; exact h1le
              | true =>
                obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                simp only [Std.uncurry_apply_pair] at hf
                obtain ⟨b3, -, hf⟩ := Library.bind_ok_inv hf
                cases b3 with
                | true =>
                  obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                  cases (Library.ok_pair_inj hf).2; exact h1le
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
                      · exact .of_same (v4_reassembled_keeps_route6 hf) h1le
                      · cases (Library.ok_pair_inj hf).2; exact h1le
                    · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_eq_ok_cases hf with hf | hf
                      · exact .of_same (v4_reassembled_keeps_route6 hf) h1le
                      · cases (Library.ok_pair_inj hf).2; exact h1le
                  · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_eq_ok_cases hf with hf | hf
                    · exact .of_same (v4_reassembled_keeps_route6 hf) h1le
                    · cases (Library.ok_pair_inj hf).2; exact h1le

private theorem v6_gather_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {pkt : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {a}
    (hg : fictionet_layer_ip.v6.gather (ipMem R MB) ip now cast p pkt at_f = ok (a, ip'))
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  unfold fictionet_layer_ip.v6.gather at hg
  obtain ⟨o, -, hg⟩ := Library.bind_ok_inv hg
  cases o with
  | none => cases (Library.ok_pair_inj hg).2; exact hcur
  | some _ =>
    iterate 5 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
    rcases if_eq_ok_cases hg with hg | hg
    · cases (Library.ok_pair_inj hg).2; exact hcur
    · rcases if_eq_ok_cases hg with hg | hg
      · cases (Library.ok_pair_inj hg).2; exact hcur
      · rcases if_eq_ok_cases hg with hg | hg
        · cases (Library.ok_pair_inj hg).2; exact hcur
        · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
          rcases if_eq_ok_cases hg with hg | hg
          · cases (Library.ok_pair_inj hg).2; exact hcur
          · obtain ⟨eff, heff, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨ip1, hexp, hg⟩ := Library.bind_ok_inv hg
            have h1le := ip_expire_key_route6Kept hexp hcur
            obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
            simp only [Std.uncurry_apply_pair] at hg
            rcases if_eq_ok_cases hg with hg | hg
            · cases (Library.ok_pair_inj hg).2; exact h1le
            · obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
              simp only [Std.uncurry_apply_pair] at hg
              obtain ⟨b1, -, hg⟩ := Library.bind_ok_inv hg
              cases b1 with
              | true =>
                obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                cases (Library.ok_pair_inj hg).2; exact h1le
              | false =>
                obtain ⟨⟨b2, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                simp only [Std.uncurry_apply_pair] at hg
                cases b2 with
                | false =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  cases (Library.ok_pair_inj hg).2; exact h1le
                | true =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  obtain ⟨⟨b3, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                  simp only [Std.uncurry_apply_pair] at hg
                  cases b3 with
                  | false =>
                    obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                    cases (Library.ok_pair_inj hg).2; exact h1le
                  | true =>
                    simp only [↓reduceIte] at hg
                    rcases if_eq_ok_cases hg with hg | hg
                    · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_eq_ok_cases hg with hg | hg
                      · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        iterate 3 (obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg; simp only [Std.uncurry_apply_pair] at hg)
                        iterate 3 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_eq_ok_cases hg with hg | hg
                        · exact .of_same (v6_reassembled_keeps_route6 hg) h1le
                        · cases (Library.ok_pair_inj hg).2; exact h1le
                      · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_eq_ok_cases hg with hg | hg
                        · exact .of_same (v6_reassembled_keeps_route6 hg) h1le
                        · cases (Library.ok_pair_inj hg).2; exact h1le
                    · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_eq_ok_cases hg with hg | hg
                      · exact .of_same (v6_reassembled_keeps_route6 hg) h1le
                      · cases (Library.ok_pair_inj hg).2; exact h1le

theorem ip_arrive_route6Kept
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes R MB).arrive ip now below = ok (a, ip'))
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  dsimp only [StackDriven.Prepare.ipTakes] at ha
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at ha
  obtain ⟨now1, hct, ha⟩ := Library.bind_ok_inv ha
  cases below with
  | Packet ii =>
    cases ii with
    | Ipv4 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1cur : Route6Kept kept h1 := by
        split at hh1
        · exact host_set_now_route6Kept hh1 hcur
        · cases Library.ok_inj hh1; exact hcur
      unfold fictionet_layer_ip.v4.arrive at ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1cur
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
            cases (Library.ok_pair_inj ha).2; exact h1cur
          | false => cases (Library.ok_pair_inj ha).2; exact h1cur
        | false =>
          obtain ⟨frag, -, ha⟩ := Library.bind_ok_inv ha
          cases frag with
          | true => exact v4_fragment_route6Kept ha h1cur
          | false =>
            obtain ⟨⟨_, h1⟩, hdel, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2
            unfold fictionet_layer_ip.v4.deliver at hdel
            split at hdel
            · exact v4_icmp_route6Kept hdel h1cur
            · iterate 2 obtain ⟨_, -, hdel⟩ := Library.bind_ok_inv hdel
              cases (Library.ok_pair_inj hdel).2; exact h1cur
    | Ipv6 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1cur : Route6Kept kept h1 := by
        split at hh1
        · exact host_set_now_route6Kept hh1 hcur
        · cases Library.ok_inj hh1; exact hcur
      obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      unfold fictionet_layer_ip.v6.arrive at ha
      obtain ⟨dec, -, ha⟩ := Library.bind_ok_inv ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1cur
      | some _ =>
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | false => cases (Library.ok_pair_inj ha).2; exact h1cur
        | true =>
          obtain ⟨b1, -, ha⟩ := Library.bind_ok_inv ha
          cases b1 with
          | false => cases (Library.ok_pair_inj ha).2; exact h1cur
          | true =>
            cases dec with
            | Ok pkt =>
              have hdel : ∀ {h2 : StackIpHost R MB} {link d a'},
                  fictionet_layer_ip.v6.deliver (ipMem R MB) h1 now1 pkt link false d = ok (a', h2) →
                  Route6Kept kept h2 := by
                intro h2 link d a' hd
                unfold fictionet_layer_ip.v6.deliver at hd
                cases htail : pkt.tail with
                | Ipsec _ _ | NoNext _ | Fragment _ =>
                  simp only [htail] at hd; cases (Library.ok_pair_inj hd).2; exact h1cur
                | Upper _ _ =>
                  simp only [htail] at hd
                  obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                  rcases if_eq_ok_cases hd with hd | hd
                  · cases (Library.ok_pair_inj hd).2; exact h1cur
                  · rcases if_eq_ok_cases hd with hd | hd
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      rcases if_eq_ok_cases hd with hd | hd
                      · obtain ⟨h3, hset, hd⟩ := Library.bind_ok_inv hd
                        have h3le := host_settle_owed_route6Kept hset h1cur
                        rcases if_eq_ok_cases hd with hd | hd
                        · cases (Library.ok_pair_inj hd).2; exact h3le
                        · obtain ⟨⟨_, h4⟩, ht, hd⟩ := Library.bind_ok_inv hd
                          simp only [Std.uncurry_apply_pair] at hd
                          exact .of_same (v6_icmp_keeps_route6 hd) (host_tick_route6Kept ht h3le)
                      · obtain ⟨⟨_, h3⟩, ht, hd⟩ := Library.bind_ok_inv hd
                        simp only [Std.uncurry_apply_pair] at hd
                        exact .of_same (v6_icmp_keeps_route6 hd) (host_tick_route6Kept ht h1cur)
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      cases (Library.ok_pair_inj hd).2; exact h1cur
              cases htail : pkt.tail with
              | Upper _ _ | Ipsec _ _ | NoNext _ =>
                simp only [htail] at ha
                obtain ⟨⟨_, h2⟩, hd, ha⟩ := Library.bind_ok_inv ha
                cases (Library.ok_pair_inj ha).2; exact hdel hd
              | Fragment _ =>
                simp only [htail] at ha
                exact v6_gather_route6Kept ha h1cur
            | Err _ =>
              obtain ⟨o1, -, ha⟩ := Library.bind_ok_inv ha
              cases o1 with
              | none => cases (Library.ok_pair_inj ha).2; exact h1cur
              | some _ =>
                dsimp only at ha
                rcases if_eq_ok_cases ha with ha | ha
                · obtain ⟨h2, hset, ha⟩ := Library.bind_ok_inv ha
                  have h2le := host_settle_owed_route6Kept hset h1cur
                  rcases if_eq_ok_cases ha with ha | ha
                  · cases (Library.ok_pair_inj ha).2; exact h2le
                  · obtain ⟨⟨_, h3⟩, ht, ha⟩ := Library.bind_ok_inv ha
                    simp only [Std.uncurry_apply_pair] at ha
                    obtain ⟨h4, hp, ha⟩ := Library.bind_ok_inv ha
                    cases (Library.ok_pair_inj ha).2
                    exact .of_same (v6_parameter_keeps_route6 hp) (host_tick_route6Kept ht h2le)
                · obtain ⟨⟨_, h2⟩, ht, ha⟩ := Library.bind_ok_inv ha
                  simp only [Std.uncurry_apply_pair] at ha
                  obtain ⟨h3, hp, ha⟩ := Library.bind_ok_inv ha
                  cases (Library.ok_pair_inj ha).2
                  exact .of_same (v6_parameter_keeps_route6 hp) (host_tick_route6Kept ht h1cur)
    | Failure _ => cases (Library.ok_pair_inj ha).2; exact hcur
  | Address rep =>
    obtain ⟨ip1, ha6, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    refine .of_same (ip_lower_progress_keeps_route6 hlp) ?_
    unfold fictionet_layer_ip.Ip.address6 at ha6
    cases rep <;> (
      obtain ⟨⟨_, _, _, _, _, _, _, chg⟩, -, ha6⟩ := Library.bind_ok_inv ha6
      simp only [Std.uncurry_apply_pair] at ha6
      cases chg with
      | true => exact ip_apply6_route6Kept ha6 hcur
      | false => cases Library.ok_inj ha6; exact hcur)
  | Unreachable _ =>
    obtain ⟨ip1, hunr, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    refine .of_same (ip_lower_progress_keeps_route6 hlp) ?_
    unfold fictionet_layer_ip.Ip.unreachable at hunr
    iterate 2 obtain ⟨_, -, hunr⟩ := Library.bind_ok_inv hunr
    split at hunr <;> (cases Library.ok_inj hunr; exact hcur)
  | Parameters _ =>
    obtain ⟨h1, hlp0, ha⟩ := Library.bind_ok_inv ha
    have h1now : route6Part h1 = route6Part ip.host := by
      unfold fictionet_layer_ip.Host.link_parameters at hlp0
      obtain ⟨_, -, hlp0⟩ := Library.bind_ok_inv hlp0
      split at hlp0
      · iterate 3 obtain ⟨_, -, hlp0⟩ := Library.bind_ok_inv hlp0
        obtain ⟨⟨_, _⟩, -, hlp0⟩ := Library.bind_ok_inv hlp0
        cases Library.ok_inj hlp0; rfl
      · cases Library.ok_inj hlp0; rfl
    obtain ⟨ip1, hrt, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    refine .of_same (ip_lower_progress_keeps_route6 hlp) ?_
    unfold fictionet_layer_ip.Ip.router6 at hrt
    split at hrt
    · exact ip_apply6_route6Kept hrt (.of_same h1now hcur)
    · cases Library.ok_inj hrt; exact .of_same h1now hcur

end StackGlue.Poll

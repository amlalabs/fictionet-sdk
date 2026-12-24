import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixAddr

/-! # Native IPv6 table fit preservation for `Ip.Takes.arrive` -/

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

private theorem v4_reassembled_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (hr : v4.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    SameSixFit ip.host ip'.host := by
  unfold v4.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2; exact SameSixFit.refl _
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; exact SameSixFit.refl _
    · obtain ⟨o1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      cases o1 with
      | none => cases Library.ok_inj hh1; exact SameSixFit.refl _
      | some _ =>
        dsimp only at hh1
        rcases if_ok_split_six hh1 with hh1 | hh1
        · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨b2, -, hh1⟩ := Library.bind_ok_inv hh1
          cases b2 with
          | true => cases Library.ok_inj hh1; exact SameSixFit.refl _
          | false =>
            iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
            rcases if_ok_split_six hh1 with hh1 | hh1
            · iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
              rcases if_ok_split_six hh1 with hh1 | hh1
              · iterate 6 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
                exact v4_echo_keeps_six_fit hh1
              · rcases if_ok_split_six hh1 with hh1 | hh1
                · exact v4_handle_redirect_keeps_six_fit hh1
                · cases Library.ok_inj hh1; exact SameSixFit.refl _
            · cases Library.ok_inj hh1; exact SameSixFit.refl _
        · cases Library.ok_inj hh1; exact SameSixFit.refl _

private theorem v6_reassembled_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64} {at_ : Usize} {a}
    (hr : v6.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    SameSixFit ip.host ip'.host := by
  unfold v6.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2; exact SameSixFit.refl _
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2; exact SameSixFit.refl _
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
          · exact v6_echo_whole_keeps_six_fit hh1
          · cases Library.ok_inj hh1; exact SameSixFit.refl _
        | Ipsec _ _ | NoNext _ | Fragment _ =>
          simp only [htail] at hh1; cases Library.ok_inj hh1; exact SameSixFit.refl _
      | Err _ =>
        obtain ⟨o1, -, hh1⟩ := Library.bind_ok_inv hh1
        cases o1 with
        | none => cases Library.ok_inj hh1; exact SameSixFit.refl _
        | some _ => exact v6_parameter_keeps_six_fit hh1

private theorem v4_icmp_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64}
    {arr : v4.Arrived} {d : Slice U8} {a}
    (hi : v4.icmp (ipMem R MB) h now arr d = ok (a, h')) : SameSixFit h h' := by
  have hSetOpt : ∀ {h0 h2 : StackIpHost R MB} {now1 : U64},
      (if h0.routes4_len != 0#usize then Host.set_now (ipMem R MB) h0 now1 else ok h0) = ok h2 →
      SameSixFit h0 h2 := by
    intro h0 h2 now1 hrun
    split at hrun
    · exact host_set_now_keeps_six_fit hrun
    · cases Library.ok_inj hrun; exact SameSixFit.refl _
  unfold v4.icmp at hi
  obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
  cases o with
  | none => cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
  | some _ =>
    iterate 2 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
    split at hi
    · obtain ⟨⟨_, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
      simp only [Std.uncurry_apply_pair] at hi
      have h1Same := host_tick_keeps_six_fit ht
      split at hi
      · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
        cases (Library.ok_pair_inj hi).2
        exact h1Same.trans (host_set_now_keeps_six_fit hs)
      · cases (Library.ok_pair_inj hi).2; exact h1Same
    · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
      split at hi
      · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
        split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1Same := host_settle_owed_keeps_six_fit hset
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1Same
            · obtain ⟨⟨_, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              have h2Same := h1Same.trans (host_tick_keeps_six_fit ht)
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hecho, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact (h2Same.trans (hSetOpt hh3)).trans (v4_echo_keeps_six_fit hecho)
          · obtain ⟨⟨_, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            have h1Same := host_tick_keeps_six_fit ht
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact (h1Same.trans (hSetOpt hh2)).trans (v4_echo_keeps_six_fit hecho)
        · obtain ⟨⟨_, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          have h1Same := host_tick_keeps_six_fit ht
          split at hi
          · obtain ⟨h2, hs, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact h1Same.trans (host_set_now_keeps_six_fit hs)
          · cases (Library.ok_pair_inj hi).2; exact h1Same
      · split at hi
        · split at hi
          · obtain ⟨h1, hset, hi⟩ := Library.bind_ok_inv hi
            have h1Same := host_settle_owed_keeps_six_fit hset
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1Same
            · obtain ⟨⟨_, h2⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              have h2Same := h1Same.trans (host_tick_keeps_six_fit ht)
              obtain ⟨h3, hh3, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨h4, hred, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact (h2Same.trans (hSetOpt hh3)).trans (v4_handle_redirect_keeps_six_fit hred)
          · obtain ⟨⟨_, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            have h1Same := host_tick_keeps_six_fit ht
            obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨h3, hred, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact (h1Same.trans (hSetOpt hh2)).trans (v4_handle_redirect_keeps_six_fit hred)
        · obtain ⟨⟨_, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          have h1Same := host_tick_keeps_six_fit ht
          obtain ⟨h2, hh2, hi⟩ := Library.bind_ok_inv hi
          have h2Same := h1Same.trans (hSetOpt hh2)
          split at hi
          · cases (Library.ok_pair_inj hi).2; exact h2Same
          · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact h2Same)

private theorem v6_icmp_keeps_six_fit {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64} {frags : Bool} {d : Slice U8} {a}
    (hi : v6.icmp (ipMem R MB) h now frags d = ok (a, h')) : SameSixFit h h' := by
  unfold v6.icmp at hi
  obtain ⟨r, -, hi⟩ := Library.bind_ok_inv hi
  cases r with
  | Err _ => cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
  | Ok pkt =>
    cases htail : pkt.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      simp only [htail] at hi; cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
    | Upper _ _ =>
      simp only [htail] at hi
      obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
      cases o with
      | none => cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
      | some msg =>
        cases msg with
        | V6EchoRequest _ _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | true => cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
          | false =>
            obtain ⟨h1, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact v6_echo_keeps_six_fit hecho
        | V6PacketTooBig _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
          | true =>
            obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
            · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
              cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _)
        | _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _
          | true =>
            obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact SameSixFit.refl _)

private theorem v4_fragment_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {a}
    (hf : v4.fragment (ipMem R MB) ip now link p = ok (a, ip')) :
    SameSixFit ip.host ip'.host := by
  unfold v4.fragment at hf
  obtain ⟨o, -, hf⟩ := Library.bind_ok_inv hf
  cases o with
  | none => cases (Library.ok_pair_inj hf).2; exact SameSixFit.refl _
  | some _ =>
    iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
    rcases if_ok_split_six hf with hf | hf
    · cases (Library.ok_pair_inj hf).2; exact SameSixFit.refl _
    · rcases if_ok_split_six hf with hf | hf
      · cases (Library.ok_pair_inj hf).2; exact SameSixFit.refl _
      · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
        rcases if_ok_split_six hf with hf | hf
        · cases (Library.ok_pair_inj hf).2; exact SameSixFit.refl _
        · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
          iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
          obtain ⟨ip1, hexp, hf⟩ := Library.bind_ok_inv hf
          have h1Same := ip_expire_key_keeps_six_fit hexp
          obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
          simp only [Std.uncurry_apply_pair] at hf
          rcases if_ok_split_six hf with hf | hf
          · cases (Library.ok_pair_inj hf).2; exact h1Same
          · obtain ⟨⟨b1, _⟩, -, hf⟩ := Library.bind_ok_inv hf
            simp only [Std.uncurry_apply_pair] at hf
            cases b1 with
            | false =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              cases (Library.ok_pair_inj hf).2; exact h1Same
            | true =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              obtain ⟨⟨b2, _⟩, -, hf⟩ := Library.bind_ok_inv hf
              simp only [Std.uncurry_apply_pair] at hf
              cases b2 with
              | false =>
                obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                cases (Library.ok_pair_inj hf).2; exact h1Same
              | true =>
                obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                simp only [Std.uncurry_apply_pair] at hf
                obtain ⟨b3, -, hf⟩ := Library.bind_ok_inv hf
                cases b3 with
                | true =>
                  obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                  cases (Library.ok_pair_inj hf).2; exact h1Same
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hf
                  rcases if_ok_split_six hf with hf | hf
                  · iterate 2 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_ok_split_six hf with hf | hf
                    · iterate 2 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      iterate 2 (obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf; simp only [Std.uncurry_apply_pair] at hf)
                      obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                      simp only [Std.uncurry_apply_pair] at hf
                      iterate 3 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_ok_split_six hf with hf | hf
                      · have h2 := v4_reassembled_keeps_six_fit hf; exact h1Same.trans h2
                      · cases (Library.ok_pair_inj hf).2; exact h1Same
                    · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_ok_split_six hf with hf | hf
                      · have h2 := v4_reassembled_keeps_six_fit hf; exact h1Same.trans h2
                      · cases (Library.ok_pair_inj hf).2; exact h1Same
                  · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_ok_split_six hf with hf | hf
                    · have h2 := v4_reassembled_keeps_six_fit hf; exact h1Same.trans h2
                    · cases (Library.ok_pair_inj hf).2; exact h1Same

private theorem v6_gather_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {pkt : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {a}
    (hg : v6.gather (ipMem R MB) ip now cast p pkt at_f = ok (a, ip')) :
    SameSixFit ip.host ip'.host := by
  unfold v6.gather at hg
  obtain ⟨o, -, hg⟩ := Library.bind_ok_inv hg
  cases o with
  | none => cases (Library.ok_pair_inj hg).2; exact SameSixFit.refl _
  | some _ =>
    iterate 5 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
    rcases if_ok_split_six hg with hg | hg
    · cases (Library.ok_pair_inj hg).2; exact SameSixFit.refl _
    · rcases if_ok_split_six hg with hg | hg
      · cases (Library.ok_pair_inj hg).2; exact SameSixFit.refl _
      · rcases if_ok_split_six hg with hg | hg
        · cases (Library.ok_pair_inj hg).2; exact SameSixFit.refl _
        · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
          rcases if_ok_split_six hg with hg | hg
          · cases (Library.ok_pair_inj hg).2; exact SameSixFit.refl _
          · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨ip1, hexp, hg⟩ := Library.bind_ok_inv hg
            have h1Same := ip_expire_key_keeps_six_fit hexp
            obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
            simp only [Std.uncurry_apply_pair] at hg
            rcases if_ok_split_six hg with hg | hg
            · cases (Library.ok_pair_inj hg).2; exact h1Same
            · obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
              simp only [Std.uncurry_apply_pair] at hg
              obtain ⟨b1, -, hg⟩ := Library.bind_ok_inv hg
              cases b1 with
              | true =>
                obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                cases (Library.ok_pair_inj hg).2; exact h1Same
              | false =>
                obtain ⟨⟨b2, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                simp only [Std.uncurry_apply_pair] at hg
                cases b2 with
                | false =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  cases (Library.ok_pair_inj hg).2; exact h1Same
                | true =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  obtain ⟨⟨b3, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                  simp only [Std.uncurry_apply_pair] at hg
                  cases b3 with
                  | false =>
                    obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                    cases (Library.ok_pair_inj hg).2; exact h1Same
                  | true =>
                    simp only [↓reduceIte] at hg
                    rcases if_ok_split_six hg with hg | hg
                    · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_ok_split_six hg with hg | hg
                      · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        iterate 3 (obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg; simp only [Std.uncurry_apply_pair] at hg)
                        iterate 3 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_ok_split_six hg with hg | hg
                        · have h2 := v6_reassembled_keeps_six_fit hg; exact h1Same.trans h2
                        · cases (Library.ok_pair_inj hg).2; exact h1Same
                      · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_ok_split_six hg with hg | hg
                        · have h2 := v6_reassembled_keeps_six_fit hg; exact h1Same.trans h2
                        · cases (Library.ok_pair_inj hg).2; exact h1Same
                    · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_ok_split_six hg with hg | hg
                      · have h2 := v6_reassembled_keeps_six_fit hg; exact h1Same.trans h2
                      · cases (Library.ok_pair_inj hg).2; exact h1Same

/-- Every successful native `Ip.Takes.arrive` return leaves `six.len`,
`address_limits`, `config.mtu` and the tables of groups unchanged. -/
theorem ip_arrive_keeps_six_fit {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (ipTakes R MB).arrive ip now below = ok (a, ip')) :
    SameSixFit ip.host ip'.host := by
  dsimp only [ipTakes] at ha
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at ha
  obtain ⟨now1, -, ha⟩ := Library.bind_ok_inv ha
  cases below with
  | Packet ii =>
    cases ii with
    | Ipv4 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1Same : SameSixFit ip.host h1 := by
        split at hh1
        · exact host_set_now_keeps_six_fit hh1
        · cases Library.ok_inj hh1; exact SameSixFit.refl _
      unfold v4.arrive at ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1Same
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
            cases (Library.ok_pair_inj ha).2; exact h1Same
          | false => cases (Library.ok_pair_inj ha).2; exact h1Same
        | false =>
          obtain ⟨frag, -, ha⟩ := Library.bind_ok_inv ha
          cases frag with
          | true => exact h1Same.trans (v4_fragment_keeps_six_fit ha)
          | false =>
            obtain ⟨⟨_, h1⟩, hdel, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2
            unfold v4.deliver at hdel
            split at hdel
            · exact h1Same.trans (v4_icmp_keeps_six_fit hdel)
            · iterate 2 obtain ⟨_, -, hdel⟩ := Library.bind_ok_inv hdel
              cases (Library.ok_pair_inj hdel).2; exact h1Same
    | Ipv6 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1Same : SameSixFit ip.host h1 := by
        split at hh1
        · exact host_set_now_keeps_six_fit hh1
        · cases Library.ok_inj hh1; exact SameSixFit.refl _
      obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      unfold v6.arrive at ha
      obtain ⟨dec, -, ha⟩ := Library.bind_ok_inv ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact h1Same
      | some _ =>
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | false => cases (Library.ok_pair_inj ha).2; exact h1Same
        | true =>
          obtain ⟨b1, -, ha⟩ := Library.bind_ok_inv ha
          cases b1 with
          | false => cases (Library.ok_pair_inj ha).2; exact h1Same
          | true =>
            cases dec with
            | Ok pkt =>
              have hdel : ∀ {h2 : StackIpHost R MB} {link d a'},
                  v6.deliver (ipMem R MB) h1 now1 pkt link false d = ok (a', h2) →
                  SameSixFit ip.host h2 := by
                intro h2 link d a' hd
                unfold v6.deliver at hd
                cases htail : pkt.tail with
                | Ipsec _ _ | NoNext _ | Fragment _ =>
                  simp only [htail] at hd; cases (Library.ok_pair_inj hd).2; exact h1Same
                | Upper _ _ =>
                  simp only [htail] at hd
                  obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                  rcases if_ok_split_six hd with hd | hd
                  · cases (Library.ok_pair_inj hd).2; exact h1Same
                  · rcases if_ok_split_six hd with hd | hd
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      rcases if_ok_split_six hd with hd | hd
                      · obtain ⟨h3, hset, hd⟩ := Library.bind_ok_inv hd
                        have h3Same := h1Same.trans (host_settle_owed_keeps_six_fit hset)
                        rcases if_ok_split_six hd with hd | hd
                        · cases (Library.ok_pair_inj hd).2; exact h3Same
                        · obtain ⟨⟨_, h4⟩, ht, hd⟩ := Library.bind_ok_inv hd
                          simp only [Std.uncurry_apply_pair] at hd
                          exact (h3Same.trans (host_tick_keeps_six_fit ht)).trans
                            (v6_icmp_keeps_six_fit hd)
                      · obtain ⟨⟨_, h3⟩, ht, hd⟩ := Library.bind_ok_inv hd
                        simp only [Std.uncurry_apply_pair] at hd
                        exact (h1Same.trans (host_tick_keeps_six_fit ht)).trans
                          (v6_icmp_keeps_six_fit hd)
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      cases (Library.ok_pair_inj hd).2; exact h1Same
              cases htail : pkt.tail with
              | Upper _ _ | Ipsec _ _ | NoNext _ =>
                simp only [htail] at ha
                obtain ⟨⟨_, h2⟩, hd, ha⟩ := Library.bind_ok_inv ha
                cases (Library.ok_pair_inj ha).2; exact hdel hd
              | Fragment _ =>
                simp only [htail] at ha
                exact h1Same.trans (v6_gather_keeps_six_fit ha)
            | Err _ =>
              obtain ⟨o1, -, ha⟩ := Library.bind_ok_inv ha
              cases o1 with
              | none => cases (Library.ok_pair_inj ha).2; exact h1Same
              | some _ =>
                dsimp only at ha
                rcases if_ok_split_six ha with ha | ha
                · obtain ⟨h2, hset, ha⟩ := Library.bind_ok_inv ha
                  have h2Same := h1Same.trans (host_settle_owed_keeps_six_fit hset)
                  rcases if_ok_split_six ha with ha | ha
                  · cases (Library.ok_pair_inj ha).2; exact h2Same
                  · obtain ⟨⟨_, h3⟩, ht, ha⟩ := Library.bind_ok_inv ha
                    simp only [Std.uncurry_apply_pair] at ha
                    obtain ⟨h4, hp, ha⟩ := Library.bind_ok_inv ha
                    cases (Library.ok_pair_inj ha).2
                    exact (h2Same.trans (host_tick_keeps_six_fit ht)).trans
                      (v6_parameter_keeps_six_fit hp)
                · obtain ⟨⟨_, h2⟩, ht, ha⟩ := Library.bind_ok_inv ha
                  simp only [Std.uncurry_apply_pair] at ha
                  obtain ⟨h3, hp, ha⟩ := Library.bind_ok_inv ha
                  cases (Library.ok_pair_inj ha).2
                  exact (h1Same.trans (host_tick_keeps_six_fit ht)).trans
                    (v6_parameter_keeps_six_fit hp)
    | Failure _ => cases (Library.ok_pair_inj ha).2; exact SameSixFit.refl _
  | Address rep =>
    obtain ⟨ip1, ha6, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    have h1Same : SameSixFit ip.host ip1.host := by
      unfold Ip.address6 at ha6
      cases rep with
      | Assigned _ =>
        obtain ⟨⟨_, len1, _, _, _, _, _, chg⟩, hloop, ha6⟩ := Library.bind_ok_inv ha6
        simp only [Std.uncurry_apply_pair] at ha6
        have hLen : len1 = ip.host.six.len := address6_loop0_keeps_len hloop
        cases chg with
        | true =>
          have hA := ip_apply6_keeps_six_fit ha6
          exact ⟨hA.1.trans hLen, hA.2.1, hA.2.2⟩
        | false => cases Library.ok_inj ha6; exact ⟨hLen, rfl, rfl, rfl⟩
      | Duplicate _ _ =>
        obtain ⟨⟨_, len1, _, _, _, _, _, chg⟩, hloop, ha6⟩ := Library.bind_ok_inv ha6
        simp only [Std.uncurry_apply_pair] at ha6
        have hLen : len1 = ip.host.six.len := address6_loop1_keeps_len hloop
        cases chg with
        | true =>
          have hA := ip_apply6_keeps_six_fit ha6
          exact ⟨hA.1.trans hLen, hA.2.1, hA.2.2⟩
        | false => cases Library.ok_inj ha6; exact ⟨hLen, rfl, rfl, rfl⟩
      | Deprecated _ => exact ip_deprecate6_keeps_six_fit ha6
      | Preferred _ => exact ip_deprecate6_keeps_six_fit ha6
      | Invalid _ =>
        obtain ⟨⟨_, len1, _, _, _, _, _, chg⟩, hloop, ha6⟩ := Library.bind_ok_inv ha6
        simp only [Std.uncurry_apply_pair] at ha6
        have hLen : len1 = ip.host.six.len := address6_loop2_keeps_len hloop
        cases chg with
        | true =>
          have hA := ip_apply6_keeps_six_fit ha6
          exact ⟨hA.1.trans hLen, hA.2.1, hA.2.2⟩
        | false => cases Library.ok_inj ha6; exact ⟨hLen, rfl, rfl, rfl⟩
    exact h1Same.trans (ip_lower_progress_keeps_six_fit hlp)
  | Unreachable _ =>
    obtain ⟨ip1, hunr, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    have h1Same : SameSixFit ip.host ip1.host := by
      unfold Ip.unreachable at hunr
      iterate 2 obtain ⟨_, -, hunr⟩ := Library.bind_ok_inv hunr
      split at hunr <;> (cases Library.ok_inj hunr; exact SameSixFit.refl _)
    exact h1Same.trans (ip_lower_progress_keeps_six_fit hlp)
  | Parameters _ =>
    obtain ⟨h1, hlp0, ha⟩ := Library.bind_ok_inv ha
    have h1Same := host_link_parameters_keeps_six_fit hlp0
    obtain ⟨ip1, hrt, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨ip2, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    have h2Same : SameSixFit h1 ip1.host := by
      unfold Ip.router6 at hrt
      split at hrt
      · have hA := ip_apply6_keeps_six_fit hrt
        exact ⟨hA.1, hA.2.1, hA.2.2⟩
      · cases Library.ok_inj hrt; exact SameSixFit.refl _
    exact (h1Same.trans h2Same).trans (ip_lower_progress_keeps_six_fit hlp)

#print axioms ip_arrive_keeps_six_fit

end StackGlue.Poll

import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Icmp

/-! Low-MTU (`68..575`) whole-datagram IPv6 delivery (`v6_deliver_native_of_lt_576`)
directly on `IpNativeEvolvedInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Deliver

variable {R MB : Usize}

/-! ## Section 3: Low-MTU `v6.deliver` directly on `IpNativeEvolvedInv` -/

/-- Postcondition of low-MTU `v6.deliver` directly on `IpNativeEvolvedInv`. -/
structure V6DeliverNativeLowPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : IpHostLowV6 R MB) : Prop where
  deliver_ok : v6.deliver (ipMem R MB) s.host now h link false p = ok (a, h')
  not_held : match (generalizing := false) a with | .Held | .Refused _ => False | _ => True
  outcome :
    (a = .Done ∧ h' = s.host ∧ LeftOwed (ipMem R MB) s.host now ∧
      ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
    (∃ (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List Whole.Ev),
      NativeSettlePre c e4 e6 r4 r6 g4 g6 t s s1 q q0 pre ∧
      (pre ≠ [] → h'.now.val = t) ∧
      ∃ ev q',
        ¬ ev.Reconfig ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (IpLayerV4.castOf link != .unicast))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
        (((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ h'.now = s.host.now ∧ q'.aged = q0.aged) ∨
         ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t ∧ q'.aged = t)) ∧
        (match (generalizing := false) a with
         | .Done => (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
         | .Up u => ∃ u', (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧ ReadUp6 u u' ∧
             (∀ pr d, u = .Upward (.Transport pr d) →
               40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
               (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
               limit6 (wire d.packet.val) ≤ U32.max)
         | .Held | .Refused _ => False) ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
        q'.reasm = q.reasm)

/-- Low-MTU (`c.mtu.val < 576`) `v6.deliver` directly on `IpNativeEvolvedInv`. -/
theorem v6_deliver_native_of_lt_576
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 576)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max (min now.val (U64.max - 1)) s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (hend_le : h.end.val ≤ p.length) (hlim_eq : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none))
    (hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
      .ok (match h.tail with
           | .Upper pr a => .upper pr.val a.val
           | .Ipsec pr a => .ipsec pr.val a.val
           | .NoNext a => .noNext a.val
           | .Fragment a => .fragmentData (a.val + 8)))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    ∃ a h', V6DeliverNativeLowPost c e4 e6 r4 r6 g4 g6 s q now t link p h a h' := by
  let mem := ipMem R MB
  have hfitw : (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) := by
    have : (wire p.val).length = p.length := wire_length p.val; unfold limit6 payloadLength6 at hlim_eq; omega
  have hwf6 : WellFormed6 (wire p.val) := ⟨by simpa [wire_length] using h40, hv6, hfitw⟩
  have hlim_at : ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = none := by
    have hspec := Ipv6Walk.ipv6_packet_decode p
    rw [hdec, WP.spec_ok] at hspec
    obtain ⟨_, _, _, _, _, _, hlim⟩ := hspec
    exact hlim
  have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) hfitw hno_mj hwf6.1 hv6 hlim_at
  cases htl : h.tail with
  | Ipsec pr at_ =>
    rw [htl] at hcw_ok
    obtain ⟨hpr_ipsec, hwf_u⟩ := hto_wf.ipsec pr.val at_.val hcw_ok
    have hacc_eq : ∀ pr' pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' → pr' = pr.val := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_u] at this; injection this with h1 _; exact h1.symm
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none) q := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨pr', pos', ha, _, h50, h51, _⟩; rcases hpr_ipsec with h50' | h51' <;> have := hacc_eq _ _ ha <;> omega
      · rintro ⟨pos', ha⟩; rcases hpr_ipsec with h50' | h51' <;> have := hacc_eq _ _ ha <;> omega
    exact ⟨.Done, s.host, {
      deliver_ok := by unfold v6.deliver; rw [htl], not_held := trivial
      outcome := Or.inr ⟨s, q, [], nativeSettlePre_nil hinv, (fun h => absurd rfl h),
        .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, q, (by intro hr; cases hr),
        hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, rfl, hinv, rfl⟩ }⟩
  | NoNext a =>
    rw [htl] at hcw_ok
    have hwf_nn := hto_wf.no_next a.val hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_nn] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none) q :=
      ⟨Or.inl ⟨fun ⟨pr', pos', ha, _⟩ => hna pr' pos' ha, fun ⟨pos', ha⟩ => hna 58 pos' ha⟩, rfl⟩
    exact ⟨.Done, s.host, {
      deliver_ok := by unfold v6.deliver; rw [htl], not_held := trivial
      outcome := Or.inr ⟨s, q, [], nativeSettlePre_nil hinv, (fun h => absurd rfl h),
        .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, q, (by intro hr; cases hr),
        hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, rfl, hinv, rfl⟩ }⟩
  | Fragment a =>
    rw [htl] at hcw_ok
    obtain ⟨_, _, hwf_f⟩ := hto_wf.fragment (a.val + 8) hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_f] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none) q :=
      ⟨Or.inl ⟨fun ⟨pr', pos', ha, _⟩ => hna pr' pos' ha, fun ⟨pos', ha⟩ => hna 58 pos' ha⟩, rfl⟩
    exact ⟨.Done, s.host, {
      deliver_ok := by unfold v6.deliver; rw [htl], not_held := trivial
      outcome := Or.inr ⟨s, q, [], nativeSettlePre_nil hinv, (fun h => absurd rfl h),
        .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, q, (by intro hr; cases hr),
        hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, rfl, hinv, rfl⟩ }⟩
  | Upper pr at_ =>
    rw [htl] at hcw_ok
    have hwf_u := hto_wf.upper pr.val at_.val hcw_ok
    have hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr.val at_.val := ⟨hwf6, haddr, hwf_u⟩
    have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    by_cases hgt32 : h.end > UScalar.cast .Usize core.num.U32.MAX
    · have hge_232 : 2 ^ 32 ≤ limit6 (wire p.val) := by
        have hlt' : U32.max < h.end.val := by rw [← hmax32]; exact hgt32
        have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
        rw [← hlim_eq]; omega
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none) q :=
        ⟨Or.inr ⟨rfl, rfl, hge_232⟩, rfl⟩
      exact ⟨.Done, s.host, {
        deliver_ok := by unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte]
        not_held := trivial
        outcome := Or.inr ⟨s, q, [], nativeSettlePre_nil hinv, (fun h => absurd rfl h),
          .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, q, (by intro hr; cases hr),
          hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, rfl, hinv, rfl⟩ }⟩
    · have hend32 : h.end.val ≤ U32.max := by
        have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := fun hc => hgt32 hc
        rw [hmax32] at this; omega
      have hcu := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
        (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
        pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [ite_eq_right hno_mj] at hcw_ok; exact hcw_ok)
      have h40_at : 40 ≤ at_.val := (chainUpperAt_bounds _ _ _ _ _ hcu).1
      have hle_at : at_.val ≤ h.end.val := by
        have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu).2
        have hpl_l : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
          unfold v6Payload slice; simp only [List.length_take, List.length_drop]
          have : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := hfitw; omega
        unfold limit6 payloadLength6 at hlim_eq; omega
      by_cases h58 : pr = v6.ICMP6
      · have hpr58 : pr = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 at h58; exact h58
        subst hpr58
        have hicmp_from : ∀ (hx : IpHostLowV6 R MB) (qx : Whole.State),
            IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hx } qx →
            s.host.now.val ≤ hx.now.val → hx.now.val ≤ t →
            ∃ a h', (do let (now1, host2) ← Host.tick mem hx now; v6.icmp mem host2 now1 false p) = ok (a, h') ∧
              (match a with | .Held | .Refused _ => False | _ => True) ∧
              ∃ (eff : U64) (k4 : Nat → Bool) (k6 : PathEntry → Bool) (qa : Whole.State),
                eff.val = t ∧
                Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qx (.age t k4 k6) qa ∧
                qa = { qx with pmtu4 := qa.pmtu4, paths := { qx.paths with paths := qa.paths.paths }, aged := t } ∧
                IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { hx with now := eff } } qa ∧
              ∃ ev q',
                ¬ ev.Reconfig ∧
                Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qa ev q' ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (IpLayerV4.castOf link != .unicast))] ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t ∧ q'.aged = t ∧
                (match a with
                 | .Done => (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
                 | .Up u => ∃ u', (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧ ReadUp6 u u' ∧
                     (∀ pr d, u = .Upward (.Transport pr d) →
                       40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
                       (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
                       limit6 (wire d.packet.val) ≤ U32.max)
                 | .Held | .Refused _ => False) ∧
                IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
                q'.reasm = qx.reasm := by
          intro hx qx hinvx hge hle
          let eff : U64 := if callNow now > hx.now then callNow now else hx.now
          have htick : Host.tick mem hx now = ok (eff, { hx with now := eff }) := host_tick_spec mem hx now
          have heff_v := ipEff_val now hx.now
          have heff_val : eff.val = t := by
            have hle' : hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := ht ▸ hle
            rw [heff_v, ht]; generalize min now.val (U64.max - 1) = m at hle' ⊢; omega
          have heff_ge : hx.now.val ≤ eff.val := by rw [heff_v]; exact Nat.le_max_right _ _
          have hinv_eff := hinvx.with_now heff_ge (by have : hx.now.val < U64.max := hinvx.nowBelowMax; omega)
          obtain ⟨k4, k6, qa, hage_step, hinv_qa, hqa_shape⟩ :=
            hinv_eff.age_step t (Nat.le_trans hinvx.agedLe (heff_val ▸ heff_ge)) (heff_val ▸ le_refl _)
          obtain ⟨o⟩ := v6_icmp_native_of_lt_1280 { s with host := { hx with now := eff } } qa eff link p h at_
            hinv_qa (by omega) hdec htl haddr hacc h40 hv6 h40_at hle_at hend_le hend32 hlim_eq hsrc hdst
          have ha_out := o.arrival_out
          refine ⟨o.a, { hx with now := eff }, v6_low_bind htick o.icmp_ok, by revert ha_out; cases o.a <;> simp,
            eff, k4, k6, qa, heff_val, hage_step, hqa_shape, hinv_qa,
            _, qa, (by intro hr; cases hr), o.step, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val],
            heff_val, by rw [hqa_shape], ?_, hinv_qa, by rw [hqa_shape]⟩
          have hstep := o.step
          revert ha_out hstep
          cases o.a with
          | Done => intro ha_out _; rw [ha_out]; rfl
          | Up u =>
            intro ha_out hstep; revert ha_out hstep
            cases hout : o.out with
            | none =>
              intro ha_out _; dsimp only at ha_out; unfold ReadUp6 at ha_out
              cases u with | Upward ua => cases ua <;> exact False.elim ha_out | ProbeDue _ _ => exact False.elim ha_out
            | transport pr' d' =>
              intro _ hstep
              exact False.elim (by obtain ⟨hri, _⟩ := hstep; revert hri; cases o.act <;> intro hri <;> cases hri)
            | error pr' e' =>
              intro ha_out _
              exact ⟨.upward (.error pr' e'), rfl, ha_out, fun _ _ heq => by rw [heq] at ha_out; exact False.elim ha_out⟩
          | Held | Refused _ => intro ha_out _; exact False.elim ha_out
        -- The ICMPv6 type is read first: only an Echo Request (type 128) waits for room.
        obtain ⟨asks, hasks⟩ : ∃ asks : Bool, (if at_ < p.len then do
              let i2 ← p.index_usize at_
              ok (decide (i2 = 128#u8))
            else ok false) = ok asks := by
          split
          · rename_i hlt
            obtain ⟨x, hx, -⟩ := ok_of_spec (Slice.index_usize_spec p at_ (by scalar_tac))
            exact ⟨decide (x = 128#u8), by simp only [hx, bind_ok]⟩
          · exact ⟨_, rfl⟩
        by_cases hfull_asks : asks = true ∧ s.host.icmp.len >= s.host.icmp.count
        · obtain ⟨hasks_t, hfull⟩ := hfull_asks
          obtain ⟨settled⟩ := settle_owed_native_unaged hinv now t
          have hdel_settle : v6.deliver mem s.host now h link false p =
              (if settled.ring.len >= settled.ring.count then ok (.Done, { s.host with icmp := settled.ring, now := settled.clock })
               else do
                 let (now1, host2) ← Host.tick mem { s.host with icmp := settled.ring, now := settled.clock } now
                 v6.icmp mem host2 now1 false p) := by
            unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, hasks, hasks_t, hfull,
                decide_true, Bool.and_self]
            rw [settled.run, bind_ok]
          have hcnt_eq : settled.ring.count = s.host.icmp.count := by
            have h1 := settled.inv.ringFrozen; have h2 := hinv.ringFrozen
            rw [settled.stateEq] at h1; exact UScalar.eq_of_val_eq (by dsimp only at h1; omega)
          by_cases hfull1 : settled.ring.len >= settled.ring.count
          · have hds : settled.drops = [] := by
              have h1 : settled.state.owed.length = settled.ring.len.val := settled.inv.owed.frames_len
              have h2 : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
              have h3 := congrArg List.length settled.owedEq; rw [List.length_append] at h3
              have h4 : settled.ring.count.val ≤ settled.ring.len.val := hfull1
              have hle_cnt : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.len_le
              rw [hcnt_eq] at h4
              cases hd : settled.drops with
              | nil => rfl
              | cons _ _ => simp only [hd, List.length_cons] at h3; omega
            obtain ⟨hn', hi'⟩ := settled.none_dropped hds
            refine ⟨.Done, s.host, {
              deliver_ok := by rw [hdel_settle, ite_eq_left hfull1, hi', hn'], not_held := trivial
              outcome := Or.inl ⟨rfl, rfl, ?_, at_.val, hacc⟩ }⟩
            obtain ⟨entries, active, o, hre, hac, hff⟩ := settled.ring_eq
            have hpos : 0 < s.host.icmp.len.val := by have h2 : s.host.icmp.count.val ≤ s.host.icmp.len.val := hfull; omega
            exact ⟨entries, active, o, settled.ring, hre, hac, hff, by rw [hi']; exact hpos⟩
          · have hn_ge : s.host.now.val ≤ settled.clock.val := by
              by_cases hd : settled.drops = []
              · rw [(settled.none_dropped hd).1]
              · rw [settled.now_eq hd]; exact Nat.le_max_right _ _
            have hn_le : settled.clock.val ≤ t := by
              calc settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
                    by_cases hd : settled.drops = []
                    · rw [(settled.none_dropped hd).1]; exact Nat.le_max_right _ _
                    · exact (settled.now_eq hd).le
                _ = t := ht.symm
            obtain ⟨a, h', hk, ha_ok, eff, k4, k6, qa, heff, hage, hqa, hinva, ev, q', hnr, hstep,
                hbel, habv, hdwn, htm, hnow', hqag, hup, hinv', hqr'⟩ :=
              hicmp_from { s.host with icmp := settled.ring, now := settled.clock } settled.state settled.inv hn_ge hn_le
            refine ⟨a, h', {
              deliver_ok := by rw [hdel_settle]; simp only [hfull1, ↓reduceIte]; exact hk
              not_held := ha_ok
              outcome := Or.inr ⟨_, qa, _,
                nativeSettlePre_aged settled.runs settled.stateEq hage hqa hinva heff, fun _ => hnow',
                ev, q', hnr, hstep, hbel, habv, hdwn, Or.inr ⟨htm, hnow', hqag⟩,
                hup, hinv', by rw [hqr', settled.stateEq]⟩ }⟩
        · obtain ⟨a, h', hk, ha_ok, eff, k4, k6, qa, heff, hage, hqa, hinva, ev, q', hnr, hstep,
              hbel, habv, hdwn, htm, hnow', hqag, hup, hinv', hqr'⟩ :=
            hicmp_from s.host q hinv (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _)
          exact ⟨a, h', {
            deliver_ok := by
              unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, hasks]
              rw [ite_eq_right (by simpa using hfull_asks)]
              exact hk
            not_held := ha_ok
            outcome := Or.inr ⟨_, qa, _,
              nativeSettlePre_aged (ds := []) (.nil rfl) rfl hage hqa hinva heff, fun _ => hnow',
              ev, q', hnr, hstep, hbel, habv, hdwn, Or.inr ⟨htm, hnow', hqag⟩,
              hup, hinv', hqr'⟩ }⟩
      · have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; exact e))
        have hCfg576 := hinv.cfgOk.liftConfigOk_576 hlt
        obtain ⟨u, rec6, htr⟩ :=
          v6_transport_spec { c with mtu := 576#usize } e4 e6 g4 g6 hCfg576 h pr at_ link p h40 hv6 h40_at hle_at hend_le hend32
            hlim_eq hsrc hdst hno_mj hcw_ok
            ((hostOf_with_mtu_addressed6 c 576#usize e4 e6 g4 g6 (wire p.val)).mpr haddr)
            ((accepted6_with_mtu_iff c 576#usize e4 e6 g4 g6 (wire p.val) pr.val at_.val).mpr hacc) hne58
        have hnot58 : ¬ ∃ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos' := by
          rintro ⟨pos', ha'⟩; have h1 := hacc.2.2; have h2 := ha'.2.2; rw [h1] at h2; injection h2 with hp _; exact hne58 hp
        have hrv : Recv6 (hostOf c e4 e6 g4 g6) (wire p.val) (IpLayerV4.castOf link != .unicast) (.transport pr.val rec6) :=
          (recv6_with_mtu_iff c 576#usize e4 e6 g4 g6 (wire p.val) _ _).mp
            (by have hr := htr.recv; unfold IpLayerV4.castOf; cases link <;> simpa [bne, BEq.beq] using hr)
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) (.transport pr.val rec6)) q :=
          ⟨Or.inl ⟨hrv, hnot58⟩, rfl⟩
        exact ⟨.Up u, s.host, {
          deliver_ok := by unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, htr.transport_ok]
          not_held := trivial
          outcome := Or.inr ⟨s, q, [], nativeSettlePre_nil hinv, (fun h => absurd rfl h),
            .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) (.transport pr.val rec6), q, (by intro hr; cases hr),
            hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩,
            ⟨.upward (.transport pr.val rec6), rfl, htr.read_up, fun pr' d heq => by
              have hdl := htr.delivered pr' d heq
              exact ⟨hdl.len_ge_40, hdl.version_6,
                ⟨at_.val, (accepted6_with_mtu_iff c 576#usize e4 e6 g4 g6 (wire d.packet.val) pr'.val at_.val).mp hdl.accepted⟩,
                hdl.limit_le⟩⟩,
            hinv, rfl⟩ }⟩

end NativeArrivalLowMtuV6Deliver

#print axioms nativeSettlePre_nil
#print axioms nativeSettlePre_aged
#print axioms v6_icmp_native_of_lt_1280
#print axioms v6_deliver_native_of_lt_576

end StackGlue.Poll

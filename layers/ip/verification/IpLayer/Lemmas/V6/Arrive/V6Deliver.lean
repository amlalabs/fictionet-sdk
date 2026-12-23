import IpLayer.Lemmas.V6.Arrive.V6GatherCarried
import IpLayer.Lemmas.V6.Icmp.V6Icmp
import IpLayer.Lemmas.Age
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

This file: `v6_gather_spec`, `v6_deliver_spec`, `walkOptions_soft_only`, `walkChain_upper_soft_only`, `ArriveBody6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v6.gather` gives for an IPv6 fragment: the arrival `a`, the state `s'`,
and the expiry logged ahead of it with the state it leaves. -/
structure V6GatherPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  gather_ok : v6.gather mem s now cast p h at_f = ok (a, s')
  arrival : ∃ s1 q0 pre, GatherArrival6 mem c e4 e6 g4 g6 s q now t cast p h at_f a s'
        (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) (ReasmV6Inv (hostOf c e4 e6 g4 g6))
        (fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log)) s1 q0 pre

theorem v6_gather_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Fragment at_f)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', V6GatherPost mem c e4 e6 g4 g6 s q now t cast p h at_f a s' := by
  obtain ⟨a, s', hg⟩ :=
    v6_gather_carried_spec mem c e4 e6 g4 g6 s q hinv True
      ⟨reasmV6Inv_stored hinv6, fun _ => hinv6⟩ hunf now t ht ht_lt cast p h at_f hdec htail h40 hv6 haddr hsrc hdst
  obtain ⟨s1, q0, pre, harr⟩ := hg.arrival
  have before := harr.pre_ok
  have live0 := harr.table.2 True.intro
  have beforeLive : ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now)
      s s1 q q0 pre := by
    rcases before with empty | ⟨ev, expired⟩
    · exact Or.inl empty
    · exact Or.inr ⟨ev, { expired with entries := live0 }⟩
  exact ⟨a, s',
    { gather_ok := hg.gather_ok
      arrival := ⟨s1, q0, pre,
        { pre_ok := beforeLive, inv := harr.inv, table := live0, sent4_eq := harr.sent4_eq,
          body := harr.body.map (fun _ table => table.2 True.intro)
            (fun _ _ held => v6HeldCarried_live True.intro held) }⟩ }⟩

/-! ## `v6.deliver` -/

/-- What `v6.deliver` gives for a datagram that needs no reassembly: the arrival
`a`, the host `h'`, and either a quiet discard or the steps it takes. -/
structure V6DeliverPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  deliver_ok : v6.deliver mem s.host now h link false p = ok (a, h')
  /-- Nothing is held or refused. The matches on `a` here and in `outcome` do not
  generalize over the fields before them. -/
  not_held : (match (generalizing := false) a with | .Held | .Refused _ => False | _ => True)
  outcome : ((a = .Done ∧ h' = s.host ∧ IpLayerFrontFitting.LeftOwed mem s.host now ∧
         ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
       (∃ (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q0 : Whole.State) (pre : List Whole.Ev),
         IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre ∧
         (pre ≠ [] → h'.now.val = t) ∧
         ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧
         (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
         (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
         (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
         (((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ h'.now = s.host.now) ∨
          ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t)) ∧
         (match (generalizing := false) a with
          | .Done => (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
          | .Up u => ∃ u', (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧ ReadUp6 u u' ∧
              (∀ pr d, u = .Upward (.Transport pr d) →
                40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
                (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
                limit6 (wire d.packet.val) ≤ U32.max)
          | .Held | .Refused _ => False) ∧
         IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
         q'.reasm = q.reasm ∧ q'.sent4 = q.sent4 ∧
         h'.limit = s.host.limit))

/-- **100% unconditional specification of `v6.deliver`**:
- Non-ICMP transport packets (`protocol ≠ 58`) NEVER check `host.icmp.len >= host.icmp.count`.
- Only accepted ICMPv6 packets (`protocol = 58`) may bail out when `0 < host.icmp.len` (`controlOnly`).
- Packets with `h.end > U32.MAX` refine `Whole.Step.recv6 ... .none` via `jumbograms6 = false`. -/
theorem v6_deliver_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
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
    ∃ a h', V6DeliverPost mem c e4 e6 g4 g6 s q now t link p h a h' := by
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
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨pr', pos', ha, _, h50, h51, _⟩; rcases hpr_ipsec with h50' | h51' <;> have := hacc_eq _ _ ha <;> omega
      · rintro ⟨pos', ha⟩; rcases hpr_ipsec with h50' | h51' <;> have := hacc_eq _ _ ha <;> omega
    exact ⟨.Done, s.host,
      { deliver_ok := by unfold v6.deliver; rw [htl]
        not_held := trivial
        outcome := Or.inr ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, (fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩ }⟩
  | NoNext a =>
    rw [htl] at hcw_ok
    have hwf_nn := hto_wf.no_next a.val hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_nn] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
      ⟨Or.inl ⟨fun ⟨pr', pos', ha, _⟩ => hna pr' pos' ha, fun ⟨pos', ha⟩ => hna 58 pos' ha⟩, rfl⟩
    exact ⟨.Done, s.host,
      { deliver_ok := by unfold v6.deliver; rw [htl]
        not_held := trivial
        outcome := Or.inr ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, (fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩ }⟩
  | Fragment a =>
    rw [htl] at hcw_ok
    obtain ⟨_, _, hwf_f⟩ := hto_wf.fragment (a.val + 8) hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_f] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
      ⟨Or.inl ⟨fun ⟨pr', pos', ha, _⟩ => hna pr' pos' ha, fun ⟨pos', ha⟩ => hna 58 pos' ha⟩, rfl⟩
    exact ⟨.Done, s.host,
      { deliver_ok := by unfold v6.deliver; rw [htl]
        not_held := trivial
        outcome := Or.inr ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, (fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩ }⟩
  | Upper pr at_ =>
    rw [htl] at hcw_ok
    have hwf_u := hto_wf.upper pr.val at_.val hcw_ok
    have hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr.val at_.val := ⟨hwf6, haddr, hwf_u⟩
    have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    by_cases hgt32 : h.end > UScalar.cast .Usize core.num.U32.MAX
    · have hge_232 : 2 ^ 32 ≤ limit6 (wire p.val) := by
        have hlt : U32.max < h.end.val := by rw [← hmax32]; exact hgt32
        have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
        rw [← hlim_eq]; omega
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
        ⟨Or.inr ⟨rfl, rfl, hge_232⟩, rfl⟩
      exact ⟨.Done, s.host,
        { deliver_ok := by unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte]
          not_held := trivial
          outcome := Or.inr ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, (fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl⟩ }⟩
    · have hend32 : h.end.val ≤ U32.max := by
        have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := fun hc => hgt32 hc
        rw [hmax32] at this; omega
      have hcu := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
        (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
        pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [v6_if_f hno_mj] at hcw_ok; exact hcw_ok)
      have h40_at : 40 ≤ at_.val := (chainUpperAt_bounds _ _ _ _ _ hcu).1
      have hle_at : at_.val ≤ h.end.val := by
        have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu).2
        have hpl_l : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
          unfold v6Payload slice; simp only [List.length_take, List.length_drop]
          have : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := hfitw
          omega
        unfold limit6 payloadLength6 at hlim_eq; omega
      by_cases h58 : pr = v6.ICMP6
      · have hpr58 : pr = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 at h58; exact h58
        subst hpr58
        -- From a host with room in its queue (`s.host` itself, or the settled one).
        have hicmp_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State),
            IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
            ((∃ hlt : at_.val < p.length, p.val[at_.val] = 128#u8) → hx.icmp.len.val < hx.icmp.count.val) →
            s.host.now.val ≤ hx.now.val → hx.now.val ≤ t → hx.limit = s.host.limit →
            ∃ a h', (do
                let (now1, host2) ← Host.tick mem hx now
                v6.icmp mem host2 now1 false p) = ok (a, h') ∧
              (match a with | .Held | .Refused _ => False | _ => True) ∧
              ∃ (eff : U64) (ev0 : Whole.Ev) (qa : Whole.State),
                eff.val = t ∧
                Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qx ev0 qa ∧
                ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev0 = [] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev0 = [] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev0 = [] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev0 = [] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev0 = some t) ∧
                qa = { qx with pmtu4 := qa.pmtu4, paths := { qx.paths with paths := qa.paths.paths }, aged := t } ∧
                IpInv mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qa ∧
              ∃ ev q',
                Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qa ev q' ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
                (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t ∧
                (match a with
                 | .Done => (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
                 | .Up u => ∃ u', (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧ ReadUp6 u u' ∧
                     (∀ pr d, u = .Upward (.Transport pr d) →
                       40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
                       (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
                       limit6 (wire d.packet.val) ≤ U32.max)
                 | .Held | .Refused _ => False) ∧
                IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
                q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 ∧ h'.limit = s.host.limit := by
          intro hx qx hinvx hroomx hge hle hlimx
          let eff : U64 := if callNow now > hx.now then callNow now else hx.now
          have htick : Host.tick mem hx now = ok (eff, { hx with now := eff }) := host_tick_spec mem hx now
          have heff_v := ipEff_val now hx.now
          have heff_val : eff.val = t := by
            have hle' : hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := ht ▸ hle
            rw [heff_v, ht]
            generalize min now.val (U64.max - 1) = m at hle' ⊢
            omega
          have heff_ge : hx.now.val ≤ eff.val := by rw [heff_v]; exact Nat.le_max_right _ _
          have hinv_eff := ipInv_with_now hinvx eff heff_ge (by have : hx.now.val < U64.max := hinvx.nowBelowMax; omega)
          -- An Echo Reply is sized at the ticked clock: the learned estimates are aged to it first.
          obtain ⟨ev0, qa, hage⟩ := IpLayerAge.ip_age hinv_eff eff.val
            (Nat.le_trans hinvx.agedLe heff_ge) (le_refl _)
          have hqa := hage.state_eq
          have hqa_reasm : qa.reasm = qx.reasm := by rw [hqa]
          have hqa_sent4 : qa.sent4 = qx.sent4 := by rw [hqa]
          obtain ⟨o⟩ :=
            v6_icmp_spec mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qa eff link p h at_
              hage.inv hage.aged_eq hroomx hdec htl haddr hacc h40 hv6 h40_at hle_at hend_le hend32 hlim_eq hsrc hdst
          have hq_fields : o.q'.reasm = qx.reasm ∧ o.q'.sent4 = qx.sent4 := by
            obtain ⟨_, _, _, _, _, _, hq'⟩ := o.step; rw [hq']; exact ⟨hqa_reasm, hqa_sent4⟩
          have hnow' : o.h'.now.val = t := by rw [o.core.now_eq]; exact heff_val
          have ha_out := o.arrival_out
          refine ⟨o.a, o.h', v6_step_bind htick o.icmp_ok, by revert ha_out; cases o.a <;> simp,
            eff, ev0, qa, heff_val, hage.step,
            ⟨hage.below_nil, hage.above_nil, hage.up_nil, hage.down_nil, by rw [hage.time_eq, heff_val]⟩,
            by rw [← heff_val]; exact hqa, hage.inv,
            _, o.q', o.step, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val], hnow', ?_, o.inv,
            hq_fields.1, hq_fields.2, o.limit.trans hlimx⟩
          have hstep := o.step
          revert ha_out hstep
          cases o.a with
          | Done => intro ha_out _; rw [ha_out]; rfl
          | Up u =>
            intro ha_out hstep
            revert ha_out hstep
            cases hout : o.out with
            | none =>
              intro ha_out _
              dsimp only at ha_out; unfold ReadUp6 at ha_out
              cases u with
              | Upward ua => cases ua <;> exact False.elim ha_out
              | ProbeDue _ _ => exact False.elim ha_out
            | transport pr' d' =>
              intro _ hstep
              exact False.elim (by
                obtain ⟨hri, _⟩ := hstep
                revert hri
                cases o.act <;> intro hri <;> cases hri)
            | error pr' e' =>
              intro ha_out _
              exact ⟨.upward (.error pr' e'), rfl, ha_out,
                fun _ _ heq => by rw [heq] at ha_out; exact False.elim ha_out⟩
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
          obtain ⟨settled⟩ :=
            IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
          have hsettle := settled.run; have hft := settled.settled
          have hnnil := settled.none_dropped; have hncons := settled.now_eq
          have hinv0 := settled.inv
          have hdel_settle : v6.deliver mem s.host now h link false p =
              (if settled.ring.len >= settled.ring.count then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := settled.ring, now := settled.clock })
               else do
                 let (now1, host2) ← Host.tick mem { s.host with icmp := settled.ring, now := settled.clock } now
                 v6.icmp mem host2 now1 false p) := by
            unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, hasks, hasks_t, hfull, hsettle,
                decide_true, Bool.and_self]
          have hcnt_eq : settled.ring.count = s.host.icmp.count := hft.count
          by_cases hfull1 : settled.ring.len >= settled.ring.count
          · -- Nothing was dropped: the queue is still full, and its head fits.
            have hle_cnt : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.len_le
            have hds : settled.drops = [] := by
              have h1 := hft.len
              have h2 : settled.ring.count.val ≤ settled.ring.len.val := hfull1
              rw [hcnt_eq] at h2
              cases dropped : settled.drops with
              | nil => rfl
              | cons _ _ => simp only [dropped, List.length_cons] at h1; omega
            have hi' : settled.ring = s.host.icmp := hft.same hds
            have hn' : settled.clock = s.host.now := hnnil hds
            refine ⟨.Done, s.host,
              { deliver_ok := by rw [hdel_settle, ite_eq_left hfull1, hi', hn']
                not_held := trivial
                outcome := Or.inl ⟨rfl, rfl, ?_, at_.val, hacc⟩ }⟩
            refine settled.leftOwed ?_
            have h2 : s.host.icmp.count.val ≤ s.host.icmp.len.val := hfull
            have := hinv.owed.count_pos
            rw [hi']
            omega
          · have hroom1 : settled.ring.len.val < settled.ring.count.val := by
              have : ¬ (settled.ring.count.val ≤ settled.ring.len.val) := fun hc => hfull1 hc; omega
            have hn_ge : s.host.now.val ≤ settled.clock.val := by
              by_cases hd : settled.drops = []
              · rw [hnnil hd]
              · rw [hncons hd]; exact Nat.le_max_right _ _
            have hn_le : settled.clock.val ≤ t := by
              calc
                settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
                  by_cases hd : settled.drops = []
                  · rw [hnnil hd]; exact Nat.le_max_right _ _
                  · exact (hncons hd).le
                _ = t := ht.symm
            have hq0 := hft.stateEq
            obtain ⟨a, h', hk, ha_ok, eff, ev0, qa, heff, hst0, hio0, hqa, hinva, ev, q', hstep, hbel, habv, hdwn, htm,
                hnow', hup, hinv', hqr', hqs', hlim'⟩ :=
              hicmp_from { s.host with icmp := settled.ring, now := settled.clock } settled.state hinv0 (fun _ => hroom1) hn_ge hn_le rfl
            refine ⟨a, h',
              { deliver_ok := by rw [hdel_settle]; simp only [hfull1, ↓reduceIte]; exact hk
                not_held := ha_ok
                outcome := Or.inr ⟨_, qa, _,
                  IpLayerFrontFitting.settlePre_aged hft.runs hq0 hst0 hio0 hqa hinva rfl heff, fun _ => hnow',
                  ev, q', hstep, hbel, habv, hdwn,
                  Or.inr ⟨htm, hnow'⟩, hup, hinv', by rw [hqr', hq0], by rw [hqs', hq0], hlim'⟩ }⟩
        · -- Not an Echo Request, or room in the reply ring: the message goes on to `v6.icmp`.
          have hroom : (∃ hlt : at_.val < p.length, p.val[at_.val] = 128#u8) →
              s.host.icmp.len.val < s.host.icmp.count.val := by
            rintro ⟨hlt, h128⟩
            have hasks_t : asks = true := by
              have hlt' : at_ < p.len := by scalar_tac
              obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec p at_ (by scalar_tac))
              simp only [hlt', ↓reduceIte, hx, bind_ok, ok.injEq] at hasks
              rw [← hasks, hxv, h128]; decide
            have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := fun hc => hfull_asks ⟨hasks_t, hc⟩
            omega
          obtain ⟨a, h', hk, ha_ok, eff, ev0, qa, heff, hst0, hio0, hqa, hinva, ev, q', hstep, hbel, habv, hdwn, htm,
              hnow', hup, hinv', hqr', hqs', hlim'⟩ :=
            hicmp_from s.host q hinv hroom (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _) rfl
          have hdel_ok : v6.deliver mem s.host now h link false p = ok (a, h') := by
            unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, hasks]
            rw [ite_eq_right (by simpa using hfull_asks)]
            exact hk
          refine ⟨a, h',
            { deliver_ok := hdel_ok
              not_held := ha_ok
              outcome := Or.inr ⟨_, qa, _,
                IpLayerFrontFitting.settlePre_aged (ds := []) (.nil rfl) rfl hst0 hio0 hqa hinva rfl heff,
                fun _ => hnow', ev, q', hstep, hbel, habv, hdwn,
                Or.inr ⟨htm, hnow'⟩, hup, hinv', hqr', hqs', hlim'⟩ }⟩
      · have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; exact e))
        obtain ⟨u, rec6, htr⟩ :=
          v6_transport_spec c e4 e6 g4 g6 hinv.cfgOk h pr at_ link p h40 hv6 h40_at hle_at hend_le hend32
            hlim_eq hsrc hdst hno_mj hcw_ok haddr hacc hne58
        have htr_ok := htr.transport_ok
        have hrecv6 := htr.recv
        have hru6 := htr.read_up
        have htr_info := htr.delivered
        have hnot58 : ¬ ∃ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos' := by
          rintro ⟨pos', ha'⟩; have h1 := hacc.2.2; have h2 := ha'.2.2; rw [h1] at h2; injection h2 with hp _; exact hne58 hp
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) (.transport pr.val rec6)) q :=
          ⟨Or.inl ⟨hrecv6, hnot58⟩, rfl⟩
        exact ⟨.Up u, s.host,
          { deliver_ok := by
              unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, htr_ok]
            not_held := trivial
            outcome := Or.inr ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, (fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) (.transport pr.val rec6), q, hstep,
              rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
              ⟨.upward (.transport pr.val rec6), rfl, hru6, fun pr' d heq => by
                have hdl := htr_info pr' d heq
                have h40d := hdl.len_ge_40; have hv6d := hdl.version_6; have haccd := hdl.accepted
                have hlimd := hdl.limit_le
                exact ⟨h40d, hv6d, ⟨at_.val, haccd⟩, hlimd⟩⟩, hinv, rfl, rfl, rfl⟩ }⟩

/-! ## `v6.arrive` -/

private theorem walkOptions_soft_only (cfg : Ipv6Config) (isHbh : Bool) (hStart pl : Nat) :
    ∀ (n pos : Nat) (bs : Bytes), bs.length ≤ n →
      ∀ e ∈ (walkOptions cfg isHbh hStart pl pos bs).soft,
        (∃ k, e = .padNonzero k) ∨ (∃ k, e = .optionFormat k) := by
  intro n; induction n with
  | zero =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons _ _ => simp at hle
  | succ n ih =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons ty rest =>
      unfold walkOptions at he
      by_cases h0 : ty.toNat = 0
      · rw [v6_if_t h0] at he; exact ih (pos + 1) rest (by simp at hle; omega) e he
      · rw [v6_if_f h0] at he
        cases rest with
        | nil => cases he
        | cons len tail =>
          dsimp only at he
          by_cases hgt : len.toNat > tail.length
          · rw [v6_if_t hgt] at he; cases he
          · rw [v6_if_f hgt] at he
            have hdrop_le : (tail.drop len.toNat).length ≤ n := by simp at hle ⊢; omega
            by_cases h1 : ty.toNat = 1
            · rw [v6_if_t h1] at he; dsimp only at he
              simp only [List.mem_append, List.mem_map] at he
              rcases he with ⟨k, _, rfl⟩ | he
              · exact Or.inl ⟨_, rfl⟩
              · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
            · rw [v6_if_f h1] at he
              by_cases h5 : ty.toNat = 5 ∧ isHbh = true
              · rw [v6_if_t h5] at he
                by_cases hl2 : len.toNat ≠ 2
                · rw [v6_if_t hl2] at he; cases he
                · rw [v6_if_f hl2] at he; dsimp only at he
                  simp only [List.mem_append] at he
                  rcases he with he | he
                  · by_cases hmod : (pos - hStart) % 2 ≠ 0
                    · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                    · rw [v6_if_f hmod] at he; cases he
                  · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
              · rw [v6_if_f h5] at he
                by_cases h194 : ty.toNat = 194
                · rw [v6_if_t h194] at he
                  by_cases hnh : ¬ isHbh = true
                  · rw [v6_if_t hnh] at he; cases he
                  · rw [v6_if_f hnh] at he
                    by_cases hl4 : len.toNat ≠ 4
                    · rw [v6_if_t hl4] at he; cases he
                    · rw [v6_if_f hl4] at he
                      by_cases hpl0 : pl ≠ 0
                      · rw [v6_if_t hpl0] at he; cases he
                      · rw [v6_if_f hpl0] at he
                        by_cases hj : be32 (tail.take len.toNat) 0 ≤ 65535
                        · rw [v6_if_t hj] at he; cases he
                        · rw [v6_if_f hj] at he; dsimp only at he
                          simp only [List.mem_append] at he
                          rcases he with he | he
                          · by_cases hmod : (pos - hStart) % 4 ≠ 2
                            · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                            · rw [v6_if_f hmod] at he; cases he
                          · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                · rw [v6_if_f h194] at he
                  by_cases hrec : cfg.recognizesOption ty.toNat = true ∨ optionAction ty.toNat = 0
                  · rw [v6_if_t hrec] at he; exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                  · rw [v6_if_f hrec] at he; cases he

theorem walkChain_upper_soft_only (cfg : Ipv6Config) (pl : Nat) :
    ∀ (n nh nhPos : Nat) (isFirst : Bool) (pos : Nat) (l : Bytes) (basePl pr at_ : Nat),
      l.length ≤ n →
      (walkChain cfg pl nh nhPos isFirst pos l basePl).result = .ok (.upper pr at_) →
      ∀ e ∈ (walkChain cfg pl nh nhPos isFirst pos l basePl).soft,
        (∃ k, e = .padNonzero k) ∨ (∃ k, e = .optionFormat k) := by
  intro n; induction n with
  | zero =>
    intro nh nhPos isFirst pos l basePl pr at_ hle hres e he
    have hl0 : l.length = 0 := by omega
    unfold walkChain at hres he
    by_cases h59 : nh = nhNoNext; · rw [v6_if_t h59] at hres; cases hres
    rw [v6_if_f h59] at hres he
    by_cases h0f : nh = nhHopByHop ∧ ¬ isFirst = true; · rw [v6_if_t h0f] at hres; cases hres
    rw [v6_if_f h0f] at hres he
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t hext, v6_if_t (show l.length < 2 by omega)] at hres; cases hres
    rw [v6_if_f hext] at hres he
    by_cases h44 : nh = nhFragment
    · rw [v6_if_t h44] at hres
      by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at hres; cases hres
      have hl8 : l.length < 8 := by omega
      rw [v6_if_f hpl] at hres; simp only [hl8, ↓reduceDIte] at hres; cases hres
    rw [v6_if_f h44] at hres he
    by_cases h51 : nh = nhAuth
    · rw [v6_if_t h51] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h51] at hres he
    by_cases h50 : nh = 50
    · rw [v6_if_t h50] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h50] at hres he
    by_cases hrec : nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true
    · rw [v6_if_t hrec] at he; cases he
    · rw [v6_if_f hrec] at hres; cases hres
  | succ n ih =>
    intro nh nhPos isFirst pos l basePl pr at_ hle hres e he
    unfold walkChain at hres he
    by_cases h59 : nh = nhNoNext; · rw [v6_if_t h59] at hres; cases hres
    rw [v6_if_f h59] at hres he
    by_cases h0f : nh = nhHopByHop ∧ ¬ isFirst = true; · rw [v6_if_t h0f] at hres; cases hres
    rw [v6_if_f h0f] at hres he
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t hext] at hres he
      by_cases hl2 : l.length < 2; · rw [v6_if_t hl2] at hres; cases hres
      rw [v6_if_f hl2] at hres he
      by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
      · simp only [hfit, ↓reduceDIte] at hres he
        have hdrop_le : (l.drop (8 + 8 * byteAt l 1)).length ≤ n := by simp; omega
        by_cases hr : nh = nhRouting
        · rw [v6_if_t hr] at hres he
          by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
          · rw [v6_if_t hsl] at hres; cases hres
          · rw [v6_if_f hsl] at hres he
            exact ih _ _ false _ (l.drop (8 + 8 * byteAt l 1)) basePl pr at_ hdrop_le hres e he
        · rw [v6_if_f hr] at hres he
          cases hst : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2) (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
          | some e0 => rw [hst] at hres; cases hres
          | none =>
            rw [hst] at hres he; simp only [List.mem_append] at he
            rcases he with he | he
            · exact walkOptions_soft_only cfg (decide (nh = nhHopByHop)) pos basePl _ (pos + 2) _ (le_refl _) e he
            · exact ih _ _ false _ (l.drop (8 + 8 * byteAt l 1)) basePl pr at_ hdrop_le hres e he
      · simp only [hfit, ↓reduceDIte] at hres; cases hres
    rw [v6_if_f hext] at hres he
    by_cases h44 : nh = nhFragment
    · rw [v6_if_t h44] at hres
      by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at hres; cases hres
      rw [v6_if_f hpl] at hres
      by_cases hl8 : l.length < 8
      · simp only [hl8, ↓reduceDIte] at hres; cases hres
      · simp only [hl8, ↓reduceDIte] at hres
        by_cases hc1 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
        · rw [v6_if_t hc1] at hres; cases hres
        · rw [v6_if_f hc1] at hres
          by_cases hc2 : be16 l 2 / 8 = 0 ∧ ¬ (be16 l 2 % 2 = 1)
          · rw [v6_if_t hc2] at hres
            have hdrop_le : (l.drop 8).length ≤ n := by simp; omega
            rw [v6_if_t h44, v6_if_f hpl] at he; simp only [hl8, ↓reduceDIte] at he
            rw [v6_if_f hc1, v6_if_t hc2] at he
            exact ih _ _ false _ (l.drop 8) basePl pr at_ hdrop_le hres e he
          · rw [v6_if_f hc2] at hres; split_ifs at hres <;> cases hres
    rw [v6_if_f h44] at hres he
    by_cases h51 : nh = nhAuth
    · rw [v6_if_t h51] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h51] at hres he
    by_cases h50 : nh = 50
    · rw [v6_if_t h50] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h50] at hres he
    by_cases hrec : nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true
    · rw [v6_if_t hrec] at he; cases he
    · rw [v6_if_f hrec] at hres; cases hres

/-- The exact arrival result, sharing its source events and clock facts
between stored and live retained-fragment certificates. -/
abbrev ArriveBody6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop :=
      ReasmV6Inv (hostOf c e4 e6 g4 g6))
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop :=
      fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log))
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop := V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) : Prop :=
  (match a with | .Refused _ => False | _ => True) ∧
  ((a = .Done ∧ s' = s ∧ IpLayerFrontFitting.LeftOwed mem s.host now ∧
    ((∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
     (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e))) ∨
   (∃ s1 q0 pre, (ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now)
        s s1 q q0 pre zeroOk ∨ IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) ∧
     IpInv mem c e4 e6 g4 g6 s1 q0 ∧ tableOk q0.reasm ∧ q0.sent4 = q.sent4 ∧
     ∃ ev q',
     Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧
     (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
     (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
     (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
     (((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ s'.host.now = s1.host.now) ∨
      ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ s'.host.now.val = t)) ∧
     ((a = .Done ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
       ((IpInv mem c e4 e6 g4 g6 s' q' ∧ tableOk q'.reasm ∧ q'.sent4 = q.sent4) ∨
        (∃ ag qa ev2 q2,
          s'.host.now.val = t ∧
          AgedRun6 c e4 e6 g4 g6 t q' ag qa ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qa ev2 q2 ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev2 = [] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev2 = [] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev2 = [] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev2 = [] ∧
          ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev2 = none ∨
           (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev2 = some t) ∧
          IpInv mem c e4 e6 g4 g6 s' q2 ∧ tableOk q2.reasm ∧ q2.sent4 = q.sent4))) ∨
      (∃ u u', a = .Up u ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧
        ReadUp6 u u' ∧
        (∀ pr d, u = .Upward (.Transport pr d) →
          40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
          (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
          limit6 (wire d.packet.val) ≤ U32.max) ∧
        IpInv mem c e4 e6 g4 g6 s' q' ∧ tableOk q'.reasm ∧ q'.sent4 = q.sent4) ∨
      (a = .Held ∧ s'.host.now.val = t ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
        heldOk s' q' ∧ q'.sent4 = q.sent4))))

end IpLayerV6

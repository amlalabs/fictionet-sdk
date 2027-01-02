import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.V6.Arrive.V6GatherCarried
import IpLayer.Lemmas.MessageLost
import IpLayer.Lemmas.V6.Icmp.V6DeliverIcmp
import IpLayer.Lemmas.V6.Icmp.V6Icmp
import IpLayer.Lemmas.Age
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

This file: `v6_gather_spec`, `v6_deliver_spec`, `ArriveBody6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v6.gather` gives for an IPv6 fragment: the arrival `a`, the state `s'`,
and the expiry logged ahead of it with the state it leaves. -/
structure V6GatherPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
        (ReasmV6Inv (hostOf c e4 e6 g4 g6))
        (fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log)) s1 q0 pre

theorem v6_gather_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
  have live0 := harr.table.2 True.intro
  exact ⟨a, s',
    { gather_ok := hg.gather_ok
      arrival := ⟨s1, q0, pre,
        { pre_ok := harr.pre_ok, inv := harr.inv, table := live0, sent4_eq := harr.sent4_eq,
          body := harr.body.map (fun _ table => table.2 True.intro)
            (fun _ _ held => v6HeldCarried_live True.intro held) }⟩ }⟩

/-! ## `v6.deliver` -/

/-- What `v6.deliver` gives for a datagram that needs no reassembly: the arrival
`a`, the host `h'`, and what it does once the events `pre` have settled the owed queue: it leaves the packet
unanswered, for want of room, or takes a step. -/
structure V6DeliverPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
  outcome : ∃ (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q0 : Whole.State) (pre : List Whole.Ev),
       IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre ∧
       ((a = .Done ∧ { s with host := h' } = s1 ∧ IpLayerFrontFitting.LeftOwed mem s.host now ∧
         ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
        ((pre ≠ [] → h'.now.val = t) ∧
         ∃ ev q',
         IpLayerHost.IpStep mem (hostOf c e4 e6 g4 g6) q0 ev q' ∧
         (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
         (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
         (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
         (((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ h'.now = s1.host.now) ∨
          ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t)) ∧
         (match (generalizing := false) a with
          | .Done => (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
          | .Up u => ∃ u', (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧ ReadUp6 u u' ∧
              (∀ pr d, u = .Upward (.Transport pr d) →
                40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
                (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
                limit6 (wire d.packet.val) ≤ U32.max)
          | .Held | .Refused _ => False) ∧
         IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
         q'.reasm = q.reasm ∧ q'.sent4 = q.sent4 ∧
         h'.limit = s.host.limit ∧ h'.ident4 = s.host.ident4))

/-- **100% unconditional specification of `v6.deliver`**:
- Non-ICMP transport packets (`protocol ≠ 58`) NEVER check `host.icmp.len >= host.icmp.most`.
- Only accepted ICMPv6 packets (`protocol = 58`) may bail out when `0 < host.icmp.len` (`controlOnly`).
- Packets with `h.end > U32.MAX` refine `Whole.Step.recv6 ... .none` via `jumbograms6 = false`. -/
theorem v6_deliver_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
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
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) (whole : ∀ at_, h.tail ≠ .Fragment at_) :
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
    obtain ⟨_, hwf_i⟩ := hto_wf.ipsec pr.val at_.val hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_i] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
      recv6_silent hna fun _ fragment => by
        obtain ⟨_, walk⟩ := fragment.2.2.1
        rw [hwf_i] at walk; cases walk
    exact ⟨.Done, s.host,
      { deliver_ok := by unfold v6.deliver; rw [htl]
        not_held := trivial
        outcome := ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, Or.inr ⟨(fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) .none, q, .inl hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl, rfl⟩⟩ }⟩
  | NoNext a =>
    rw [htl] at hcw_ok
    have hwf_nn := hto_wf.no_next a.val hcw_ok
    have hna : ∀ pr' pos', ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr' pos' := by
      intro pr' pos' ha; have := ha.2.2; rw [hwf_nn] at this; cases this
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
      recv6_silent hna fun _ fragment => by
        obtain ⟨_, walk⟩ := fragment.2.2.1
        rw [hwf_nn] at walk; cases walk
    exact ⟨.Done, s.host,
      { deliver_ok := by unfold v6.deliver; rw [htl]
        not_held := trivial
        outcome := ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, Or.inr ⟨(fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) .none, q, .inl hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl, rfl⟩⟩ }⟩
  | Fragment a => exact (whole a htl).elim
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
          outcome := ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, Or.inr ⟨(fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) .none, q, .inl hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, hinv, rfl, rfl, rfl, rfl⟩⟩ }⟩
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
        obtain ⟨asks, hasks, _⟩ := v6_asks_echo_spec h at_ p h40 hle_at hend_le hsrc hdst hlim_eq
        have placed : Placed6 p h at_ := ⟨h40, h40_at, hle_at, hend_le, hend32, hlim_eq, hsrc, hdst⟩
        obtain ⟨reply, replyIs, delivers⟩ := (RoutedInv.of_ipInv hinv).deliver_icmp6 now link placed htl hasks
        -- From a host with room for a reply that it is to make, once the messages `gone` left.
        have reads : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State) (gone : List StackBoundary.Frame),
            Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (gone.map (Whole.Ev.outTooBig t)) qx →
            qx = { q with owed := qx.owed } → IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
            (asks = true → ReplyRoom6 mem { s with host := hx } qx (wire p.val) at_.val) →
            s.host.now.val ≤ hx.now.val → hx.now.val ≤ t → hx.limit = s.host.limit → hx.ident4 = s.host.ident4 →
            v6.deliver mem s.host now h link false p = (do
              let (now1, host2) ← Host.tick mem hx now
              v6.icmp mem host2 now1 false p) →
            ∃ a h', V6DeliverPost mem c e4 e6 g4 g6 s q now t link p h a h' := by
          intro hx qx gone runs from_ inv room lower upper limit counters run
          obtain ⟨eff, _, tick⟩ := host_tick_val mem hx now
          have ticked := tick.run
          have value := tick.eff_val
          obtain rfl := tick.host_eq
          have clock : eff.val = t := by omega
          have below : hx.now.val < U64.max := inv.nowBelowMax
          have upto : hx.now.val ≤ eff.val := by omega
          -- An Echo Reply is sized at the ticked clock: the learned estimates are aged to it first.
          obtain ⟨_, qa, aged⟩ := IpLayerAge.ip_age (ipInv_with_now inv eff upto (by omega)) eff.val
            (inv.agedLe.trans upto) le_rfl
          have same := aged.state_eq
          obtain ⟨o⟩ :=
            v6_icmp_spec mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qa eff link p h at_
              aged.inv aged.aged_eq rfl
              (fun asked => by rw [same]; exact room (Library.ok_inj (hasks.symm.trans asked)))
              hdec htl haddr hacc h40 hv6 h40_at hle_at hend_le hend32 hlim_eq hsrc hdst
          have kept : o.q'.reasm = q.reasm ∧ o.q'.sent4 = q.sent4 := by
            obtain ⟨_, _, _, _, _, _, left⟩ := o.step
            rw [left]
            exact ⟨(congrArg Whole.State.reasm same).trans (congrArg Whole.State.reasm from_ :),
              (congrArg Whole.State.sent4 same).trans (congrArg Whole.State.sent4 from_ :)⟩
          have late : o.h'.now.val = t := by rw [o.core.now_eq]; exact clock
          have shown := o.arrival_out
          refine ⟨o.a, o.h', {
            deliver_ok := by rw [run, ticked, bind_ok]; exact o.icmp_ok
            not_held := by revert shown; cases o.a <;> simp
            outcome := ⟨_, qa, _,
              IpLayerFrontFitting.settlePre_aged runs from_ aged.step
                ⟨aged.below_nil, aged.above_nil, aged.up_nil, aged.down_nil, clock ▸ aged.time_eq⟩ (clock ▸ same) aged.inv
                aged.silent4 (congrArg _ limit) counters clock,
              .inr ⟨fun _ => late, _, o.q', .inl o.step, rfl, rfl, rfl, .inr ⟨congrArg some clock, late⟩, ?_, o.inv,
                kept.1, kept.2, o.limit.trans limit, o.core.ident4.trans counters⟩⟩ }⟩
          have step := o.step
          revert shown step
          cases o.a with
          | Done => intro shown _; rw [shown]; rfl
          | Up u =>
            intro shown step
            revert shown step
            cases o.out with
            | none =>
              intro shown _
              dsimp only at shown; unfold ReadUp6 at shown
              cases u with
              | Upward ua => cases ua <;> exact False.elim shown
              | ProbeDue _ _ => exact False.elim shown
            | transport _ _ =>
              intro _ step
              exact False.elim (by
                obtain ⟨recv, _⟩ := step
                revert recv
                cases o.act <;> intro recv <;> cases recv)
            | error pr' e' =>
              intro shown _
              exact ⟨.upward (.error pr' e'), rfl, shown,
                fun _ _ same => by rw [same] at shown; exact False.elim shown⟩
          | Held | Refused _ => intro shown _; exact False.elim shown
        by_cases waits : asks = true ∧ reply.val ≤ min s.reasm.data_max.val 65535 + 40
        swap
        · -- Not an Echo Request, or one too long to answer: the message goes on to `v6.icmp`.
          exact reads s.host q [] (.nil rfl) rfl hinv (fun asked fits => (waits ⟨asked, by dsimp only at fits; omega⟩).elim) le_rfl (by omega) rfl rfl
            (by rw [delivers]; exact ite_eq_right waits)
        dsimp only at delivers
        rw [ite_eq_left waits] at delivers
        -- From a host with a place for the reply (`s.host` itself, or the settled one).
        have answers : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State) (gone : List StackBoundary.Frame),
            IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s { s with host := hx } q qx (gone.map (Whole.Ev.outTooBig t)) →
            Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (gone.map (Whole.Ev.outTooBig t)) qx →
            qx = { q with owed := qx.owed } → IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
            hx.icmp.len.val < hx.icmp.most.val → s.host.now.val ≤ hx.now.val → hx.now.val ≤ t → hx.limit = s.host.limit →
            hx.ident4 = s.host.ident4 → Host.place_for_answer mem s.host now = ok (true, hx) →
            ∃ a h', V6DeliverPost mem c e4 e6 g4 g6 s q now t link p h a h' := by
          intro hx qx gone settledPre runs from_ inv₀ free lower upper limit counters places
          have place := inv₀.room_iff.mpr free
          obtain ⟨_, ring, _, asked, made⟩ := (RoutedInv.of_ipInv inv₀).asks_reply place (len := reply) (by
            show _ ≤ s.reasm.data_max.val + 40
            omega)
          have inv := inv₀.asked made
          rw [IpEffect.room_for_answer_placed places, asked, bind_ok] at delivers
          simp only [bind_ok, Std.uncurry_apply_pair] at delivers
          cases made with
          | @refused _ no same owes refused =>
            have lost : MessageLost mem (hostOf c e4 e6 g4 g6) hx qx now t false reply.val { hx with icmp := ring } no hx.icmp qx [] :=
              { prefix_ := .unneeded, whole := nofun, same := rfl, asked := .refused same owes refused, free := fun _ => free }
            have ⟨asks, may⟩ := lost.asks (n := (wire p.val).length + 48) (by
              rw [replyIs, show (wire p.val).length = p.length from wire_length _]; omega)
            exact ⟨.Done, _, {
              deliver_ok := delivers
              not_held := trivial
              outcome := ⟨_, qx, _, settledPre, .inr ⟨fun some_ => by
                  obtain ⟨_, _, before⟩ := settledPre
                  exact before.now_eq some_,
                .refused (.answer (.input (.ipv6 (wire p.val) (link != .Unicast)))) no, _,
                .inr ⟨_, _, rfl, refused.grows, .inl ⟨at_.val, hacc⟩, asks, may, rfl⟩, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, rfl, inv,
                (congrArg Whole.State.reasm from_ :), (congrArg Whole.State.sent4 from_ :), limit, counters⟩⟩ }⟩
          | room same room =>
            rw [List.append_nil] at inv
            exact reads { hx with icmp := ring } qx gone runs from_ inv (fun _ _ => ⟨place, by rw [← replyIs]; exact room⟩)
              lower upper limit counters delivers
        by_cases full : s.host.icmp.len >= s.host.icmp.most
        · obtain ⟨settled⟩ :=
            IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
          have places := IpEffect.place_for_answer_full full settled.run
          by_cases still : settled.ring.len >= settled.ring.most
          · rw [decide_eq_false (not_lt.mpr still)] at places
            exact ⟨.Done, _,
              { deliver_ok := by rw [delivers, IpEffect.room_for_answer_unplaced places, bind_ok]; rfl
                not_held := trivial
                outcome := ⟨_, _, _, settled.settlePre ht, Or.inl ⟨rfl, rfl,
                  settled.full_owes still, at_.val, hacc⟩⟩ }⟩
          · rw [decide_eq_true (not_le.mp still)] at places
            have between : s.host.now.val ≤ settled.clock.val ∧ settled.clock.val ≤ t := by
              by_cases none_ : settled.drops = []
              · rw [settled.none_dropped none_]; omega
              · rw [settled.now_eq none_]; omega
            exact answers _ settled.state settled.drops (settled.settlePre ht) settled.settled.runs
              settled.settled.stateEq settled.inv (Nat.lt_of_not_le still) between.1 between.2 rfl rfl places
        · exact answers s.host q [] (IpLayerFrontFitting.settlePre_nil hinv) (.nil rfl) rfl hinv
            (Nat.lt_of_not_le full) le_rfl (by omega) rfl rfl (IpEffect.place_for_answer_free (not_le.mp full))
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
          ⟨Or.inl ⟨hrecv6, hnot58, fun position fragment => (Accepted6.not_fragment hacc position fragment).elim⟩, rfl⟩
        exact ⟨.Up u, s.host,
          { deliver_ok := by
              unfold v6.deliver; rw [htl]; simp only [lift, bind_ok, hgt32, ↓reduceIte, h58, htr_ok]
            not_held := trivial
            outcome := ⟨s, q, [], IpLayerFrontFitting.settlePre_nil hinv, Or.inr ⟨(fun h => absurd rfl h), .recv6 (wire p.val) (link != .Unicast) (.transport pr.val rec6), q, .inl hstep,
              rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
              ⟨.upward (.transport pr.val rec6), rfl, hru6, fun pr' d heq => by
                have hdl := htr_info pr' d heq
                have h40d := hdl.len_ge_40; have hv6d := hdl.version_6; have haccd := hdl.accepted
                have hlimd := hdl.limit_le
                exact ⟨h40d, hv6d, ⟨at_.val, haccd⟩, hlimd⟩⟩, hinv, rfl, rfl, rfl, rfl⟩⟩ }⟩

/-! ## `v6.arrive` -/

/-- The exact arrival result, sharing its source events and clock facts
between stored and live retained-fragment certificates. -/
abbrev ArriveBody6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
      fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log)) : Prop :=
  (match a with | .Refused _ => False | _ => True) ∧
  ∃ s1 q0 pre, (IpLayerExpire.ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) ∧
    IpInv mem c e4 e6 g4 g6 s1 q0 ∧ tableOk q0.reasm ∧ q0.sent4 = q.sent4 ∧
    ((a = .Done ∧ s' = s1 ∧ IpLayerFrontFitting.LeftOwed mem s.host now ∧
      ((∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
       (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e))) ∨
     ∃ ev q',
     IpLayerHost.IpStep mem (hostOf c e4 e6 g4 g6) q0 ev q' ∧
     (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
     (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
     (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
     (((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ s'.host.now = s1.host.now) ∨
      ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ s'.host.now.val = t)) ∧
     (((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
       ((a = .Done ∧ IpInv mem c e4 e6 g4 g6 s' q' ∧ tableOk q'.reasm ∧ q'.sent4 = q.sent4 ∧
          s'.host.ident4 = s1.host.ident4) ∨
        (s'.host.now.val = t ∧ ∃ i, (IpLayerId4.hostIds s1.host).Idle i ∧
          Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q q' i a s'))) ∨
      (∃ u u', a = .Up u ∧ (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧
        ReadUp6 u u' ∧
        (∀ pr d, u = .Upward (.Transport pr d) →
          40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
          (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
          limit6 (wire d.packet.val) ≤ U32.max) ∧
        IpInv mem c e4 e6 g4 g6 s' q' ∧ tableOk q'.reasm ∧ q'.sent4 = q.sent4 ∧ s'.host.ident4 = s1.host.ident4)))

end IpLayerV6

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v6_deliver_moves {hd : fictionet_proto_ip.ipv6.Packet}
    {link : fictionet_interface_packets.LinkCast} {fragments : Bool} {d : Slice U8} {out}
    (ran : v6.deliver mem h now hd link fragments d = ok out) : HostMoves now h out.2 := by
  walk ran out
  unfold v6.deliver
  answer_steps
  all_goals first
    | (moves_back [(host_tick_moves (by assumption)).1, answer_room_moves (by assumption)]; done)
    | (intro _ ran
       refine .trans ?_ (v6_icmp_moves ran)
       moves_back [(host_tick_moves (by assumption)).1, answer_room_moves (by assumption)])

end IpLayerMoves

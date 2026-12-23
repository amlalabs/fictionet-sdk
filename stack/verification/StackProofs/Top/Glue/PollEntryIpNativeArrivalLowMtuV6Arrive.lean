import IpLayer.Top.Fragment.Refused
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Deliver
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6GatherSwept

/-! Low-MTU (`68..575`) `v6.arrive` directly on `IpNativeEvolvedInv`
(`ArriveBody6Native` and `v6_arrive_native_of_lt_576`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6

variable {R MB : Usize}

/-! ## Section 1: Low-MTU `v6.arrive` directly on `IpNativeEvolvedInv` -/

/-- Combined low-MTU postcondition of `v6.arrive` on `IpNativeEvolvedInv`. -/
def ArriveBody6Native
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB) : Prop :=
  (match (generalizing := false) a with | .Refused _ => False | _ => True) ∧
  ((a = .Done ∧ s' = s ∧ LeftOwed (ipMem R MB) s.host now ∧
      ((∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
       (∃ err, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err))) ∨
   (∃ s1 q0 pre,
      ((∃ at_f : Nat × Nat, walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6)
              40 6 true = .fragment at_f.1 at_f.2 ∧
          EvolvedFragmentEnds (IpEvolvedStep c₀) c₀
            (DroppedFirst6 (hostOf c e4 e6 g4 g6) st.q (wire p.val) at_f.1 ∧ a = .Done ∧ s' = s)
            (datagramKey6 (wire p.val) at_f.1) t s st s1 q0 pre) ∨
       (NoFragment6 (hostOf c e4 e6 g4 g6) (wire p.val) ∧ ∃ preW, pre = preW.map IpEvolvedEv.normal ∧
          NativeSettlePre c e4 e6 r4 r6 g4 g6 t s s1 st.q q0 preW)) ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q0 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm ∧
      ∃ ev q',
        ¬ ev.Reconfig ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (IpLayerV4.castOf link != .unicast))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
        (((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ s'.host.now = s1.host.now) ∨
         ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ s'.host.now.val = t)) ∧
        ((a = .Done ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
            ((IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm) ∨
             (∃ ag qa ev2 q2, s'.host.now.val = t ∧ AgedRun6 c e4 e6 g4 g6 t q' ag qa ev2 ∧
               SilentStep6Native c e4 e6 r4 r6 g4 g6 t s' qa ev2 q2))) ∨
         (∃ u u', a = .Up u ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧
            ReadUp6 u u' ∧
            (∀ pr dg, u = .Upward (.Transport pr dg) →
              40 ≤ dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 6 ∧
              (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire dg.packet.val) pr.val pos) ∧
              limit6 (wire dg.packet.val) ≤ U32.max) ∧
            IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm) ∨
         (a = .Held ∧ s'.host.now.val = t ∧
            (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧
            (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
            Nonempty (V6HeldNative c e4 e6 r4 r6 g4 g6 s' q')))))

/-- When `v6.problem_of` names a Parameter Problem for a packet addressed to this host, low-MTU
`v6.arrive` goes on to the report of the packet's error `e`, or finds its queue of messages full. -/
private theorem v6_arrive_report_native
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hlt : c.mtu.val < 576)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    {dec : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error} {source destination : U128}
    (hdec_ok : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok dec)
    (hends_eq : v6.ends dec p = ok (some (source, destination))) (hsrc : v6.source_ok source = ok true)
    (hus_ok : v6.Host.for_us6 (ipMem R MB) s.host destination = ok true)
    {prob : v6.Problem} (hop_ok : v6.problem_of dec = ok (some prob))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) {e : Ipv6Error}
    (herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e) :
    ∃ a s', v6.arrive (ipMem R MB) s now link p = ok (a, s') ∧
      ArriveBody6Native c₀ c e4 e6 r4 r6 g4 g6 s st now t link p a s' := by
  let mem := ipMem R MB
  obtain ⟨he6, _⟩ := hinv.e6_nil_and_v6_len_zero_of_lt_1280 (by omega)
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  have hpar_from : ∀ (hx : IpHostLowV6 R MB) (qx : Whole.State),
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hx } qx →
      s.host.now.val ≤ hx.now.val → hx.now.val ≤ t →
      ∃ h' ev q', (do
          let (now1, h1) ← Host.tick mem hx now
          let h2 ← v6.parameter mem h1 now1 link p prob
          ok ((fictionet_core.layer.Arrival.Done : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken), ({ s with host := h2, reasm := s.reasm } : StackDriven.IpState R MB))) =
          ok (fictionet_core.layer.Arrival.Done, { s with host := h' }) ∧
        ¬ ev.Reconfig ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qx ev q' ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (IpLayerV4.castOf link != .unicast))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
        q'.reasm = qx.reasm := by
    intro hx qx hinvx hge hle
    let eff : U64 := if now > hx.now then now else hx.now
    have htick : Host.tick mem hx now = ok (eff, { hx with now := eff }) := by
      unfold Host.tick; rw [call_time_eq, bind_ok, callNow_of_lt (by omega)]; dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = t := by
      have hle' : hx.now.val ≤ max now.val s.host.now.val := ht ▸ hle
      rw [ht]; dsimp only [eff]; split_ifs with hg
      · have : hx.now.val < now.val := hg; omega
      · have : ¬ (hx.now.val < now.val) := hg; omega
    have heff_ge : hx.now.val ≤ eff.val := by
      dsimp only [eff]; split_ifs with hg
      · have : hx.now.val < now.val := hg; omega
      · exact le_refl _
    have hinv_eff := hinvx.with_now heff_ge (by rw [heff_val]; exact ht_lt)
    obtain ⟨_, hv6zx⟩ := hinv_eff.e6_nil_and_v6_len_zero_of_lt_1280 (by omega)
    obtain ⟨s6x, hs6x, _, _⟩ := hinv_eff.addr6
    have hpar_ok := v6_parameter_eq_host_of_v6_len_zero mem { hx with now := eff } s6x eff link p prob hs6x hv6zx
    have hstep_p := v6_parameter_step_of_e6_nil he6 qx eff.val (wire p.val) (IpLayerV4.castOf link != .unicast)
      e haddr
    exact ⟨{ hx with now := eff }, _, qx, v6_low_bind htick (v6_low_bind hpar_ok rfl),
      (by intro hr; cases hr), hstep_p, rfl, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val],
      heff_val, hinv_eff, rfl⟩
  have harr_pre : ∀ (k : Result (fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken × StackDriven.IpState R MB)),
      (if s.host.icmp.len >= s.host.icmp.count then do
         let h ← Host.settle_owed mem s.host now
         if h.icmp.len >= h.icmp.count then ok (fictionet_core.layer.Arrival.Done, { s with host := h, reasm := s.reasm })
         else do
           let (now1, h1) ← Host.tick mem h now
           let h2 ← v6.parameter mem h1 now1 link p prob
           ok (fictionet_core.layer.Arrival.Done, { s with host := h2, reasm := s.reasm })
       else do
         let (now1, h1) ← Host.tick mem s.host now
         let h2 ← v6.parameter mem h1 now1 link p prob
         ok (fictionet_core.layer.Arrival.Done, ({ s with host := h2, reasm := s.reasm } : StackDriven.IpState R MB))) = k →
      v6.arrive mem s now link p = k := by
    intro k hk; rw [← hk]
    unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_eq ?_)
    dsimp only; refine v6_low_bind hsrc ?_; rw [ite_eq_left rfl]
    refine v6_low_bind hus_ok ?_; rw [ite_eq_left rfl]; exact v6_low_bind hop_ok rfl
  by_cases hfull : s.host.icmp.len >= s.host.icmp.count
  · obtain ⟨settled⟩ := settle_owed_native_unaged hinv now t
    have hcnt_eq : settled.ring.count = s.host.icmp.count := by
      have h1 := settled.inv.ringFrozen; have h2 := hinv.ringFrozen
      rw [settled.stateEq] at h1; exact UScalar.eq_of_val_eq (by dsimp only at h1; omega)
    by_cases hfull1 : settled.ring.len >= settled.ring.count
    · have hds : settled.drops = [] := by
        have h1 : settled.state.owed.length = settled.ring.len.val := settled.inv.owed.frames_len
        have h2 : st.q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
        have h3 := congrArg List.length settled.owedEq; rw [List.length_append] at h3
        have h4 : settled.ring.count.val ≤ settled.ring.len.val := hfull1
        have hle_cnt : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.len_le
        rw [hcnt_eq] at h4
        cases hd : settled.drops with
        | nil => rfl
        | cons _ _ => simp only [hd, List.length_cons] at h3; omega
      obtain ⟨hn', hi'⟩ := settled.none_dropped hds
      have harr_bail : v6.arrive mem s now link p = ok (.Done, s) := by
        have h0 : v6.arrive mem s now link p =
            ok (.Done, { s with host := { s.host with icmp := settled.ring, now := settled.clock } }) := by
          apply harr_pre; simp only [hfull, ↓reduceIte]
          refine v6_low_bind settled.run ?_; simp only [hfull1, ↓reduceIte]
        rw [h0, hi', hn']
      refine ⟨.Done, s, harr_bail, trivial, Or.inl ⟨rfl, rfl, ?_, Or.inr ⟨e, herr_host⟩⟩⟩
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
          _ = t := htc.symm
      have hq0 := settled.stateEq
      obtain ⟨h', ev, q', hk, hnr, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr'⟩ :=
        hpar_from { s.host with icmp := settled.ring, now := settled.clock } settled.state settled.inv hn_ge hn_le
      have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
        apply harr_pre; simp only [hfull, ↓reduceIte]
        refine v6_low_bind settled.run ?_; simp only [hfull1, ↓reduceIte]; exact hk
      have hsp : NativeSettlePre c e4 e6 r4 r6 g4 g6 t s
          { s with host := { s.host with icmp := settled.ring, now := settled.clock } } st.q settled.state
          (settled.drops.map (Whole.Ev.outTooBig t)) :=
        { runs := settled.runs
          no_reconfig := fun ev' hev' => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev'; intro hr; cases hr
          below_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
          above_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
          up_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
          down_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
          at_t := fun ev' hev' tx htx => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev'
            change some t = some tx at htx; injection htx with h; exact h.symm
          inv := settled.inv, reasm_eq := by rw [hq0]
          clock_move := by
            by_cases hd : settled.drops = []
            · exact Or.inl ⟨by simp [hd], (settled.none_dropped hd).1⟩
            · exact Or.inr ⟨by simp [hd], (settled.now_eq hd).trans htc.symm⟩ }
      exact ⟨.Done, { s with host := h' }, harr_par, trivial,
        Or.inr ⟨{ s with host := { s.host with icmp := settled.ring, now := settled.clock } }, settled.state,
          (settled.drops.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal,
          Or.inr ⟨.inl ⟨_, herr_host⟩, _, rfl, hsp⟩, settled.inv, by rw [hq0]; exact hinv6, ev, q', hnr,
          hstep_p, hbel, habv, hdwn, Or.inr ⟨htm, hnow'⟩,
          Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr', hq0]; exact hinv6⟩⟩⟩⟩
  · obtain ⟨h', ev, q', hk, hnr, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr'⟩ :=
      hpar_from s.host st.q hinv (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _)
    have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
      apply harr_pre; simp only [hfull, ↓reduceIte]; exact hk
    exact ⟨.Done, { s with host := h' }, harr_par, trivial,
      Or.inr ⟨s, st.q, [], Or.inr ⟨.inl ⟨_, herr_host⟩, [], rfl, nativeSettlePre_nil hinv⟩, hinv, hinv6, ev, q', hnr,
        hstep_p, hbel, habv, hdwn, Or.inr ⟨htm, hnow'⟩,
        Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6⟩⟩⟩⟩

/-- Full low-MTU (`c.mtu.val < 576`) `v6.arrive` directly on
`IpNativeEvolvedInv` for any IPv6 packet. -/
theorem v6_arrive_native_of_lt_576
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hlt : c.mtu.val < 576)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hunf : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths) (htie : Routes4NoBcastTie e4 r4)
    (plain4 : c.any_ip = false ∨ r4 = [])
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v6.arrive (ipMem R MB) s now link p = ok (a, s') ∧
      ArriveBody6Native c₀ c e4 e6 r4 r6 g4 g6 s st now t link p a s' := by
  let mem := ipMem R MB
  have hCfg576 := hinv.cfgOk.liftConfigOk_576 hlt
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  have hquiet_done : NoFragment6 (hostOf c e4 e6 g4 g6) (wire p.val) →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none) st.q →
      v6.arrive mem s now link p = ok (.Done, s) →
      ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
        ArriveBody6Native c₀ c e4 e6 r4 r6 g4 g6 s st now t link p a s' := fun none_ hstep harr =>
    ⟨.Done, s, harr, trivial, Or.inr ⟨s, st.q, [], Or.inr ⟨none_, [], rfl, nativeSettlePre_nil hinv⟩, hinv, hinv6,
      .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, st.q, (by intro hr; cases hr),
      hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, hinv6⟩⟩⟩⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  obtain ⟨answer, hop_ok, said⟩ := ok_of_spec (problemOf_report c e4 e6 g4 g6 p dec hdec_ok)
  cases dec with
  | Err refusal =>
    have hraw : match (generalizing := false) refusal with
        | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val
        | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C (wire p.val) err | none => False := by
      cases refusal <;> exact hdec_spec
    have hnone : NoFragment6 (hostOf c e4 e6 g4 g6) (wire p.val) := .of_refusal hraw
    have hnot_acc := reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire p.val) refusal hraw
    have narrow : ∀ position, Frag6Input (hostOf c e4 e6 g4 g6) (wire p.val) position → FragDrop6 (hostOf c e4 e6 g4 g6) ipChoices (wire p.val) position :=
      fun _ _ => .inr (.inr (.inl (show c.mtu.val < 1280 by omega)))
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    have hends_eq : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
      unfold v6.ends; exact v6_low_bind hfix_ok (by cases ofix <;> rfl)
    cases ofix with
    | none =>
      have short : ¬ ((wire p.val).length ≥ 40 ∧ v6Version (wire p.val) = 6) := fun ⟨long, version⟩ => by
        rcases hfix_spec with ⟨short, -⟩ | ⟨-, other⟩
        · exact absurd long (Nat.not_le.mpr short)
        · exact absurd version other.2
      exact hquiet_done hnone (recv6_silent hnot_acc (fun _ fragment => absurd ⟨fragment.1.1, fragment.1.2.1⟩ short))
        (by unfold v6.arrive; exact v6_low_bind hdec_ok (v6_low_bind hends_eq rfl))
    | some fixed =>
      have hfx := Ipv6FixedFields.of hfix_spec
      obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec fixed.source)
      obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (v6_for_us6_of_lt_1280 hinv (by omega) fixed.destination)
      have haddr_iff : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) ↔ bsok = true ∧ b_us = true := by
        have h40w : 40 ≤ (wire p.val).length := hfx.len_ge_40
        have hsw : fixed.source.val = v6Src (wire p.val) := hfx.source_eq
        have hdw : fixed.destination.val = v6Dst (wire p.val) := hfx.destination_eq
        rw [← hostOf_with_mtu_addressed6 c 576#usize e4 e6 g4 g6 (wire p.val),
          addressed6_iff { c with mtu := 576#usize } e4 e6 g4 g6 hCfg576 (wire p.val),
          source6_eq (wire p.val) h40w, destination6_eq (wire p.val) h40w, ← hsw, ← hdw, hsrc_ok_iff, hus_val]
        exact Iff.rfl
      by_cases hsok : bsok = true
      · by_cases hus : b_us = true
        · have haddr := haddr_iff.mpr ⟨hsok, hus⟩
          cases answer with
          | none =>
            exact hquiet_done hnone (recv6_silent hnot_acc narrow) (by
              unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_eq ?_)
              dsimp only; refine v6_low_bind hsrc_ok_eq ?_; rw [ite_eq_left hsok]
              refine v6_low_bind hus_ok ?_; rw [ite_eq_left hus]; exact v6_low_bind hop_ok rfl)
          | some prob =>
            obtain ⟨e, has, -⟩ := said
            exact v6_arrive_report_native s st hinv hlt hinv6 hcnt_pos now t ht ht_lt link p hdec_ok hends_eq (hsok ▸ hsrc_ok_eq)
              (hus ▸ hus_ok) hop_ok haddr has
        · exact hquiet_done hnone (recv6_not_ours fun to_us => hus (haddr_iff.mp to_us).2) (by
            unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_eq ?_)
            dsimp only; refine v6_low_bind hsrc_ok_eq ?_; rw [ite_eq_left hsok]
            refine v6_low_bind hus_ok ?_; rw [ite_eq_right hus])
      · exact hquiet_done hnone (recv6_not_ours fun to_us => hsok (haddr_iff.mp to_us).1) (by
          unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_eq ?_)
          dsimp only; refine v6_low_bind hsrc_ok_eq ?_; rw [ite_eq_right hsok])
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq, _⟩ := hdec_spec
    have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := by
      unfold ipv6Meaning at hmean; by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
      rw [ite_eq_right hneg] at hmean; cases hmean
    have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
    have hend_w : h.end.val = 40 + v6PacketPayloadLength (wire p.val) := hend_eq
    have hsrc_w : h.source.val = v6Src (wire p.val) := hsrc_eq
    have hdst_w : h.destination.val = v6Dst (wire p.val) := hdst_eq
    have hend_le : h.end.val ≤ p.length := by rw [hend_w]; simpa [wire_length] using hcond.2.1
    have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
        v6ValidJumboField (wire p.val) = none) := by
      intro hmj
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
          v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
          v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
      unfold ipv6Meaning ipv6Walk at hmean; rw [ite_eq_left hcond', ite_eq_left hmj'] at hmean
      by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length < 42
      · rw [ite_eq_left h42] at hmean; cases hmean
      · rw [ite_eq_right h42] at hmean
        by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length <
            48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
        · rw [ite_eq_left h48] at hmean; cases hmean
        · rw [ite_eq_right h48] at hmean; dsimp only at hmean
          cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
              true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
              (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
            (rw [hws] at hmean; cases hmean)
    have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
        .ok (match h.tail with
             | .Upper pr a => .upper pr.val a.val | .Ipsec pr a => .ipsec pr.val a.val
             | .NoNext a => .noNext a.val | .Fragment a => .fragmentData (a.val + 8)) := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      rw [ite_eq_left hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error _ =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t0 =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean; have ht0 : m.tail = t0 := by rw [← hmean]
        rw [← ht0, hmtail]; rfl
    have hends_ok : v6.ends (.Ok h) p = ok (some (h.source, h.destination)) := rfl
    obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec h.source)
    by_cases hsok : bsok = true
    · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (v6_for_us6_of_lt_1280 hinv (by omega) h.destination)
      by_cases hus : b_us = true
      · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          rw [← hostOf_with_mtu_addressed6 c 576#usize e4 e6 g4 g6 (wire p.val),
            addressed6_iff { c with mtu := 576#usize } e4 e6 g4 g6 hCfg576 (wire p.val),
            source6_eq _ hcond.1, destination6_eq _ hcond.1, ← hsrc_w, ← hdst_w]
          exact ⟨hsrc_ok_iff.mp hsok, by
            change ((!interfaceLocal6 _ || (hostOf c e4 e6 g4 g6).loopback) &&
                ((hostOf c e4 e6 g4 g6).own6 _ || (hostOf c e4 e6 g4 g6).groups6 _)) = true
            rw [← hus_val, hus]⟩
        cases answer with
        | some prob =>
          obtain ⟨e, has, -⟩ := said
          exact v6_arrive_report_native s st hinv hlt hinv6 hcnt_pos now t ht ht_lt link p hdec_ok hends_ok (hsok ▸ hsrc_ok_eq)
            (hus ▸ hus_ok) hop_ok haddr has
        | none =>
        cases htl : h.tail with
        | Fragment at_f =>
          obtain ⟨a, s', hgc⟩ := v6_gather_native_swept hHost hR4Eq hR6Eq hinv hlt hinv6 hunf hns htie plain4
            now t ht ht_lt link p h at_f hdec_ok htl h40p hcond.2.2 haddr hsrc_w hdst_w
          obtain ⟨eff, s1, q0, pre, heff_val, hpre, hinv1, hinv6_1, hbody⟩ := hgc.after_pre
          have hwalk := (decode_fragment_props c e4 e6 g4 g6 p h at_f hdec_ok htl).walk_eq
          have harr_ok : v6.arrive mem s now link p = ok (a, s') := by
            unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_ok ?_)
            dsimp only; refine v6_low_bind hsrc_ok_eq ?_; rw [ite_eq_left hsok]
            refine v6_low_bind hus_ok ?_; rw [ite_eq_left hus]
            refine v6_low_bind hop_ok ?_; dsimp only; rw [htl]; exact hgc.run
          rcases hbody with ⟨rfl, hs_eq, _, hst⟩ | ⟨rfl, _, hnow', hi, hst⟩ | ⟨rfl, _, hnow', q1, hst1, _, hrest⟩ |
              ⟨rfl, _, hnow', q1, hst1, _, hhd_d⟩
          · exact ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1,
                .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, q0, (by intro hr; cases hr),
                hst, rfl, rfl, rfl, Or.inl ⟨rfl, by rw [hs_eq]⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨by rw [hs_eq]; exact hinv1, hinv6_1⟩⟩⟩⟩
          · exact ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1, _, q0, (by intro hr; cases hr),
                hst, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hi, hinv6_1⟩⟩⟩⟩
          · refine ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1, _, q1, (by intro hr; cases hr),
                hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩⟩
            rcases hrest with ⟨hi, hi6⟩ | ⟨ag, qa, ev2, q2, hag, hsilent⟩
            · exact Or.inl ⟨hi, hi6⟩
            · exact Or.inr ⟨ag, qa, ev2, q2, hnow', hag, hsilent⟩
          · exact ⟨.Held, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1, _, q1, (by intro hr; cases hr),
                hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inr (Or.inr ⟨rfl, hnow', rfl, rfl, hhd_d⟩)⟩⟩
        | Upper _ _ | Ipsec _ _ | NoNext _ =>
          obtain ⟨a, h', hdel⟩ :=
            v6_deliver_native_of_lt_576 s st.q hinv hlt hcnt_pos now t htc link p h hdec_ok h40p hcond.2.2
              hend_le hend_w hsrc_w hdst_w hno_mj hcw_ok haddr (by simp [htl])
          have harr_ok : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
            unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_ok ?_)
            dsimp only; refine v6_low_bind hsrc_ok_eq ?_; rw [ite_eq_left hsok]
            refine v6_low_bind hus_ok ?_; rw [ite_eq_left hus]
            refine v6_low_bind hop_ok ?_; dsimp only; rw [htl]; exact v6_low_bind hdel.deliver_ok rfl
          rcases hdel.outcome with ⟨rfl, hh_eq, hrest, hacc58⟩ |
              ⟨s1, q0, preW, hsp, hpre_now, ev, q', hnr, hst, hbel, habv, hdwn, htm, hup, hinv', hqr'⟩
          · have hs_eq : { s with host := h' } = s := by cases s; cases hh_eq; rfl
            rw [hs_eq] at harr_ok
            exact ⟨.Done, s, harr_ok, trivial, Or.inl ⟨rfl, rfl, hrest, Or.inl hacc58⟩⟩
          · refine ⟨a, { s with host := h' }, harr_ok, by have hnh := hdel.not_held; cases a <;> simp at hnh ⊢,
              Or.inr ⟨s1, q0, preW.map IpEvolvedEv.normal, Or.inr ⟨.inr (.inr (.inl (no_fragment_for_host _ _ _ _ _ fun _ no => by rw [hcw_ok, htl] at no; simp at no))), preW, rfl, hsp⟩, hsp.inv, by rw [hsp.reasm_eq]; exact hinv6,
                ev, q', hnr, hst, hbel, habv, hdwn, ?_, ?_⟩⟩
            · rcases htm with ⟨htn, hnw, _⟩ | ⟨hts, hnw, _⟩
              · refine Or.inl ⟨htn, ?_⟩
                rcases hsp.clock_move with ⟨_, hs1_eq⟩ | ⟨hne, hcm⟩
                · exact hnw.trans hs1_eq.symm
                · exact UScalar.eq_of_val_eq ((hpre_now hne).trans hcm.symm)
              · exact Or.inr ⟨hts, hnw⟩
            cases a with
            | Done => exact Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6⟩⟩
            | Up u =>
              obtain ⟨u', hup_eq, hru, htr⟩ := hup
              exact Or.inr (Or.inl ⟨u, u', rfl, hup_eq, hru, htr, hinv', by rw [hqr']; exact hinv6⟩)
            | Held | Refused _ => exact False.elim hdel.not_held
      · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          intro ha
          rw [← hostOf_with_mtu_addressed6 c 576#usize e4 e6 g4 g6 (wire p.val),
            addressed6_iff { c with mtu := 576#usize } e4 e6 g4 g6 hCfg576 (wire p.val),
            destination6_eq _ hcond.1, ← hdst_w] at ha
          have h2 : ((!interfaceLocal6 (natBytes 16 h.destination.val) || (hostOf c e4 e6 g4 g6).loopback) &&
              ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 h.destination.val) ||
                (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 h.destination.val))) = true := ha.2
          rw [← hus_val, Bool.eq_false_iff.mpr hus] at h2; cases h2
        exact hquiet_done (.inr (.inl hna)) (recv6_not_ours hna) (by
          unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_ok ?_)
          dsimp only; refine v6_low_bind hsrc_ok_eq ?_; rw [ite_eq_left hsok]
          refine v6_low_bind hus_ok ?_; rw [ite_eq_right hus])
    · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
        intro ha
        rw [← hostOf_with_mtu_addressed6 c 576#usize e4 e6 g4 g6 (wire p.val),
          addressed6_iff { c with mtu := 576#usize } e4 e6 g4 g6 hCfg576 (wire p.val),
          source6_eq _ hcond.1, ← hsrc_w] at ha
        exact hsok (hsrc_ok_iff.mpr ha.1)
      exact hquiet_done (.inr (.inl hna)) (recv6_not_ours hna) (by
        unfold v6.arrive; refine v6_low_bind hdec_ok (v6_low_bind hends_ok ?_)
        dsimp only; refine v6_low_bind hsrc_ok_eq ?_; rw [ite_eq_right hsok])


end NativeArrivalLowMtuV6

end StackGlue.Poll

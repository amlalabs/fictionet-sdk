import IpLayer.Lemmas.V6.Arrive.V6Deliver
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Lemmas.V6.ProblemReport
import IpLayer.Top.Fragment.Refused
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.V6.Arrive.V6GatherCarried
import IpLayer.Lemmas.V6.Send.V6Parameter

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

This file: `v6_arrive_carried_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- When `v6.problem_of` names a Parameter Problem for a packet addressed to this host, `v6.arrive`
queues that report of the packet's error `e`, or finds its queue of messages full. -/
theorem v6_arrive_report_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    {dec : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error} {source destination : U128}
    (decoded : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok dec)
    (ends : v6.ends dec p = ok (some (source, destination))) (source_ok : v6.source_ok source = ok true)
    (for_us : v6.Host.for_us6 mem s.host destination = ok true)
    {prob : v6.Problem} (earned : v6.problem_of dec = ok (some prob))
    (long : 40 ≤ p.length) (version : v6Version (wire p.val) = 6) (to_us : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    {e : Ipv6Error} (has : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e)
    (small : prob.code.val ≤ 3) (report : e.report = .parameterProblem prob.code.val prob.pointer.val)
    (group2 : prob.group = true ↔ ∃ pos, e = .optionUnrecognized pos 2) :
    ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
      ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
        (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live) := by
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  -- From a host with room in its queue (`s.host` itself, or the settled one).
  have hpar_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State),
      IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
      hx.icmp.len.val < hx.icmp.count.val →
      s.host.now.val ≤ hx.now.val → hx.now.val ≤ t →
      ∃ h' ev q', (do
          let (now1, h1) ← Host.tick mem hx now
          let h2 ← v6.parameter mem h1 now1 link p prob
          ok (fictionet_core.layer.Arrival.Done, ({ s with host := h2, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) =
          (ok (fictionet_core.layer.Arrival.Done, { s with host := h' }) : Result (fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qx ev q' ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
        q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
    intro hx qx hinvx hroomx hge hle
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
    have hinv_eff := ipInv_with_now hinvx eff heff_ge (by rw [heff_val]; exact ht_lt)
    obtain ⟨h', hpar_ok, hcore', hpar_res⟩ :=
      v6_parameter_spec mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qx eff link p prob
        e hinv_eff rfl long version to_us has small report group2
    rcases hpar_res with ⟨owe, q', hstep_p, hinv'⟩ | ⟨_, hlen_eq⟩
    · have hnow' : h'.now.val = t := by rw [hcore'.now_eq]; exact heff_val
      have hq_fields : q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
        obtain ⟨_, hq'⟩ := hstep_p; rw [hq']; exact ⟨rfl, rfl⟩
      refine ⟨h', _, q', v6_step_bind htick (v6_step_bind hpar_ok rfl), hstep_p,
        rfl, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val], hnow', hinv', hq_fields.1, hq_fields.2⟩
    · exfalso; change hx.icmp.len.val = hx.icmp.count.val at hlen_eq; omega
  have harr_pre : ∀ (k : Result (fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)),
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
         ok (fictionet_core.layer.Arrival.Done, ({ s with host := h2, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) = k →
      v6.arrive mem s now link p = k := by
    intro k hk
    rw [← hk]
    unfold v6.arrive; refine v6_step_bind decoded (v6_step_bind ends ?_)
    dsimp only; refine v6_step_bind source_ok ?_; rw [v6_if_t rfl]
    refine v6_step_bind for_us ?_; rw [v6_if_t rfl]
    refine v6_step_bind earned ?_; rfl
  by_cases hfull : s.host.icmp.len >= s.host.icmp.count
  · obtain ⟨settled⟩ :=
      IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
    have hsettle := settled.run; have hft := settled.settled
    have hnnil := settled.none_dropped; have hncons := settled.now_eq
    have hinv0 := settled.inv
    have hcnt_eq : settled.ring.count = s.host.icmp.count := hft.count
    by_cases hfull1 : settled.ring.len >= settled.ring.count
    · -- Nothing was dropped: the queue is still full, and its head fits.
      have hds : settled.drops = [] := by
        have h1 := hft.len
        have h2 : settled.ring.count.val ≤ settled.ring.len.val := hfull1
        have h3 : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.len_le
        rw [hcnt_eq] at h2
        cases dropped : settled.drops with
        | nil => rfl
        | cons _ _ => simp only [dropped, List.length_cons] at h1; omega
      have hi' : settled.ring = s.host.icmp := hft.same hds
      have hn' : settled.clock = s.host.now := hnnil hds
      have harr_bail0 : v6.arrive mem s now link p =
          ok (.Done, { s with host := { s.host with icmp := settled.ring, now := settled.clock } }) := by
        apply harr_pre
        simp only [hfull, ↓reduceIte, hsettle, bind_ok]
        show (if settled.ring.len >= settled.ring.count then _ else _) = _
        simp only [hfull1, ↓reduceIte]
      have harr_bail : v6.arrive mem s now link p = ok (.Done, s) := by
        rw [harr_bail0, hi', hn']
      refine ⟨.Done, s, harr_bail, trivial, Or.inl ⟨rfl, rfl, ?_, Or.inr ⟨e, has⟩⟩⟩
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
          _ = t := htc.symm
      have hq0 := hft.stateEq
      obtain ⟨h', ev, q', hk, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', hqs'⟩ :=
        hpar_from { s.host with icmp := settled.ring, now := settled.clock } settled.state hinv0 hroom1 hn_ge hn_le
      have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
        apply harr_pre
        simp only [hfull, ↓reduceIte, hsettle, bind_ok]
        show (if settled.ring.len >= settled.ring.count then _ else _) = _
        simp only [hfull1, ↓reduceIte]
        exact hk
      exact ⟨.Done, { s with host := h' }, harr_par, trivial,
        Or.inr ⟨{ s with host := { s.host with icmp := settled.ring, now := settled.clock } }, settled.state, settled.drops.map (Whole.Ev.outTooBig t),
          Or.inr ⟨settled.drops, [],
              { pre_eq := (List.append_nil _).symm, ag_io := fun _ h => (by cases h), runs := hft.runs,
                state_eq := IpLayerFrontFitting.owedAged_of_owed hq0, inv := hinv0,
                host_only := ⟨_, rfl⟩, limit_last := rfl,
                none_dropped := (fun hd => by
                  rw [hft.same (by simpa using hd), hnnil (by simpa using hd)]),
                now_eq := fun hd => (hncons (by simpa using hd)).trans htc.symm }⟩,
          hinv0, by rw [hq0]; exact hinv6, by rw [hq0], ev, q', hstep_p, hbel, habv, hdwn, Or.inr ⟨htm, hnow'⟩,
          Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr', hq0]; exact hinv6, by rw [hqs', hq0]⟩⟩⟩⟩
  · have hroom : s.host.icmp.len.val < s.host.icmp.count.val := by
      have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := fun hc => hfull hc; omega
    obtain ⟨h', ev, q', hk, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', hqs'⟩ :=
      hpar_from s.host q hinv hroom (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _)
    have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
      apply harr_pre
      simp only [hfull, ↓reduceIte]
      exact hk
    exact ⟨.Done, { s with host := h' }, harr_par, trivial,
      Or.inr ⟨s, q, [], Or.inl (.refl ..), hinv, hinv6, rfl, ev, q', hstep_p, hbel, habv, hdwn,
        Or.inr ⟨htm, hnow'⟩,
        Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6, hqs'⟩⟩⟩⟩

/-- What `v6.ends` finds: the packet's addresses, or nothing when it has no IPv6 header. -/
theorem v6_ends_spec (p : Slice U8)
    (dec : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error)
    (decoded : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok dec) :
    v6.ends dec p ⦃ found => match found with
      | none => ¬ (40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6)
      | some (source, destination) => 40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6 ∧
          source.val = v6Src (wire p.val) ∧ destination.val = v6Dst (wire p.val) ⦄ := by
  cases dec with
  | Ok h =>
    have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
    rw [decoded, WP.spec_ok] at shown
    obtain ⟨-, long, -, version, -, source, destination, -⟩ := shown
    unfold v6.ends; rw [WP.spec_ok]
    exact ⟨long, version, source, destination⟩
  | Err refusal =>
    unfold v6.ends
    apply WP.spec_bind (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    intro fixed read
    cases fixed with
    | none =>
      simp only [WP.spec_ok]
      rintro ⟨long, version⟩
      rcases read with ⟨short, -⟩ | ⟨-, other⟩
      · have short : (wire p.val).length < 40 := short
        omega
      · exact other.2 version
    | some fixed =>
      have fields := Ipv6FixedFields.of read
      simp only [WP.spec_ok]
      exact ⟨fields.len_ge_40, fields.version_6, fields.source_eq, fields.destination_eq⟩

/-- Actual IPv6 arrival with stored fragment facts and a conditional live remainder:
- Non-ICMP transport packets NEVER bail out on `icmp.len >= icmp.count`!
- Only accepted ICMPv6 (`Accepted6 ... 58`) or malformed IPv6 (`Ipv6HasError`) can bail out when `0 < s.host.icmp.len.val` (Form 2 `controlOnly`).
- Fragments refine `Whole.Step.recv6` (early drops) or `Whole.Step.frag6` (+ optional `abandon`/`dropReasm6`/`completeReasm*`/`Held` with `V6HeldCarried`).
- Preserves `IpInv` and stored facts; the incoming live guard also preserves live admission. -/
theorem v6_arrive_carried_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
      ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
        (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live) := by
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  have hquiet_done :
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q →
      v6.arrive mem s now link p = ok (.Done, s) →
      ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
        ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
          (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live) := fun hstep harr =>
    ⟨.Done, s, harr, trivial, Or.inr ⟨s, q, [], Or.inl (.refl ..), hinv, hinv6, rfl,
      .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, hinv6, rfl⟩⟩⟩⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  obtain ⟨answer, hearned, said⟩ := ok_of_spec (problemOf_report c e4 e6 g4 g6 p dec hdec_ok)
  obtain ⟨found, hends_ok, hends⟩ := ok_of_spec (v6_ends_spec p dec hdec_ok)
  cases found with
  | none =>
    refine hquiet_done (recv6_silent (fun _ _ ha => absurd ⟨ha.1.1, ha.1.2.1⟩ hends)
      (fun _ fragment => absurd ⟨fragment.1.1, fragment.1.2.1⟩ hends)) ?_
    unfold v6.arrive; exact v6_step_bind hdec_ok (v6_step_bind hends_ok rfl)
  | some found =>
  obtain ⟨source, destination⟩ := found
  obtain ⟨h40w, hv6, hsrc, hdst⟩ := hends
  have h40p : 40 ≤ p.length := by simpa [wire_length] using h40w
  obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec source)
  obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s.host
    (by rw [hinv.cfgEq]) hinv.addr6 hinv.groups6Len hinv.groups6Take
    (fun g joined => (hinv.cfgOk.groups6_ok g joined).1) destination (hinv.none_taken6 _))
  have haddr_iff : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) ↔ bsok = true ∧ b_us = true := by
    rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val), source6_eq _ h40w, destination6_eq _ h40w, ← hsrc, ← hdst,
      ← hus_val, hsrc_ok_iff]
  have not_ours : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q := fun other =>
    recv6_silent (fun _ _ ha => other ha.2.1) (fun _ fragment => absurd fragment.2.1 other)
  by_cases hsok : bsok = true
  swap
  · refine hquiet_done (not_ours fun to_us => hsok (haddr_iff.mp to_us).1) ?_
    unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
    dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok]
  by_cases hus : b_us = true
  swap
  · refine hquiet_done (not_ours fun to_us => hus (haddr_iff.mp to_us).2) ?_
    unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
    dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
    refine v6_step_bind hus_ok ?_; rw [v6_if_f hus]
  have haddr := haddr_iff.mpr ⟨hsok, hus⟩
  cases answer with
  | some problem =>
    obtain ⟨e, has, small, report, group2, -⟩ := said
    exact v6_arrive_report_spec mem c e4 e6 g4 g6 s q hinv live hinv6 now t ht ht_lt link p hdec_ok hends_ok
      (hsok ▸ hsrc_ok_eq) (hus ▸ hus_ok) hearned h40p hv6 haddr has small report group2
  | none =>
  cases dec with
  | Err refusal =>
    have raw : match (generalizing := false) refusal with
        | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val
        | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C (wire p.val) err | none => False := by
      cases refusal <;> exact hdec_spec
    have silent : IpEffect.problemOfRefusal refusal = none :=
      Library.ok_inj ((IpEffect.problem_of_eq (.Err refusal)).symm.trans hearned)
    refine hquiet_done (recv6_silent
      (reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire p.val) refusal raw)
      fun position ⟨well, _, ⟨field, walk⟩, _⟩ =>
        (no_fragment_of_silent_refusal c e4 e6 g4 g6 (wire p.val) refusal raw silent well position field walk).elim) ?_
    unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
    dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
    refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]; exact v6_step_bind hearned rfl
  | Ok h =>
    have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
    rw [hdec_ok, WP.spec_ok] at shown
    obtain ⟨hcw_ok, -, hfitp, -, hlim_eq, hsrc_eq, hdst_eq, -⟩ := shown
    have hend_le : h.end.val ≤ p.length := by simpa [hlim_eq] using hfitp
    have hno_mj := (decode_walk_ok p h hdec_ok).no_missing_jumbo
    cases htl : h.tail with
    | Fragment at_f =>
      obtain ⟨a, s', hgc⟩ :=
        v6_gather_carried_spec mem c e4 e6 g4 g6 s q hinv live hinv6 hunf now t ht ht_lt link p h at_f hdec_ok htl h40p hv6 haddr
          hsrc_eq hdst_eq
      obtain ⟨s1, q0, pre, harr⟩ := hgc.arrival
      have hpre := harr.pre_ok; have hinv1 := harr.inv; have hinv6_1 := harr.table
      have hs4x := harr.sent4_eq; have hbody := harr.body
      have harr_ok : v6.arrive mem s now link p = ok (a, s') := by
        unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
        dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
        refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]
        refine v6_step_bind hearned ?_; dsimp only; rw [htl]; exact hgc.gather_ok
      rcases hbody with ⟨rfl, hs_eq, hst⟩ | ⟨rfl, state, hnow', hi, hst⟩ | hdone | hheld
      · subst hs_eq
        exact ⟨.Done, s', harr_ok, trivial,
          Or.inr ⟨s', q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, .recv6 (wire p.val) (link != .Unicast) .none, q0, hst,
            rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv1, hinv6_1, hs4x⟩⟩⟩⟩
      · exact ⟨.Done, s', harr_ok, trivial,
          Or.inr ⟨s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, _, q0, hst, rfl, rfl, rfl, Or.inr ⟨rfl, by rw [state]; exact hnow'⟩,
            Or.inl ⟨rfl, rfl, Or.inl ⟨hi, hinv6_1, hs4x⟩⟩⟩⟩
      · obtain rfl := hdone.done
        have hnow' := hdone.clock
        obtain ⟨q1, hst1, hrest⟩ := hdone.next
        refine ⟨.Done, s', harr_ok, trivial,
          Or.inr ⟨s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, _,
            q1, hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩⟩
        rcases hrest with ⟨hi, hi6, hs4''⟩ | ⟨ag, qa, ev2, q2, hag, hsilent⟩
        · exact Or.inl ⟨hi, hi6, hs4''.trans hs4x⟩
        · exact Or.inr ⟨ag, qa, ev2, q2, hnow', hag, hsilent.step, hsilent.below, hsilent.above, hsilent.up, hsilent.down,
            hsilent.time, hsilent.inv, hsilent.table, hsilent.sent4_eq.trans hs4x, hsilent.silent⟩
      · obtain rfl := hheld.held
        have hnow' := hheld.clock
        obtain ⟨q1, hst1, hhd_d, hs4'⟩ := hheld.next
        exact ⟨.Held, s', harr_ok, trivial,
          Or.inr ⟨s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, _,
            q1, hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩,
            Or.inr (Or.inr ⟨rfl, hnow', rfl, hhd_d, hs4'.trans hs4x⟩)⟩⟩
    | Upper _ _ | Ipsec _ _ | NoNext _ =>
      obtain ⟨a, h', hdel⟩ :=
        v6_deliver_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos now t htc link p h hdec_ok h40p hv6
          hend_le hlim_eq hsrc_eq hdst_eq hno_mj hcw_ok haddr (by simp [htl])
      have hdel_ok := hdel.deliver_ok
      have ha_ok := hdel.not_held
      have hres := hdel.outcome
      have harr_ok : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
        unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
        dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
        refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]
        refine v6_step_bind hearned ?_; dsimp only; rw [htl]; exact v6_step_bind hdel_ok rfl
      rcases hres with ⟨rfl, rfl, hrest, hacc58⟩ |
          ⟨s1, q0, pre, hsp, hnow0, ev, q', hst, hbel, habv, hdwn, htm, hup, hinv', hqr', hs4', _⟩
      · exact ⟨.Done, s, harr_ok, trivial, Or.inl ⟨rfl, rfl, hrest, Or.inl hacc58⟩⟩
      · obtain ⟨ds, ag, hdrops⟩ := hsp
        have hq0 := hdrops.state_eq
        refine ⟨a, { s with host := h' }, harr_ok, by cases a <;> simp at ha_ok ⊢,
          Or.inr ⟨s1, q0, pre, Or.inr ⟨ds, ag, hdrops⟩,
            hdrops.inv, by rw [hq0]; exact hinv6, by rw [hq0], ev, q', hst, hbel, habv, hdwn, ?_, ?_⟩⟩
        · rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
          · refine Or.inl ⟨htn, ?_⟩
            by_cases hp : pre = []
            · show h'.now = s1.host.now; rw [hnw, hdrops.none_dropped hp]
            · exact UScalar.eq_of_val_eq ((hnow0 hp).trans (hdrops.now_eq hp).symm)
          · exact Or.inr ⟨hts, hnw⟩
        cases a with
        | Done => exact Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6, hs4'⟩⟩
        | Up u =>
          obtain ⟨u', hup_eq, hru, htr⟩ := hup
          exact Or.inr (Or.inl ⟨u, u', rfl, hup_eq, hru, htr, hinv', by rw [hqr']; exact hinv6, hs4'⟩)
        | Held | Refused _ => exact False.elim ha_ok

/-- When `ipv6.decode` rejects a packet with `Error.OptionLimit`, `v6.arrive`
silently discards it and leaves the IP layer state unchanged (`ok (.Done, s)`). -/
theorem v6_arrive_optionLimit_done
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (pos : Usize)
    (hdec_ok : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Err (.OptionLimit pos))) :
    v6.arrive mem s now link p = ok (.Done, s) := by
  obtain ⟨ofix, hfix_ok, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  have hends_eq : v6.ends (.Err (.OptionLimit pos)) p =
      ok (ofix.map fun f => (f.source, f.destination)) := by
    unfold v6.ends; exact v6_step_bind hfix_ok (by cases ofix <;> rfl)
  unfold v6.arrive
  refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
  cases ofix with
  | none => rfl
  | some fixed =>
    dsimp only
    obtain ⟨bsok, hsrc_ok_eq, _⟩ := ok_of_spec (source_ok_spec fixed.source)
    refine v6_step_bind hsrc_ok_eq ?_
    cases bsok with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      obtain ⟨b_us, hus_ok, _⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s.host
        (by rw [hinv.cfgEq]) hinv.addr6 hinv.groups6Len hinv.groups6Take
        (fun g joined => (hinv.cfgOk.groups6_ok g joined).1) fixed.destination (hinv.none_taken6 _))
      refine v6_step_bind hus_ok ?_
      cases b_us with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        have hop_ok : v6.problem_of (.Err (.OptionLimit pos)) = ok none :=
          IpEffect.problem_of_eq (.Err (.OptionLimit pos))
        exact v6_step_bind hop_ok rfl

end IpLayerV6

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v6_arrive_moves (laws : MemLaws mem) {link : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {out} (ran : v6.arrive mem ip now link p = ok out) : IpMoves mem now ip out.2 := by
  walk ran out
  unfold v6.arrive
  answer_steps
  all_goals first
    | exact .refl _
    | exact fun _ ran => v6_gather_moves laws ran
    | (rename_i ran; exact .of_host (v6_deliver_moves ran) rfl)
    | (rename_i ran _; exact .of_host (host_settle_owed_moves ran) rfl)
    | (rename_i settled _ _ _ tick _ ran
       exact .of_host ((host_settle_owed_moves settled).trans
        (host_tick_then tick (.of_owed (v6_parameter_owed ..) ran))) rfl)
    | (rename_i tick _ ran
       exact .of_host (host_tick_then tick (.of_owed (v6_parameter_owed ..) ran)) rfl)

end IpLayerMoves

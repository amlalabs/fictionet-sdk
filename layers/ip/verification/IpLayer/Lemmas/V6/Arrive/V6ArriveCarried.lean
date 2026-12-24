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
  cases dec with
  | Err refusal =>
    have hraw : match (generalizing := false) refusal with
        | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val
        | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C (wire p.val) err | none => False := by
      cases refusal <;> exact hdec_spec
    have hstep_quiet (whole : ∀ position, ¬ Frag6Input (hostOf c e4 e6 g4 g6) (wire p.val) position) :
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
      recv6_silent (reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire p.val) refusal hraw)
        fun position fragment => (whole position fragment).elim
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    have hends_eq : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
      unfold v6.ends; exact v6_step_bind hfix_ok (by cases ofix <;> rfl)
    cases ofix with
    | none =>
      exact hquiet_done (hstep_quiet fun position fragment => by
        obtain ⟨⟨long, version, _⟩, _⟩ := fragment
        rcases hfix_spec with ⟨short, _⟩ | ⟨_, _, other⟩
        · exact Nat.not_lt.mpr long short
        · exact other version) (by unfold v6.arrive; exact v6_step_bind hdec_ok (v6_step_bind hends_eq rfl))
    | some fixed =>
      have hfx := Ipv6FixedFields.of hfix_spec
      have h40w := hfx.len_ge_40; have hv6 := hfx.version_6; have hfsrc := hfx.source_eq
      have hfdst := hfx.destination_eq
      have h40p : 40 ≤ p.length := by simpa [wire_length] using h40w
      obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec fixed.source)
      by_cases hsok : bsok = true
      · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s.host
          (by rw [hinv.cfgEq]) hinv.addr6 hinv.groups6Len hinv.groups6Take
          (fun g joined => (hinv.cfgOk.groups6_ok g joined).1) fixed.destination (hinv.none_taken6 _))
        by_cases hus : b_us = true
        · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
            have h40w' : 40 ≤ (wire p.val).length := h40w
            have hfsrc' : fixed.source.val = v6Src (wire p.val) := hfsrc
            have hfdst' : fixed.destination.val = v6Dst (wire p.val) := hfdst
            rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val)]
            rw [source6_eq _ h40w', destination6_eq _ h40w', ← hfsrc', ← hfdst']
            exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
          have hpo_spec : ∃ op, op = IpEffect.problemOf refusal ∧ v6.problem_of refusal = ok op ∧
              match op with
              | none => ∀ err, Ipv6Walk.spec6 refusal = some err → err = .truncated ∨ err = .badVersion ∨
                  (∃ at_, err = .ipsecMalformed at_) ∨ ∀ group, err.AllowedReport group .silent
              | some prob =>
                ∃ err, Ipv6Walk.spec6 refusal = some err ∧
                  prob.code.val ≤ 3 ∧
                  err.report = .parameterProblem prob.code.val prob.pointer.val ∧
                  (prob.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :=
            ⟨_, rfl, IpEffect.problem_of_eq refusal, problemOf_report refusal⟩
          obtain ⟨op, hop_eq, hop_ok, hop_spec⟩ := hpo_spec
          cases op with
          | none =>
            exact hquiet_done (hstep_quiet fun position ⟨well, _, ⟨field, walk⟩, _⟩ =>
              no_fragment_of_silent_refusal c e4 e6 g4 g6 (wire p.val) refusal hraw hop_eq.symm well position field walk) (by
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]; exact v6_step_bind hop_ok rfl)
          | some prob =>
            obtain ⟨err, hspec_eq, hcle, hrep_eq, hgrp_iff⟩ := hop_spec
            have herr_c : Ipv6HasError Ipv6Walk.C (wire p.val) err := by
              cases refusal with
              | OptionLimit _ => simp [Ipv6Walk.spec6] at hspec_eq
              | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
              | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
              | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
              | IpsecMalformed _ | JumboMalformed _ =>
                simp only [Ipv6Walk.spec6, Option.some.injEq] at hspec_eq
                subst hspec_eq; exact hdec_spec
            have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err :=
              (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) err).mpr herr_c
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
                  err hinv_eff rfl h40p hv6 haddr herr_host hcle hrep_eq hgrp_iff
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
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]
              refine v6_step_bind hop_ok ?_; rfl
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
                refine ⟨.Done, s, harr_bail, trivial, Or.inl ⟨rfl, rfl, ?_, Or.inr ⟨err, herr_host⟩⟩⟩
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
        · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := fun ha => by
            rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val), destination6_eq _ (show 40 ≤ (wire p.val).length from h40w),
              ← show fixed.destination.val = v6Dst (wire p.val) from hfdst] at ha
            exact hus (hus_val.trans ha.2)
          exact hquiet_done (hstep_quiet fun _ fragment => hna fragment.2.1) (by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
      · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := fun ha => by
          rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val), source6_eq _ (show 40 ≤ (wire p.val).length from h40w),
            ← show fixed.source.val = v6Src (wire p.val) from hfsrc] at ha
          exact hsok (hsrc_ok_iff.mpr ha.1)
        exact hquiet_done (hstep_quiet fun _ fragment => hna fragment.2.1) (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq, _⟩ := hdec_spec
    have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := by
      unfold ipv6Meaning at hmean
      by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
      rw [v6_if_f hneg] at hmean; cases hmean
    have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
    have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := hcond.2.1
    have hlim_eq : h.end.val = limit6 (wire p.val) := hend_eq
    have hend_le : h.end.val ≤ p.length := by rw [hlim_eq]; simpa [wire_length] using hfitp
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
      unfold ipv6Meaning ipv6Walk at hmean
      rw [v6_if_t hcond', v6_if_t hmj'] at hmean
      by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length < 42
      · rw [v6_if_t h42] at hmean; cases hmean
      · rw [v6_if_f h42] at hmean
        by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length <
            48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
        · rw [v6_if_t h48] at hmean; cases hmean
        · rw [v6_if_f h48] at hmean; dsimp only at hmean
          cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
              true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
              (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
            (rw [hws] at hmean; cases hmean)
    have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
        .ok (match h.tail with
             | .Upper pr a => .upper pr.val a.val
             | .Ipsec pr a => .ipsec pr.val a.val
             | .NoNext a => .noNext a.val
             | .Fragment a => .fragmentData (a.val + 8)) := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      rw [v6_if_t hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error _ =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t0 =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean
        have ht0 : m.tail = t0 := by rw [← hmean]
        rw [← ht0, hmtail]; rfl
    have hends_ok : v6.ends (.Ok h) p = ok (some (h.source, h.destination)) := rfl
    obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec h.source)
    by_cases hsok : bsok = true
    · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s.host
          (by rw [hinv.cfgEq]) hinv.addr6 hinv.groups6Len hinv.groups6Take
          (fun g joined => (hinv.cfgOk.groups6_ok g joined).1) h.destination (hinv.none_taken6 _))
      by_cases hus : b_us = true
      · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          have h40w' : 40 ≤ (wire p.val).length := hcond.1
          have hsrc' : h.source.val = v6Src (wire p.val) := hsrc_eq
          have hdst' : h.destination.val = v6Dst (wire p.val) := hdst_eq
          rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val)]
          rw [source6_eq _ h40w', destination6_eq _ h40w', ← hsrc', ← hdst']
          exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
        cases htl : h.tail with
        | Fragment at_f =>
          obtain ⟨a, s', hgc⟩ :=
            v6_gather_carried_spec mem c e4 e6 g4 g6 s q hinv live hinv6 hunf now t ht ht_lt link p h at_f hdec_ok htl h40p hcond.2.2 haddr
              hsrc_eq hdst_eq
          obtain ⟨s1, q0, pre, harr⟩ := hgc.arrival
          have hpre := harr.pre_ok; have hinv1 := harr.inv; have hinv6_1 := harr.table
          have hs4x := harr.sent4_eq; have hbody := harr.body
          have harr_ok : v6.arrive mem s now link p = ok (a, s') := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact hgc.gather_ok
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
            v6_deliver_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos now t htc link p h hdec_ok h40p hcond.2.2
              hend_le hlim_eq hsrc_eq hdst_eq hno_mj hcw_ok haddr (by simp [htl])
          have hdel_ok := hdel.deliver_ok
          have ha_ok := hdel.not_held
          have hres := hdel.outcome
          have harr_ok : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact v6_step_bind hdel_ok rfl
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
      · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val)] at ha
          have hdst' : h.destination.val = v6Dst (wire p.val) := hdst_eq
          rw [destination6_eq _ hcond.1, ← hdst'] at ha
          have := ha.2; rw [← hus_val, Bool.eq_false_iff.mpr hus] at this; cases this
        have hstep_na : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
          recv6_silent (fun _ _ ha => (hna ha.2.1).elim) fun _ fragment => (hna fragment.2.1).elim
        exact hquiet_done hstep_na (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
          refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
    · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
        intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val)] at ha
        have hsrc' : h.source.val = v6Src (wire p.val) := hsrc_eq
        rw [source6_eq _ hcond.1, ← hsrc'] at ha
        exact hsok (hsrc_ok_iff.mpr ha.1)
      have hstep_na : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
        recv6_silent (fun _ _ ha => (hna ha.2.1).elim) fun _ fragment => (hna fragment.2.1).elim
      exact hquiet_done hstep_na (by
        unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
        dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])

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
        have hop_ok : v6.problem_of (.OptionLimit pos) = ok none := IpEffect.problem_of_eq (.OptionLimit pos)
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

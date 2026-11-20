import DhcpClientAck

/-! # A received message, in a state with room

Step 2 of the receive path, the input step:

* `answer_spec`: in REQUESTING, REBOOTING, RENEWING and REBINDING,
  `answer` is the `nak`, `ack` or `discard` case of `ClientInputStep`
  (RFC 2131 sections 3.1, 3.2 and 4.4.5). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8} {c : DhcpEngineSpec.ClientConfig}
  {E : Type} {einst : Entropy E} {e : E} {r : DhcpEngineSpec.Entropy}

/-- A new scratch buffer of the same length changes nothing the spec sees. -/
theorem related_scratch {msg : Received B → DhcpEngineSpec.Message} {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (sc : alloc.vec.Vec U8)
    (hl : sc.val.length = s.scratch.val.length) : Related msg c { s with scratch := sc } a := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  exact ⟨h.fixed.withScratch sc hl, h.rows, xs, hq, by simp [view, offers]⟩

theorem inv_scratch {msg : Received B → DhcpEngineSpec.Message} {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (hi : Inv msg c s a) (sc : alloc.vec.Vec U8) :
    Inv msg c { s with scratch := sc } a :=
  ⟨hi.within, hi.started, hi.requested, hi.charge, hi.facts, hi.chosen, hi.ahead, hi.candidate⟩

/-- The spec's test of a reply in a phase with an outstanding request. -/
theorem actionable_request {a : DhcpEngineSpec.ClientState} {M : DhcpEngineSpec.Message}
    (hp : a.phase = .requesting ∨ a.phase = .rebooting ∨ a.phase = .renewing ∨
      a.phase = .rebinding)
    (hm : DhcpEngineSpec.replyMatches c a M = true) :
    DhcpEngineSpec.actionable c a M =
      (if a.candidate.isSome then M.msgType == .nak
       else M.msgType == .nak ||
         (DhcpEngineSpec.ackFor a M && (DhcpEngineSpec.leaseFrom a.requestAt M).isSome)) := by
  unfold DhcpEngineSpec.actionable
  rcases hp with hp | hp | hp | hp <;> simp [hm, hp]

/-- `answer`: a DHCPNAK is `nakClient`; a DHCPACK while no candidate
waits, for the outstanding request, with a lease, is `acceptAck`; every
other reply is discarded (RFC 2131 sections 3.1, 3.2 and 4.4.5). -/
theorem answer_spec (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    (he : EntropyRel einst e r) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related (msgOf bytes) c s a) (hi : Inv (msgOf bytes) c s a)
    (hroom : DhcpEngineSpec.ClientOutputRoom c a) (m : Received B) (hd : Decoded bytes m)
    (hr : Reads s bytes m)
    (hp : a.phase = .requesting ∨ a.phase = .rebooting ∨ a.phase = .renewing ∨
      a.phase = .rebinding)
    (hm : DhcpEngineSpec.replyMatches c a (msgOf bytes m) = true) :
    ∃ s', Client.answer inst cl einst s e m = ok s' ∧
      ∃ a', DhcpEngineSpec.ClientInputStep c r a (msgOf bytes m) a' ∧
        Related (msgOf bytes) c s' a' ∧ Frame (msgOf bytes) c s s' := by
  have hact := actionable_request hp hm
  have hty := msgOf_type hd
  have hns : a.phase ≠ .selecting := by rcases hp with hp | hp | hp | hp <;> rw [hp] <;> decide
  have hni : a.phase ≠ .informing := by rcases hp with hp | hp | hp | hp <;> rw [hp] <;> decide
  have hlt : a.outputs.length < c.outputCapacity := by
    unfold DhcpEngineSpec.ClientOutputRoom at hroom
    omega
  unfold Client.answer
  cases hk : m.reading.kind with
  | Nak =>
    obtain ⟨s', hs', hr', hfr⟩ := nak_spec (inst := inst) (cl := cl) he h hi.within hlt
    have hnak : (msgOf bytes m).msgType = .nak := by rw [hty, hk]; rfl
    refine ⟨s', by simpa using hs', _, .nak a _ ?_ hns hni hnak, hr', hfr⟩
    rw [hact, hnak]
    split <;> simp
  | Ack =>
    have hack : (msgOf bytes m).msgType = .ack := by rw [hty, hk]; rfl
    cases hc : s.candidate with
    | some x =>
      have hs : ({ s with candidate := some x } : Client B OFFERS OUT) = s := by rw [← hc]
      have hac : a.candidate.isSome = true := by
        obtain ⟨xs, -, rfl⟩ := h.queue
        simp [view, hc]
      refine ⟨s, by simp [hs], a, .discard a _ (by rw [hact]; simp [hac, hack]), h, Frame.refl s⟩
    | none =>
      have hs : ({ s with candidate := none } : Client B OFFERS OUT) = s := by rw [← hc]
      have hac : a.candidate = none := by
        obtain ⟨xs, -, rfl⟩ := h.queue
        simp [view, hc]
      have h0 : Related (msgOf bytes) c { s with candidate := none } a := by rw [hs]; exact h
      have hi0 : Inv (msgOf bytes) c { s with candidate := none } a := by rw [hs]; exact hi
      have hr0 : Reads { s with candidate := none } bytes m := by rw [hs]; exact hr
      obtain ⟨f, sc, hfc, hl, hfa⟩ := facts_spec (cl := cl) hb _ m h0.fixed.scratch hd hr0
      have h1 := related_scratch h0 sc hl
      have hi1 := inv_scratch hi0 sc
      have hy := msgOf_yiaddr hd
      have hackfor := ack_for_spec (inst := inst) (cl := cl) h1 hi1 (msgOf bytes m)
        m.reading.header.yiaddr f.server_id hack hy hfa.server.symm
      have hfr0 : Frame (msgOf bytes) c s { { s with candidate := none } with scratch := sc } :=
        Frame.of_eq rfl rfl (Or.inl (by simp))
      cases hA : DhcpEngineSpec.ackFor a (msgOf bytes m) with
      | false =>
        refine ⟨_, by simp [hfc, hackfor, hA], a,
          .discard a _ (by rw [hact]; simp [hac, hack, hA]), h1, hfr0⟩
      | true =>
        have hreq : s.request_at.val = a.requestAt := by
          obtain ⟨xs, -, rfl⟩ := h.queue
          rfl
        obtain ⟨t, ht, htv⟩ := times_spec (inst := inst) (cl := cl)
          { { s with candidate := none } with scratch := sc } m.reading.header.yiaddr f
          (msgOf bytes m) hfa hy (by have := Inv.request_at h hi; simpa using this)
        simp only at htv
        rw [hreq] at htv
        cases t with
        | none =>
          have hnl : DhcpEngineSpec.leaseFrom a.requestAt (msgOf bytes m) = none := by
            cases hL : DhcpEngineSpec.leaseFrom a.requestAt (msgOf bytes m) with
            | none => rfl
            | some _ => rw [hL] at htv; cases htv
          refine ⟨_, by simp [hfc, hackfor, hA, ht], a,
            .discard a _ (by rw [hact]; simp [hac, hack, hA, hnl]), h1, hfr0⟩
        | some T =>
          obtain ⟨l, hL, htl⟩ : ∃ l, DhcpEngineSpec.leaseFrom a.requestAt (msgOf bytes m) = some l ∧
              timesOf T = leaseTimes l := by
            cases hL : DhcpEngineSpec.leaseFrom a.requestAt (msgOf bytes m) with
            | none => rw [hL] at htv; cases htv
            | some l => rw [hL] at htv; exact ⟨l, rfl, by simpa using htv⟩
          have hw1 : Within a := hi.within
          obtain ⟨s', hs', hr', hfr⟩ := accept_ack_spec (inst := inst) (cl := cl) hb hf he h1 hw1
            (by unfold DhcpEngineSpec.ClientOutputRoom at hroom; omega) m hd
            ((hr0.scratch sc hl)) f hfa T l htl
            (by rw [leaseFrom_origin hL]; simp [hreq])
          refine ⟨s', by simp [hfc, hackfor, hA, ht, hs'], _,
            .ack a _ l (by rw [hact]; simp [hac, hack, hA, hL]) hns hni hack hL, hr',
            hfr0.trans hfr⟩
  | Discover | Offer | Request | Decline | Release | Inform =>
    refine ⟨s, rfl, a, .discard a _ ?_, h, Frame.refl s⟩
    rw [hact]
    split <;> simp [hty, hk, DhcpDecode.typeOf, DhcpEngineSpec.ackFor]

/-- `input`, in a state with room: one `ClientInputStep` of the message the
payload is. The transaction and the client identity come first
(`replyMatches`); the phase then decides whether an OFFER is collected,
an INFORM's ACK applied, or a request answered; everything else is
discarded with the spec state unchanged (RFC 2131 sections 3.1, 3.2,
4.4.1, 4.4.3 and 4.4.5, RFC 6842 section 3). -/
theorem input_spec (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    (he : EntropyRel einst e r) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related (msgOf bytes) c s a) (hi : Inv (msgOf bytes) c s a)
    (hroom : DhcpEngineSpec.ClientRoom c a) (m : Received B) (hd : Decoded bytes m) :
    ∃ s', Client.input inst cl einst s e m = ok s' ∧
      ∃ a', DhcpEngineSpec.ClientInputStep c r a (msgOf bytes m) a' ∧
        Related (msgOf bytes) c s' a' ∧ Frame (msgOf bytes) c s s' := by
  obtain ⟨xs, hq, ha⟩ := h.queue
  have hxid : a.xid = w32 s.xid := by rw [ha]; rfl
  have hphase : a.phase = phase s.phase := by rw [ha]; rfl
  have hrm : DhcpEngineSpec.replyMatches c a (msgOf bytes m) =
      (decide (m.reading.header.xid = s.xid) && identity c (msgOf bytes m)) := by
    rw [replyMatches_identity, hxid, xid_test hd]
  have hty := msgOf_type hd
  have hlt : a.outputs.length < c.outputCapacity := by
    have := hroom.1
    unfold DhcpEngineSpec.ClientOutputRoom at this
    omega
  by_cases hx : m.reading.header.xid = s.xid
  swap
  · refine ⟨s, by unfold Client.input; simp [hx], a, .discard a _ ?_, h, Frame.refl s⟩
    unfold DhcpEngineSpec.actionable
    rw [hrm]
    simp [hx]
  obtain ⟨idx, sc, hbuild, hid, hl, hr1⟩ := identified_after_build (cl := cl) hb s h.fixed m hd
  have h1 : Related (msgOf bytes) c { s with index := idx, scratch := sc } a := by
    refine ⟨h.fixed.withScratch sc hl, h.rows, xs, hq, ?_⟩
    rw [ha]
    simp [view, offers]
  have hi1 : Inv (msgOf bytes) c { s with index := idx, scratch := sc } a :=
    ⟨hi.within, hi.started, hi.requested, hi.charge, hi.facts, hi.chosen, hi.ahead, hi.candidate⟩
  have hfr1 : Frame (msgOf bytes) c s { s with index := idx, scratch := sc } :=
    Frame.of_eq rfl rfl (Or.inl rfl)
  -- `replyMatches` fails on the identity: discarded.
  cases hI : identity c (msgOf bytes m)
  · refine ⟨_, by unfold Client.input; simp [hx, hb m.payload, hbuild, hid, hI], a, .discard a _ ?_, h1, hfr1⟩
    unfold DhcpEngineSpec.actionable
    rw [hrm]
    simp [hI]
  have hrm' : DhcpEngineSpec.replyMatches c a (msgOf bytes m) = true := by
    rw [hrm]; simp [hx, hI]
  have hcp := hi.candidate
  -- Phases without a transaction or a candidate discard every reply.
  have quiet : a.phase ≠ .selecting → a.phase ≠ .informing → a.phase ≠ .requesting →
      a.phase ≠ .rebooting → a.phase ≠ .renewing → a.phase ≠ .rebinding →
      DhcpEngineSpec.actionable c a (msgOf bytes m) = false := by
    intro h1 h2 h3 h4 h5 h6
    have hc : a.candidate.isSome = false := by
      cases hcs : a.candidate.isSome
      · rfl
      · rcases hcp hcs with h' | h'
        · exact absurd h' h3
        · exact absurd h' h4
    unfold DhcpEngineSpec.actionable
    simp [hrm', h1, h2, h3, h4, h5, h6, hc]
  have hgo : Client.input inst cl einst s e m = (match s.phase with
      | Phase.Init => ok { s with index := idx, scratch := sc }
      | Phase.InitReboot => ok { s with index := idx, scratch := sc }
      | Phase.Selecting =>
        match m.reading.kind with
        | fictionet_proto_dhcp.dhcp.MessageType.Offer =>
          if DhcpEngineSpec.hostAddress (w32 m.reading.header.yiaddr)
          then do
            let (o, self2) ← Client.word inst cl { s with index := idx, scratch := sc } m 54#u8
            match o with
            | none => ok self2
            | some s1 =>
              let (lease, self3) ← Client.duration_option inst cl self2 m 51#u8
              let (acceptable, self4) ← Client.acceptable inst cl self3 m s1 lease
              Client.collect inst cl self4 m s1 acceptable
          else ok { s with index := idx, scratch := sc }
        | _ => ok { s with index := idx, scratch := sc }
      | Phase.Requesting => Client.answer inst cl einst { s with index := idx, scratch := sc } e m
      | Phase.Bound => ok { s with index := idx, scratch := sc }
      | Phase.Renewing => Client.answer inst cl einst { s with index := idx, scratch := sc } e m
      | Phase.Rebinding => Client.answer inst cl einst { s with index := idx, scratch := sc } e m
      | Phase.Rebooting => Client.answer inst cl einst { s with index := idx, scratch := sc } e m
      | Phase.Informing =>
        match m.reading.kind with
        | fictionet_proto_dhcp.dhcp.MessageType.Ack =>
          Client.inform_ack inst cl { s with index := idx, scratch := sc } m
        | _ => ok { s with index := idx, scratch := sc }
      | Phase.Informed => ok { s with index := idx, scratch := sc }
      | Phase.Stopped => ok { s with index := idx, scratch := sc }) := by
    unfold Client.input
    simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hb m.payload, bind_ok, hbuild, bind_ok, hid]
    simp only [hI, bind_ok, host_address_spec]
    cases s.phase <;> try rfl
    all_goals cases m.reading.kind <;> rfl
  rw [hgo]
  clear hgo
  cases hps : s.phase
  all_goals rw [hps] at hphase h1 hi1 hfr1 hr1
  case Init | InitReboot | Bound | Informed | Stopped =>
    refine ⟨_, rfl, a, .discard a _ (quiet ?_ ?_ ?_ ?_ ?_ ?_), h1, hfr1⟩ <;>
      rw [hphase] <;> decide
  case Requesting | Rebooting | Renewing | Rebinding =>
    obtain ⟨s', hs', a', hstep, hr', hfr⟩ := answer_spec (inst := inst) (cl := cl) hb hf he h1 hi1
      hroom.1 m hd hr1 (by rw [hphase]; decide) hrm'
    exact ⟨s', hs', a', hstep, hr', hfr1.trans hfr⟩
  case Informing =>
    cases hk : m.reading.kind
    case Ack =>
      have hack : (msgOf bytes m).msgType = .ack := by rw [hty, hk]; rfl
      obtain ⟨s', hs', hr', hfr⟩ := inform_ack_spec (cl := cl) hb hf h1
        (by have := hroom.1; unfold DhcpEngineSpec.ClientOutputRoom at this; omega) m hd hr1
      refine ⟨s', hs', _, .inform a _ ?_ hphase, hr', hfr1.trans hfr⟩
      unfold DhcpEngineSpec.actionable
      simp [hrm', hphase, hack, phase]
    all_goals
      refine ⟨_, rfl, a, .discard a _ ?_, h1, hfr1⟩
      unfold DhcpEngineSpec.actionable
      simp [hrm', hphase, hty, hk, DhcpDecode.typeOf, phase]
  case Selecting =>
    have hsel : DhcpEngineSpec.actionable c a (msgOf bytes m) =
        ((msgOf bytes m).msgType == .offer && (msgOf bytes m).serverId.isSome &&
          DhcpEngineSpec.hostAddress (msgOf bytes m).yiaddr) := by
      unfold DhcpEngineSpec.actionable
      simp [hrm', hphase, phase]
    cases hk : m.reading.kind
    case Offer =>
      have hoffer : (msgOf bytes m).msgType = .offer := by rw [hty, hk]; rfl
      have hy := msgOf_yiaddr hd
      by_cases hy0 : DhcpEngineSpec.hostAddress (w32 m.reading.header.yiaddr) = false
      · refine ⟨_, by simp [hy0], a, .discard a _ ?_, h1, hfr1⟩
        rw [hsel, hy, hy0]
        simp
      have hy1 : DhcpEngineSpec.hostAddress (w32 m.reading.header.yiaddr) = true := by
        simpa using hy0
      obtain ⟨w, sc2, hw, hl2, hwv⟩ := word_spec (cl := cl) hb _ m 54#u8 hr1
      have hsid : (msgOf bytes m).serverId = w.map w32 := by
        rw [hwv, msgOf_serverId hd, ← wireOf_opts, addrOpt_wordOf _ _ (by decide)]
        rfl
      have hy0' : DhcpEngineSpec.hostAddress (msgOf bytes m).yiaddr = true := by
        rw [hy]
        exact hy1
      have h2 := related_scratch h1 sc2 hl2
      have hr2 := hr1.scratch sc2 hl2
      cases w with
      | none =>
        refine ⟨_, by simp [hy1, hw], a, .discard a _ ?_, h2,
          hfr1.trans (Frame.of_eq rfl rfl (Or.inl rfl))⟩
        rw [hsel, hsid]
        simp
      | some srv =>
        obtain ⟨d, sc3, hdo, hl3, hdv⟩ := duration_option_msg (cl := cl) hb _ m 51#u8 hr2
          (by decide)
        have hlease : d.map dur = (msgOf bytes m).leaseTime := by
          rw [hdv, (msgOf_durations hd).1]
          rfl
        have hr3 := hr2.scratch sc3 hl3
        obtain ⟨sc4, hac, hl4⟩ := acceptable_spec (cl := cl) hb _ (h2.fixed.withScratch sc3 hl3)
          m hd hr3 srv (by rw [hsid]; rfl) d hlease
        have h4 := related_scratch (related_scratch h2 sc3 hl3) sc4 hl4
        have hcap : s.offer_count.val < OFFERS.val := by
          have h' := hroom.2
          rcases h' with h' | h'
          · exact absurd hphase h'
          rw [ha] at h'
          simp only [view, List.length_map] at h'
          rw [offers_length h.rows, h.fixed.config.offerCapacity] at h'
          simpa using h'
        obtain ⟨s', hs', hr', hra, hch, hfacts⟩ := collect_spec (inst := inst) (cl := cl) h4
          hi.within.1 hcap m srv (DhcpEngineSpec.acceptableOffer c (msgOf bytes m))
        refine ⟨s', by simp [hy1, hw, hdo, hac, hs'], _, .offer a _ ?_ hphase, hr', ?_⟩
        · rw [hsel, hsid]
          simp [hoffer, hy0']
        · refine ⟨hra, fun hf0 => hfacts (hfr1.facts hf0)
            (offer_fact hd (by rw [hsid]; rfl) rfl), fun hc0 => ?_⟩
          intro o ho
          rw [hch] at ho
          exact hc0 o ho
    all_goals
      refine ⟨_, rfl, a, .discard a _ ?_, h1, hfr1⟩
      rw [hsel, hty, hk]
      rfl

end Client

end DhcpClient

#print axioms DhcpClient.answer_spec
#print axioms DhcpClient.input_spec

import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.V6.Arrive.V6Deliver
import IpLayer.Lemmas.V6.Arrive.V6Ends
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Lemmas.V6.ProblemReport
import IpLayer.Top.Fragment.Refused
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.V6.Arrive.V6GatherCarried
import IpLayer.Lemmas.V6.Arrive.V6GatherMoves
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
queues that report of the packet's error `e`, finds its queue of messages full, or loses the report to the memory. -/
theorem v6_arrive_report_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
  have reports {k} (from_ : (do
      let (place, h) ← Host.place_for_answer mem s.host now
      if place then do
        let (now1, h1) ← Host.tick mem h now
        let h2 ← v6.parameter mem h1 now1 link p prob
        ok (fictionet_core.layer.Arrival.Done, ({ s with host := h2, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))
      else ok (fictionet_core.layer.Arrival.Done, { s with host := h, reasm := s.reasm })) = k) :
      v6.arrive mem s now link p = k := by
    rw [← from_]
    unfold v6.arrive; refine v6_step_bind decoded (v6_step_bind ends ?_)
    dsimp only; refine v6_step_bind source_ok ?_; rw [v6_if_t rfl]
    refine v6_step_bind for_us ?_; rw [v6_if_t rfl]
    refine v6_step_bind earned ?_; rfl
  -- From a host with a place for the report (`s.host` itself, or the settled one).
  have answers (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State) (gone : List StackBoundary.Frame)
      (runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (gone.map (Whole.Ev.outTooBig t)) qx)
      (from_ : qx = { q with owed := qx.owed }) (inv : IpInv mem c e4 e6 g4 g6 { s with host := hx } qx)
      (free : hx.icmp.len.val < hx.icmp.most.val) (lower : s.host.now.val ≤ hx.now.val) (upper : hx.now.val ≤ t)
      (limit : hx.limit = s.host.limit) (counters : hx.ident4 = s.host.ident4)
      (places : Host.place_for_answer mem s.host now = ok (true, hx)) :
      ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
        ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
          (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live) := by
    obtain ⟨eff, _, tick⟩ := host_tick_val mem hx now
    have ticked := tick.run
    have value := tick.eff_val
    obtain rfl := tick.host_eq
    have clock : eff.val = t := by omega
    have upto : hx.now.val ≤ eff.val := by omega
    -- The estimates are aged to the clock first, so that the log tells the time of a report that is lost.
    obtain ⟨_, qa, aged⟩ := IpLayerAge.ip_age (ipInv_with_now inv eff upto (by omega)) eff.val (inv.agedLe.trans upto) le_rfl
    have same := aged.state_eq
    have tables : qa.reasm = q.reasm ∧ qa.sent4 = q.sent4 := by rw [same, from_]; exact ⟨rfl, rfl⟩
    obtain ⟨h', ran, ends⟩ := v6_parameter_spec mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qa eff link p prob
      e aged.inv rfl long version to_us has small report group2
    have told {ev : Whole.Ev} {q' : Whole.State} (step : IpStep mem (hostOf c e4 e6 g4 g6) qa ev q')
        (below : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev =
          [.input (.ipv6 (wire p.val) (link != .Unicast))])
        (above : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [])
        (down : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [])
        (up : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [])
        (time : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∨
          (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some eff.val)
        (now_eq : h'.now = eff) (inv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } q')
        (table : q'.reasm = qa.reasm ∧ q'.sent4 = qa.sent4) (ids : h'.ident4 = hx.ident4) :
        ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
          ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
            (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live) :=
      ⟨.Done, { s with host := h' }, reports (by rw [places, bind_ok]; exact v6_step_bind ticked (v6_step_bind ran rfl)),
        trivial, _, qa, _, .inr (IpLayerFrontFitting.settlePre_aged runs from_ aged.step
          ⟨aged.below_nil, aged.above_nil, aged.up_nil, aged.down_nil, clock ▸ aged.time_eq⟩ (clock ▸ same) aged.inv
          aged.silent4 (congrArg _ limit) counters clock),
        aged.inv, by rw [tables.1]; exact hinv6, tables.2, .inr ⟨ev, q', step, below, above, down,
          time.imp (⟨·, now_eq⟩) fun at_ => ⟨clock ▸ at_, by rw [← clock]; exact congrArg _ now_eq⟩,
          .inl ⟨up, .inl ⟨rfl, inv', by rw [table.1, tables.1]; exact hinv6, table.2.trans tables.2, ids⟩⟩⟩⟩
    have retained {left : Whole.State} {drops : List StackBoundary.Frame}
        (room : IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) eff.val c.path_mtu_expiry_ms.2
          qa drops left.owed False) (shape : left = { qa with owed := left.owed }) : left = qa := by
      have none_ : drops = [] := by
        by_contra some_
        have full := room.full some_
        rw [aged.inv.ringFrozen, aged.inv.messages] at full
        exact (Nat.not_le_of_lt free) full
      have went := room.went
      rw [none_] at went
      exact shape.trans (by rw [← went.owed_of_nil])
    rcases ends with ⟨core, owe, left, q', drops, room, shape, step, inv'⟩ | ⟨ring, left, drops, rfl, room, shape, full, inv'⟩ |
      ⟨no, ring, left, drops, _, len, short, lost⟩
    · rw [retained (room.frame False.elim) shape] at step
      exact told (.inl step) rfl rfl rfl rfl (.inr rfl) core.now_eq inv' (by obtain ⟨_, is⟩ := step; rw [is]; exact ⟨rfl, rfl⟩)
        core.ident4
    · exfalso
      have length := inv'.messages
      have count := inv'.ringFrozen
      rw [retained (room.frame False.elim) shape, aged.inv.messages] at length
      rw [retained (room.frame False.elim) shape, aged.inv.ringFrozen] at count
      dsimp only at length count
      omega
    · obtain rfl := retained (lost.prefix_.room_made (.of_ipInv aged.inv) rfl) lost.prefix_.state
      have asks := lost.asks (n := (wire p.val).length + 48) (by rw [wire_length]; exact short)
      exact told (ev := .refused (.answer (.input (.ipv6 (wire p.val) (link != .Unicast)))) no)
        (.inr ⟨_, _, rfl, (lost.asked.lost rfl).grows, .inr ⟨e, has⟩, asks.1, asks.2, rfl⟩) rfl rfl rfl rfl (.inl rfl)
        (by rw [lost.same]) (lost.ip_inv aged.inv) ⟨rfl, rfl⟩ (by rw [lost.same])
  by_cases full : s.host.icmp.len >= s.host.icmp.most
  · obtain ⟨settled⟩ := IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
    have places := IpEffect.place_for_answer_full full settled.run
    by_cases still : settled.ring.len >= settled.ring.most
    · rw [decide_eq_false (not_lt.mpr still)] at places
      exact ⟨.Done, _, reports (by rw [places, bind_ok]; rfl), trivial, _, _, _, .inr (settled.settlePre htc), settled.inv,
        by rw [settled.settled.stateEq]; exact hinv6, by rw [settled.settled.stateEq],
        .inl ⟨rfl, rfl, settled.full_owes still, .inr ⟨e, has⟩⟩⟩
    · rw [decide_eq_true (not_le.mp still)] at places
      have between : s.host.now.val ≤ settled.clock.val ∧ settled.clock.val ≤ t := by
        by_cases none_ : settled.drops = []
        · rw [settled.none_dropped none_]; omega
        · rw [settled.now_eq none_]; omega
      exact answers _ settled.state settled.drops settled.settled.runs settled.settled.stateEq settled.inv
        (Nat.lt_of_not_le still) between.1 between.2 rfl rfl places
  · exact answers s.host q [] (.nil rfl) rfl hinv (Nat.lt_of_not_le full) le_rfl (by omega) rfl rfl
      (IpEffect.place_for_answer_free (not_le.mp full))

/-- Actual IPv6 arrival with stored fragment facts and a conditional live remainder:
- Non-ICMP transport packets NEVER bail out on `icmp.len >= icmp.most`!
- Only accepted ICMPv6 (`Accepted6 ... 58`) or malformed IPv6 (`Ipv6HasError`) can bail out when `0 < s.host.icmp.len.val` (Form 2 `controlOnly`).
- Fragments refine `Whole.Step.recv6` (early drops) or `Whole.Step.frag6` (+ optional `abandon`/`dropReasm6`/`completeReasm*`/`Held` with `V6HeldCarried`).
- Preserves `IpInv` and stored facts; the incoming live guard also preserves live admission. -/
theorem v6_arrive_carried_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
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
    ⟨.Done, s, harr, trivial, s, q, [], Or.inl (.refl ..), hinv, hinv6, rfl,
      Or.inr ⟨.recv6 (wire p.val) (link != .Unicast) .none, q, .inl hstep, rfl, rfl, rfl,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, Or.inl ⟨rfl, hinv, hinv6, rfl, rfl⟩⟩⟩⟩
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
      rcases hbody with ⟨rfl, hs_eq, hst⟩ | taken
      · subst hs_eq
        exact ⟨.Done, s', harr_ok, trivial,
          s', q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, Or.inr ⟨.recv6 (wire p.val) (link != .Unicast) .none, q0, .inl hst,
            rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, Or.inl ⟨rfl, hinv1, hinv6_1, hs4x, rfl⟩⟩⟩⟩
      · obtain ⟨q1, i, hst1, idle, settled⟩ := taken.next
        exact ⟨a, s', harr_ok, by rcases settled.answers with rfl | rfl <;> trivial,
          s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, Or.inr ⟨_, q1, .inl hst1, rfl, rfl, rfl, Or.inr ⟨rfl, taken.clock⟩,
            Or.inl ⟨rfl, Or.inr ⟨taken.clock, i, idle, settled.since hs4x⟩⟩⟩⟩
    | Upper _ _ | Ipsec _ _ | NoNext _ =>
      obtain ⟨a, h', hdel⟩ :=
        v6_deliver_spec mem c e4 e6 g4 g6 s q hinv now t htc link p h hdec_ok h40p hv6
          hend_le hlim_eq hsrc_eq hdst_eq hno_mj hcw_ok haddr (by simp [htl])
      have hdel_ok := hdel.deliver_ok
      have ha_ok := hdel.not_held
      have hres := hdel.outcome
      have harr_ok : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
        unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
        dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
        refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]
        refine v6_step_bind hearned ?_; dsimp only; rw [htl]; exact v6_step_bind hdel_ok rfl
      obtain ⟨s1, q0, pre, before, hres⟩ := hres
      obtain ⟨_, _, hdrops⟩ := id before
      have hq0 := hdrops.state_eq
      refine ⟨a, { s with host := h' }, harr_ok, by cases a <;> simp at ha_ok ⊢, s1, q0, pre, Or.inr before, hdrops.inv,
        by rw [hq0]; exact hinv6, by rw [hq0], ?_⟩
      rcases hres with ⟨rfl, same, hrest, hacc58⟩ |
          ⟨hnow0, ev, q', hst, hbel, habv, hdwn, htm, hup, hinv', hqr', hs4', _, hids⟩
      · exact Or.inl ⟨rfl, same, hrest, Or.inl hacc58⟩
      · have hids' : h'.ident4 = s1.host.ident4 := hids.trans hdrops.ident4_eq.symm
        refine Or.inr ⟨ev, q', hst, hbel, habv, hdwn, ?_, ?_⟩
        · rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
          · refine Or.inl ⟨htn, ?_⟩
            by_cases hp : pre = []
            · show h'.now = s1.host.now; rw [hnw, hdrops.none_dropped hp]
            · exact UScalar.eq_of_val_eq ((hnow0 hp).trans (hdrops.now_eq hp).symm)
          · exact Or.inr ⟨hts, hnw⟩
        cases a with
        | Done => exact Or.inl ⟨hup, Or.inl ⟨rfl, hinv', by rw [hqr']; exact hinv6, hs4', hids'⟩⟩
        | Up u =>
          obtain ⟨u', hup_eq, hru, htr⟩ := hup
          exact Or.inr ⟨u, u', rfl, hup_eq, hru, htr, hinv', by rw [hqr']; exact hinv6, hs4', hids'⟩
        | Held | Refused _ => exact False.elim ha_ok

/-- When `ipv6.decode` rejects a packet with `Error.OptionLimit`, `v6.arrive`
silently discards it and leaves the IP layer state unchanged (`ok (.Done, s)`). -/
theorem v6_arrive_optionLimit_done
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
  have parameter {base reached final : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : U64}
      {problem : v6.Problem}
      (tick : Host.tick mem base now = ok (t, reached))
      (ran : v6.parameter mem reached t link p problem = ok final) : HostMoves now base final := by
    have clock : (Machines.callNow t).val ≤ reached.now.val := by
      rw [Machines.callNow_val, (host_tick_moves tick).2]
      exact Nat.min_le_left _ _
    exact host_tick_then tick (.of_owed (v6_parameter_owed _ _ _ _ _ clock) ran)
  walk ran out
  unfold v6.arrive
  answer_steps
  all_goals first
    | exact .refl _
    | exact fun _ ran => (v6_gather_moves laws ran).1
    | (rename_i ran; exact .of_host (v6_deliver_moves ran) rfl)
    | (rename_i ran _; exact .of_host (echo_room_moves ran) rfl)
    | (rename_i room _ _ _ tick _ ran
       exact .of_host ((echo_room_moves room).trans (parameter tick ran)) rfl)

end IpLayerMoves

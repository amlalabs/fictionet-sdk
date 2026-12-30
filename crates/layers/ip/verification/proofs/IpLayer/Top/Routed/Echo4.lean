import IpLayer.Lemmas.V4.Deliver.QuietIcmp4
import IpLayer.Lemmas.V4.Echo.EchoAnswer
import IpLayer.Lemmas.V4.Echo.EchoRequest
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Error4.EndReply
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.PathRoom4
import IpLayer.Top.Routed.Ticks4

/-! # An IPv4 Echo Request arrives

It waits while the queue of ICMP messages is full (`deliver_echo4_full`). With room there (`RoutedInv.deliver_echo4`)
the host answers it from the address asked, and the answer goes to a first hop of its own path. Where the route that
took that address in has ended, nothing is sent. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {now : U64}

/-- **`v4.echo` on a host with static routes**, for an address it holds or takes in, with the learned path estimates `aged`
to its clock. The host answers as the rules allow,
and each message it owes goes to a first hop of its own path; or its queue is full. -/
theorem RoutedInv.echo4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (aged : q.aged = s.host.now.val)
    {link : StackBoundary.LinkCast} {request : fictionet_proto_ip.icmp.Echo} {taking : TakenAddress}
    (takes : taking = (hostView c e4 e6 r4 r6 s.host).arrivesFor4 h.source h.destination)
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) taking) e4 (wire p.val) link h request) (t : Nat) :
    ∃ h', v4.echo mem s.host h request p = ok h' ∧ h' = { s.host with icmp := h'.icmp, ident4 := h'.ident4 } ∧
      ((s.host.icmp.len.val = s.host.icmp.count.val ∧
          IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) [] (IpLayerId4.hostIds h') ∧
          RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
        ∃ act owe, Answer4 (askedHost c e4 e6 r4 g4 g6 s.host.now h.source taking) ipChoices t q.paths q.pmtu4 (emtu4Of (askedHost c e4 e6 r4 g4 g6 s.host.now h.source taking) q.reassembly_data4 - 20) (wire p.val) link
            act owe q.paths ∧
          IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h') ∧
          RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
          ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧ taking.OnlySelf4 f.bytes ∧
            OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taking) r4 r6 q.paths s.host.now.val
              (Whole.key4 f.bytes) f.nextHop) := by
  subst takes
  have own := (IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 s.host) e6 g4 g6 _ _ _).mp asked.own
  have sends : (hostView c e4 e6 r4 r6 s.host).sends4 h.destination = true := by
    unfold IpAdmissionView.sends4
    rcases own with held | named
    · rw [held]; rfl
    · obtain ⟨_, takes, _, _⟩ := (IpAdmissionView.arrivesFor4_named _ _ _).2.2 _ named
      rw [takes, (IpAdmissionView.arrivesFor4_unicast named).2.2]; simp
  obtain ⟨_, path, least, limited⟩ := inv.path_limit4 aged h.source
  have first {hop : List UInt8} := inv.first_hop4 (tos := 0#u8) (hop := hop) fresh own fun _ => rfl
  obtain ⟨h', run, outcome⟩ := v4_echo_answer (sel := selectRoute4 r4 h.source s.host.now) (paths := q.paths) inv.memLaws
    inv.cfgEq inv.cfgOk.hop_limit_pos inv.owed inv.icmpSizeMtu inv.holds_longest4 inv.icmpCountHalf inv.addr4 asked (by rw [inv.reads.sends4_run, sends]) path least limited
    (inv.reads.next_hop4_for_run _ _ _) (fun none_ ⟨_, hop⟩ => by
      obtain ⟨_, found, _⟩ := first.mp hop
      rw [none_] at found; cases found) t
  rcases outcome with ⟨rfl, answer⟩ | ⟨_, owe, sent, outcome⟩
  · exact ⟨_, run, rfl, .inr ⟨_, [], answer, .undrawn (.refl _) nofun, by simpa using inv, nofun⟩⟩
  · have left := sent.routed_inv inv
    have ids := sent.ids inv.owed inv.ident4Key inv.nowBelowMax
    refine ⟨h', run, sent.kept, outcome.imp (fun ⟨none_, full⟩ => ⟨full, none_ ▸ ids, by simpa [none_] using left⟩)
      fun ⟨act, answer⟩ => ⟨act, owe, answer, ids, left, fun f inside => ?_⟩⟩
    obtain ⟨next, found, part⟩ := sent.part f inside
    have version := part.first
    refine ⟨by omega, IpAdmissionView.arrivesFor4_onlySelf (congrArg PathKey.source part.goes), ?_⟩
    rw [part.goes, part.next_hop]
    exact (orderedFirstHop4_iff inv.paths.failed (by
      rw [addr4_natBytes]; exact selectRoute4_ordered r4 h.source s.host.now)).mpr (first.mpr ⟨next, found, rfl⟩)

/-- A datagram to an address the host held or took in is accepted for it `later` too, while the host still sends from
that address. -/
private theorem arrivesFor4_later {view later : IpAdmissionView} (config : later.config = view.config)
    (addresses : later.addresses4 = view.addresses4) {source d : U32}
    (own : view.holds4 d = true ∨ (view.arrivesFor4 source d).v4 = some d) (sends : later.sends4 d = true)
    {cfg : HostConfig} {w : List UInt8} {link : StackBoundary.LinkCast} (octets : destination4 w = natBytes 4 d.val)
    (addressed : Addressed4 (hostConfigTaking cfg (view.arrivesFor4 source d)) w link) :
    (later.holds4 d = true ∨ (later.arrivesFor4 source d).v4 = some d) ∧
      Addressed4 (hostConfigTaking cfg (later.arrivesFor4 source d)) w link := by
  have same (a : U32) : later.holds4 a = view.holds4 a := by unfold IpAdmissionView.holds4; rw [addresses]
  have plain {view : IpAdmissionView} (held : view.holds4 d = true) : view.arrivesFor4 source d = {} := by
    unfold IpAdmissionView.arrivesFor4 IpAdmissionView.takenFrom4; simp [held]
  rcases own with held | named
  · have held' := (same d).trans held
    exact ⟨.inl held', by rw [plain held']; rw [plain held] at addressed; exact addressed⟩
  · obtain ⟨_, _, free, _⟩ := (view.arrivesFor4_named source d).2.2 d named
    have accepts : (!bcast4 view.addresses4 d && (view.config.loopback || !view.holds4 source)) = true := by
      by_contra closed
      unfold IpAdmissionView.arrivesFor4 at named
      rw [ite_eq_right closed] at named; cases named
    have takes : later.takes4 d = true := by
      unfold IpAdmissionView.sends4 at sends
      rw [same, free, Bool.false_or, Bool.and_eq_true] at sends
      exact sends.1
    have named' : (later.arrivesFor4 source d).v4 = some d := by
      unfold IpAdmissionView.arrivesFor4
      rw [addresses, config, same, ite_eq_left accepts]
      unfold IpAdmissionView.takenFrom4
      simp [takes, same, free]
    obtain ⟨destined, trusted, broadcast⟩ := addressed
    refine ⟨.inr named', ?_, ?_, broadcast⟩
    · unfold destined4 at destined ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true] at destined ⊢
      refine ⟨destined.1, .inl (.inl ?_)⟩
      show (cfg.local4 _ || (later.arrivesFor4 source d).names4 _) = true
      rw [octets, TakenAddress.names4, named']; simp
    · unfold validSource4InProfile at trusted ⊢
      simp only [Bool.and_eq_true] at trusted ⊢
      refine ⟨trusted.1, ?_⟩
      show (!((cfg.rejectOwnSource4 && (later.arrivesFor4 source d).v4.isNone) && _)) = true
      rw [named']; simp

/-- `v4.deliver` of an Echo Request to the host: with a full queue it first drops the messages that no longer fit; then it
moves the clock and answers. -/
private theorem echo_run (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8)
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) (link : fictionet_interface_packets.LinkCast)
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    ∃ request : fictionet_proto_ip.icmp.Echo,
      (∃ code, icmp4Meaning (payload4 (wire p.val)) = some (.echo code request.identifier.bv request.sequence.bv
        ((payload4 (wire p.val)).drop 8))) ∧
      ∀ host, v4.deliver mem host now h { cast := .Ours, link } p =
        let answered := fun host => do
          let host1 ← IpEffect.ticked4 mem host now
          let host2 ← v4.echo mem host1 h request p
          ok (fictionet_core.layer.Arrival.Done, host2)
        if host.icmp.len >= host.icmp.count then do
          let host1 ← Host.settle_owed mem host now
          if host1.icmp.len >= host1.icmp.count then ok (.Done, host1) else answered host1
        else answered host := by
  obtain ⟨message, sum, is, means, good⟩ := icmp_datagram taken icmp
  rw [← means] at long kind ⊢
  obtain ⟨type, readType, typeIs⟩ := message_type long
  obtain rfl : type = 8#u8 := UScalar.eq_of_val_eq (typeIs.symm.trans kind)
  obtain ⟨i2, i3, i5, i6, read2, read3, read5, read6, asks⟩ := echo_request long kind
  refine ⟨{ identifier := _, sequence := _ }, ⟨_, asks⟩, fun host => ?_⟩
  have answers (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
      IpEffect.echoAnswered mem now h message p host = (do
        let host1 ← IpEffect.ticked4 mem host now
        let host2 ← v4.echo mem host1 h
          { identifier := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
            sequence := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]) } p
        ok (fictionet_core.layer.Arrival.Done, host2)) := by
    obtain ⟨_, _, tick⟩ := host_tick_val mem host now
    unfold IpEffect.echoAnswered IpEffect.ticked4
    rw [tick.run, bind_ok, bind_ok]
    simp only [read2, read3, read5, read6, lift, bind_ok]
    rfl
  rw [IpEffect.deliver_icmp_eq mem host now { cast := .Ours, link } is, ite_eq_right (by
      rw [wire_length] at long
      simp [good.mpr checks, show ¬ (Slice.len message < 8#usize) by change ¬ message.val.length < 8; omega]),
    readType, bind_ok]
  simp only [↓reduceIte, show IpEffect.castOurs .Ours = ok true from rfl, bind_ok, answers]
  rfl

/-- **An Echo Request waits behind a full queue.** The host drops the messages that no longer fit their paths. Where that
makes no room, the call ends; else it goes on as with room. -/
theorem deliver_echo4_full {host host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8)
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) (link : fictionet_interface_packets.LinkCast)
    (full : host.icmp.count.val ≤ host.icmp.len.val) (settled : Host.settle_owed mem host now = ok host1) :
    v4.deliver mem host now h { cast := .Ours, link } p =
      if host1.icmp.count.val ≤ host1.icmp.len.val then ok (.Done, host1)
      else v4.deliver mem host1 now h { cast := .Ours, link } p := by
  obtain ⟨_, _, run⟩ := echo_run taken icmp checks long kind link mem now
  rw [run, run]
  dsimp only
  rw [ite_eq_left (show host.icmp.len >= host.icmp.count from full), settled, bind_ok]
  by_cases still : host1.icmp.count.val ≤ host1.icmp.len.val
  · rw [ite_eq_left still, ite_eq_left (show host1.icmp.len >= host1.icmp.count from still)]
  · rw [ite_eq_right still, ite_eq_right (show ¬ host1.icmp.len >= host1.icmp.count from still), ite_eq_right
      (show ¬ host1.icmp.len >= host1.icmp.count from still)]

/-- **An Echo Request is answered**, with room for the reply. It was accepted `before` the host dropped messages to make
that room, and `host1` is the host with its clock moved. The reply goes from
the address asked, if the host still sends from it, and to a first hop of its own path. It is sized by the estimates that
hold at that time, so the state `qa` they are aged to comes first. -/
theorem RoutedInv.deliver_echo4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (now : U64)
    (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8) (whole : Whole4 (wire p.val))
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) {link : fictionet_interface_packets.LinkCast}
    (room : s.host.icmp.len.val < s.host.icmp.count.val) {before : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (addressed : Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6)
      ((hostView c e4 e6 r4 r6 before).arrivesFor4 h.source h.destination)) (wire p.val) (castOf link))
    (own : (hostConfigTaking (hostOf c e4 e6 g4 g6)
      ((hostView c e4 e6 r4 r6 before).arrivesFor4 h.source h.destination)).local4 (destination4 (wire p.val)) = true) :
    let t := max (callNow now).val s.host.now.val
    ∃ host1 host' keep4 keep6 qa, v4.deliver mem s.host now h { cast := .Ours, link } p = ok (.Done, host') ∧
      host1.now.val = t ∧ (∀ cfg ch, Whole.Step cfg ch q (.age t keep4 keep6) qa) ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := t } ∧
      host1.address_limits = s.host.address_limits ∧ host1.ident4 = s.host.ident4 ∧
      host' = { host1 with icmp := host'.icmp, ident4 := host'.ident4 } ∧
      redirOf host1 = redirOf s.host ∧ RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := host1 } qa ∧
      let taking := (hostView c e4 e6 r4 r6 host1).arrivesFor4 h.source h.destination
      ((host' = host1 ∧ (hostView c e4 e6 r4 r6 host1).sends4 h.destination = false) ∨
        ∃ act owe, Whole.Step (askedHost c e4 e6 r4 g4 g6 host1.now h.source taking) ipChoices qa
            (.icmp4 t (wire p.val) (castOf link) .none act owe) { qa with owed := qa.owed ++ owe } ∧
          IpLayerId4.IdsOwe c qa.owed (IpLayerId4.hostIds host1) owe (IpLayerId4.hostIds host') ∧
          RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := host' } { qa with owed := qa.owed ++ owe } ∧
          ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧ taking.OnlySelf4 f.bytes ∧
            OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taking) r4 r6 qa.paths t
              (Whole.key4 f.bytes) f.nextHop) := by
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, allowed⟩ := info
  obtain ⟨host1, ticks, clock, limits, ring, same, redirect, ticked⟩ := inv.ticks4 now
  obtain ⟨keep4, keep6, qa, ages, after, same_⟩ := ticked.age (inv.agedLe.trans (le_max_right _ _)) clock.ge
  obtain ⟨request, message, run⟩ := echo_run taken icmp checks long kind link mem now
  replace run := run s.host
  dsimp only at run
  rw [ite_eq_right (show ¬ s.host.icmp.len >= s.host.icmp.count from Nat.not_le.mpr room), ticks, bind_ok] at run
  have octets : destination4 (wire p.val) = natBytes 4 h.destination.val :=
    slice4_word (by have : 20 ≤ (wire p.val).length := info.well_formed.1; omega) info.destination_eq
  have protocol : v4Protocol (wire p.val) = 1 := by rw [← info.protocol_eq, icmp]; rfl
  rw [octets] at own
  cases sends : (hostView c e4 e6 r4 r6 host1).sends4 h.destination with
  | false =>
    refine ⟨host1, host1, keep4, keep6, qa, ?_, clock, ages, same_, limits, same, rfl, redirect, after,
        .inl ⟨rfl, sends⟩⟩
    obtain ⟨_, read, fits, _⟩ := after.addr4
    rw [run, v4_echo_silent ⟨_, read, fits⟩ request info.well_formed info.header_len_eq info.total_len_eq long
      (by rw [after.reads.sends4_run, sends]), bind_ok]
  | true =>
    obtain ⟨own', addressed'⟩ := arrivesFor4_later (view := hostView c e4 e6 r4 r6 before)
      (later := hostView c e4 e6 r4 r6 host1) rfl rfl
      ((IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 before) e6 g4 g6 _ _ _).mp own) sends octets addressed
    have asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6)
        ((hostView c e4 e6 r4 r6 host1).arrivesFor4 h.source h.destination)) e4 (wire p.val) (castOf link) h request :=
      ⟨info.well_formed, whole, info.clean, addressed', allowed, protocol, info.header_len_eq, info.total_len_eq,
        info.source_eq, info.destination_eq, info.meaning, long, checks, kind, message,
        (IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 host1) e6 g4 g6 _ _ _).mpr own', after.single4 own'⟩
    obtain ⟨host', echoed, kept, outcome⟩ := after.echo4
      (by rw [redirect]; exact fresh.imp_right fun fresh => by rw [same_]; exact fresh) (by rw [same_]; exact clock.symm) rfl asked
      (max (callNow now).val s.host.now.val)
    refine ⟨host1, host', keep4, keep6,
        qa, by rw [run, echoed, bind_ok], clock, ages, same_, limits, same, kept, redirect, after, .inr ?_⟩
    rcases outcome with ⟨full, _⟩ | ⟨act, owe, answer, ids, left, first⟩
    · dsimp only at full; rw [ring] at full; omega
    · refine ⟨act, owe, StepIcmp4Facts.step (paths := qa.paths) (owed' := qa.owed) {
        icmp_protocol := protocol
        accepted := ⟨⟨info.well_formed, whole, addressed', info.clean⟩, allowed⟩
        recv_icmp := RecvIcmp4QuotedFields.none_of fun quoted => by
          have quote := quoted.error_quote
          rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote; cases quote
        answer, rerouted := IpLayerRedirect.rerouted_refl _ _ _
        state_eq := by simp [RfcFormIpReading.ipHostChoices] },
        ids, left, ?_⟩
      rw [← clock]; exact first

end IpLayerTop

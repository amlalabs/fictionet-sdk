import IpLayer.Lemmas.V4.Echo.EchoAnswer
import IpLayer.Lemmas.V4.Echo.EchoAsks4
import IpLayer.Lemmas.V4.Echo.Unanswered4
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Error4.EndReply
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.OwedSettled
import IpLayer.Top.Routed.PathRoom4
import IpLayer.Top.Routed.Ticks4

/-! # An IPv4 Echo Request arrives

With room among the ICMP messages (`RoutedInv.deliver_echo4`) the host answers it from the address asked, and the answer goes to a first hop of its own path. Where the route that
took that address in has ended, nothing is sent. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {now : U64}

/-- **`v4.echo` on a host with static routes**, for an address it holds or takes in, with the learned path estimates `aged`
to its clock. The host answers as the rules allow,
and each message it owes goes to a first hop of its own path. Its ring has a place and room for the reply. -/
theorem RoutedInv.echo4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (place : q.messages < q.ring) (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (aged : q.aged = s.host.now.val)
    {link : StackBoundary.LinkCast} {request : fictionet_proto_ip.icmp.Echo} {taking : TakenAddress}
    (takes : taking = (hostView c e4 e6 r4 r6 s.host).arrivesFor4 h.source h.destination)
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) taking) e4 (wire p.val) link h request)
    (room : HasRoom mem s.host.icmp q.owed (20 + (payload4 (wire p.val)).length)) (t : Nat) :
    ∃ h', v4.echo mem s.host h request p = ok h' ∧ h' = { s.host with icmp := h'.icmp, ident4 := h'.ident4 } ∧
      ∃ act owe, Answer4 (askedHost c e4 e6 r4 g4 g6 s.host.now h.source taking) ipChoices t q.paths q.pmtu4
          (emtu4Of (askedHost c e4 e6 r4 g4 g6 s.host.now h.source taking) q.reassembly_data4 - 20) (wire p.val) link
          act owe q.paths ∧
        IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h') ∧
        RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
        ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧ taking.OnlySelf4 f.bytes ∧
          OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taking) r4 r6 q.paths s.host.now.val
            (Whole.key4 f.bytes) f.nextHop := by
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
    inv.cfgEq inv.cfgOk.hop_limit_pos inv.addr4 asked room (by rw [inv.reads.sends4_run, sends]) path least limited
    (inv.reads.next_hop4_for_run _ _ _) (fun none_ ⟨_, hop⟩ => by
      obtain ⟨_, found, _⟩ := first.mp hop
      rw [none_] at found; cases found) t
  rcases outcome with ⟨rfl, answer⟩ | ⟨_, owe, act, sent, answer⟩
  · exact ⟨_, run, rfl, _, [], answer, .undrawn (.refl _) nofun, by simpa using inv, nofun⟩
  · refine ⟨h', run, sent.kept, act, owe, answer, sent.ids inv.owed inv.ident4Key inv.nowBelowMax,
      sent.routed_inv inv (.inr place), fun f inside => ?_⟩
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

/-- **An Echo Request to `asked` is answered**, unless its reply is too long. It was accepted `before` the
host made room for the reply, and `host1` is the host with its clock moved. The reply goes from
the address asked, if the host still sends from it, and to a first hop of its own path. It is sized by the estimates that
hold at that time, so the state `qa` they are aged to comes first. -/
theorem RoutedInv.deliver_echo4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (now : U64)
    (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8) (whole : Whole4 (wire p.val))
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) {link : fictionet_interface_packets.LinkCast}
    {asked : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {len : Usize} (reply : len.val = 20 + (payload4 (wire p.val)).length)
    (goes : EchoTaken mem asked s q now len) {before : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (addressed : Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6)
      ((hostView c e4 e6 r4 r6 before).arrivesFor4 h.source h.destination)) (wire p.val) (castOf link))
    (own : (hostConfigTaking (hostOf c e4 e6 g4 g6)
      ((hostView c e4 e6 r4 r6 before).arrivesFor4 h.source h.destination)).local4 (destination4 (wire p.val)) = true) :
    let t := max (callNow now).val s.host.now.val
    ∃ host1 host' keep4 keep6 qa, v4.deliver mem asked now h { cast := .Ours, link } p = ok (.Done, host') ∧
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
  intro t
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  obtain ⟨info, allowed⟩ := info
  obtain ⟨host1, ticks, clock, limits, ring, same, redirect, ticked⟩ := inv.ticks4 now
  obtain ⟨keep4, keep6, qa, ages, after, same_⟩ := ticked.age (inv.agedLe.trans (le_max_right _ _)) clock.ge
  obtain ⟨request, message, run⟩ := echo_run taken icmp checks long kind link mem now reply
  replace run := run asked
  have run : v4.deliver mem asked now h { cast := .Ours, link } p =
      (if min s.reasm.data_max.val 65535 + 40 < len.val then ok (.Done, host1) else do
        let host2 ← v4.echo mem host1 h request p
        ok (fictionet_core.layer.Arrival.Done, host2)) := by
    cases goes with
    | @room most longest is short asks place room =>
      rw [run, longest, bind_ok, ite_eq_left (show len ≤ most from (by omega : len.val ≤ most.val)), asks, bind_ok, ite_eq_right (Nat.not_lt.mpr short)]
      simp only [Std.uncurry_apply_pair, ↓reduceIte, ticks, bind_ok]
    | long same long =>
      subst same
      obtain ⟨most, longest, is⟩ := inv.longest_spec
      rw [run, longest, bind_ok, ite_eq_right (show ¬ len ≤ most from (by omega : ¬ len.val ≤ most.val)), ticks, bind_ok, ite_eq_left long]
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
      (by rw [after.reads.sends4_run, sends]), bind_ok, ite_self]
  | true =>
    obtain ⟨own', addressed'⟩ := arrivesFor4_later (view := hostView c e4 e6 r4 r6 before)
      (later := hostView c e4 e6 r4 r6 host1) rfl rfl
      ((IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 before) e6 g4 g6 _ _ _).mp own) sends octets addressed
    have request_ : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6)
        ((hostView c e4 e6 r4 r6 host1).arrivesFor4 h.source h.destination)) e4 (wire p.val) (castOf link) h request :=
      ⟨info.well_formed, whole, info.clean, addressed', allowed, protocol, info.header_len_eq, info.total_len_eq,
        info.source_eq, info.destination_eq, info.meaning, long, checks, kind, message,
        (IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 host1) e6 g4 g6 _ _ _).mpr own', after.single4 own'⟩
    obtain ⟨host', delivers, kept, act, owe, answer, ids, left, first⟩ : ∃ host',
        v4.deliver mem asked now h { cast := .Ours, link } p = ok (.Done, host') ∧
        host' = { host1 with icmp := host'.icmp, ident4 := host'.ident4 } ∧ ∃ act owe,
        Answer4 (askedHost c e4 e6 r4 g4 g6 host1.now h.source ((hostView c e4 e6 r4 r6 host1).arrivesFor4 h.source h.destination))
          ipChoices t qa.paths qa.pmtu4
          (emtu4Of (askedHost c e4 e6 r4 g4 g6 host1.now h.source
            ((hostView c e4 e6 r4 r6 host1).arrivesFor4 h.source h.destination)) qa.reassembly_data4 - 20) (wire p.val) (castOf link)
          act owe qa.paths ∧
        IpLayerId4.IdsOwe c qa.owed (IpLayerId4.hostIds host1) owe (IpLayerId4.hostIds host') ∧
        RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := host' } { qa with owed := qa.owed ++ owe } ∧
        ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧
          ((hostView c e4 e6 r4 r6 host1).arrivesFor4 h.source h.destination).OnlySelf4 f.bytes ∧
          OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6)
            ((hostView c e4 e6 r4 r6 host1).arrivesFor4 h.source h.destination)) r4 r6 qa.paths host1.now.val
            (Whole.key4 f.bytes) f.nextHop := by
      cases goes with
      | long _ long =>
        obtain ⟨act, answer⟩ := after.echo4_unanswered (sel := selectRoute4 r4 h.source host1.now) request_ (by rw [← reply]; exact long) t
        exact ⟨host1, by rw [run, ite_eq_left long], rfl, act, [], answer, .undrawn (.refl _) nofun, by simpa using after, nofun⟩
      | room _ _ short _ place room =>
        obtain ⟨host', echoed, rest⟩ := after.echo4 (by rw [same_]; exact place)
          (by rw [redirect]; exact fresh.imp_right fun fresh => by rw [same_]; exact fresh) (by rw [same_]; exact clock.symm) rfl
          request_ (by rw [ring, same_, ← reply]; exact room) t
        exact ⟨host', by rw [run, ite_eq_right (Nat.not_lt.mpr short), echoed, bind_ok], rest⟩
    refine ⟨host1, host', keep4, keep6, qa, delivers, clock, ages, same_, limits, same, kept, redirect, after, .inr ?_⟩
    refine ⟨act, owe, StepIcmp4Facts.step (paths := qa.paths) (owed' := qa.owed) {
      icmp_protocol := protocol
      accepted := ⟨⟨info.well_formed, whole, addressed', info.clean⟩, allowed⟩
      recv_icmp := RecvIcmp4QuotedFields.none_of fun quoted => by
        have quote := quoted.error_quote
        rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote; cases quote
      answer, rerouted := IpLayerRedirect.rerouted_refl _ _ _
      state_eq := by simp [RfcFormIpReading.ipHostChoices] },
      ids, left, ?_⟩
    rw [clock] at first; exact first

end IpLayerTop

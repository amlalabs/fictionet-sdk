import IpLayer.Top.Error4.EndReply
import IpLayer.Top.Runs.QuietEnd4

/-! # When a host sends no Time Exceeded about an IPv4 fragment

`Quiet4` lists the reasons, for a host with any static routes. `RoutedInv.quiet4` gives one from the class the host
finds for the fragment's destination; `Quiet4.quietEnd4` is the rule for a host with static routes, and
`Quiet4.quoteSilent` the one for a host without. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c c₀ : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The error RFC 1122 3.2.2 forbids about the first fragment `z`. -/
abbrev Suppressed4 (cfg : HostConfig) (z : Zero) : Prop :=
  Icmp4ErrorSuppressed false (errorContext4 cfg cfg.upper4).srcIsBroadcast
    ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 cfg (destination4 z.header)⟩

/-- Why the host `cfg`, read as `view`, sends no Time Exceeded about the first fragment `z`. -/
inductive Quiet4 (cfg : HostConfig) (view : IpAdmissionView) (z : Zero) : Prop
  /-- RFC 1122 3.2.2 forbids it. -/
  | suppressed (forbidden : Suppressed4 cfg z)
  /-- The source is one of the host's own addresses. -/
  | ownSource (rejects : cfg.rejectOwnSource4 = true) (own : cfg.local4 (source4 z.invoking) = true)
  /-- It is an ICMP message no error is sent about. -/
  | noErrorAbout (about : zeroNoErrorAbout4 z)
  /-- The destination is one host's, and this host neither holds it nor takes it in. -/
  | notOurs (held : cfg.local4 (destination4 z.header) = false)
      (single : broadcastTo4 cfg (destination4 z.header) = false ∧ multicast4 (destination4 z.header) = false)
      (taken : (view.arrivesFor4 (wireSource4 z.invoking) (wireDestination4 z.invoking)).v4 = none)
  /-- There is no way back to the source. -/
  | noHop (silent : ∀ from_, from_ = wireDestination4 z.invoking ∨ view.holds4 from_ = true →
      view.nextHop4 view.stored from_ (wireSource4 z.invoking) 0#u8 = none)

section Suppressed

variable {z : Zero} {source destination : U32}

theorem suppressed4_of_group (group : z.linkGroup = true) : Suppressed4 (hostOf c e4 e6 g4 g6) z := by
  unfold Suppressed4 Icmp4ErrorSuppressed Icmp4ErrorForbidden
  rw [group]; exact .inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))

private theorem word_bv {a : U32} {n : Nat} (value : a.val = n) : BitVec.ofNat 32 n = a.bv :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← value, Nat.mod_eq_of_lt (u32_lt a)]; rfl)

/-- A fragment to a broadcast or multicast address gets no error. -/
theorem _root_.IpLayerV4.FirstPart4.suppressed_destination (kept : FirstPart4 z source destination)
    (many : IsBcast4 e4 destination ∨ destination.val / 2 ^ 28 = 14) : Suppressed4 (hostOf c e4 e6 g4 g6) z := by
  unfold Suppressed4 Icmp4ErrorSuppressed Icmp4ErrorForbidden v4IsMulticast
  dsimp only
  rw [kept.kept, kept.destination_octets, broadcastTo4_hostOf_iff, word_bv kept.destination_val]
  exact .inl (.inr (many.elim .inl fun group => .inr (.inl group)))

/-- A fragment whose source is not one host's gets no error. -/
theorem _root_.IpLayerV4.FirstPart4.suppressed_source (kept : FirstPart4 z source destination)
    (bad : source.val / 2 ^ 24 = 0 ∨ source.val / 2 ^ 28 = 15 ∨
      validSource4 (hostOf c e4 e6 g4 g6) (source4 z.invoking) = false) : Suppressed4 (hostOf c e4 e6 g4 g6) z := by
  rw [kept.source_octets, Bool.eq_false_iff, ne_eq, validSource4_hostOf_iff, not_not] at bad
  by_contra clean
  unfold Suppressed4 Icmp4ErrorSuppressed Icmp4ErrorForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast
    v4IsMulticast v4IsClassE v4IsLimitedBroadcast errorContext4 at clean
  dsimp only at clean
  rw [word_bv kept.source_val, show source.bv.toNat = source.val from rfl, Bool.or_eq_true, broadcast4_hostOf_iff,
    linkLocalBroadcast4_natBytes] at clean
  simp only [not_or] at clean
  obtain ⟨_, _, _, _, _, _, _, zero, loop, ⟨broadcast, linkLocal⟩, limited, group, classE⟩ := clean.1
  rcases bad with bad | bad | (bad | bad | bad) | bad | bad
  · exact zero bad
  · exact classE ⟨bad, limited⟩
  · exact group bad
  · exact limited bad
  · exact linkLocal bad
  · exact loop bad
  · exact broadcast bad

end Suppressed

/-- The host finds a class for the fragment. One for itself has a valid source, none that the host refuses as its own, and the host
holds its destination or takes it in. -/
theorem RoutedInv.class4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {z : Zero} {source destination : U32}
    (kept : FirstPart4 z source destination) :
    ∃ cast, v4.Host.addressed4 mem s.host source destination .Unicast = ok cast ∧
      (cast = .Ours → validSource4 (hostOf c e4 e6 g4 g6) (source4 z.invoking) = true ∧
        ¬ ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true) ∧
        ((hostView c e4 e6 r4 r6 s.host).holds4 destination = true ∨
          ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination).v4 = some destination)) := by
  obtain ⟨cast, class_, _, _, ours, _⟩ := addressed4_taking inv.reads (g6 := g6) inv.cfgOk.at1280 inv.groups4Len
    inv.groups4Take kept.trusted.1 kept.source_val kept.destination_val .Unicast
  refine ⟨cast, class_, fun isOurs => ?_⟩
  obtain ⟨⟨_, valid, _⟩, own, _⟩ := ours.mp isOurs
  rw [kept.destination_octets] at own
  obtain ⟨valid, other⟩ := Bool.and_eq_true_iff.mp valid
  refine ⟨valid, fun ⟨rejects, isOwn⟩ => ?_, (IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 s.host) e6 g4 g6 _ _ _).mp own⟩
  obtain ⟨-, nothing, named⟩ := (hostView c e4 e6 r4 r6 s.host).arrivesFor4_named source destination
  cases taken : ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination).v4 with
  | none =>
    rw [nothing taken, hostConfigTaking_none] at other
    change (!((hostOf c e4 e6 g4 g6).rejectOwnSource4 && (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking))) = true at other
    rw [rejects, isOwn] at other
    cases other
  | some d =>
    rcases (named d taken).2.2.2 with open_ | free
    · have : (!c.loopback) = true := rejects
      rw [show c.loopback = true from open_] at this; cases this
    · rw [kept.source_octets, local4_hostOf_iff] at isOwn
      obtain ⟨cidr, inside, same⟩ := isOwn
      exact List.any_eq_false.mp free cidr inside
        (decide_eq_true (UScalar.eq_of_val_eq same))

/-- A fragment the host does not find for itself, or whose source is not one host's, leaves it quiet. -/
theorem RoutedInv.quiet4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {z : Zero} {source destination : U32}
    (kept : FirstPart4 z source destination) {cast : v4.Cast4}
    (class_ : v4.Host.addressed4 mem s.host source destination .Unicast = ok cast)
    (silent : ¬ (cast = .Ours ∧ source.val / 2 ^ 24 ≠ 0 ∧ source.val / 2 ^ 28 ≠ 15)) :
    Quiet4 (hostOf c e4 e6 g4 g6) (hostView c e4 e6 r4 r6 s.host) z := by
  set view := hostView c e4 e6 r4 r6 s.host with viewIs
  obtain ⟨sourceIs, destinationIs⟩ := kept.words
  obtain ⟨_, again, notAcquiring, addressed, ours, broadcast, multicast⟩ := addressed4_taking inv.reads
    (g6 := g6) inv.cfgOk.at1280 inv.groups4Len inv.groups4Take kept.trusted.1 kept.source_val kept.destination_val .Unicast
  obtain rfl := Library.ok_inj (class_.symm.trans again)
  by_cases bad : source.val / 2 ^ 24 = 0 ∨ source.val / 2 ^ 28 = 15 ∨
      validSource4 (hostOf c e4 e6 g4 g6) (source4 z.invoking) = false
  · exact .suppressed (kept.suppressed_source bad)
  by_cases many : IsBcast4 e4 destination ∨ destination.val / 2 ^ 28 = 14
  · exact .suppressed (kept.suppressed_destination many)
  simp only [not_or, Bool.not_eq_false] at bad
  obtain ⟨named, notClassE, valid⟩ := bad
  cases cast with
  | Ours => exact absurd ⟨rfl, named, notClassE⟩ silent
  | Acquiring => exact absurd rfl notAcquiring
  | Broadcast => exact absurd (.inl (broadcast.mp rfl).2.1) many
  | Multicast =>
    refine absurd (.inr ?_) many
    rcases (multicast.mp rfl).2.1 with all | member
    · omega
    · exact (inv.cfgOk.groups4_ok destination member).1
  | Not =>
    have notHere : ¬ Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6) (view.arrivesFor4 source destination))
        z.invoking .unicast := mt addressed.mpr (not_not.mpr rfl)
    cases here : (hostConfigTaking (hostOf c e4 e6 g4 g6) (view.arrivesFor4 source destination)).local4
        (destination4 z.invoking) with
    | false =>
      obtain ⟨held, free⟩ := Bool.or_eq_false_iff.mp here
      obtain ⟨broadcast_, group⟩ := not_or.mp many
      refine .notOurs (by rw [kept.kept]; exact held) ⟨?_, ?_⟩ (Option.eq_none_iff_forall_ne_some.mpr fun d named_ => ?_)
      · rw [kept.kept, kept.destination_octets]
        exact Bool.eq_false_iff.mpr (mt (broadcastTo4_hostOf_iff c e4 e6 g4 g6 _).mp broadcast_)
      · rw [kept.kept, kept.destination_octets]
        exact Bool.eq_false_iff.mpr (mt (multicast4_natBytes _).mp group)
      rw [sourceIs, destinationIs] at named_
      rw [TakenAddress.names4, named_, ((view.arrivesFor4_named _ _).2.2 d named_).1, kept.destination_octets] at free
      simp at free
    | true =>
      by_cases own : (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧
          (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true
      · exact .ownSource own.1 own.2
      refine absurd ⟨?_, ?_, fun no => by cases no⟩ notHere
      · unfold destined4; rw [kept.remote, here]; rfl
      · unfold validSource4InProfile
        rw [Bool.and_eq_true]
        refine ⟨valid, ?_⟩
        cases taken : (view.arrivesFor4 source destination).v4 with
        | none =>
          rw [(view.arrivesFor4_named source destination).2.1 taken, hostConfigTaking_none]
          exact Bool.not_eq_true' _ |>.mpr (Bool.eq_false_iff.mpr (mt Bool.and_eq_true_iff.mp own))
        | some _ => simp [hostConfigTaking, taken]

/-- The rule for a host with static routes: the end at the host's clock brings no error. -/
theorem Quiet4.quietEnd4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {st : IpEvolvedState}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (rows4 : st.tried4 = r4)
    (paths : st.q.paths = q.paths) {z : Zero}
    (takes : st.takenFor4 s.host.now z.invoking =
      (hostView c e4 e6 r4 r6 s.host).arrivesFor4 (wireSource4 z.invoking) (wireDestination4 z.invoking))
    (quiet : Quiet4 (hostOf c e4 e6 g4 g6) (hostView c e4 e6 r4 r6 s.host) z) :
    st.QuietEnd4 c₀ s.host.now.val z := by
  have at_ {clock : U64} (same : clock.val = s.host.now.val) : clock = s.host.now := UScalar.eq_of_val_eq same
  cases quiet with
  | suppressed forbidden => exact .of_suppressed (by rw [host]; exact forbidden)
  | ownSource rejects own => exact .inl (by rw [host]; exact ⟨rejects, own⟩)
  | noErrorAbout about => exact .of_noErrorAbout about
  | notOurs held _ none_ =>
    exact .inr (.inr ⟨fun clock same => by rw [at_ same, takes, none_], .inl (by rw [host]; exact held)⟩)
  | noHop silent =>
    have no := inv.no_reply4 (c₀ := c₀) fresh z silent
    cases taken : (st.takenFor4 s.host.now z.invoking).v4 with
    | some _ =>
      exact .inr (.inl ⟨s.host.now, rfl, by rw [taken]; rfl, by rw [host, rows4, paths, takes]; exact no⟩)
    | none =>
      refine .inr (.inr ⟨fun clock same => by rw [at_ same]; exact taken, .inr ?_⟩)
      rw [takes] at taken
      rw [((hostView c e4 e6 r4 r6 s.host).arrivesFor4_named _ _).2.1 taken] at no
      rw [host, rows4, paths]
      simpa only [← ordered_reply4_iff (r6 := st.routes6) inv.paths.failed, hostConfigTaking_none] using no

/-- Without static routes the host takes nothing in. -/
theorem hostView_arrives_noRoutes {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (source destination : U32) :
    (hostView c e4 e6 [] r6 host).arrivesFor4 source destination = {} := by
  simp [IpAdmissionView.arrivesFor4, IpAdmissionView.takenFrom4, IpAdmissionView.takes4, IpAdmissionView.tried4, hostView,
    triedOrder_nil, selectRoute4_nil]

/-- Without static routes a next hop is on-link, by a Redirect or by the default router. -/
theorem hostView_nextHop4_noRoutes {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (routed : host.redirect4_set = true → staticOrDefault4 c e4 none = some host.redirect4_router) (clock : U64)
    (source destination : U32) (tos : U8) : (hostView c e4 e6 [] r6 host).nextHop4 clock source destination tos =
      hop4For c e4 (redirOf host) source destination tos := by
  simp only [IpAdmissionView.nextHop4, IpAdmissionView.takes4, IpAdmissionView.tried4, hostView, triedOrder_nil,
    selectRoute4_nil, Option.any_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact hop4Routed_of_routed (redirOf_none_or routed)

/-- The rule for a host without static routes: the end brings no error. -/
theorem Quiet4.quoteSilent (pathsInv : PathsInv c (redirOf s.host) q.paths) (usable : RedirUsable e4 c (redirOf s.host))
    (routed : s.host.redirect4_set = true → staticOrDefault4 c e4 none = some s.host.redirect4_router)
    {z : Zero} (destined : destined4 (hostOf c e4 e6 g4 g6) (destination4 z.header) = true)
    (quiet : Quiet4 (hostOf c e4 e6 g4 g6) (hostView c e4 e6 [] r6 s.host) z) :
    expireReasm4QuoteSilent (hostOf c e4 e6 g4 g6) q.paths z := by
  cases quiet with
  | suppressed forbidden => exact .inr (.inr (.inr fun _ _ response => absurd forbidden response.fields.not_suppressed))
  | ownSource rejects own => exact .inl (.inr ⟨rejects, own⟩)
  | noErrorAbout about => exact .inr (.inr (.inl about))
  | notOurs held single _ =>
    unfold destined4 at destined
    rw [held, single.1, single.2] at destined; simp at destined
  | noHop silent =>
    refine .inr (.inr (.inr fun out x response => ?_))
    let from_ : U32 := ⟨out.header.src⟩
    have own : (hostView c e4 e6 [] r6 s.host).holds4 from_ = true := by
      have both := (IpAdmissionView.taking_local4 (hostView c e4 e6 [] r6 s.host) e6 g4 g6 0#u32 0#u32 from_).mp
        (by rw [hostView_arrives_noRoutes, hostConfigTaking_none]; exact response.fields.src_own)
      rw [hostView_arrives_noRoutes] at both
      exact both.resolve_right fun no => by cases no
    have none_ := silent from_ (.inr own)
    rw [hostView_nextHop4_noRoutes routed] at none_
    unfold Whole.key4Datagram
    rw [response.fields.dst_eq]
    exact no_firstHop4_any_tos c e4 e6 g4 g6 _ q.paths pathsInv usable from_ _ 0#u8 none_ _

end IpLayerTop

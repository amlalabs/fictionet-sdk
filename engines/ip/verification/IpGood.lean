import IpKeptDelivered6
import IpKeptIcmpOptions4
import IpKeptSent

namespace IpSpec

open Interface
open FictionetSpec.Ip (v4Protocol v4Ihl)

/-- What every reachable spec machine satisfies, apart from the Rust state. -/
structure Good (cfg : Config) (m : Machine) : Prop where
  fits : m.Fits cfg
  distinct : SlotsDistinct m
  oneRoute : (m.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup
  onePath : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup
  pathFamily : ∀ e ∈ m.pathMtu, e.source.length = e.destination.length
  routeFamily : ∀ r ∈ m.routes, r.gateway.length = if r.ipv6 then 16 else 4
  oneFailed : m.failed.Nodup
  freshSlots : Fresh cfg m
  zeroHeaders : ∀ e ∈ m.slots, ZeroHasHeader e
  idle : m.controls = [] ∧ m.errors = []

theorem Good.start (cfg : Config) (valid : cfg.Valid) (now : Nat) : Good cfg (start cfg now) := by
  cases valid
  refine ⟨start_fits cfg now, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Interface.start, SlotsDistinct, Fresh]

/-- Spec-side invariants found after the freeze: facts about the spec machine,
proved from `start` (`Kept.start`) through every admitted step
(`Kept.admitted`). -/
structure Kept (cfg : Config) (m : Machine) : Prop where
  /-- Every stored offset-zero fragment holds its fixed header and the Next
  Header octet it names lies inside it (RFC 791 3.2 step 11, RFC 8200 4.5). An
  IPv4 one is the datagram's own header with its Protocol field (`zero4of`), so
  it is a prefix of what it quotes. That clause is for IPv4 only: an IPv6 stored
  header has the Next Header octet that named the Fragment header changed
  (`zero6of`), so it is not a prefix of `invoking`. -/
  zeroStored : ∀ e ∈ m.slots, ∀ z, e.2.zero = some z →
    headerOf e.1 ≤ z.header.length ∧ z.nextHeaderField < z.header.length ∧
    (∀ a b c d, e.1 = .v4 a b c d → z.header = header4 z.invoking ∧
      z.header.length ≤ 60 ∧ z.nextHeaderField = 9 ∧ z.nextHeader = v4Protocol z.invoking)
  /-- Every kept fragment's ECN is a two-bit field (RFC 3168 5). -/
  ecn : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.ecn < 4
  /-- Every held IPv6 delivery is its whole packet (RFC 8200 3, RFC 2675 2). -/
  delivered6 : ∀ d ∈ m.delivered, d.ipv6 = true →
    40 + payloadLength6 d.invoking = d.invoking.length
  /-- Every Path MTU row's TOS is normalized for its family: an IPv4 path is
  keyed by TOS (RFC 1191 3, RFC 1122 3.3.1.2) and an IPv6 path has none
  (RFC 8201). `setPathMtu` and `pathEntry` store `routeTos`. -/
  pathNormal : ∀ e ∈ m.pathMtu, routeTos e.ipv6 e.tos = e.tos
  /-- Every stored IPv4 offset-zero header is as long as its IHL says, its
  options passed the receive checks, and the quoted datagram fits its 16-bit
  Total Length (RFC 791 3.1, 3.2 step 11; RFC 1122 3.2.1.8). -/
  zero4 : ∀ e ∈ m.slots, ∀ z, e.2.zero = some z → ∀ a b c d, e.1 = .v4 a b c d →
    z.header.length = v4Ihl z.header * 4 ∧ optionsFault4 z.header = none ∧
      z.invoking.length ≤ 65535
  /-- Every stored IPv6 offset-zero header, the headers before the Fragment
  header, fits a Payload Length of 65,535 after the fixed header: a first
  fragment is kept only when its reassembled packet's Payload Length can be
  at most 65,535 (RFC 8200 4.5, `Queueable`). -/
  zero6 : ∀ e ∈ m.slots, ∀ z, e.2.zero = some z → ∀ a b c, e.1 = .v6 a b c →
    z.header.length ≤ 40 + 65535
  /-- Every kept fragment ends at or before the known end of its datagram
  (RFC 791 3.2, RFC 1122 3.3.2, RFC 8200 4.5). -/
  ends : ∀ e ∈ m.slots, ∀ n, e.2.last = some n → ∀ f ∈ e.2.fragments, f.finish ≤ n
  /-- Every kept fragment ends within 65,535 octets (RFC 791 3.1 Total Length;
  RFC 8200 4.5). -/
  fragmentEnd : ∀ e ∈ m.slots, ∀ f ∈ e.2.fragments, f.finish ≤ 65535
  /-- Every queued ICMP message has at most 40 octets of options; an IPv4 one
  has an option area a sender may send (no option error, no Security option)
  and fits a 65,535-octet datagram with any encoding (RFC 791 3.1; RFC 1122
  3.2.2.6 for the reflected Echo options). -/
  icmpOptions4 : ∀ o ∈ m.icmpTransmitted, o.options.length ≤ 40 ∧ (o.ipv6 = false →
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (optionArea4 o.options) e true) ∧
    SecurityOk (optionArea4 o.options) ∧
    ∀ payload, IcmpEncoded o payload →
      20 + 4 * ((o.options.length + 3) / 4) + payload.length ≤ 65535)
  /-- Every kept sent packet is no longer than its family's quote room: the
  history keeps only the octets an ICMP error can quote (`Machine.record`;
  RFC 1812 4.3.2.3, RFC 4443 2.4(c)). -/
  sentLength : ∀ p ∈ m.sent, p.bytes.length ≤ quoteRoom p.ipv6
  /-- Every kept IPv4 sent packet holds its whole header, and its option area
  is one a sender may write: no option error in sender mode and only assigned
  Security levels (RFC 791 3.1). Every IPv4 packet the host sends meets
  `SendOptions4` (`Emits4`) or is a fragment of such a datagram (`Fragments4`,
  RFC 791 3.2), and its header is at most 60 of the 548 octets kept. -/
  sentOptions4 : ∀ p ∈ m.sent, p.ipv6 = false → 20 ≤ v4Ihl p.bytes * 4 ∧
    v4Ihl p.bytes * 4 ≤ p.bytes.length ∧
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError ((header4 p.bytes).drop 20) e true) ∧
    IpSpec.SecurityOk ((header4 p.bytes).drop 20)
  /-- No two kept fragments of an IPv6 packet overlap: an overlapping one
  gives the packet up (RFC 5722 4, `Receive6.overlap`), so a completed IPv6
  packet has one reassembly (`Reassembles`). -/
  apart6 : ∀ e ∈ m.slots, ∀ a b c, e.1 = .v6 a b c →
    e.2.fragments.Pairwise (fun x y => ¬ Overlap x y)
  /-- The octet a stored IPv6 offset-zero header names its Fragment header
  with is the IPv6 header's Next Header or an extension header's first
  octet (RFC 8200 4, 4.5), never one of octets 0 to 5. -/
  field6 : ∀ e ∈ m.slots, ∀ z, e.2.zero = some z → ∀ a b c, e.1 = .v6 a b c →
    6 ≤ z.nextHeaderField
  /-- A reassembly whose end is known holds a fragment: the end is set only
  by a kept fragment with M clear (`FinalEnd`; RFC 791 3.2 step (10), RFC
  8200 4.5), and a given-up reassembly forgets it (`abandon`). -/
  known : ∀ e ∈ m.slots, ∀ n, e.2.last = some n → e.2.fragments ≠ []

theorem Kept.start (cfg : Config) (now : Nat) : Kept cfg (start cfg now) :=
  ⟨by simp [Interface.start], by simp [Interface.start], by simp [Interface.start],
    by simp [Interface.start], by simp [Interface.start], by simp [Interface.start],
    by simp [Interface.start], by simp [Interface.start], icmpOptions4_start cfg now,
    sentLength_start cfg now, sentOptions4_start cfg now, by simp [Interface.start],
    by simp [Interface.start], by simp [Interface.start]⟩

theorem slotsOk_of {cfg : Config} {m : Machine} (headers : ∀ e ∈ m.slots, ZeroHasHeader e)
    (k : Kept cfg m) : SlotsOk m := by
  intro e mem
  refine ⟨?_, k.ecn e mem, k.fragmentEnd e mem, k.ends e mem, k.apart6 e mem, k.known e mem⟩
  intro z stored
  obtain ⟨header, named, v4⟩ := k.zeroStored e mem z stored
  exact ⟨header, named, v4, headers e mem z stored, k.zero4 e mem z stored,
    k.zero6 e mem z stored, k.field6 e mem z stored⟩

theorem slotsOk_kept {cfg : Config} {m : Machine} (ok : SlotsOk m)
    (delivered : DeliveredWhole6 m) (normal : ∀ e ∈ m.pathMtu, routeTos e.ipv6 e.tos = e.tos)
    (icmp : IcmpOptions4 m) (sentLength : SentLength m) (sentOptions4 : SentOptions4 m) :
    (∀ e ∈ m.slots, ZeroHasHeader e) ∧ Kept cfg m := by
  refine ⟨fun e mem z stored => ((ok e mem).1 z stored).2.2.2.1,
    ⟨?_, fun e mem => (ok e mem).2.1, delivered, normal,
      fun e mem z stored => ((ok e mem).1 z stored).2.2.2.2.1,
      fun e mem z stored => ((ok e mem).1 z stored).2.2.2.2.2.1,
      fun e mem => (ok e mem).2.2.2.1, fun e mem => (ok e mem).2.2.1, icmp, sentLength,
      sentOptions4, fun e mem => (ok e mem).2.2.2.2.1,
      fun e mem z stored => ((ok e mem).1 z stored).2.2.2.2.2.2,
      fun e mem => (ok e mem).2.2.2.2.2⟩⟩
  intro e mem z stored
  obtain ⟨header, named, v4, _⟩ := (ok e mem).1 z stored
  exact ⟨header, named, v4⟩

theorem icmpDrain_idle {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after) :
    after.controls = [] ∧ after.errors = [] := by
  induction h with
  | done _ controls errors => exact ⟨controls, errors⟩
  | control => assumption
  | error => assumption

theorem transition_idle {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after) (idle : s.controls = [] ∧ s.errors = []) :
    after.controls = [] ∧ after.errors = [] := by
  cases h <;> first
  | exact icmpDrain_idle (by assumption)
  | exact idle

theorem admitted_idle {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after) (idle : s.controls = [] ∧ s.errors = []) :
    after.controls = [] ∧ after.errors = [] := by
  cases h with
  | accept action => exact transition_idle action idle
  | congested => exact idle

theorem dispatch4_tables {cfg h payload fr rp inv} {s s' : Machine}
    (h : Dispatch4 cfg h payload fr rp inv s s') :
    s'.routes = s.routes ∧ s'.pathMtu = s.pathMtu ∧ s'.failed = s.failed := by
  cases h <;> first
  | exact ⟨rfl, rfl, rfl⟩
  | (simp only [Machine.report, Machine.drop]; split <;> exact ⟨rfl, rfl, rfl⟩)

theorem dispatch6_tables {cfg p limit protocol position fr lm} {s s' : Machine}
    (h : Dispatch6 cfg p limit protocol position fr lm s s') :
    s'.routes = s.routes ∧ s'.pathMtu = s.pathMtu ∧ s'.failed = s.failed := by
  cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem receive4_tables {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') :
    s'.routes = s.routes ∧ s'.pathMtu = s.pathMtu ∧ s'.failed = s.failed := by
  cases h with
  | whole =>
      rename_i dispatch
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with eq | ⟨_, eq⟩ <;>
        subst eq <;> (have facts := dispatch4_tables dispatch; exact facts)
  | finish =>
      rename_i dispatch
      have facts := dispatch4_tables dispatch
      exact facts
  | badOption | sourceRouteFailed =>
      simp only [Machine.report, Machine.drop]; split <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem receive6_tables {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fr : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fr s') :
    s'.routes = s.routes ∧ s'.pathMtu = s.pathMtu ∧ s'.failed = s.failed := by
  induction h with
  | upper => exact dispatch6_tables (by assumption)
  | atomic | finish => assumption
  | problem | unaligned | tooLong | headless =>
      simp only [Machine.report, Machine.drop]; split <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem nextHop_oneRoute {cfg : Config} {s : Machine} {v : Bool} {src dst hop : List UInt8}
    {tos : Nat} {routes : List Route} (h : NextHop cfg s v src dst tos hop routes)
    (d : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := by
  cases h with
  | direct | cached => exact d
  | default g remote absent usable =>
      have none : s.routes.find? (·.on v dst tos) = none := by
        simpa [Machine.route] using absent
      have each := List.find?_eq_none.mp none
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨d, List.nodup_singleton _, ?_⟩
      intro a ha b hb eq
      obtain ⟨r, mem, rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_singleton] at hb
      have key := eq.trans hb
      have hit : r.on v dst tos = true := by
        simp only [Prod.mk.injEq] at key
        simp [Route.on, key.1, key.2.1, key.2.2]
      exact each r mem hit

theorem icmpRoute_oneRoute {cfg : Config} {s : Machine} {o : IcmpOutgoing}
    {hop : List UInt8} {routes : List Route} (h : IcmpRoute cfg s o hop routes)
    (d : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup :=
  nextHop_oneRoute h.1 d

theorem rerouted_key {cfg : Config} {s : Machine} {v : Bool} {g : List UInt8} {r r' : Route}
    (h : Rerouted cfg s v g r r') :
    (r'.ipv6, r'.destination, r'.tos) = (r.ipv6, r.destination, r.tos) := by
  unfold Rerouted at h
  split at h
  · simp only [h.1, h.2.1, h.2.2.1]
  · rw [h]

theorem rerouted_keys {cfg : Config} {s : Machine} {v : Bool} {g : List UInt8}
    (rs routes : List Route) (len : routes.length = rs.length)
    (each : ∀ e ∈ rs.zip routes, Rerouted cfg s v g e.1 e.2) :
    routes.map (fun r => (r.ipv6, r.destination, r.tos)) =
      rs.map (fun r => (r.ipv6, r.destination, r.tos)) := by
  induction rs generalizing routes with
  | nil => have eq := List.eq_nil_of_length_eq_zero len; subst eq; rfl
  | cons r rs ih =>
      cases routes with
      | nil => simp at len
      | cons r' routes =>
          simp only [List.map_cons]
          rw [rerouted_key (each (r, r') List.mem_cons_self)]
          rw [ih routes (by simpa using len)
            (fun e mem => each e (List.mem_cons_of_mem _ mem))]

theorem redirect_routeKeys (s : Machine) (v : Bool) (sender dst : List UInt8)
    (tos : Option Nat) (g : List UInt8) :
    (s.redirect v sender dst tos g).routes.map (fun r => (r.ipv6, r.destination, r.tos)) =
      s.routes.map (fun r => (r.ipv6, r.destination, r.tos)) := by
  simp only [Machine.redirect, List.map_map]
  apply List.map_congr_left
  intro r _
  dsimp
  split <;> rfl

theorem pathsAfterRoutes_keys (ps : List PathMtu) (before after : List Route) :
    (pathsAfterRoutes ps before after).map (fun e => (e.ipv6, e.source, e.destination, e.tos)) =
      ps.map (fun e => (e.ipv6, e.source, e.destination, e.tos)) := by
  simp only [pathsAfterRoutes, List.map_map]
  apply List.map_congr_left
  intro e _
  dsimp
  split <;> rfl

theorem pathsAfterRoutes_pathFamily {ps : List PathMtu} (before after : List Route)
    (family : ∀ e ∈ ps, e.source.length = e.destination.length) :
    ∀ e ∈ pathsAfterRoutes ps before after, e.source.length = e.destination.length := by
  intro e mem
  change e ∈ ps.map _ at mem
  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
  rw [← eq]
  split <;> exact family old oldMem

theorem markFailed_oneFailed (s : Machine) (v : Bool) (g : List UInt8)
    (d : s.failed.Nodup) : (s.markFailed v g).failed.Nodup := by
  refine List.nodup_append.mpr ⟨d.sublist List.filter_sublist, List.nodup_singleton _, ?_⟩
  intro a ha b hb eq
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at ha
  simp only [List.mem_singleton] at hb
  exact ha.2 (eq.trans hb)

theorem icmpAction_routeKeys {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (h : IcmpAction cfg s c effect) :
    (effect.apply s).routes.map (fun r => (r.ipv6, r.destination, r.tos)) =
      s.routes.map (fun r => (r.ipv6, r.destination, r.tos)) := by
  cases h <;> first
  | rfl
  | exact redirect_routeKeys _ _ _ _ _ _
  | (unfold reportReceived; dsimp only; split <;> rfl)

theorem icmpAction_oneFailed {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (h : IcmpAction cfg s c effect) (d : s.failed.Nodup) : (effect.apply s).failed.Nodup := by
  cases h <;> first
  | exact d
  | exact d.sublist List.filter_sublist
  | (unfold reportReceived; dsimp only; split <;> exact d)

theorem errorAction_tables {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (h : ErrorAction cfg s r effect) :
    (effect.apply s).routes = s.routes ∧ (effect.apply s).pathMtu = s.pathMtu ∧
      (effect.apply s).failed = s.failed := by
  cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem icmpDrain_oneRoute {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after)
    (d : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (after.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := by
  induction h with
  | done => exact d
  | control s after c rest effect head action drain ih =>
      apply ih
      have key := icmpAction_routeKeys action
      rw [← key] at d
      exact d
  | error s after r rest effect head action drain ih =>
      apply ih
      have tables := errorAction_tables action
      rw [← tables.1] at d
      exact d

theorem icmpDrain_oneFailed {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after)
    (d : s.failed.Nodup) : after.failed.Nodup := by
  induction h with
  | done => exact d
  | control s after c rest effect head action drain ih =>
      have kept := icmpAction_oneFailed action d
      exact ih kept
  | error s after r rest effect head action drain ih =>
      apply ih
      have tables := errorAction_tables action
      rw [← tables.2.2] at d
      exact d

theorem transition_oneRoute {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after)
    (d : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (after.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      apply icmpDrain_oneRoute handled
      rw [(receive4_tables receive).1]
      exact d
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      apply icmpDrain_oneRoute handled
      rw [(receive6_tables receive).1]
      exact d
  | tick =>
      apply icmpDrain_oneRoute (by assumption)
      exact d
  | portUnreachable4 | portUnreachable6 =>
      apply icmpDrain_oneRoute (by assumption)
      simp only [Machine.report]; split <;> exact d
  | send4 | send6 | probe4 | probe6 | sendFragments4 | sendFragments6 =>
      exact nextHop_oneRoute (by assumption) d
  | emitIcmp4 | emitIcmp4Fragments | emitIcmp6 | emitIcmp6Fragments =>
      exact icmpRoute_oneRoute (by assumption) d
  | redirect => rw [redirect_routeKeys]; exact d
  | adviseNegative | linkFailureCurrent =>
      rename_i moved
      rw [rerouted_keys _ _ moved.1 moved.2]
      exact d
  | _ => exact d

theorem transition_oneFailed {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after) (d : s.failed.Nodup) : after.failed.Nodup := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      apply icmpDrain_oneFailed handled
      rw [(receive4_tables receive).2.2]
      exact d
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      apply icmpDrain_oneFailed handled
      rw [(receive6_tables receive).2.2]
      exact d
  | tick =>
      apply icmpDrain_oneFailed (by assumption)
      exact d
  | portUnreachable4 | portUnreachable6 =>
      apply icmpDrain_oneFailed (by assumption)
      simp only [Machine.report]; split <;> exact d
  | redirect | advisePositive => exact d.sublist List.filter_sublist
  | adviseNegative | linkFailureCurrent => exact markFailed_oneFailed _ _ _ d
  | _ => exact d

theorem pathEntry_key (s : Machine) (v : Bool) (src dst : List UInt8) (tos initial : Nat) :
    let e := s.pathEntry v src dst tos initial
    (e.ipv6, e.source, e.destination, e.tos) = (v, src, dst, routeTos v tos) := by
  unfold Machine.pathEntry
  cases found : s.pathMtu.find? (·.on v src dst tos) with
  | none => rfl
  | some e =>
      have hit := List.find?_some found
      simp only [PathMtu.on, Bool.and_eq_true, beq_iff_eq] at hit
      simp only [Option.getD_some, hit.1.1.1, hit.1.1.2, hit.1.2, hit.2]

theorem pathEntry_normalized (s : Machine) (v : Bool) (src dst : List UInt8) (tos initial : Nat) :
    let e := s.pathEntry v src dst tos initial
    routeTos e.ipv6 e.tos = e.tos := by
  have key := pathEntry_key s v src dst tos initial
  simp only [Prod.mk.injEq] at key
  dsimp only
  rw [key.1, key.2.2.2]
  cases v <;> rfl

theorem putPath_onePath (s : Machine) (e : PathMtu)
    (normalized : routeTos e.ipv6 e.tos = e.tos)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    ((s.putPath e).map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  unfold Machine.putPath
  simp only [List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr
    ⟨d.sublist (List.filter_sublist.map _), List.nodup_singleton _, ?_⟩
  intro a ha b hb eq
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp ha
  have miss := (List.mem_filter.mp mem).2
  simp only [List.mem_singleton] at hb
  have key := eq.trans hb
  simp only [Prod.mk.injEq] at key
  have hit : p.on e.ipv6 e.source e.destination e.tos = true := by
    simp [PathMtu.on, normalized, key.1, key.2.1, key.2.2.1, key.2.2.2]
  simp [hit] at miss

theorem putPath_pathFamily (s : Machine) (e : PathMtu)
    (family : ∀ p ∈ s.pathMtu, p.source.length = p.destination.length)
    (newFamily : e.source.length = e.destination.length) :
    ∀ p ∈ s.putPath e, p.source.length = p.destination.length := by
  intro p mem
  rcases List.mem_append.mp mem with mem | mem
  · exact family p (List.mem_of_mem_filter mem)
  · exact (List.mem_singleton.mp mem) ▸ newFamily

theorem setPathMtu_onePath (s : Machine) (v : Bool) (src dst : List UInt8) (tos mtu : Nat)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    ((s.setPathMtu v src dst tos mtu).pathMtu.map
      (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  have norm : routeTos v (routeTos v tos) = routeTos v tos := by cases v <;> rfl
  simpa only [Machine.putPath, Machine.setPathMtu, PathMtu.on, norm] using
    putPath_onePath s ⟨v, src, dst, routeTos v tos, mtu, none, none, none, none⟩ norm d

theorem setPathMtu_pathFamily (s : Machine) (v : Bool) (src dst : List UInt8) (tos mtu : Nat)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length)
    (newFamily : src.length = dst.length) :
    ∀ e ∈ (s.setPathMtu v src dst tos mtu).pathMtu,
      e.source.length = e.destination.length := by
  simpa only [Machine.putPath, Machine.setPathMtu, PathMtu.on,
    show routeTos v (routeTos v tos) = routeTos v tos by cases v <;> rfl] using
    putPath_pathFamily s ⟨v, src, dst, routeTos v tos, mtu, none, none, none, none⟩ family newFamily

theorem receivedPmtu_onePath {cfg : Config} {s : Machine} (c : Control)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    ((receivedPmtu cfg s c).map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  unfold receivedPmtu
  cases c.ipv6 <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Bool.true_and]
  · split
    · apply putPath_onePath _ _ _ d
      exact pathEntry_normalized _ _ _ _ _ _
    · exact d
  · split
    · split
      · exact d
      · apply putPath_onePath _ _ _ d
        exact pathEntry_normalized _ _ _ _ _ _
    · exact d

theorem probeSucceeded_pathKeys (s : Machine) (v : Bool) (src dst : List UInt8) (tos mtu : Nat) :
    ((s.probeSucceeded v src dst tos mtu).pathMtu.map
      (fun e => (e.ipv6, e.source, e.destination, e.tos))) =
      s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos)) := by
  simp only [Machine.probeSucceeded, List.map_map]
  apply List.map_congr_left
  intro e _
  dsimp
  split <;> rfl

theorem icmpAction_onePath {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (h : IcmpAction cfg s c effect)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    ((effect.apply s).pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  cases h <;> first
  | exact d
  | (change ((pathsAfterRoutes _ _ _).map _).Nodup; rw [pathsAfterRoutes_keys]; exact d)
  | (unfold reportReceived; dsimp only; split
     · exact d
     · exact receivedPmtu_onePath _ d)

theorem icmpDrain_onePath {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    (after.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  induction h with
  | done => exact d
  | control s after c rest effect head action drain ih =>
      have kept := icmpAction_onePath action d
      exact ih kept
  | error s after r rest effect head action drain ih =>
      apply ih
      have tables := errorAction_tables action
      rw [← tables.2.1] at d
      exact d

theorem transition_onePath {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    (after.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      apply icmpDrain_onePath handled
      rw [(receive4_tables receive).2.1]
      exact d
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      apply icmpDrain_onePath handled
      rw [(receive6_tables receive).2.1]
      exact d
  | tick => apply icmpDrain_onePath (by assumption); exact d
  | portUnreachable4 | portUnreachable6 =>
      apply icmpDrain_onePath (by assumption)
      simp only [Machine.report]; split <;> exact d
  | probe4 | probe6 =>
      apply putPath_onePath _ _ _ d
      exact pathEntry_normalized _ _ _ _ _ _
  | redirect | adviseNegative | linkFailureCurrent =>
      change ((pathsAfterRoutes _ _ _).map _).Nodup
      rw [pathsAfterRoutes_keys]
      exact d
  | probeSucceeded => rw [probeSucceeded_pathKeys]; exact d
  | _ => exact d

theorem address4_lengths (p : List UInt8) (long : 20 ≤ p.length) :
    (source4 p).length = 4 ∧ (destination4 p).length = 4 := by
  simp only [source4, destination4, FictionetSpec.Ip.slice, List.length_take, List.length_drop]
  omega

theorem address6_lengths (p : List UInt8) (long : 40 ≤ p.length) :
    (source6 p).length = 16 ∧ (destination6 p).length = 16 := by
  simp only [source6, destination6, FictionetSpec.Ip.slice, List.length_take, List.length_drop]
  omega

theorem quoteMatches4_lengths {q : List UInt8} {sent : SentPacket}
    (hit : quoteMatches false q sent = true) :
    (source4 q).length = 4 ∧ (destination4 sent.bytes).length = 4 := by
  have long : 20 ≤ (q.take 548).length := by
    unfold quoteMatches quoteRoom at hit
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hit
    omega
  have original : 20 ≤ q.length := by simp only [List.length_take] at long; omega
  refine ⟨(address4_lengths q original).1, ?_⟩
  have sentLong : 20 ≤ sent.bytes.length := by
    by_contra short
    have opts : options4 sent.bytes = [] := by
      have shortHeader : (header4 sent.bytes).length ≤ 20 := by
        simp only [header4, List.length_take]
        omega
      have drop : (header4 sent.bytes).drop 20 = [] := List.drop_eq_nil_iff.mpr shortHeader
      simp [options4, drop, optionList]
    have eq : destination4 (q.take 548) = destination4 sent.bytes := by
      unfold quoteMatches quoteRoom at hit
      simp only [Bool.false_eq_true, ↓reduceIte, opts, List.filter_nil, List.any_nil,
        Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hit
      tauto
    have sized := congrArg List.length eq
    rw [(address4_lengths (q.take 548) long).2] at sized
    simp only [destination4, FictionetSpec.Ip.slice, List.length_take, List.length_drop] at sized
    omega
  exact (address4_lengths sent.bytes sentLong).2

theorem quoteMatches6_lengths {q : List UInt8} {sent : SentPacket}
    (hit : quoteMatches true q sent = true) :
    (source6 q).length = 16 ∧ (destination6 q).length = 16 := by
  have long : 40 ≤ (q.take 1232).length := by
    unfold quoteMatches quoteRoom at hit
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hit
    omega
  apply address6_lengths
  simp only [List.length_take] at long
  omega

theorem pathEntry_pathFamily (s : Machine) (v : Bool) (src dst : List UInt8) (tos initial : Nat)
    (family : src.length = dst.length) :
    (s.pathEntry v src dst tos initial).source.length =
      (s.pathEntry v src dst tos initial).destination.length := by
  have key := pathEntry_key s v src dst tos initial
  simp only [Prod.mk.injEq] at key
  rw [key.2.1, key.2.2.1]
  exact family

theorem receivedPmtu_pathFamily {cfg : Config} {s : Machine} (c : Control)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ receivedPmtu cfg s c, e.source.length = e.destination.length := by
  cases v : c.ipv6 with
  | false =>
      unfold receivedPmtu
      simp only [v, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      split
      · rename_i active
        have present : (s.sent.find? (quoteMatches false (errorQuote c))).isSome = true := by
          simp only [Bool.and_eq_true] at active
          exact active.2
        cases found : s.sent.find? (quoteMatches false (errorQuote c)) with
        | none => simp [found] at present
        | some sent =>
            simp only [Option.map_some, Option.getD_some]
            apply putPath_pathFamily _ _ family
            apply pathEntry_pathFamily
            have lengths := quoteMatches4_lengths (List.find?_some found)
            exact lengths.1.trans lengths.2.symm
      · exact family
  | true =>
      unfold receivedPmtu
      simp only [v, ↓reduceIte, Bool.true_and]
      split
      · rename_i active
        split
        · exact family
        · apply putPath_pathFamily _ _ family
          apply pathEntry_pathFamily
          have present : (s.sent.find? (quoteMatches true (errorQuote c))).isSome = true := by
            simp only [Bool.and_eq_true] at active
            exact active.2
          cases found : s.sent.find? (quoteMatches true (errorQuote c)) with
          | none => simp [found] at present
          | some sent =>
              have lengths := quoteMatches6_lengths (List.find?_some found)
              exact lengths.1.trans lengths.2.symm
      · exact family

theorem icmpAction_pathFamily {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (h : IcmpAction cfg s c effect)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ (effect.apply s).pathMtu, e.source.length = e.destination.length := by
  cases h <;> first
  | exact family
  | exact pathsAfterRoutes_pathFamily _ _ family
  | (unfold reportReceived; dsimp only; split
     · exact family
     · exact receivedPmtu_pathFamily _ family)

theorem icmpDrain_pathFamily {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ after.pathMtu, e.source.length = e.destination.length := by
  induction h with
  | done => exact family
  | control s after c rest effect head action drain ih =>
      have kept := icmpAction_pathFamily action family
      exact ih kept
  | error s after r rest effect head action drain ih =>
      apply ih
      have tables := errorAction_tables action
      rw [← tables.2.1] at family
      exact family

theorem probeSucceeded_pathFamily (s : Machine) (v : Bool) (src dst : List UInt8) (tos mtu : Nat)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ (s.probeSucceeded v src dst tos mtu).pathMtu,
      e.source.length = e.destination.length := by
  intro e mem
  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
  split at eq <;> subst eq <;> exact family old oldMem

theorem transition_pathFamily {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ after.pathMtu, e.source.length = e.destination.length := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      apply icmpDrain_pathFamily handled
      rw [(receive4_tables receive).2.1]
      exact family
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      apply icmpDrain_pathFamily handled
      rw [(receive6_tables receive).2.1]
      exact family
  | tick => apply icmpDrain_pathFamily (by assumption); exact family
  | portUnreachable4 | portUnreachable6 =>
      apply icmpDrain_pathFamily (by assumption)
      simp only [Machine.report]; split <;> exact family
  | probe4 =>
      rename_i req mtu bytes hop routes v allowed emits fresh route
      apply putPath_pathFamily _ _ family
      apply pathEntry_pathFamily
      have ok := allowed.2.2.2
      simp only [v, Bool.false_eq_true, ↓reduceIte] at ok
      exact ok.1.2.1.trans ok.1.2.2.1.symm
  | probe6 =>
      rename_i req mtu bytes hop routes v allowed emits route
      apply putPath_pathFamily _ _ family
      apply pathEntry_pathFamily
      have ok := allowed.2.2.2
      simp only [v, ↓reduceIte] at ok
      exact ok.1.2.1.trans ok.1.2.2.1.symm
  | redirect | adviseNegative | linkFailureCurrent =>
      exact pathsAfterRoutes_pathFamily _ _ family
  | probeSucceeded => exact probeSucceeded_pathFamily _ _ _ _ _ _ family
  | _ => exact family

theorem admitted_oneRoute {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after)
    (d : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (after.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := by
  cases h with
  | accept action => exact transition_oneRoute action d
  | congested => exact d

theorem admitted_onePath {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    (after.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  cases h with
  | accept action => exact transition_onePath action d
  | congested => exact d

theorem admitted_pathFamily {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ after.pathMtu, e.source.length = e.destination.length := by
  cases h with
  | accept action => exact transition_pathFamily action family
  | congested => exact family

theorem admitted_oneFailed {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after) (d : s.failed.Nodup) : after.failed.Nodup := by
  cases h with
  | accept action => exact transition_oneFailed action d
  | congested => exact d

theorem admitted_freshSlots {cfg : Config} (valid : cfg.Valid) {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after) (fresh : Fresh cfg s) : Fresh cfg after := by
  cases h with
  | accept action => exact transition_fresh valid action fresh
  | congested => exact fresh

theorem put_zeroHeaders (s : Machine) (k : Key) (v : Option Reassembly)
    (headers : ∀ e ∈ s.slots, ZeroHasHeader e)
    (newHeader : ∀ r, v = some r → ZeroHasHeader (k, r)) :
    ∀ e ∈ (s.put k v).slots, ZeroHasHeader e := by
  rw [Machine.put_eq]
  intro e mem
  rcases List.mem_append.mp mem with old | new
  · exact headers e (List.mem_of_mem_filter old)
  · cases v with
    | none => cases new
    | some r =>
        have eq := List.mem_singleton.mp new
        subst e
        exact newHeader r rfl

theorem accumulate_zeroHeaders (s : Machine) (k : Key) (g : Fragment) (z : Option Zero)
    (headers : ∀ e ∈ s.slots, ZeroHasHeader e)
    (newHeader : ∀ zero, z = some zero → headerOf k ≤ zero.invoking.length) :
    ZeroHasHeader (k, accumulate s.now (s.lookup k) g z) := by
  intro zero stored
  cases old : s.lookup k with
  | none =>
      simp only [old, accumulate] at stored
      exact newHeader zero stored
  | some r =>
      obtain ⟨⟨oldKey, oldValue⟩, mem, key, value⟩ := lookup_mem old
      dsimp only at key value
      cases key
      cases value
      have previous := headers (k, r) mem
      simp only [old, accumulate] at stored
      cases z with
      | none => exact previous zero stored
      | some first =>
          have eq : first = zero := Option.some.inj stored
          subst zero
          exact newHeader first rfl

theorem zeroIf4_hasHeader {cfg : Config} {p : List UInt8} {b : LinkCast} {g : Fragment}
    (ok : WellFormed4 p) :
    ∀ zero, zeroIf4 cfg p b g = some zero → headerOf (key4 p) ≤ zero.invoking.length := by
  intro zero stored
  unfold zeroIf4 at stored
  split at stored
  · have eq := Option.some.inj stored
    subst zero
    change 20 ≤ (p.take (FictionetSpec.Ip.v4TotalLength p)).length
    simp only [List.length_take]
    have ihl := ok.2.2.1
    have total := ok.2.2.2.1
    have packetLong := ok.1
    omega
  · cases stored

theorem receive4_zeroHeaders {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b after) (headers : ∀ e ∈ s.slots, ZeroHasHeader e) :
    ∀ e ∈ after.slots, ZeroHasHeader e := by
  cases h with
  | whole =>
      rename_i dispatch
      rw [dispatch4_slots dispatch]
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with same | ⟨_, same⟩ <;> subst same
      · exact headers
      · exact put_zeroHeaders _ _ none headers (by intro r eq; cases eq)
  | finish =>
      rename_i dispatch
      rw [dispatch4_slots dispatch]
      exact put_zeroHeaders _ _ none headers (by intro r eq; cases eq)
  | keep =>
      apply put_zeroHeaders _ _ _ headers
      intro r eq
      cases eq
      exact accumulate_zeroHeaders _ _ _ _ headers (zeroIf4_hasHeader (by assumption))
  | irregularAbandon | ecnConflict | finishOversize =>
      exact put_zeroHeaders _ _ none headers (by intro r eq; cases eq)
  | badOption | sourceRouteFailed =>
      simp only [Machine.report, Machine.drop]; split <;> exact headers
  | _ => exact headers

theorem icmpDrain_zeroHeaders {cfg : Config} {s after : Machine}
    (h : IcmpDrain cfg s after) (headers : ∀ e ∈ s.slots, ZeroHasHeader e) :
    ∀ e ∈ after.slots, ZeroHasHeader e := by
  rw [icmpDrain_slots h]
  exact headers

theorem tick_zeroHeaders {cfg : Config} {s : Machine} (now : Nat)
    (headers : ∀ e ∈ s.slots, ZeroHasHeader e) :
    ∀ e ∈ (s.tick cfg now).slots, ZeroHasHeader e := by
  intro e mem
  exact headers e (List.mem_of_mem_filter mem)

theorem expire_zeroHeaders {cfg : Config} {s : Machine} (now : Nat)
    (headers : ∀ e ∈ s.slots, ZeroHasHeader e) :
    ∀ e ∈ (s.expire cfg now).slots, ZeroHasHeader e := by
  intro e mem
  exact headers e (List.mem_of_mem_filter mem)

theorem receive4_oneRoute {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b after)
    (d : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (after.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := by
  rw [(receive4_tables h).1]
  exact d

theorem receive6_oneRoute {cfg : Config} {s after : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fr : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fr after)
    (d : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (after.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := by
  rw [(receive6_tables h).1]
  exact d

theorem receive4_onePath {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b after)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    (after.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  rw [(receive4_tables h).2.1]
  exact d

theorem receive6_onePath {cfg : Config} {s after : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fr : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fr after)
    (d : (s.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup) :
    (after.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  rw [(receive6_tables h).2.1]
  exact d

theorem receive4_pathFamily {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b after)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ after.pathMtu, e.source.length = e.destination.length := by
  rw [(receive4_tables h).2.1]
  exact family

theorem receive6_pathFamily {cfg : Config} {s after : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fr : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fr after)
    (family : ∀ e ∈ s.pathMtu, e.source.length = e.destination.length) :
    ∀ e ∈ after.pathMtu, e.source.length = e.destination.length := by
  rw [(receive6_tables h).2.1]
  exact family

theorem receive4_oneFailed {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b after) (d : s.failed.Nodup) : after.failed.Nodup := by
  rw [(receive4_tables h).2.2]
  exact d

theorem receive6_oneFailed {cfg : Config} {s after : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fr : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fr after)
    (d : s.failed.Nodup) : after.failed.Nodup := by
  rw [(receive6_tables h).2.2]
  exact d

theorem admitted_otherFields {cfg : Config} (valid : cfg.Valid) {m m' : Machine} {msg : Message}
    (g : Good cfg m) (a : Admitted cfg m msg m') :
    m'.Fits cfg ∧ SlotsDistinct m' ∧
    (m'.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup ∧
    (m'.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup ∧
    (∀ e ∈ m'.pathMtu, e.source.length = e.destination.length) ∧
    m'.failed.Nodup ∧ Fresh cfg m' ∧ (m'.controls = [] ∧ m'.errors = []) :=
  ⟨a.fits g.fits, admitted_distinct a g.distinct, admitted_oneRoute a g.oneRoute,
    admitted_onePath a g.onePath, admitted_pathFamily a g.pathFamily,
    admitted_oneFailed a g.oneFailed, admitted_freshSlots valid a g.freshSlots,
    admitted_idle a g.idle⟩

/-! ## Route gateways keep their family's length

Every gateway a route can take is a configured default (`NextHop.default`,
`Rerouted`, through `Usable`) or the gateway of a valid Redirect
(`RedirectValid`), and `Config.Valid.gateways` and `RedirectValid` give each
its family's length (RFC 791 3.1, RFC 8200 3, RFC 1122 3.3.1.1). -/

theorem gateways_length {cfg : Config} (valid : cfg.Valid) {v : Bool} {g : List UInt8}
    (mem : g ∈ gateways cfg v) : g.length = if v then 16 else 4 := by
  cases v
  · exact valid.gateways.1 g mem
  · exact valid.gateways.2 g mem

theorem nextHop_routeFamily {cfg : Config} (valid : cfg.Valid) {s : Machine} {v : Bool}
    {src dst hop : List UInt8} {tos : Nat} {routes : List Route}
    (h : NextHop cfg s v src dst tos hop routes)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ routes, r.gateway.length = if r.ipv6 then 16 else 4 := by
  cases h with
  | direct | cached => exact fam
  | default g remote absent usable =>
      intro r mem
      rcases List.mem_append.mp mem with old | new
      · exact fam r old
      · rw [List.mem_singleton.mp new]
        exact gateways_length valid usable.1

theorem icmpRoute_routeFamily {cfg : Config} (valid : cfg.Valid) {s : Machine} {o : IcmpOutgoing}
    {hop : List UInt8} {routes : List Route} (h : IcmpRoute cfg s o hop routes)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ routes, r.gateway.length = if r.ipv6 then 16 else 4 :=
  nextHop_routeFamily valid h.1 fam

theorem redirect_routeFamily (s : Machine) (v : Bool) (sender dst : List UInt8)
    (tos : Option Nat) (g : List UInt8) (len : g.length = if v then 16 else 4)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ (s.redirect v sender dst tos g).routes,
      r.gateway.length = if r.ipv6 then 16 else 4 := by
  intro r mem
  simp only [Machine.redirect] at mem
  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
  subst eq
  split
  · rename_i hit
    simp only [Route.redirected, Bool.and_eq_true, beq_iff_eq] at hit
    rw [hit.1.1.1]
    exact len
  · exact fam old oldMem

theorem rerouted_routeFamily {cfg : Config} (valid : cfg.Valid) {s : Machine} {v : Bool}
    {g : List UInt8} (rs routes : List Route) (len : routes.length = rs.length)
    (each : ∀ e ∈ rs.zip routes, Rerouted cfg s v g e.1 e.2)
    (fam : ∀ r ∈ rs, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ routes, r.gateway.length = if r.ipv6 then 16 else 4 := by
  intro r' mem
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
  have hr : i < rs.length := len ▸ hi
  have pair : (rs[i], r') ∈ rs.zip routes := by
    rw [← eq]
    exact List.mem_iff_getElem.mpr ⟨i, by simp [hr, hi], by simp⟩
  have moved := each _ pair
  unfold Rerouted at moved
  dsimp only at moved
  split at moved
  · rename_i hit
    rw [moved.1, hit.1]
    exact gateways_length valid moved.2.2.2.2.1
  · rw [moved]
    exact fam _ (List.getElem_mem hr)

theorem icmpAction_routeFamily {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (h : IcmpAction cfg s c effect)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ (effect.apply s).routes, r.gateway.length = if r.ipv6 then 16 else 4 := by
  cases h with
  | redirect4 code gateway q family message known complete valid =>
      exact redirect_routeFamily _ _ _ _ _ _ valid.2.2 fam
  | _ =>
      first
      | exact fam
      | (unfold reportReceived; dsimp only; split <;> exact fam)

theorem icmpDrain_routeFamily {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ after.routes, r.gateway.length = if r.ipv6 then 16 else 4 := by
  induction h with
  | done => exact fam
  | control s after c rest effect head action drain ih =>
      have moved := icmpAction_routeFamily action fam
      exact ih moved
  | error s after r rest effect head action drain ih =>
      have tables := errorAction_tables action
      have moved : ∀ r ∈ (effect.apply s).routes, r.gateway.length = if r.ipv6 then 16 else 4 := by
        rw [tables.1]
        exact fam
      exact ih moved

theorem transition_routeFamily {cfg : Config} (valid : cfg.Valid) {s after : Machine}
    {msg : Message} (h : Transition cfg s msg after)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ after.routes, r.gateway.length = if r.ipv6 then 16 else 4 := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      apply icmpDrain_routeFamily handled
      rw [(receive4_tables receive).1]
      exact fam
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      apply icmpDrain_routeFamily handled
      rw [(receive6_tables receive).1]
      exact fam
  | tick =>
      apply icmpDrain_routeFamily (by assumption)
      exact fam
  | portUnreachable4 | portUnreachable6 =>
      apply icmpDrain_routeFamily (by assumption)
      simp only [Machine.report]; split <;> exact fam
  | send4 | send6 | probe4 | probe6 | sendFragments4 | sendFragments6 =>
      exact nextHop_routeFamily valid (by assumption) fam
  | emitIcmp4 | emitIcmp4Fragments | emitIcmp6 | emitIcmp6Fragments =>
      exact icmpRoute_routeFamily valid (by assumption) fam
  | redirect =>
      rename_i ok
      exact redirect_routeFamily _ _ _ _ _ _ ok.2.2 fam
  | adviseNegative | linkFailureCurrent =>
      rename_i moved
      exact rerouted_routeFamily valid _ _ moved.1 moved.2 fam
  | _ => exact fam

theorem admitted_routeFamily {cfg : Config} (valid : cfg.Valid) {s after : Machine}
    {msg : Message} (h : Admitted cfg s msg after)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4) :
    ∀ r ∈ after.routes, r.gateway.length = if r.ipv6 then 16 else 4 := by
  cases h with
  | accept action => exact transition_routeFamily valid action fam
  | congested => exact fam

/-! ## Path MTU rows keep a normalized TOS

Every row is stored by `putPath` of a `pathEntry` (`receivedPmtu`, the
probes), whose TOS is `routeTos` (`pathEntry_normalized`); the other steps
change only a row's estimate or probe, never its key. -/

theorem putPath_pathNormal (s : Machine) (e : PathMtu)
    (normal : ∀ p ∈ s.pathMtu, routeTos p.ipv6 p.tos = p.tos)
    (new : routeTos e.ipv6 e.tos = e.tos) :
    ∀ p ∈ s.putPath e, routeTos p.ipv6 p.tos = p.tos := by
  intro p mem
  rcases List.mem_append.mp mem with mem | mem
  · exact normal p (List.mem_of_mem_filter mem)
  · exact (List.mem_singleton.mp mem) ▸ new

theorem pathsAfterRoutes_pathNormal {ps : List PathMtu} (before after : List Route)
    (normal : ∀ e ∈ ps, routeTos e.ipv6 e.tos = e.tos) :
    ∀ e ∈ pathsAfterRoutes ps before after, routeTos e.ipv6 e.tos = e.tos := by
  intro e mem
  change e ∈ ps.map _ at mem
  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
  rw [← eq]
  split <;> exact normal old oldMem

theorem receivedPmtu_pathNormal {cfg : Config} {s : Machine} (c : Control)
    (normal : ∀ e ∈ s.pathMtu, routeTos e.ipv6 e.tos = e.tos) :
    ∀ e ∈ receivedPmtu cfg s c, routeTos e.ipv6 e.tos = e.tos := by
  unfold receivedPmtu
  cases c.ipv6 <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Bool.true_and]
  · split
    · exact putPath_pathNormal _ _ normal (pathEntry_normalized _ _ _ _ _ _)
    · exact normal
  · split
    · split
      · exact normal
      · exact putPath_pathNormal _ _ normal (pathEntry_normalized _ _ _ _ _ _)
    · exact normal

theorem icmpAction_pathNormal {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (h : IcmpAction cfg s c effect)
    (normal : ∀ e ∈ s.pathMtu, routeTos e.ipv6 e.tos = e.tos) :
    ∀ e ∈ (effect.apply s).pathMtu, routeTos e.ipv6 e.tos = e.tos := by
  cases h <;> first
  | exact normal
  | exact pathsAfterRoutes_pathNormal _ _ normal
  | (unfold reportReceived; dsimp only; split
     · exact normal
     · exact receivedPmtu_pathNormal _ normal)

theorem icmpDrain_pathNormal {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after)
    (normal : ∀ e ∈ s.pathMtu, routeTos e.ipv6 e.tos = e.tos) :
    ∀ e ∈ after.pathMtu, routeTos e.ipv6 e.tos = e.tos := by
  induction h with
  | done => exact normal
  | control s after c rest effect head action drain ih =>
      have kept := icmpAction_pathNormal action normal
      exact ih kept
  | error s after r rest effect head action drain ih =>
      apply ih
      have tables := errorAction_tables action
      rw [← tables.2.1] at normal
      exact normal

theorem probeSucceeded_pathNormal (s : Machine) (v : Bool) (src dst : List UInt8) (tos mtu : Nat)
    (normal : ∀ e ∈ s.pathMtu, routeTos e.ipv6 e.tos = e.tos) :
    ∀ e ∈ (s.probeSucceeded v src dst tos mtu).pathMtu, routeTos e.ipv6 e.tos = e.tos := by
  intro e mem
  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
  split at eq <;> subst eq <;> exact normal old oldMem

theorem transition_pathNormal {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after)
    (normal : ∀ e ∈ s.pathMtu, routeTos e.ipv6 e.tos = e.tos) :
    ∀ e ∈ after.pathMtu, routeTos e.ipv6 e.tos = e.tos := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      apply icmpDrain_pathNormal handled
      rw [(receive4_tables receive).2.1]
      exact normal
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      apply icmpDrain_pathNormal handled
      rw [(receive6_tables receive).2.1]
      exact normal
  | tick => apply icmpDrain_pathNormal (by assumption); exact normal
  | portUnreachable4 | portUnreachable6 =>
      apply icmpDrain_pathNormal (by assumption)
      simp only [Machine.report]; split <;> exact normal
  | probe4 | probe6 =>
      exact putPath_pathNormal _ _ normal (pathEntry_normalized _ _ _ _ _ _)
  | redirect | adviseNegative | linkFailureCurrent =>
      exact pathsAfterRoutes_pathNormal _ _ normal
  | probeSucceeded => exact probeSucceeded_pathNormal _ _ _ _ _ _ normal
  | _ => exact normal

theorem admitted_pathNormal {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after)
    (normal : ∀ e ∈ s.pathMtu, routeTos e.ipv6 e.tos = e.tos) :
    ∀ e ∈ after.pathMtu, routeTos e.ipv6 e.tos = e.tos := by
  cases h with
  | accept action => exact transition_pathNormal action normal
  | congested => exact normal

/-- The stored IPv4 header facts `admitted_icmpOptions4` reads. -/
theorem Kept.storedHeaders4 {cfg : Config} {m : Machine} (k : Kept cfg m) : StoredHeaders4 m := by
  intro e mem z stored a b c d key
  obtain ⟨long, -, v4⟩ := k.zeroStored e mem z stored
  obtain ⟨exact, accepted, -⟩ := k.zero4 e mem z stored a b c d key
  refine ⟨?_, (v4 a b c d key).1, exact, accepted⟩
  rw [key] at long
  exact long

/-- Every admitted step from a `Good` state keeps the `Kept` facts. -/
theorem Kept.admitted {cfg : Config} (valid : cfg.Valid) {m m' : Machine} {msg : Message}
    (g : Good cfg m) (k : Kept cfg m) (a : Admitted cfg m msg m') : Kept cfg m' :=
  have ok := slotsOk_of g.zeroHeaders k
  (slotsOk_kept (admitted_slotsOk a ok) (admitted_whole a ok k.delivered6)
    (admitted_pathNormal a k.pathNormal)
    (admitted_icmpOptions4 valid g.idle k.storedHeaders4 a k.icmpOptions4)
    (admitted_sentLength a k.sentLength)
    (admitted_sentOptions4 a k.icmpOptions4 k.sentOptions4)).2

/-- Every admitted step from a `Good` state with its `Kept` facts is `Good`.
`zeroHeaders` alone is not kept (`ShortRebuiltHeader` below): the IPv6 finish
rebuilds from the stored header, and `Kept.zeroStored` is what bounds it. -/
theorem Good.admitted {cfg : Config} (valid : cfg.Valid) {m m' : Machine} {msg : Message}
    (g : Good cfg m) (k : Kept cfg m) (a : Admitted cfg m msg m') : Good cfg m' := by
  obtain ⟨fits, distinct, oneRoute, onePath, pathFamily, oneFailed, fresh, idle⟩ :=
    admitted_otherFields valid g a
  exact ⟨fits, distinct, oneRoute, onePath, pathFamily,
    admitted_routeFamily valid a g.routeFamily, oneFailed, fresh,
    (slotsOk_kept (cfg := cfg) (admitted_slotsOk a (slotsOk_of g.zeroHeaders k))
      (admitted_whole a (slotsOk_of g.zeroHeaders k) k.delivered6)
      (admitted_pathNormal a k.pathNormal)
      (admitted_icmpOptions4 valid g.idle k.storedHeaders4 a k.icmpOptions4)
      (admitted_sentLength a k.sentLength)
      (admitted_sentOptions4 a k.icmpOptions4 k.sentOptions4)).1, idle⟩

namespace ShortRebuiltHeader

def bytes : List UInt8 := [59, 0, 0, 1, 0, 0, 0, 1]

def packet : List UInt8 :=
  [96, 0, 0, 0, 0, 8, 44, 64] ++ RfcExamples.local6 ++ RfcExamples.local6 ++
    [59, 0, 0, 8, 0, 0, 0, 1]

def zero : Zero :=
  { header := [], nextHeaderField := 0, nextHeader := 44,
    invoking := List.replicate 40 0, reportable := false, linkGroup := false }

def held : Reassembly :=
  { first := 0, fragments := [⟨0, bytes, true, 0⟩], last := none,
    zero := some zero, abandoned := false }

def before : Machine :=
  { start RfcExamples.config 0 with slots := [(key6 packet 40, held)] }

def combined : Reassembly :=
  accumulate before.now (before.lookup (key6 packet 40)) (piece6 packet 48 40)
    (zeroIf6 RfcExamples.config packet 48 40 6 false (piece6 packet 48 40))

def after : Machine :=
  (before.put (key6 packet 40) none).put (key6 bytes 0)
    (some (accumulate 0 none (piece6 bytes 8 0)
      (zeroIf6 RfcExamples.config bytes 8 0 0 false (piece6 bytes 8 0))))

theorem before_good : Good RfcExamples.config before := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold SlotsDistinct; decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [before, Interface.start]
  · simp [before, Interface.start]
  · decide +kernel
  · simp [Fresh, before, held, Interface.start, timeout, key6]
  · simp [before, Interface.start, ZeroHasHeader, held, zero, headerOf, key6]
  · exact ⟨rfl, rfl⟩

theorem finished : Finished combined 8 zero := by
  refine ⟨rfl, ⟨8, rfl, ?_⟩, rfl⟩
  intro i hi
  refine ⟨⟨0, bytes, true, 0⟩, by decide +kernel, ?_, ?_⟩
  · change 0 ≤ i; omega
  · exact hi

theorem reassembled : Reassembles combined.fragments 8 bytes := by
  refine ⟨rfl, ?_⟩
  intro i byte hit
  refine ⟨⟨0, bytes, true, 0⟩, by decide +kernel, ?_⟩
  simpa [Fragment.byteAt] using hit

theorem rest : Receive6 RfcExamples.config (before.put (key6 packet 40) none)
    bytes 8 44 0 0 false false true after := by
  apply Receive6.keep _ _ _ _ _ _ _ _ _ 0 0
  · decide +kernel
  · unfold Queueable Aligned
    decide +kernel
  · unfold Fits6; decide +kernel
  · exact Or.inr (by decide +kernel)
  · intro r found
    have absent : (before.put (key6 packet 40) none).lookup (key6 bytes 0) = none := rfl
    rw [absent] at found
    cases found
  · intro n z done
    have impossible := done.1
    change none = some n at impossible
    cases impossible

theorem step : Admitted RfcExamples.config before (.packet6 packet false) after := by
  refine .accept (.packet6 before after after packet false ?_ ?_ ?_ ?_) ?_
  · unfold WellFormed6; decide +kernel
  · unfold Addressed6; decide +kernel
  · apply Receive6.finish before after packet 48 44 40 6 true false false 40 6 8 zero bytes 0
    · decide +kernel
    · unfold Queueable Aligned
      decide +kernel
    · unfold Fits6; decide +kernel
    · exact Or.inl (by decide +kernel)
    · intro r found
      have eq : r = held := Option.some.inj found.symm
      subst r
      refine ⟨rfl, ?_, ?_⟩
      · intro old mem
        have eq : old = ⟨0, bytes, true, 0⟩ := List.mem_singleton.mp mem
        subst old
        unfold Overlap
        decide +kernel
      · unfold EndFits
        decide +kernel
    · exact finished
    · decide +kernel
    · exact reassembled
    · unfold ReassemblyEcn FictionetSpec.Ip.EcnReassembly; decide +kernel
    · unfold LastEcn; decide +kernel
    · exact rest
  · exact IcmpDrain.done _ rfl rfl
  · decide +kernel

theorem zeroHeaders_false : ¬ (∀ e ∈ after.slots, ZeroHasHeader e) := by
  intro all
  have one := all (key6 bytes 0, accumulate 0 none (piece6 bytes 8 0)
    (zeroIf6 RfcExamples.config bytes 8 0 0 false (piece6 bytes 8 0)))
    (show _ ∈ after.slots from List.mem_singleton_self _)
  have small := one (zero6of RfcExamples.config bytes 8 0 0 false) rfl
  change 40 ≤ 8 at small
  omega

theorem after_not_good : ¬ Good RfcExamples.config after := fun h => zeroHeaders_false h.zeroHeaders

end ShortRebuiltHeader

end IpSpec

#print axioms IpSpec.Admitted.fits
#print axioms IpSpec.admitted_distinct
#print axioms IpSpec.admitted_oneRoute
#print axioms IpSpec.admitted_onePath
#print axioms IpSpec.admitted_pathFamily
#print axioms IpSpec.admitted_oneFailed
#print axioms IpSpec.admitted_freshSlots
#print axioms IpSpec.admitted_idle
#print axioms IpSpec.receive4_zeroHeaders
#print axioms IpSpec.admitted_otherFields
#print axioms IpSpec.transition_routeFamily
#print axioms IpSpec.admitted_routeFamily
#print axioms IpSpec.ShortRebuiltHeader.before_good
#print axioms IpSpec.ShortRebuiltHeader.step
#print axioms IpSpec.ShortRebuiltHeader.after_not_good
#print axioms IpSpec.Good.start
#print axioms IpSpec.Kept.admitted
#print axioms IpSpec.Kept.start
#print axioms IpSpec.Good.admitted
#print axioms IpSpec.admitted_pathNormal

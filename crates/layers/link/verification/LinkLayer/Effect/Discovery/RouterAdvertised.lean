import FictionetLayerLink.Groups.discovery_dad_deadline
import LinkLayer.Effect.Discovery.ClampMs
import Library
import FictionetLayerLink.Groups.discovery_Link_refresh_deadlines_loop0
import FictionetLayerLink.Groups.discovery_Link_router_advertised

/-! # `discovery::Link::router_advertised`, the one place proofs read it

`router_advertised` acts on a valid Router Advertisement (RFC 4861 section
6.3.4). It reads the source's entry (`nd::Nd::entry`), learns from the
advertisement (`nd::ra_learn`) and applies that with `apply6`. It then sets
the host's variables: Cur Hop Limit when the advertisement names one; a new
BaseReachableTime, with a fresh ReachableTime from `sample_reachable`, when
it names one that differs; RetransTimer when it names one; LinkMTU when the
MTU option is within the link's range. The source's place on the Default
Router List follows its lifetime (`router_lifetime`). That operation may
already owe the new parameters to IP. Otherwise, a changed Cur Hop Limit
or LinkMTU owes the current parameters (`owe_parameters`). A nonzero
lifetime ends the router solicitations. When a timer changed, the deadlines
are computed again (`refresh_deadlines`, `next_due`). Any other message
leaves the link as it was.

`router_advertised_effect` states a run as `RouterAdvertisedRun`. It is the
only proof that unfolds `discovery.Link.router_advertised`. A proof that
starts from a run reads it with
`cases (router_advertised_effect mem ..).mp run with | other .. | advertised steps => ..`
and takes the calls by name (`steps.apply6`, `steps.report`); a proof that
needs a run builds `(router_advertised_effect mem ..).mpr (.advertised { header := .., .. })`.

Reachable Time and Retrans Timer are taken through `clamp_ms` (at least
100 ms, Reachable Time at most 3,600,000 ms). Values the body computes
inline are the definitions `raHop`, `raMtu`, `raReachableChanged`, `raTimingChanged`, `raSolicited` and `raTimes`
(the 24 fields the translation carries through the Reachable Time step).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-! ## The values the body computes inline -/

/-- Cur Hop Limit after the advertisement: its own when nonzero, else `cur`. -/
def raHop (hop cur : U8) : U8 := if hop != 0#u8 then hop else cur

/-- Whether the advertised BaseReachableTime `reachable` (zero: unspecified)
differs from the link's `base`. -/
def raReachableChanged (reachable base : U64) : Bool := (reachable != 0#u64) && (reachable != base)

/-- LinkMTU after the advertisement: the MTU option's `mtu` when nonzero
(the wire parser already enforces `MIN_LINK_MTU ≤ mtu ≤ device_mtu`), else `cur`. -/
def raMtu (mtu cur : U32) : U32 :=
  if mtu != 0#u32 then mtu else cur

/-- Whether a timer changed: a new BaseReachableTime, or a Retrans Timer. -/
def raTimingChanged (reachable base : U64) (retrans : U32) : Bool :=
  raReachableChanged reachable base || (retrans != 0#u32)

/-- A nonzero router lifetime ends the router solicitations (`solicit_at`
is `u64::MAX`) once one went; before that only its time is kept. -/
def raSolicited (lifetime : U16) (now : U64) (s : Link M A N O N6 R6 D6 Ow OU) :
    Link M A N O N6 R6 D6 Ow OU :=
  if lifetime != 0#u16 then
    if s.nd.solicitations = 0#u8 then { s with nd := { s.nd with last_rs := .At now } }
    else { s with nd := { s.nd with solicit_at := core.num.U64.MAX } }
  else s

/-- The 24 fields of `n`, as the translation carries them through the
Reachable Time step. -/
def raTimes (n : nd.Nd M A N O N6 R6 D6 Ow OU) :=
  (n.own, n.own_len, n.cache, n.routers, n.base_reachable_ms, n.reachable_ms, n.retrans_ms,
    n.cur_hop_limit, n.link_mtu, n.dad_transmits, n.solicitations, n.solicit_at,
    n.random, n.nonces, n.generation, n.router_told, n.router_next, n.dests, n.enabled, n.enabled_at, n.rs_delay, n.last_rs,
    n.ns_unheld, n.dest_next)

/-! ## The relation -/

/-- The Reachable Time step on `n` with Cur Hop Limit `hop`: a changed
BaseReachableTime `reachable` draws a new ReachableTime (`sample_reachable`),
otherwise only the Cur Hop Limit is set. -/
inductive RaReachable (n : nd.Nd M A N O N6 R6 D6 Ow OU) (hop : U8) (reachable : U64) :
    nd.Nd M A N O N6 R6 D6 Ow OU → Prop
  /-- A new BaseReachableTime: the drawn ReachableTime `r`. -/
  | draw {r : U64} {n1 : nd.Nd M A N O N6 R6 D6 Ow OU}
      (changed : raReachableChanged reachable n.base_reachable_ms = true)
      (sample : nd.Nd.sample_reachable mem
        { n with base_reachable_ms := reachable, cur_hop_limit := hop } reachable = ok (r, n1)) :
      RaReachable n hop reachable { n1 with reachable_ms := r }
  /-- BaseReachableTime unspecified or the same. -/
  | keep (same : raReachableChanged reachable n.base_reachable_ms = false) :
      RaReachable n hop reachable { n with cur_hop_limit := hop }

/-- RetransTimer after an advertisement with Retrans Timer `retrans`, on a
link whose RetransTimer is `cur`. -/
inductive RaRetrans (retrans : U32) (cur : U64) : U64 → Prop
  /-- A Retrans Timer: its value, through `clamp_ms` up to `u32::MAX`. -/
  | taken {v : U64} (nonzero : retrans ≠ 0#u32)
      (clamp : discovery.clamp_ms retrans (core.convert.num.FromU64U32.from core.num.U32.MAX) = ok v) :
      RaRetrans retrans cur v
  /-- Unspecified: the link's. -/
  | kept (unspecified : retrans = 0#u32) : RaRetrans retrans cur cur

/-- Report changed link parameters unless the router update already sent them. -/
inductive RaReport (before : Link M A N O N6 R6 D6 Ow OU)
    (routerTold : U128) (after : Link M A N O N6 R6 D6 Ow OU) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | report {out : Link M A N O N6 R6 D6 Ow OU}
      (changed : (((after.nd.cur_hop_limit != before.nd.cur_hop_limit) ||
        (after.nd.link_mtu != before.nd.link_mtu)) && (after.nd.router_told = routerTold)) = true)
      (owe : discovery.Link.owe_parameters mem after = ok out) :
      RaReport before routerTold after out
  | quiet (same : (((after.nd.cur_hop_limit != before.nd.cur_hop_limit) ||
        (after.nd.link_mtu != before.nd.link_mtu)) && (after.nd.router_told = routerTold)) = false) :
      RaReport before routerTold after after

/-- The deadlines: computed again when a timer changed (`timing`). -/
inductive RaDeadlines (s : Link M A N O N6 R6 D6 Ow OU) (timing : Bool) : Link M A N O N6 R6 D6 Ow OU → Prop
  /-- A timer changed: `refresh_deadlines`, then `next_due`. -/
  | refresh {s1 : Link M A N O N6 R6 D6 Ow OU} {due : U64} (changed : timing = true)
      (refresh : discovery.Link.refresh_deadlines mem s = ok s1)
      (next : discovery.Link.next_due mem s1 = ok due) :
      RaDeadlines s timing { s1 with due := due }
  /-- No timer changed. -/
  | keep (same : timing = false) : RaDeadlines s timing s

/-- The calls a run on a Router Advertisement makes: the header's fields,
the source's entry `before` and what the advertisement makes of it
(`after`), `apply6` (`s1`), the advertised BaseReachableTime `base`,
the Reachable Time step (`n1`), RetransTimer `retransMs`,
`router_lifetime` (`s2`), the optional parameters report (`s3`), and the
deadlines (`s'`). -/
structure RouterAdvertisedSteps (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (env : ndwire.Envelope)
    (rd : ndwire.Read) (hop : U8) (managed other : Bool) (seconds : U16)
    (reachableTime retransTimer : U32) (before after : Option nd.Entry)
    (s1 : Link M A N O N6 R6 D6 Ow OU) (base : U64) (n1 : nd.Nd M A N O N6 R6 D6 Ow OU) (retransMs : U64)
    (s2 s3 s' : Link M A N O N6 R6 D6 Ow OU) : Prop where
  /-- The link is a host's. -/
  host : mem.IS_ROUTER = ok false
  /-- The message is a Router Advertisement. -/
  header : rd.header = .RouterAdvertisement hop managed other seconds reachableTime retransTimer
  /-- The source's entry. -/
  entry : nd.Nd.entry mem s.nd env.source = ok before
  /-- What the advertisement makes of it. -/
  learn : nd.ra_learn rd.slla before = ok after
  /-- The entry applied. -/
  apply6 : discovery.Link.apply6 mem s now env.source after nd.NO_ACTIONS discovery.Confirmed.No = ok s1
  /-- The advertised BaseReachableTime, through `clamp_ms` up to
  `MAX_REACHABLE_TIME_MS`. -/
  reachable : discovery.clamp_ms reachableTime nd.MAX_REACHABLE_TIME_MS = ok base
  /-- The Reachable Time step, with the new Cur Hop Limit. -/
  draw : RaReachable mem s1.nd (raHop hop s1.nd.cur_hop_limit) base n1
  /-- The new RetransTimer. -/
  retrans : RaRetrans retransTimer n1.retrans_ms retransMs
  /-- The Default Router List, after installing the advertised timer and link parameters. -/
  lifetime : discovery.Link.router_lifetime mem
    { s1 with nd := { n1 with retrans_ms := retransMs, link_mtu := raMtu rd.mtu n1.link_mtu } }
    now env.source seconds = ok s2
  /-- The parameters report, unless the router update already sent it. -/
  report : RaReport mem s1 n1.router_told s2 s3
  /-- The deadlines, after what a nonzero lifetime makes of the router solicitations. -/
  deadlines : RaDeadlines mem (raSolicited seconds now s3)
    (raTimingChanged base s1.nd.base_reachable_ms retransTimer) s'

/-- The effect relation of `discovery::Link::router_advertised`. -/
inductive RouterAdvertisedRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (env : ndwire.Envelope)
    (rd : ndwire.Read) : Link M A N O N6 R6 D6 Ow OU → Prop
  /-- A router's link, or not a Router Advertisement: nothing changes. -/
  | other (ignored : mem.IS_ROUTER = ok true ∨ mem.IS_ROUTER = ok false ∧
        ∀ hop managed other lifetime reachableTime retransTimer,
          rd.header ≠ .RouterAdvertisement hop managed other lifetime reachableTime retransTimer) :
      RouterAdvertisedRun s now env rd s
  /-- A Router Advertisement: the steps. -/
  | advertised {hop : U8} {managed other : Bool} {seconds : U16} {reachableTime retransTimer : U32}
      {before after : Option nd.Entry} {s1 : Link M A N O N6 R6 D6 Ow OU} {base : U64}
      {n1 : nd.Nd M A N O N6 R6 D6 Ow OU} {retransMs : U64} {s2 s3 s' : Link M A N O N6 R6 D6 Ow OU}
      (steps : RouterAdvertisedSteps mem s now env rd hop managed other seconds reachableTime
        retransTimer before after s1 base n1 retransMs s2 s3 s') :
      RouterAdvertisedRun s now env rd s'

/-! ## Reading the body -/

/-- The translation's Cur Hop Limit is `raHop`. -/
private theorem hop_ite (hop cur : U8) :
    (if hop != 0#u8 then ok hop else ok cur : Result U8) = ok (raHop hop cur) := by
  unfold raHop
  split <;> rfl

/-- The translation's LinkMTU is `raMtu`. -/
private theorem mtu_ite (mtu cur : U32) :
    (if mtu != 0#u32 then ok mtu else ok cur : Result U32) = ok (raMtu mtu cur) := by
  unfold raMtu
  split <;> rfl

/-- The translation's RetransTimer is a `RaRetrans`. -/
private theorem retrans_iff (retrans : U32) (cur r : U64) :
    (if retrans != 0#u32 then do
        let most ← lift (core.convert.num.FromU64U32.from core.num.U32.MAX)
        discovery.clamp_ms retrans most
      else ok cur : Result U64) = ok r ↔ RaRetrans retrans cur r := by
  constructor
  · intro h
    by_cases nonzero : retrans = 0#u32
    · subst nonzero
      rw [ite_eq_right (by decide), ok.injEq] at h
      subst h
      exact .kept rfl
    · rw [ite_eq_left (bne_iff_ne.mpr nonzero)] at h
      simp only [lift, Std.bind_ok] at h
      exact .taken nonzero h
  · intro h
    cases h with
    | taken nonzero clamp =>
      rw [ite_eq_left (bne_iff_ne.mpr nonzero)]
      simp only [lift, Std.bind_ok]
      exact clamp
    | kept unspecified => subst unspecified; rw [ite_eq_right (by decide)]

/-- The translation's solicitation step is `raSolicited`. -/
private theorem solicited_ite (lifetime : U16) (now : U64) (s : Link M A N O N6 R6 D6 Ow OU) :
    (if lifetime != 0#u16 then do
        let (i, w) ← if s.nd.solicitations = 0#u8 then ok (s.nd.solicit_at, When.At now)
          else ok (core.num.U64.MAX, s.nd.last_rs)
        ok { s with nd := { s.nd with solicit_at := i, last_rs := w } }
      else ok s : Result (Link M A N O N6 R6 D6 Ow OU)) = ok (raSolicited lifetime now s) := by
  unfold raSolicited
  by_cases some : (lifetime != 0#u16) = true
  · rw [ite_eq_left some, ite_eq_left some]
    by_cases none_sent : s.nd.solicitations = 0#u8
    · rw [ite_eq_left none_sent, ite_eq_left none_sent]; exact Std.bind_ok _ _
    · rw [ite_eq_right none_sent, ite_eq_right none_sent]; exact Std.bind_ok _ _
  · rw [ite_eq_right some, ite_eq_right some]

/-- The translation's Reachable Time step is a `RaReachable`, carried as
`raTimes`. -/
private theorem reachable_iff (n : nd.Nd M A N O N6 R6 D6 Ow OU) (hop : U8) (reachable : U64) (t) :
    (if (reachable != 0#u64) && (reachable != n.base_reachable_ms) then do
        let (i, n1) ← nd.Nd.sample_reachable mem
          { n with base_reachable_ms := reachable, cur_hop_limit := hop } reachable
        ok (n1.own, n1.own_len, n1.cache, n1.routers, n1.base_reachable_ms, i,
          n1.retrans_ms, n1.cur_hop_limit, n1.link_mtu, n1.dad_transmits,
          n1.solicitations, n1.solicit_at, n1.random, n1.nonces, n1.generation, n1.router_told,
          n1.router_next, n1.dests, n1.enabled, n1.enabled_at, n1.rs_delay, n1.last_rs, n1.ns_unheld,
          n1.dest_next)
      else
        ok (n.own, n.own_len, n.cache, n.routers, n.base_reachable_ms, n.reachable_ms,
          n.retrans_ms, hop, n.link_mtu, n.dad_transmits, n.solicitations,
          n.solicit_at, n.random, n.nonces, n.generation, n.router_told, n.router_next, n.dests, n.enabled, n.enabled_at, n.rs_delay,
          n.last_rs, n.ns_unheld, n.dest_next)) = ok t ↔
      ∃ n1, RaReachable mem n hop reachable n1 ∧ t = raTimes n1 := by
  constructor
  · intro h
    by_cases changed : ((reachable != 0#u64) && (reachable != n.base_reachable_ms)) = true
    · rw [ite_eq_left changed] at h
      obtain ⟨⟨r, n1⟩, sample, h⟩ := Library.bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      simp only [ok.injEq] at h
      exact ⟨_, .draw changed sample, h.symm⟩
    · rw [ite_eq_right changed, ok.injEq] at h
      exact ⟨_, .keep (Bool.eq_false_iff.mpr changed), h.symm⟩
  · rintro ⟨n1, run, rfl⟩
    cases run with
    | draw changed sample =>
      rw [ite_eq_left (show ((reachable != 0#u64) && (reachable != n.base_reachable_ms)) = true from changed),
        sample, Std.bind_ok]
      rfl
    | keep same =>
      rw [ite_eq_right (show ¬ ((reachable != 0#u64) && (reachable != n.base_reachable_ms)) = true by
        unfold raReachableChanged at same; rw [same]; decide)]
      rfl

/-- The translation's parameters report is a `RaReport`. -/
private theorem report_iff (before : Link M A N O N6 R6 D6 Ow OU) (routerTold : U128)
    (after out : Link M A N O N6 R6 D6 Ow OU) :
    (if ((after.nd.cur_hop_limit != before.nd.cur_hop_limit) ||
        (after.nd.link_mtu != before.nd.link_mtu)) && (after.nd.router_told = routerTold) then
        discovery.Link.owe_parameters mem after
      else ok after) = ok out ↔ RaReport mem before routerTold after out := by
  constructor
  · intro h
    split at h
    · rename_i changed
      exact .report changed h
    · rename_i unchanged
      cases Result.ok_injective h
      exact .quiet (Bool.eq_false_iff.mpr unchanged)
  · intro h
    cases h with
    | report changed owe => rw [ite_eq_left changed]; exact owe
    | quiet same => rw [ite_eq_right (by rw [same]; decide)]

/-- The translation's deadlines step is a `RaDeadlines`. -/
private theorem deadlines_iff (s : Link M A N O N6 R6 D6 Ow OU) (timing : Bool) (s' : Link M A N O N6 R6 D6 Ow OU) :
    (if timing = true then do
        let s1 ← discovery.Link.refresh_deadlines mem s
        let due ← discovery.Link.next_due mem s1
        ok { s1 with due := due }
      else ok s) = ok s' ↔ RaDeadlines mem s timing s' := by
  constructor
  · intro h
    by_cases changed : timing = true
    · rw [ite_eq_left changed] at h
      obtain ⟨s1, refresh, h⟩ := Library.bind_ok_inv h
      obtain ⟨due, next, h⟩ := Library.bind_ok_inv h
      rw [ok.injEq] at h
      subst h
      exact .refresh changed refresh next
    · rw [ite_eq_right changed, ok.injEq] at h
      subst h
      exact .keep (Bool.eq_false_iff.mpr changed)
  · intro h
    cases h with
    | refresh changed refresh next => rw [ite_eq_left changed, refresh, Std.bind_ok, next, Std.bind_ok]
    | keep same => rw [ite_eq_right (by rw [same]; decide)]

/-- A run of `router_advertised` is a `RouterAdvertisedRun`. -/
theorem router_advertised_to_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (env : ndwire.Envelope)
    (rd : ndwire.Read) (s' : Link M A N O N6 R6 D6 Ow OU)
    (h : discovery.Link.router_advertised mem s now env rd = ok s') :
    RouterAdvertisedRun mem s now env rd s' := by
  unfold discovery.Link.router_advertised at h
  obtain ⟨isRouter, role, h⟩ := Library.bind_ok_inv h
  cases isRouter with
  | true =>
    simp only [↓reduceIte, ok.injEq] at h
    subst h
    exact .other (.inl role)
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases header : rd.header with
  | RouterAdvertisement hop managed other lifetime reachableTime retransTimer =>
    rw [header] at h
    dsimp only at h
    obtain ⟨before, entry, h⟩ := Library.bind_ok_inv h
    obtain ⟨after, learn, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, apply6, h⟩ := Library.bind_ok_inv h
    obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
    rw [hop_ite, ok.injEq] at hi
    subst hi
    obtain ⟨reachable, hreachable, h⟩ := Library.bind_ok_inv h
    obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
    obtain ⟨n1, draw, rfl⟩ := (reachable_iff mem _ _ _ _).mp ht
    dsimp only [raTimes] at h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨retrans, hretrans, h⟩ := Library.bind_ok_inv h
    have retrans_run := (retrans_iff _ _ _).mp hretrans
    obtain ⟨mtu, hmtu, h⟩ := Library.bind_ok_inv h
    rw [mtu_ite, ok.injEq] at hmtu
    subst hmtu
    obtain ⟨s2, lifetime_run, h⟩ := Library.bind_ok_inv h
    obtain ⟨s3, report, h⟩ := Library.bind_ok_inv h
    replace report := (report_iff mem s1 n1.router_told s2 s3).mp report
    obtain ⟨s4, hs4, h⟩ := Library.bind_ok_inv h
    rw [solicited_ite, ok.injEq] at hs4
    subst hs4
    have deadlines := (deadlines_iff mem (raSolicited lifetime now s3)
      (raTimingChanged reachable s1.nd.base_reachable_ms retransTimer) s').mp h
    exact .advertised
      { host := role, header, entry, learn, apply6, reachable := hreachable, draw, retrans := retrans_run,
        report, lifetime := lifetime_run, deadlines }
  | RouterSolicitation | NeighborSolicitation _ | NeighborAdvertisement _ _ _ _ | Redirect _ _ =>
    simp only [header, ok.injEq] at h
    subst h
    exact .other (.inr ⟨role, fun _ _ _ _ _ _ => by rw [header]; simp⟩)

/-- A `RouterAdvertisedRun` is a run of `router_advertised`. -/
theorem router_advertised_of_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (env : ndwire.Envelope)
    (rd : ndwire.Read) (s' : Link M A N O N6 R6 D6 Ow OU) (run : RouterAdvertisedRun mem s now env rd s') :
    discovery.Link.router_advertised mem s now env rd = ok s' := by
  unfold discovery.Link.router_advertised
  cases run with
  | other ignored =>
    obtain role | ⟨role, header⟩ := ignored
    · rw [role, Std.bind_ok, ite_eq_left rfl]
    rw [role, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    cases h : rd.header with
    | RouterAdvertisement hop managed other lifetime reachableTime retransTimer =>
      exact absurd h (header hop managed other lifetime reachableTime retransTimer)
    | RouterSolicitation | NeighborSolicitation _ | NeighborAdvertisement _ _ _ _ | Redirect _ _ =>
      rfl
  | @advertised hop managed other seconds reachableTime retransTimer before after s1 base n1
      retransMs s2 s3 _ steps =>
    rw [steps.host, Std.bind_ok, ite_eq_right Bool.false_ne_true, steps.header]
    dsimp only
    rw [steps.entry, Std.bind_ok, steps.learn, Std.bind_ok, steps.apply6, Std.bind_ok, hop_ite,
      Std.bind_ok]
    rw [steps.reachable, Std.bind_ok]
    rw [(reachable_iff mem _ _ _ _).mpr ⟨_, steps.draw, rfl⟩, Std.bind_ok]
    show (do
      let i14 ← if retransTimer != 0#u32 then do
          let most ← lift (core.convert.num.FromU64U32.from core.num.U32.MAX)
          discovery.clamp_ms retransTimer most
        else ok n1.retrans_ms
      let i15 ← if rd.mtu != 0#u32 then ok rd.mtu
        else ok n1.link_mtu
      let self2 ← discovery.Link.router_lifetime mem
        { s1 with nd := { n1 with retrans_ms := i14, link_mtu := i15 } } now env.source seconds
      let self3 ←
        if ((self2.nd.cur_hop_limit != s1.nd.cur_hop_limit) || (self2.nd.link_mtu != s1.nd.link_mtu)) &&
            (self2.nd.router_told = n1.router_told) then
          discovery.Link.owe_parameters mem self2
        else ok self2
      let self4 ← if seconds != 0#u16 then do
          let (i17, w1) ← if self3.nd.solicitations = 0#u8 then ok (self3.nd.solicit_at, When.At now)
            else ok (core.num.U64.MAX, self3.nd.last_rs)
          ok { self3 with nd := { self3.nd with solicit_at := i17, last_rs := w1 } }
        else ok self3
      if ((base != 0#u64) && (base != s1.nd.base_reachable_ms)) || (retransTimer != 0#u32) then do
        let self5 ← discovery.Link.refresh_deadlines mem self4
        let i16 ← discovery.Link.next_due mem self5
        ok { self5 with due := i16 }
      else ok self4) = ok s'
    rw [(retrans_iff _ _ _).mpr steps.retrans, Std.bind_ok, mtu_ite, Std.bind_ok]
    rw [steps.lifetime, Std.bind_ok, (report_iff mem _ _ _ _).mpr steps.report, Std.bind_ok,
      solicited_ite, Std.bind_ok]
    exact (deadlines_iff mem _ _ _).mpr steps.deadlines

/-- The effect lemma of `discovery::Link::router_advertised`, the only proof
that unfolds it. -/
theorem router_advertised_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (env : ndwire.Envelope)
    (rd : ndwire.Read) (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.router_advertised mem s now env rd = ok s' ↔
      RouterAdvertisedRun mem s now env rd s' :=
  ⟨router_advertised_to_run mem s now env rd s', router_advertised_of_run mem s now env rd s'⟩

end LinkEffect

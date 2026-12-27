import IpLayer.Top.HostSettings
import IpLayer.Top.ReadsNoIds4
import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Form.Settings
import IpLayer.Top.Form.Taken
import Endpoints.Ipv4Id
import RfcFormIpHostAnyIds4
import IpLayer.Lemmas.Id4.SentCounted
import IpLayer.Lemmas.SpecFields.StepAnyIds4

/-! The events of an IP host whose addresses, routes and settings change, what each shows at
the layer's boundaries, and the state after it (`IpEvolvedStep`):
1. `.normal ev`: standard `Whole.HostStep` at the current effective `(gateway4, addrs4, six)`,
   including silent timed `age` steps (`Whole.Ev.age`) for monotonic clock advances. It leaves
   the IPv6 table: a report of the link that changes it is `.configuredReconfig6`;
2. `.routed ev lookupNow sg4 sg6`: static-route-selected `Whole.Step` honoring live
   `LongestPrefixRoute4`/`LongestPrefixRoute6` at `lookupNow` (reducing to `FirstHop`
   when static routes are empty, and blocking fallback on broadcast static routers);
   `.taken ev lookup address sg4 sg6`: the same, for a step with an address the host only
   takes in under `any_ip` (`IpLayer.Top.Form.Taken`);
3. `.commit change`: native `Stack.configure ... = ok (true, out)`, as the `IpCommit` it
   makes. The learned path MTUs, the state of the IPv6 addresses that stay, the live
   reassemblies, and a Redirect that still stands are kept; the owed messages are
   rechecked on the new addresses and routes. `.setting ev`: a call that changes `any_ip`,
   the joined groups or the IPv4 reassembly timeout (`IpSettingStep`);
4. `.configuredOut` / `.configuredOutUnsent`: native `Ip.emit` / `Ip.unsent` over both
   legacy IPv4 and static-route-queued owed ICMP frames;
5. `.configuredExpire4`: native `v4.timed_out` expiry of retained IPv4 reassemblies at their
   own deadlines,
   silently freeing stale entries whose destination is no longer local (`local4 = false`)
   and routing active Time Exceeded replies through live static routes (`FirstHopWithStatic`);
6. `.configuredReconfig6`: a report of the link that changes the IPv6 table (`SixAfterReport`), by
   native `Ip.apply6` with live IPv6 static routes (`IpEvolvedState.reconfigView`, with
   `any_ip` on or off). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- Provisional IPv4 route view keeping IPv6 entries and only the active Redirect entry. -/
def routedWrap4PathView (st : HostPaths) (redir : Option (U32 × U32 × U8 × U32)) : HostPaths :=
  { st with routes := st.routes.filter (fun entry =>
      decide (entry.key.ipv6 ≠ false ∨
        redir.map (fun (rs, rd, rt, rg) =>
          (⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩ : RouteEntry)) =
          some entry)) }

/-- Provisional IPv6 route view keeping only IPv4 entries. -/
def routedWrap6PathView (st : HostPaths) : HostPaths :=
  { st with routes := st.routes.filter (fun entry => decide (entry.key.ipv6 = false)) }

/-- Events of the evolved post-commit IP RFC (`ipEvolvedRfc`). -/
inductive IpEvolvedEv where
  | normal (ev : Whole.Ev)
  | routed (ev : Whole.Ev) (lookupNow : Nat) (sg4 : Option U32) (sg6 : Option U128)
  | taken (ev : Whole.Ev) (lookup : U64) (address : TakenAddress) (sg4 : Option U32)
      (sg6 : Option U128)
  | routedWrap4 (ev : Whole.Ev) (lookupNow : Nat) (address : TakenAddress) (sg4 : Option U32)
      (redir : Option (U32 × U32 × U8 × U32))
  | routedWrap6 (ev : Whole.Ev) (lookupNow : Nat) (address : TakenAddress) (sg6 : Option U128)
  | commit (change : IpCommit)
  | setting (ev : IpSettingEv)
  | configuredOut (now : Nat) (f : StackBoundary.Frame)
  | configuredOutUnsent (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
  | configuredExpire4 (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
  | configuredReconfig6 (ev : Whole.Ev) (e6' : Addresses6) (gw6' : U128) (now6 : U64)
      (six' : Whole.Six)

/-- Reference `Whole.whole` observations (independent of `Hosts` and `Choices`). -/
private abbrev refWhole (c₀ : Config) :
    Machines.Rfc Whole.Ev Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  Whole.whole (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 1) ipChoices

def ipEvolvedBelow (c₀ : Config) : IpEvolvedEv → List Whole.Below
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ _
  | .configuredReconfig6 ev _ _ _ _ => (refWhole c₀).below ev
  | .configuredOutUnsent _ why => [.unsent why]
  | .commit .. | .setting .. | .configuredOut .. | .configuredExpire4 .. => []

def ipEvolvedAbove (c₀ : Config) : IpEvolvedEv → List Whole.FromTransport
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).above ev
  | .setting (.timeout ms ok) => (refWhole c₀).above (.setReassemblyTimeout ms.val ok)
  | .commit .. | .setting (.anyIp ..) | .setting (.group ..) | .configuredOut .. | .configuredOutUnsent ..
  | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedUp (c₀ : Config) : IpEvolvedEv → List Whole.Up
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).up ev
  | .setting (.timeout ms ok) => (refWhole c₀).up (.setReassemblyTimeout ms.val ok)
  | .commit .. | .setting (.anyIp ..) | .setting (.group ..) | .configuredOut .. | .configuredOutUnsent ..
  | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedDown (c₀ : Config) : IpEvolvedEv → List Whole.Down
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).down ev
  | .configuredOut _ f => [.frame f]
  | .configuredOutUnsent f _ => [.request f.nextHop f.bytes.length f.tos]
  | .commit .. | .setting .. | .configuredExpire4 .. | .configuredReconfig6 .. => []

def ipEvolvedTime (c₀ : Config) : IpEvolvedEv → Option Nat
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ _ =>
      (refWhole c₀).time ev
  | .configuredOut now _ | .configuredExpire4 now _ _ => some now
  | .commit .. | .setting .. | .configuredOutUnsent .. | .configuredReconfig6 .. => none

/-- Initial state predicate for `ipEvolvedRfc`: `g4` and `g6` are the groups joined at the
start; the RFC state starts as IP's host of `c₀` does (`Whole.Hosts.Start`: the IPv6 table of
`six₀`, `c₀`'s loopback setting and reassembly timeout), with the places `six₀` names, for
addresses and for datagrams in reassembly. Its clock stands at 0 until an event brings a time. -/
def ipEvolvedStart (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (st : IpEvolvedState) : Prop :=
  (st.gateway4 = c₀.gateway4 ∧ st.anyIp = c₀.any_ip ∧ st.groups4 = g4 ∧ st.groups6 = g6 ∧
    st.timeout4 = c₀.reassembly_timeout_ms ∧ st.places6 = six₀.places ∧ st.q.aged = 0) ∧
  st.addrs4 = e4₀ ∧ st.routes4 = [] ∧ st.default4 = 0 ∧ st.routes6 = [] ∧ st.default6 = 0 ∧
  Whole.State.Initial st.q ∧ (hostsOfConfig c₀ c₀.gateway4 e4₀ g4 g6 six₀.table six₀.slots).Start st.q ∧ ctor st.q

/-- Valid ICMPv4 Time Exceeded reply frames for a retained IPv4 reassembly zero-fragment
under live IPv4 static routes `r4` at time `now`. The error's quote is whole, or cut because the
MTU is too small for it (`QuoteCut`). -/
def Expire4ReplyOk (c₀ : Config) (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (paths : HostPaths) (now : Nat) (z : Zero)
    (owe : List StackBoundary.Frame) : Prop :=
  owe ≠ [] ∧ ¬ Whole.zeroNoErrorAbout4 z ∧ ∃ full out x,
    Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout full x ∧
    let limit := min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram full))
    (out = full ∨ Whole.QuoteCut limit z.invoking full out) ∧ Whole.Carries4Reply limit out owe ∧
    ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
      FirstHopWithStatic cfg r4 r6 paths now (Whole.key4 f.bytes) f.nextHop

/-- A rule for the IPv4 Identifications: of the datagrams that drew one, in order, and of those that left,
each with its time, its lifetime and its place among the draws. -/
abbrev IdRule4 := List Ipv4Datagram → List (Nat × Nat × Nat) → Prop

/-- The step `step` of a host whose IPv4 Identifications keep the rule `keeps` in place of RFC 6864 4.3's
(`Ipv4IdentificationUniqueEach`). `keeps` is asked of every IPv4 datagram on the list of those that left
(`State.sent4`), each of them its own draw. `step` is taken from the state with that list empty, so its rule on the
Identification sees only what this step sends; every other rule stays (`Whole.HostStepAnyIds4`). -/
def KeptIds4 (keeps : IdRule4) (step : Whole.State → Whole.Ev → Whole.State → Prop) (q : Whole.State) (ev : Whole.Ev)
    (q' : Whole.State) : Prop :=
  (∃ q₁, step { q with sent4 := [] } ev q₁ ∧ q' = { q₁ with sent4 := q.sent4 ++ q₁.sent4 }) ∧
  (ev.readsIds4 = true → keeps (q'.sent4.map (·.2.2)) (q'.sent4.zipIdx.map fun x => (x.1.1, x.1.2.1, x.2)))

/-- What the host of `c₀` keeps of RFC 6864 4.3: an Identification repeats only once the counter it is drawn from has
gone around. There are 64 counters; which one a datagram draws from is the keyed hash of its addresses and protocol
(`rfc/ip/DEVIATIONS.md`, "IPv4 Identification repeats once a counter wraps"). -/
abbrev countedIds4 (c₀ : Config) : IdRule4 :=
  Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter (EndpointsProofs.foldKey c₀.ipv4_id_key) 64)

/-- The step `step` of a host that takes its IPv4 Identifications from counters. -/
def CountedIds4 (c₀ : Config) (step : Whole.State → Whole.Ev → Whole.State → Prop) (q : Whole.State) (ev : Whole.Ev)
    (q' : Whole.State) : Prop :=
  KeptIds4 (countedIds4 c₀) step q ev q'

/-- What each event does to the host, grounded 1-to-1 in native IP operations. Of a report of the
link it says what follows from the IPv6 table after it, not which table that is. `ids` puts the rule for the
IPv4 Identifications on a step of the host: `CountedIds4 c₀` in `IpEvolvedMove`. -/
def IpEvolvedMoveIds4
    (ids : (Whole.State → Whole.Ev → Whole.State → Prop) → Whole.State → Whole.Ev → Whole.State → Prop)
    (c₀ : Config) (st : IpEvolvedState) : IpEvolvedEv → IpEvolvedState → Prop
  | .normal ev, st' =>
      ¬ ev.SetsHost ∧ ∃ q', ids (Whole.HostStep (st.hosts c₀) ipChoices) st.q ev q' ∧ st' = st.after ev q'
  | .routed ev lookupNow sg4 sg6, st' =>
      ¬ ev.SetsHost ∧ ¬ ev.Reconfig ∧
      (lookupNow = st.q.aged ∨ (refWhole c₀).time ev = some lookupNow) ∧
      (∀ gw, sg4 = some gw → ∃ dst4,
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst4 lookupNow (some gw.bv)) ∧
      (∀ gw, sg6 = some gw → ∃ dst6,
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst6 lookupNow (some gw.bv)) ∧
      ∃ q', ids (Whole.Step (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) ipChoices) st.q ev q' ∧
        st' = st.after ev q'
  | .taken ev lookup address sg4 sg6, st' =>
      ¬ ev.SetsHost ∧ ¬ ev.Reconfig ∧
      (lookup.val = st.q.aged ∨ (refWhole c₀).time ev = some lookup.val) ∧
      st.Taking c₀ lookup address (arrivingDatagram ev) ∧
      (∀ gw, sg4 = some gw → ∃ dst4,
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst4 lookup.val (some gw.bv)) ∧
      (∀ gw, sg6 = some gw → ∃ dst6,
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst6 lookup.val (some gw.bv)) ∧
      ∃ q', ids (TakenStep (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address)
          (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) ipChoices) st.q ev q' ∧
        st' = st.after ev q'
  | .routedWrap4 ev lookupNow address sg4 redir, st' =>
      ∃ now clock req hop dg fr q',
        ev = Whole.Ev.send4 now clock req (.sent hop [dg]) [fr] .sent ∧
        lookupNow = st.q.aged ∧
        (∃ at_ : U64, at_.val = lookupNow ∧ st.Taking c₀ at_ address none) ∧
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination) lookupNow
          (sg4.map UScalar.bv) ∧
        (∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
          st.q.paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
            some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩) ∧
        let cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 none) address
        (∃ transient, ids (Whole.Step cfg ipChoices)
            { st.q with paths := routedWrap4PathView st.q.paths redir } ev transient ∧
          q' = { transient with paths := { transient.paths with routes := st.q.paths.routes } }) ∧
        st' = { st with q := q' }
  | .routedWrap6 ev lookupNow address sg6, st' =>
      ∃ now req fr q',
        ev = Whole.Ev.send6 now req [fr] .sent ∧
        lookupNow = st.q.aged ∧
        (∃ at_ : U64, at_.val = lookupNow ∧ st.Taking c₀ at_ address none) ∧
        LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination) lookupNow
          (sg6.map UScalar.bv) ∧
        let cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none sg6) address
        (∃ transient, Whole.Step cfg ipChoices
            { st.q with paths := routedWrap6PathView st.q.paths } ev transient ∧
          q' = { transient with paths := { transient.paths with routes := st.q.paths.routes } }) ∧
        st' = { st with q := q' }
  | .commit change, st' =>
      change.Fits st.gateway4 st.q ∧
      st' = { st with
              gateway4 := change.gateway4, addrs4 := change.addrs4
              routes4 := change.routes4, default4 := 0, routes6 := change.routes6, default6 := 0
              q := change.state (st.settings c₀) ⟨st.gateway4, st.addrs4, st.tried4⟩ st.q }
  | .setting ev, st' => IpSettingStep c₀ st ev st'
  | .configuredOut _ f, st' =>
      let cfg := st.hostConfig c₀
      let is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
      ∃ rest, st.q.owed = f :: rest ∧ f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
        (is6 = true → f.bytes.length ≤ (st.q.cfg6 cfg).mtu6 ∧
          f.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) ∧
        st' = { st with q := { st.q with
          owed := rest
          sent6 := if is6 then st.q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] else st.q.sent6 } }
  | .configuredOutUnsent f _, st' =>
      ∃ rest, st.q.owed = f :: rest ∧ f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
        st' = { st with q := { st.q with owed := rest } }
  | .configuredExpire4 now k owe, st' =>
      let cfg := st.hostConfig c₀
      ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
            ∃ z, r.zero = some z ∧ (cfg.local4 (destination4 z.header) = false ∨
              ¬ ∃ fs, Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z fs))) ∨
         (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.owed.length < st.q.ring ∧
            cfg.local4 (destination4 z.header) = true ∧
            Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z owe)) ∧
        st' = { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | .configuredReconfig6 ev e6' gw6' now6 six', st' =>
      let cfg := st.hostConfig c₀
      six'.held = e6'.held.map (fun e => (natBytes 16 e.address.val, e.«prefix».val)) ∧
      six'.configured.map (·.cidr) = e6'.configured.map cidr6Of ∧
      six'.defaultRouter = routerOf gw6' ∧
      let routes' := st.q.paths.routes.filter (fun e => !e.key.ipv6)
      let owed' := st.q.owed.filterMap ((st.reconfigView c₀ e6' gw6').recheck .V6 now6)
      ((∃ l, ev = .linkMtu l ∧
          st' = { st with q := { st.q with
            linkMtu6 := linkMtuAfter cfg.mtu6 st.q.linkMtu6 l
            six := six', paths := { st.q.paths with routes := routes' }, owed := owed' } }) ∨
       (∃ r, ev = .linkAddress r ∧
          st' = { st with q := { st.q with
            six := six', paths := { st.q.paths with routes := routes' }, owed := owed' } }))

/-- The move of the host that takes its IPv4 Identifications from counters. -/
def IpEvolvedMove (c₀ : Config) : IpEvolvedState → IpEvolvedEv → IpEvolvedState → Prop :=
  IpEvolvedMoveIds4 (CountedIds4 c₀) c₀

/-- The move `move`, and the IPv6 table is the one a report of the link makes (`SixAfterReport`). A plain step of the
host leaves the table. -/
def TableByReport (move : IpEvolvedState → IpEvolvedEv → IpEvolvedState → Prop) (st : IpEvolvedState) :
    IpEvolvedEv → IpEvolvedState → Prop
  | .normal ev, st' => move st (.normal ev) st' ∧ st'.q.six = st.q.six
  | .configuredReconfig6 ev e6' gw6' now6 six', st' =>
      SixAfterReport st.places6 st.q.six ev six' ∧ move st (.configuredReconfig6 ev e6' gw6' now6 six') st'
  | ev, st' => move st ev st'

/-- Transition relation of `ipEvolvedRfc`. -/
def IpEvolvedStep (c₀ : Config) : IpEvolvedState → IpEvolvedEv → IpEvolvedState → Prop :=
  TableByReport (IpEvolvedMove c₀)

/-- A step taken with the list of IPv4 datagrams sent emptied, whose list then meets the counted rule. -/
theorem CountedIds4.of_any {c₀ : Config} {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.StepAnyIds4 cfg ipChoices q ev q')
    (counted : ev.readsIds4 = true → SentCounted4 (EndpointsProofs.foldKey c₀.ipv4_id_key) q'.sent4) :
    CountedIds4 c₀ (Whole.Step cfg ipChoices) q ev q' := by
  obtain ⟨s, step, eq⟩ := step
  exact ⟨⟨_, step, by cases q'; simp_all⟩, counted⟩

/-- A step that reads none of the IPv4 datagrams sent is a counted step. -/
theorem CountedIds4.quiet {c₀ : Config} {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.Step cfg ipChoices q ev q') (silent : ev.readsIds4 = false := by reads_no_ids4) :
    CountedIds4 c₀ (Whole.Step cfg ipChoices) q ev q' :=
  .of_any (.of_step step) fun reads => by rw [silent] at reads; cases reads

/-- A counted step with the Identification rule left out. -/
theorem CountedIds4.toAny {c₀ : Config} {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (h : CountedIds4 c₀ (Whole.Step cfg ipChoices) q ev q') : Whole.StepAnyIds4 cfg ipChoices q ev q' := by
  obtain ⟨⟨q₁, one, rfl⟩, -⟩ := h
  exact ⟨q₁.sent4, by cases q₁; exact one, rfl⟩

/-- Of the configuration a counted step reads the key of the counters alone. -/
theorem CountedIds4.of_key {c c₀ : Config} {step : Whole.State → Whole.Ev → Whole.State → Prop} {q q' : Whole.State}
    {ev : Whole.Ev} (h : CountedIds4 c step q ev q') (same : c.ipv4_id_key = c₀.ipv4_id_key) :
    CountedIds4 c₀ step q ev q' := by
  unfold CountedIds4 countedIds4 at h ⊢
  rwa [← same]

/-- The same for a step of a host that takes addresses in by its routes. -/
theorem CountedIds4.quietTaken {c₀ : Config} {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipChoices q ev q') (silent : ev.readsIds4 = false := by reads_no_ids4) :
    CountedIds4 c₀ (TakenStep wide cfg ipChoices) q ev q' := by
  refine ⟨?_, fun reads => by rw [silent] at reads; cases reads⟩
  cases ev with
  | reject6 _ _ _ _ owe =>
    obtain ⟨ok, rfl⟩ := step
    refine ⟨_, ⟨ok, rfl⟩, ?_⟩
    cases owe <;> simp [Whole.State.owe]
  | handBack6 _ _ _ _ owe =>
    obtain ⟨ok, rfl⟩ := step
    refine ⟨_, ⟨ok, rfl⟩, ?_⟩
    cases owe <;> simp [Whole.State.owe]
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨r, n, z, body, code, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩ := step
    refine ⟨_, ⟨r, n, z, body, code, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩, ?_⟩
    cases owe <;> simp [Whole.State.owe]
  | _ => exact (CountedIds4.quiet (c₀ := c₀) (cfg := wide) (by exact step) silent).1

/-- A step of the host that reads none of the IPv4 datagrams sent is a counted step, a step that sets the
host itself included. -/
theorem CountedIds4.quietHost {c₀ : Config} {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.HostStep H ipChoices q ev q') (silent : ev.readsIds4 = false := by reads_no_ids4) :
    CountedIds4 c₀ (Whole.HostStep H ipChoices) q ev q' :=
  ⟨Whole.hostStepAnyIds4_of_hostStep step, fun reads => by rw [silent] at reads; cases reads⟩

/-- The step a counted step takes, from the state with the list of IPv4 datagrams sent emptied. -/
theorem CountedIds4.any {c₀ : Config} {step : Whole.State → Whole.Ev → Whole.State → Prop} {q q' : Whole.State}
    {ev : Whole.Ev} (h : CountedIds4 c₀ step q ev q') :
    ∃ q₁, step { q with sent4 := [] } ev q₁ ∧ q' = { q₁ with sent4 := q.sent4 ++ q₁.sent4 } := h.1

/-- A counted step of the host is a step of the form: it leaves the IPv6 table (`Whole.step_six`). -/
theorem IpEvolvedStep.counted {c₀ : Config} {st : IpEvolvedState} {ev : Whole.Ev}
    (quiet : ¬ ev.SetsHost) (q' : Whole.State) (ordinary : ¬ ev.Reconfig)
    (step : CountedIds4 c₀ (Whole.Step ((st.hosts c₀).now st.q) ipChoices) st.q ev q') :
    IpEvolvedStep c₀ st (.normal ev) (st.after ev q') := by
  obtain ⟨⟨q₁, one, rfl⟩, counted⟩ := step
  exact ⟨⟨quiet, _, ⟨⟨q₁, (Whole.hostStep_iff ordinary).2 one, rfl⟩, counted⟩, rfl⟩, (Whole.step_six one :)⟩

/-- A plain step of the host that reads none of the IPv4 datagrams sent is a step of the form. -/
theorem IpEvolvedStep.normal {c₀ : Config} {st : IpEvolvedState} {ev : Whole.Ev}
    (quiet : ¬ ev.SetsHost) (q' : Whole.State) (ordinary : ¬ ev.Reconfig)
    (step : Whole.Step ((st.hosts c₀).now st.q) ipChoices st.q ev q')
    (silent : ev.readsIds4 = false := by reads_no_ids4) :
    IpEvolvedStep c₀ st (.normal ev) (st.after ev q') :=
  .counted quiet q' ordinary (.quiet step silent)

end IpLayerTop

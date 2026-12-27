import RfcFormIpHost

/-!
# Witnesses: the host that keeps one IPv4 Redirect (`Choices.oneRedirect4`)

RFC 1122 3.3.1.3 leaves it to the host how many route cache entries it keeps, so `Redirected` lets the entry of a
Redirect before stay or go. In a host that has no other route the path of that Redirect then has a next hop after the one
step and none after the other (`older_has_hop`, `older_has_none`). `Choices.oneRedirect4` leaves the step alone in which it
goes. `followed_has_hop`: after every step in which the host follows a Redirect the path has a next hop, so a host that then
sends nothing is not excused by "no route".
-/

namespace FictionetSpec.Ip.Host.Whole.OneRedirectWitnesses

open FictionetSpec.Ip.Host

/-- The entry of the Redirect before. -/
def older : RouteEntry := ⟨⟨false, [10, 0, 0, 1], [172, 16, 0, 1], 0⟩, [10, 0, 0, 3], some [10, 0, 0, 2]⟩

/-- The entry of the Redirect that comes. -/
def newer : RouteEntry := ⟨⟨false, [10, 0, 0, 1], [172, 16, 0, 9], 0⟩, [10, 0, 0, 4], some [10, 0, 0, 2]⟩

/-- The host with these entries. -/
def having (routes : List RouteEntry) : HostPaths := ⟨routes, [], [], []⟩

/-- The new entry's path had none, so it stands in the place of the router that sent the Redirect. -/
theorem sender_marked (cfg : HostConfig) : MarkedFor cfg (having [older]) [10, 0, 0, 2] newer.key [10, 0, 0, 2] :=
  .inr ⟨fun ⟨_, _, found, _⟩ => absurd (show (none : Option RouteEntry) = some _ from found) nofun, rfl⟩

/-- The rule of the RFC lets the older entry stay. -/
theorem older_stays (cfg : HostConfig) :
    Redirected cfg (having [older]) [10, 0, 0, 2] newer.key newer.gateway (having [newer, older]) :=
  ⟨⟨_, sender_marked cfg, by decide, by decide⟩, rfl, rfl, .inl rfl⟩

/-- And lets it go. -/
theorem older_goes (cfg : HostConfig) :
    Redirected cfg (having [older]) [10, 0, 0, 2] newer.key newer.gateway (having [newer]) :=
  ⟨⟨_, sender_marked cfg, by decide, by decide⟩, rfl, rfl, .inl rfl⟩

/-- Where it stayed, the older path has a next hop while its own route is there. -/
theorem older_has_hop (cfg : HostConfig) (remote : direct cfg false older.key.source older.key.destination = false)
    (stands : older.Stands cfg) (legal : LinkBroadcastLegal cfg older.key older.gateway) :
    FirstHop cfg (having [newer, older]) older.key older.gateway :=
  .cached older remote (by decide) stands (fun no => nomatch no.2.1) legal

/-- Where it went, that path has none in a host without a default gateway. -/
theorem older_has_none (cfg : HostConfig) (remote : direct cfg false older.key.source older.key.destination = false)
    (alone : cfg.gateways4 = []) : ¬ ∃ hop, FirstHop cfg (having [newer]) older.key hop := by
  rintro ⟨_, goes⟩
  cases goes with
  | onLink here => exact absurd (here.symm.trans remote) (by decide)
  | cached _ _ found => exact nomatch show (none : Option RouteEntry) = some _ from found
  | byDefault _ _ _ listed => rw [show defaultGateways cfg older.key.ipv6 = [] from alone] at listed; cases listed

/-- What `Answer4` asks of a host that keeps one Redirect holds where the older entry went, and not where it stayed. -/
theorem one_redirect : (∀ e ∈ (having [newer]).routes, e.key.ipv6 = false → e = newer) ∧
    ¬ ∀ e ∈ (having [newer, older]).routes, e.key.ipv6 = false → e = newer := by decide

/-- **A host that followed a Redirect has a next hop for its path**, whichever step it took, where an entry of its
own names a default gateway. -/
theorem followed_has_hop {cfg : HostConfig} {st st' : HostPaths} {sender : List UInt8} {k : PathKey} {g : List UInt8}
    (good : RedirectAcceptable4 cfg st sender k g) (took : RedirectReceived4 cfg st sender k g st') (alive : st.failed = [])
    (plain : ∀ e, st.route k = some e → e.insteadOf = none → e.gateway ∈ defaultGateways cfg k.ipv6) :
    FirstHop cfg st' k g := by
  obtain ⟨⟨own, marked, found, -⟩, failed, -⟩ := took.1 good
  obtain ⟨v4, -, remote, first, legal, -⟩ := good
  have stands : own ∈ defaultGateways cfg k.ipv6 := by
    rcases marked with ⟨e, held, stands, -, instead⟩ | ⟨fresh, rfl⟩
    · have key : e.key = k := by simpa using List.find?_some held
      exact key ▸ stands own instead
    · cases first with
      | onLink here => rw [v4, remote] at here; cases here
      | cached e _ held stands =>
        cases instead : e.insteadOf with
        | none => exact plain e held instead
        | some g => exact absurd ⟨g, e, held, stands, rfl, instead⟩ fresh
      | byDefault _ _ _ listed => exact listed
  exact .cached _ (by rw [v4]; exact remote) found (fun _ is => Option.some.inj is ▸ stands) (fun no => by have mem := no.2.1; rw [failed, alive] at mem; cases mem) legal

end FictionetSpec.Ip.Host.Whole.OneRedirectWitnesses

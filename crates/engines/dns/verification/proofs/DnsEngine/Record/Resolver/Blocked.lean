import DnsEngine.Record.Resolver.Held

/-! # Which connections a resolver needs, and which lookups wait for one -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable (set : resolver.Settings) (t : Tables) (now : U64)

/-- `s`, at place `k`, may be the next server that the lookup `x` asks. -/
abbrev Held.Asks (x : Held) (k : Usize) (s : lookup.ServerRow) : Prop :=
  Next x.row x.servers set.sends_per_server k s

/-- At `now` a lookup over TCP can ask `remote` next, or a query of it on the connection `key` is
still inside its wait. -/
def InUse (key : U64) (remote : fictionet_core.addresses.Endpoint) : Prop :=
  ∃ slot x, t.held set slot = some x ∧ x.row.state = .Live ∧ x.row.tcp = true ∧
    ((∃ k s, x.Asks set k s ∧ s.remote = remote) ∨
      ∃ a ∈ x.attempts, a.route = .Tcp key ∧ now.val < a.sent.val + set.tcp_wait_ms.val)

/-- A lookup over TCP can still ask `remote`, or has a query on the connection `key`. -/
def Serves (key : U64) (remote : fictionet_core.addresses.Endpoint) : Prop :=
  ∃ slot x, t.held set slot = some x ∧ x.row.state = .Live ∧ x.row.tcp = true ∧
    ((∃ s ∈ x.servers, s.removed = false ∧ s.remote = remote) ∨
      ∃ a ∈ x.attempts, a.route = .Tcp key)

/-- What the way `way` to `remote` says of these connections. -/
def WayTo (remote : fictionet_core.addresses.Endpoint) (conns : List connections.ConnectionRow) :
    connections.Way → Prop
  | .Open key => ∃ conn ∈ conns, conn.link = .Open key ∧ conn.remote = remote
  | .Opening => (∀ conn ∈ conns, conn.remote = remote → ∀ key, conn.link ≠ .Open key) ∧
      ∃ conn ∈ conns, conn.remote = remote ∧ ∃ deadline, conn.link = .Opening deadline
  | .None => ∀ conn ∈ conns, conn.remote = remote →
      (∀ key, conn.link ≠ .Open key) ∧ ∀ deadline, conn.link ≠ .Opening deadline

/-- No connection to a server that the lookup `x` can ask is open or being opened. -/
def Unconnected (x : Held) : Prop :=
  ∀ k s, x.Asks set k s → WayTo s.remote t.connections.val .None

/-- No draw helps the lookup `x` at `now`. No connection to a server that it can ask is open, and
one is being opened, or no place is free and each open connection is in use. -/
def Blocked (x : Held) : Prop :=
  x.row.tcp = true ∧ (∃ k s, x.Asks set k s) ∧
  (∀ k s, x.Asks set k s → ∃ way, WayTo s.remote t.connections.val way ∧ ∀ key, way ≠ .Open key) ∧
  ((∃ k s, x.Asks set k s ∧ WayTo s.remote t.connections.val .Opening) ∨
    ∀ conn ∈ t.connections.val, conn.link ≠ .Free ∧
      ∀ key, conn.link = .Open key → InUse set t now key conn.remote)

/-- Why the resolver may close the connection `key`: it is `.Closing`, as an abort leaves it, or it is
open and not in use. Then no lookup can still use it, or no place is free and a lookup that is due
needs one: it can ask a server, and no connection to such a server is open or being opened. -/
def MayClose (key : U64) : Prop :=
  ∃ conn ∈ t.connections.val, conn.link = .Closing key ∨
    conn.link = .Open key ∧ ¬ InUse set t now key conn.remote ∧
      (¬ Serves set t key conn.remote ∨ (∀ other ∈ t.connections.val, other.link ≠ .Free) ∧
        ∃ slot x, t.held set slot = some x ∧ x.row.state = .Live ∧ x.row.tcp = true ∧
          x.row.next.val ≤ now.val ∧ (∃ k s, x.Asks set k s) ∧ Unconnected set t x)

/-- The lookup at `slot` has nothing to do at `now` that a draw changes, or there is no draw. -/
def Rests (draw : Option Draw) (slot : Usize) : Prop :=
  ∀ x, t.held set slot = some x → x.row.state = .Live →
    now.val < x.row.next.val ∨ draw = none ∨ Blocked set t now x

variable {set t now}

/-- A server is not both unconnected and being connected to. -/
theorem Unconnected.opening {x : Held} (none_ : Unconnected set t x) {k : Usize}
    {s : lookup.ServerRow} (chosen : x.Asks set k s) :
    ¬ WayTo s.remote t.connections.val .Opening :=
  fun ⟨_, conn, mem, remote, deadline, link⟩ => (none_ k s chosen conn mem remote).2 deadline link

/-- A lookup stays blocked while the connections stay as they are, and in use. -/
theorem Blocked.stays {t' : Tables} {now' : U64} {x : Held} (blocked : Blocked set t now x)
    (connections : t'.connections = t.connections)
    (uses : ∀ key remote, InUse set t now key remote → InUse set t' now' key remote) {next : U64} :
    Blocked set t' now' { x with row := { x.row with next } } := by
  obtain ⟨tcp, asks, shut, why⟩ := blocked
  simp only [Blocked, connections]
  exact ⟨tcp, asks, shut, why.imp_right fun full conn member =>
    ⟨(full conn member).1, fun key link => uses _ _ ((full conn member).2 key link)⟩⟩

end DnsResolver

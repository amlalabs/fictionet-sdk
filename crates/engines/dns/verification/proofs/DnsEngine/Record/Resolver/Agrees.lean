import DnsEngine.Lemmas.Resolver.Sound
import DnsEngine.Record.Resolver.Book
import DnsEngine.Top.Resolver.Program

/-! # A resolver and its run

`Agrees b sound r t run out`: what the resolver `r` holds, in its tables `t`, is what the run
shows. Every call keeps it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- `r` is a resolver that `b` built. -/
structure BuiltBy (b : builder.Builder A) (r : resolver.Resolver M L S T C R D P) (t : Tables) :
    Prop where
  settings : r.settings =
    { servers := b.limits.servers, work := b.limits.work, udp_reply_bytes := b.udp_reply_bytes,
      retry_least_ms := b.retry_least_ms, first_round_trip_ms := b.first_round_trip_ms,
      sends_per_server := b.sends_per_server, tcp_wait_ms := b.tcp_wait_ms }
  addresses : t.addresses = b.addresses
  ports : t.ports = b.excluded_ports

/-- What the run says of a connection at `now`: one that is being opened has time left, one that is
open went to its server and was not closed, and one that is to be closed was aborted. -/
structure LinkOk (run : List Event) (now : U64) (conn : connections.ConnectionRow) : Prop where
  opening : ∀ deadline, conn.link = .Opening deadline → now.val < deadline.val
  goes : ∀ key, conn.link = .Open key → GoesTo run run.length epOf(conn.remote) (.tcp key.val)
  opened : ∀ key, conn.link = .Open key → IsOpen run run.length key.val
  aborted : ∀ key, conn.link = .Closing key → Aborted run run.length key.val

/-- What the run says of all connections. -/
structure LinksOk (run : List Event) (now : U64) (conns : List connections.ConnectionRow) : Prop where
  distinct : Distinct conns
  each : ∀ conn ∈ conns, LinkOk run now conn

/-- `out` is a lookup that left the tables and whose end is still to come. -/
structure Agrees (b : builder.Builder A) (sound : SettingsOk b)
    (r : resolver.Resolver M L S T C R D P) (t : Tables) (run : List Event) (out : Option Nat) :
    Prop where
  built : BuiltBy b r t
  time : timeAt run run.length = r.opened.val + r.now.val
  book : Book (settingsOf b sound) r.opened.val run (t.held r.settings) out
  connections : LinksOk run r.now t.connections.val
  draw : ∀ draw, r.draw = some draw → Event.draw draw.id draw.port ∈ run
  closes : ClosesOk (settingsOf b sound) run
  sound : ∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
    Sound (hostOf b) r.settings r.now x
  sends : SendsOk (hostOf b) run

end DnsResolver

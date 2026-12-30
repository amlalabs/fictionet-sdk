import DnsEngine.Top.Resolver.LookupShows

/-! # When a resolver closes a connection

`ClosesOk set run`: when the resolver asks to close a connection, the program aborted it, or it is
open and the session on it is idle. So it asks once for each connection, and never for one that is
gone. -/

set_option autoImplicit false

open Dns

namespace DnsResolver

/- RFC text (verbatim):
RFC 7766 3:
  A DNS client considers an established
      DNS-over-TCP session to be idle when it has no pending queries to
      send and there are no outstanding responses.

RFC 7766 6.2.3:
  DNS clients SHOULD close the
   TCP connection of an idle session, unless an idle timeout has been
   established using some other signalling mechanism, for example,
   [edns-tcp-keepalive].
-/

/-- The connection `key` is open at place `i`. -/
def IsOpen (run : List Event) (i key : Nat) : Prop :=
  ∃ j server, j < i ∧ run[j]? = some (.connected key server) ∧
    ∀ k, j < k → k < i → run[k]? ≠ some (.closed key)

/-- The program aborted the open connection `key` before place `i`. Since then the resolver did not
ask to close it, and no other one got the key. -/
def Aborted (run : List Event) (i key : Nat) : Prop :=
  ∃ j, j < i ∧ run[j]? = some (.aborted key) ∧ IsOpen run j key ∧ ∀ k, j < k → k < i →
    run[k]? ≠ some (.close key) ∧ ∀ server, run[k]? ≠ some (.connected key server)

/-- RFC 7766 3, "no outstanding responses": at place `i` no lookup waits for a reply on the
connection `key`. Each query that went there had its whole wait, or a reply moved its lookup on,
or the query went on an older connection with this key, which is lost. -/
def NoneOutstanding (set : Settings) (run : List Event) (i key : Nat) : Prop :=
  ∀ a h request p s, run[a]? = some (.asked h request) → Live run h a i → a < p → p < i →
    run[p]? = some (.sent h (.tcp key) s) →
    timeAt run p + set.tcpWait ≤ timeAt run i ∨ Moved run h a request.question p i ∨
      Lost run (.tcp key) p i

/-- Between the places `c` and `i` the lookup sent a query to `server` over TCP, or a reply moved the
lookup on, or was a fault of the server. -/
def Served (run : List Event) (h a : Nat) (q : Question) (server : Endpoint) (c i : Nat) : Prop :=
  (∃ k own s, c < k ∧ k < i ∧ run[k]? = some (.sent h (.tcp own) s) ∧
      GoesTo run k server (.tcp own)) ∨
    Moved run h a q c i ∨
    ∃ p j route s r, c < j ∧ j < i ∧ FirstReply run h a p j route s r ∧
      GoesTo run p server route ∧ Fault q s r

/-- RFC 7766 3, "no pending queries to send": each lookup for which a connection to the server of
`key` was asked for, at place `c`, was served since. A query over UDP before `c`, whose reply was
cut short, does not count. -/
def NonePending (run : List Event) (i key : Nat) : Prop :=
  ∀ a h request c server, run[a]? = some (.asked h request) → Live run h a i → a < c → c < i →
    run[c]? = some (.connect h server) → GoesTo run i server (.tcp key) →
    Served run h a request.question server c i

/-- When the resolver closes a connection, the program aborted it, or it is open and the session on
it is idle. -/
def ClosesOk (set : Settings) (run : List Event) : Prop :=
  ∀ i key, run[i]? = some (.close key) →
    Aborted run i key ∨ IsOpen run i key ∧ NoneOutstanding set run i key ∧ NonePending run i key

end DnsResolver

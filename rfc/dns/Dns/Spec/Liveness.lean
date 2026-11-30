import Dns.Spec.Satisfiable

section

/-!
# DNS never gets stuck, and finishes

The DNS rules describe three machines:

* a TCP connection's receive buffer, which `deframe` splits into complete
  messages and an incomplete rest (RFC 1035 4.2.2, RFC 7766 8);
* the queries outstanding on one TCP connection, which each response
  removes (`TcpResponseStep`, RFC 7766 7);
* a resolver's lookup, which sends queries, retransmits, asks again after a
  truncated reply and ends with a result (`LookupOk`, RFC 1035 7.1, RFC 1123
  6.1.3.3, RFC 2181 9).

For each: in every state the rules allow, some step is allowed (never
stuck), and where the RFC promises progress the machine gets there: every
framed message is taken up however TCP segments the stream; every
outstanding query is completed once the network has delivered its
response, in any order; every lookup ends, answered or with a soft error,
within its work limit.
-/

namespace Dns.Liveness

open Dns.Run Dns.Resolver
/-- The receiver's state over a connection: octets buffered and messages
taken up so far. Each arriving segment is appended and deframed. -/
def receive : Bytes × List Bytes → Bytes → Bytes × List Bytes
  | (buf, out), seg => ((deframe (buf ++ seg)).2, out ++ (deframe (buf ++ seg)).1)

/-- A connection processing the responses `rs` in the order they arrive,
from the outstanding queries `s` to `t`. -/
inductive TcpRun : List Message → List Message → List Message → Prop
  | done (s : List Message) : TcpRun s [] s
  | step {s s' t : List Message} {r : Message} {matched : Option Message} {rs : List Message} :
      TcpResponseStep s r matched s' → TcpRun s' rs t → TcpRun s (r :: rs) t

/-! ## A resolver's lookup (RFC 1035 7.1, RFC 1123 6.1.3.3, RFC 2181 9) -/

/-- The sending rules of `LookupOk`: every transmission is a query the
stack may send for the lookup's question. -/
def SendsOk (p : Requestor) (l : Lookup) : Prop :=
  ∀ (i : Nat) t on src dst b, l.log[i]? = some (Event.sent t on src dst b) →
    ∃ q, Encodes q b ∧ QuerySenderRules q ∧ q.question = [l.question] ∧
      QueryAddressing l.servers dst ∧ QueryPortRange src.port ∧ ¬ p.unavailablePort src.port ∧
      AxfrQueryTransportOk q on ∧
      (on = .udp → UdpRequestFits p.learnedPayload b)

/-- A lookup in progress that has kept every rule of `LookupOk` that can be
checked before it ends: its transmissions are allowed, monotonic, properly
paced and within its limits, it has used no reply and returned nothing, its
caches are untouched, and the first query after each truncated reply was on
a larger channel (or the truncated reply came on TCP already). -/
def PrefixOk (p : Requestor) (l : Lookup) : Prop :=
  SendsOk p l ∧
  l.log.Pairwise (fun a b => a.time ≤ b.time) ∧
  MinIntervalOk p.rate p.minInterval ∧
  TimeoutOk p.minInterval p.noHistoryRtt (p.backoff 0) ∧
  BackoffOk p.minInterval p.maxInterval p.backoff ∧
  (∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 →
    (∀ i1 i2, (l.udpSendsAt dst)[k]? = some i1 → (l.udpSendsAt dst)[k + 1]? = some i2 →
      ¬ l.RepliedBetween p.opq dst i1 i2) →
    p.backoff k ≤ t2 - t1) ∧
  PortExclusionsUnavailable p.excludedPorts p.unavailablePort ∧
  UnpredictableQueryIdentity p.unavailablePort p.idPortWeight ∧
  l.used = none ∧ l.result = none ∧ l.cache.2 = l.cache.1 ∧
  l.negative.2 = l.negative.1 ∧ (p.caching = false → l.cache.1 = [] ∧ l.negative.1 = []) ∧
  l.transmissions + l.otherWork ≤ p.limits.work ∧
  (∀ on dst qn, l.sendsTo on dst qn ≤ 1 + p.limits.retries) ∧
  (∀ i j q r on qs qd n, l.Answers p.opq i j q r → r.header.tc = true →
    l.queryAt j = some (on, qs, qd, q) → l.requeryLimit i = some n →
    channelLimit on q < n ∨ channelLimit on q = tcpMessageLimit)

/-- The lookup ends here with a soft error (RFC 1123 6.1.3.3 (2)). -/
def finish (l : Lookup) : Lookup := { l with result := some .temporaryFailure }

/-- A TC reply still owed a query on a larger channel. -/
def Pending (p : Requestor) (l : Lookup) : Prop :=
  ∃ i j q r on qs qd, l.Answers p.opq i j q r ∧ r.header.tc = true ∧
    l.queryAt j = some (on, qs, qd, q) ∧ l.requeryLimit i = none ∧
    channelLimit on q < tcpMessageLimit

/-- The lookup with one more event in its log. -/
def push (l : Lookup) (e : Event) : Lookup := { l with log := l.log ++ [e] }

/-- The largest TCP connection number in the log. -/
def maxConn (l : Lookup) : Nat :=
  (l.log.map fun
    | .sent _ (.tcp c) .. => c
    | .received _ (.tcp c) .. => c
    | _ => 0).foldr max 0

/-- The largest timestamp in the log. -/
def maxTime (l : Lookup) : Nat :=
  (l.log.map Event.time).foldr max 0

/-! ### The premises can hold -/

open Satisfiable in
/-- The lookup to the dead server after its first transmission. -/
def deadPrefix : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server2 (b q9)], none, none, 1030, ([e1], [e1]), ([n1], [n1]),
    0, [server, server2], none, 0, false⟩

open Satisfiable in
/-- The `big.ex.` lookup just after the truncated UDP reply. -/
def tcPrefix : Lookup :=
  ⟨bigQ, [.sent 1020 .udp (client 40002) server (b q5),
      .received 1020 .udp server (client 40002) (b r5)],
    none, none, 1020, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

end Dns.Liveness

end

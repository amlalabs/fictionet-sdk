import Tls.Spec.ZeroRtt

section
namespace Tls

/-! ## Across connections -/

/- No RFC rule: ticket `x` offered in a connection's first ClientHello. -/
def OffersTicket (conn : ClientPolicy × ClientHello) (x : Bytes) : Prop :=
  (∃ (k : Nat), ∃ t age suite alpn cert, conn.1.pskOrigins[k]? = some (.ticket t age suite alpn cert) ∧
    t.ticket = x) ∧
  ∃ o, OfferedPsksOf conn.2 o ∧ ∃ i ∈ o.identities, i.identity = x

/- RFC text (verbatim):
RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
-/
/-- Appendix C.4: over a client's connections (policy and first
ClientHello of each), no ticket is offered in two of them. -/
def ClientTicketReuseShould (conns : List (ClientPolicy × ClientHello)) : Prop :=
  ∀ (i j : Nat) a b x, i ≠ j → conns[i]? = some a → conns[j]? = some b →
    OffersTicket a x → ¬ OffersTicket b x

/- RFC text (verbatim):
RFC 8446 8:
   The first class of attack can be prevented by sharing state to
   guarantee that the 0-RTT data is accepted at most once.  Servers
   SHOULD provide that level of replay safety by implementing one of the
   methods described in this section or by equivalent means.  It is
   understood, however, that due to operational concerns not all
   deployments will maintain state at that level.  Therefore, in normal
   operation, clients will not know which, if any, of these mechanisms
   servers actually implement and hence MUST only send early data which
   they deem safe to be replayed.

RFC 8446 8:
   In addition to the direct effects of replays, there is a class of
   attacks where even operations normally considered idempotent could be
   exploited by a large number of replays (timing attacks, resource
   limit exhaustion and others, as described in Appendix E.5).  Those
   can be mitigated by ensuring that every 0-RTT payload can be replayed
   only a limited number of times.  The server MUST ensure that any
   instance of it (be it a machine, a thread, or any other entity within
   the relevant serving infrastructure) would accept 0-RTT for the same
   0-RTT handshake at most once; this limits the number of replays to
   the number of server instances in the deployment.  Such a guarantee
   can be accomplished by locally recording data from recently received
   ClientHellos and rejecting repeats, or by any other method that

   provides the same or a stronger guarantee.  The "at most once per
   server instance" guarantee is a minimum requirement; servers SHOULD
   limit 0-RTT replays further when feasible.
-/
/-- §8: across every instance of a deployment (each a list of handshakes,
as in `InstanceZeroRttOk`), 0-RTT is accepted for the same 0-RTT handshake
at most once. This is the replay safety the first SHOULD asks for and the
furthest limit the second ("limit 0-RTT replays further") can reach. -/
def DeploymentZeroRttShould (instances : List (List ZeroRttHandshake)) : Prop :=
  (zeroRttRecord instances.flatten).Nodup

/- No RFC rule: a ClientHello advertises some GREASE value (RFC 8701
section 3.1 lists where a client may). -/
def AdvertisesGrease (ch : ClientHello) : Prop :=
  (∃ s ∈ ch.cipherSuites, IsGrease s) ∨ (∃ e ∈ ch.exts, IsGrease e.etype) ∨
  (∃ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs ∧ ∃ g ∈ gs, IsGrease g) ∨
  (∃ ss, ExtIs ch.exts ExtType.signatureAlgorithms signatureSchemeListG ss ∧ ∃ s ∈ ss, IsGrease s) ∨
  (∃ ss, ExtIs ch.exts ExtType.signatureAlgorithmsCert signatureSchemeListG ss ∧
    ∃ s ∈ ss, IsGrease s) ∨
  (∃ vs, ExtIs ch.exts ExtType.supportedVersions supportedVersionsCH vs ∧ ∃ v ∈ vs, IsGrease v) ∨
  (∃ m, OffersPskMode ch m ∧ IsGreasePskMode m) ∨
  (∃ n, OffersAlpn ch n ∧ IsGreaseAlpn n)

/- RFC text (verbatim):
RFC 8701 7:
   Historically, when interoperability problems arise in deploying new
   TLS features, implementations have used a fallback retry on error
   with the feature disabled.  This allows an active attacker to
   silently disable the new feature.  By preventing a class of such
   interoperability problems, GREASE reduces the need for this kind of
   fallback.  Implementations SHOULD NOT retry with GREASE disabled on
   connection failure.  While allowing an attacker to disable GREASE is
   unlikely to have immediate security consequences, such a fallback
   would prevent GREASE from defending against extensibility failures.
-/
/-- RFC 8701 section 7: over a client's consecutive connection attempts
(first ClientHello, and whether the attempt failed), an attempt after a
failed one that advertised GREASE advertises GREASE too. -/
def GreaseRetryShould (attempts : List (ClientHello × Bool)) : Prop :=
  ∀ (i : Nat) ch next, attempts[i]? = some (ch, true) → AdvertisesGrease ch →
    attempts[i + 1]? = some next → AdvertisesGrease next.1

end Tls
end

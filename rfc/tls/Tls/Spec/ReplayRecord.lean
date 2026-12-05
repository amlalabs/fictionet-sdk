import Tls.Spec.ClientHelloOk

section
namespace Tls

/- RFC text (verbatim):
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

RFC 8446 8.2:
   If the expected_arrival_time is in the window, then the server checks
   to see if it has recorded a matching ClientHello.  If one is found,
   it either aborts the handshake with an "illegal_parameter" alert or
   accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
   found, then it accepts 0-RTT and then stores the ClientHello for as
   long as the expected_arrival_time is inside the window.  Servers MAY
   also implement data stores with false positives, such as Bloom
   filters, in which case they MUST respond to apparent replay by
   rejecting 0-RTT but MUST NOT abort the handshake.

RFC 8446 8.2:
   The server MUST derive the storage key only from validated sections
   of the ClientHello.  If the ClientHello contains multiple PSK
   identities, then an attacker can create multiple ClientHellos with
   different binder values for the less-preferred identity on the
   assumption that the server will not verify it (as recommended by
   Section 4.2.11).  I.e., if the client sends PSKs A and B but the
   server prefers A, then the attacker can change the binder for B
   without affecting the binder for A.  If the binder for B is part of
   the storage key, then this ClientHello will not appear as a
   duplicate, which will cause the ClientHello to be accepted, and may
   cause side effects such as replay cache pollution, although any 0-RTT
   data will not be decryptable because it will use different keys.  If
   the validated binder or the ClientHello.random is used as the storage
   key, then this attack is not possible.
-/
/-- §8: a server instance's record of the 0-RTT handshakes it accepted.
The record is the instance's state across connections. The default is the
record of an instance that has accepted no 0-RTT.

RFC 8446 §8: "The server MUST ensure that any instance of it (be it a
machine, a thread, or any other entity within the relevant serving
infrastructure) would accept 0-RTT for the same 0-RTT handshake at most
once; this limits the number of replays to the number of server instances
in the deployment. Such a guarantee can be accomplished by locally
recording data from recently received ClientHellos and rejecting repeats,
or by any other method that provides the same or a stronger guarantee."

RFC 8446 §8.2: "If no matching ClientHello is found, then it accepts 0-RTT
and then stores the ClientHello for as long as the expected_arrival_time is
inside the window. Servers MAY also implement data stores with false
positives, such as Bloom filters, in which case they MUST respond to
apparent replay by rejecting 0-RTT but MUST NOT abort the handshake."

RFC 8446 §8.2: "The server MUST derive the storage key only from validated
sections of the ClientHello." -/
structure ReplayRecord where
  /- RFC text (verbatim):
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

  RFC 8446 8.2:
     If the expected_arrival_time is in the window, then the server checks
     to see if it has recorded a matching ClientHello.  If one is found,
     it either aborts the handshake with an "illegal_parameter" alert or
     accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
     found, then it accepts 0-RTT and then stores the ClientHello for as
     long as the expected_arrival_time is inside the window.  Servers MAY
     also implement data stores with false positives, such as Bloom
     filters, in which case they MUST respond to apparent replay by
     rejecting 0-RTT but MUST NOT abort the handshake.
  -/
  /-- §8: the ClientHellos for which this server instance accepted 0-RTT. -/
  accepted : List ClientHello := []
  /- RFC text (verbatim):
  RFC 8446 8.2:
     If the expected_arrival_time is in the window, then the server checks
     to see if it has recorded a matching ClientHello.  If one is found,
     it either aborts the handshake with an "illegal_parameter" alert or
     accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
     found, then it accepts 0-RTT and then stores the ClientHello for as
     long as the expected_arrival_time is inside the window.  Servers MAY
     also implement data stores with false positives, such as Bloom
     filters, in which case they MUST respond to apparent replay by
     rejecting 0-RTT but MUST NOT abort the handshake.
  -/
  /-- §8.2: the record reports a match for this ClientHello: an apparent
  replay. A data store "with false positives, such as Bloom filters" reports
  more ClientHellos than it recorded. -/
  apparent : ClientHello → Prop := fun _ => False
  /- RFC text (verbatim):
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

  RFC 8446 8.2:
     If the expected_arrival_time is in the window, then the server checks
     to see if it has recorded a matching ClientHello.  If one is found,
     it either aborts the handshake with an "illegal_parameter" alert or
     accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
     found, then it accepts 0-RTT and then stores the ClientHello for as
     long as the expected_arrival_time is inside the window.  Servers MAY
     also implement data stores with false positives, such as Bloom
     filters, in which case they MUST respond to apparent replay by
     rejecting 0-RTT but MUST NOT abort the handshake.
  -/
  /-- §8: "would accept 0-RTT for the same 0-RTT handshake at most once":
  the record reports every ClientHello the instance accepted 0-RTT for. -/
  recorded : ∀ ch ∈ accepted, apparent ch := by simp
  /- RFC text (verbatim):
  RFC 8446 8.2:
     The server MUST derive the storage key only from validated sections
     of the ClientHello.  If the ClientHello contains multiple PSK
     identities, then an attacker can create multiple ClientHellos with
     different binder values for the less-preferred identity on the
     assumption that the server will not verify it (as recommended by
     Section 4.2.11).  I.e., if the client sends PSKs A and B but the
     server prefers A, then the attacker can change the binder for B
     without affecting the binder for A.  If the binder for B is part of
     the storage key, then this ClientHello will not appear as a
     duplicate, which will cause the ClientHello to be accepted, and may
     cause side effects such as replay cache pollution, although any 0-RTT
     data will not be decryptable because it will use different keys.  If
     the validated binder or the ClientHello.random is used as the storage
     key, then this attack is not possible.
  -/
  /-- §8.2: "The server MUST derive the storage key only from validated
  sections of the ClientHello." So the record's answer is the same for two
  ClientHellos that differ only outside them. -/
  keyValidated : ∀ ch ch', ZeroRttValidatedEq ch ch' → (apparent ch ↔ apparent ch') := by simp
  /- RFC text (verbatim):
  RFC 8446 8.2:
     If the expected_arrival_time is in the window, then the server checks
     to see if it has recorded a matching ClientHello.  If one is found,
     it either aborts the handshake with an "illegal_parameter" alert or
     accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
     found, then it accepts 0-RTT and then stores the ClientHello for as
     long as the expected_arrival_time is inside the window.  Servers MAY
     also implement data stores with false positives, such as Bloom
     filters, in which case they MUST respond to apparent replay by
     rejecting 0-RTT but MUST NOT abort the handshake.
  -/
  /-- §8.2: the record is a data store without false positives. A data
  store "with false positives, such as Bloom filters" has `exact = false`;
  a server using one "MUST NOT abort the handshake" on an apparent replay,
  so only a server whose record is exact may abort on a matching recorded
  ClientHello (`ServerAbort.replayed`). -/
  exact : Bool := false

end Tls
end

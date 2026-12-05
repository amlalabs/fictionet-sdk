import Tls.Spec.ServerReply
import Tls.Spec.Should.Inputs

section
namespace Tls

/-! ## The server's answer to a ClientHello -/

/- RFC text (verbatim):
RFC 8446 4.1.4:
   The server's extensions MUST contain "supported_versions".
   Additionally, it SHOULD contain the minimal set of extensions
   necessary for the client to generate a correct ClientHello pair.  As
   with the ServerHello, a HelloRetryRequest MUST NOT contain any
   extensions that were not first offered by the client in its
   ClientHello, with the exception of optionally the "cookie" (see
   Section 4.2.2) extension.
-/
/-- §4.1.4: the HelloRetryRequest carries "supported_versions" and, beyond
it, only "key_share" and, when the server needs it back, "cookie". -/
def HelloRetryMinimalShould (needsCookie : Bool) (hrr : ServerHello) : Prop :=
  ∀ e ∈ hrr.exts, e.etype = ExtType.supportedVersions ∨ e.etype = ExtType.keyShare ∨
    (e.etype = ExtType.cookie ∧ needsCookie = true)

/- RFC text (verbatim):
RFC 8446 4.2.7:
   As of TLS 1.3, servers are permitted to send the "supported_groups"
   extension to the client.  Clients MUST NOT act upon any information
   found in "supported_groups" prior to successful completion of the
   handshake but MAY use the information learned from a successfully
   completed handshake to change what groups they use in their
   "key_share" extension in subsequent connections.  If the server has a
   group it prefers to the ones in the "key_share" extension but is
   still willing to accept the ClientHello, it SHOULD send
   "supported_groups" to update the client's view of its preferences;
   this extension SHOULD contain all groups the server supports,
   regardless of whether they are currently supported by the client.
-/
/-- §4.2.7: a server preferring one of its groups to every group of the
client's shares sends "supported_groups", and a "supported_groups" it sends
lists every group it supports. Both need the client to have sent
"supported_groups" (§4.2: no unsolicited responses). -/
def GroupsUpdateShould (pol : ServerPolicy) (prefers : UInt16 → UInt16 → Prop)
    (ch : ClientHello) (ee : List Extension) : Prop :=
  HasExt ch.exts ExtType.supportedGroups →
    ((∃ g ∈ pol.groups, ∀ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks →
        ∀ e ∈ ks, prefers g e.group) →
      HasExt ee ExtType.supportedGroups) ∧
    ∀ gs, ExtIs ee ExtType.supportedGroups namedGroupListG gs → ∀ g ∈ pol.groups, g ∈ gs

/- RFC text (verbatim):
RFC 7301 3.2:
   It is expected that a server will have a list of protocols that it
   supports, in preference order, and will only select a protocol if the
   client supports it.  In that case, the server SHOULD select the most
   highly preferred protocol that it supports and that is also
   advertised by the client.  In the event that the server supports no
   protocols that the client advertises, then the server SHALL respond
   with a fatal "no_application_protocol" alert.
-/
/-- RFC 7301 section 3.2: with protocols in common, the server selects the
first one in its preference order (`ServerPolicy.alpn`) the client offers. -/
def AlpnPreferenceShould (pol : ServerPolicy) (ch : ClientHello) (ee : List Extension) : Prop :=
  (∃ n ∈ pol.alpn, OffersAlpn ch n ∧ ¬ IsGreaseAlpn n) →
    ∃ (n : Bytes), ∃ (j : Nat), AlpnSelected ee n ∧ pol.alpn[j]? = some n ∧ OffersAlpn ch n ∧
      ¬ IsGreaseAlpn n ∧
      ∀ (i : Nat) m, i < j → pol.alpn[i]? = some m → ¬ OffersAlpn ch m ∨ IsGreaseAlpn m

/- RFC text (verbatim):
RFC 8446 4.2.10:
   For PSKs provisioned via NewSessionTicket, a server MUST validate
   that the ticket age for the selected PSK identity (computed by
   subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
   modulo 2^32) is within a small tolerance of the time since the ticket
   was issued (see Section 8).  If it is not, the server SHOULD proceed
   with the handshake but reject 0-RTT, and SHOULD NOT take any other
   action that assumes that this ClientHello is fresh.
-/
/-- §4.2.10: when the selected ticket's age is outside the tolerance, the
server proceeds without 0-RTT (it has no abort for this: `ServerAbort`). -/
def StaleTicketShould (pol : ServerPolicy) (ee : List Extension) : Prop :=
  (∃ i age, pol.selectedPsk = some i ∧ (i, age, false) ∈ pol.ticketAgeChecks) →
    ¬ HasExt ee ExtType.earlyData

/- RFC text (verbatim):
RFC 8446 8.2:
   When implementations are freshly started, they SHOULD reject 0-RTT as
   long as any portion of their recording window overlaps the startup
   time.  Otherwise, they run the risk of accepting replays which were
   originally sent during that period.
-/
/-- §8.2: while the recording window overlaps the startup time, no 0-RTT. -/
def FreshStartShould (startupMs : Nat) (recordingWindow : Nat → Nat × Nat)
    (pol : ServerPolicy) (ee : List Extension) : Prop :=
  (recordingWindow pol.answeredAt).1 ≤ startupMs → startupMs ≤ (recordingWindow pol.answeredAt).2 →
    ¬ HasExt ee ExtType.earlyData

/- No RFC rule: an offered identity index the server knows as an external
PSK of hash `h` (`ServerPolicy.pskTicket` is `none` for external PSKs). -/
def ExternalPskOffered (pol : ServerPolicy) (ch : ClientHello) (i : Nat) (h : HashAlg) : Prop :=
  ∃ o, OfferedPsksOf ch o ∧ i < o.identities.length ∧ pol.pskTicket i = none ∧
    pol.pskHash i = some h

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Implementor's note: When session resumption is the primary use case
   of PSKs, the most straightforward way to implement the PSK/cipher
   suite matching requirements is to negotiate the cipher suite first
   and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
   not in the PSK database or encrypted with an unknown key) SHOULD
   simply be ignored.  If no acceptable PSKs are found, the server
   SHOULD perform a non-PSK handshake if possible.  If backward
   compatibility is important, client-provided, externally established
   PSKs SHOULD influence cipher suite selection.
-/
/-- §4.2.11: when backward compatibility is important and a suite fits an
offered external PSK, the selected suite has the hash of such a PSK. -/
def ExternalPskSuiteShould (compatImportant : Bool) (pol : ServerPolicy) (ch : ClientHello)
    (sh : ServerHello) : Prop :=
  compatImportant = true →
    (∃ i h s, ExternalPskOffered pol ch i h ∧ s ∈ ch.cipherSuites ∧ s ∈ pol.suites ∧
      suiteHash s = some h) →
    ∃ i h, ExternalPskOffered pol ch i h ∧ suiteHash sh.cipherSuite = some h

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.
-/
/-- §4.2.11: the server validates no binder other than the one of the
single PSK it selected (`ServerPolicy.checkedBinders`,
`ServerPolicy.selectedPsk`). The MUST rules allow validating more. -/
def SingleBinderShould (pol : ServerPolicy) : Prop :=
  ∀ i ∈ pol.checkedBinders, pol.selectedPsk = some i

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Implementor's note: When session resumption is the primary use case
   of PSKs, the most straightforward way to implement the PSK/cipher
   suite matching requirements is to negotiate the cipher suite first
   and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
   not in the PSK database or encrypted with an unknown key) SHOULD
   simply be ignored.  If no acceptable PSKs are found, the server
   SHOULD perform a non-PSK handshake if possible.  If backward
   compatibility is important, client-provided, externally established
   PSKs SHOULD influence cipher suite selection.

RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.

RFC 8446 4.4.2.2:
   If the server cannot produce a certificate chain that is signed only
   via the indicated supported algorithms, then it SHOULD continue the
   handshake by sending the client a certificate chain of its choice
   that may include algorithms that are not known to be supported by the
   client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
   algorithm in general, but MAY do so if the client's advertisement
   permits it, and MUST NOT do so otherwise.

RFC 8446 9.2:
   Additionally, all implementations MUST support the use of the
   "server_name" extension with applications capable of using it.
   Servers MAY require clients to send a valid "server_name" extension.
   Servers requiring this extension SHOULD respond to a ClientHello
   lacking a "server_name" extension by terminating the connection with
   a "missing_extension" alert.

RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- The server's answer at the SHOULD level: `ServerReplyOk`, an abort only
with the alert of a rule that is not `shouldNot` (so "decrypt_error" for a
failed binder, "missing_extension" for a required "server_name", no abort
for unknown PSKs when a non-PSK handshake is possible, and no abort when
the server cannot produce a chain signed only by the client's algorithms,
`ServerAbort.noAdvertisedChain`: it continues with a chain of its
choice), a single validated binder (`SingleBinderShould`), and the SHOULD
rules on the HelloRetryRequest, the ServerHello and the
EncryptedExtensions. -/
def ServerReplyShould (inp : ShouldInputs) (pol : ServerPolicy) (retried : Option ServerHello)
    (ch : ClientHello) : ServerReply → Prop
  | .retry hrr => ServerReplyOk pol retried ch (.retry hrr) ∧ SingleBinderShould pol ∧
      HelloRetryMinimalShould inp.needsCookie hrr
  | .hello sh ee => ServerReplyOk pol retried ch (.hello sh ee) ∧ SingleBinderShould pol ∧
      GroupsUpdateShould pol inp.prefers ch ee ∧ AlpnPreferenceShould pol ch ee ∧
      StaleTicketShould pol ee ∧ FreshStartShould inp.startupMs inp.recordingWindow pol ee ∧
      ExternalPskSuiteShould inp.compatImportant pol ch sh
  | .abort a => ServerReplyOk pol retried ch (.abort a) ∧ SingleBinderShould pol ∧
      ∃ s, s ≠ .shouldNot ∧ ServerAbort pol ch s a

end Tls
end

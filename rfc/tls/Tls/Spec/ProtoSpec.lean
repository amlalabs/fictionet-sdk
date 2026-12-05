import Charsets.Repertoire
import CryptoSpec.AeadValid
import CryptoSpec.KeyAgreement
import CryptoSpec.Tls13
import X509.Spec.Algorithms
import X509.Spec.OcspResponse
import Tls.Spec.Presentation
import Tls.Spec.VersionAndTypes
import Tls.Spec.ExtensionTypes
import Tls.Spec.AlertCodes
import Tls.Spec.AlertErrorCodes
import Tls.Spec.CipherSuites
import Tls.Spec.NamedGroups
import Tls.Spec.SignatureSchemes
import Tls.Spec.ModesGreaseSentinels
import Tls.Spec.ExtensionContainer
import Tls.Spec.ExtensionBodies
import Tls.Spec.ExtensionBodiesNameStatus
import Tls.Spec.HandshakeMessages
import Tls.Spec.Transcript
import Tls.Spec.KeyShares
import Tls.Spec.ReceiverOutcomes
import Tls.Spec.ExtensionBlockRules
import Tls.Spec.ClientHelloViews
import Tls.Spec.ClientHelloContext
import Tls.Spec.ClientHelloFaults
import Tls.Spec.ServerHelloRetry
import Tls.Spec.ServerHelloFaults
import Tls.Spec.EncryptedExtensions
import Tls.Spec.CertificateRequestContext
import Tls.Spec.SignatureParameters
import Tls.Spec.CertificateRequestFaults
import Tls.Spec.CertificateChecks
import Tls.Spec.SchemeKeys
import Tls.Spec.SignatureVerify
import Tls.Spec.CertFacts
import Tls.Spec.CertificateFaults
import Tls.Spec.CertificateVerify
import Tls.Spec.Finished
import Tls.Spec.NewSessionTicket
import Tls.Spec.KeyUpdate
import Tls.Spec.EndOfEarlyData
import Tls.Spec.MessageOrder
import Tls.Spec.RecordStructures
import Tls.Spec.RecordContext
import Tls.Spec.PlainRecordFaults
import Tls.Spec.ProtectedRecordFaults
import Tls.Spec.ReceiveRecord
import Tls.Spec.SendingRecords
import Tls.Spec.Alerts
import Tls.Spec.SenderImplementation
import Tls.Spec.ClientPolicy
import Tls.Spec.ClientHelloOk
import Tls.Spec.ReplayRecord
import Tls.Spec.ServerPolicy
import Tls.Spec.ServerHelloOk
import Tls.Spec.EncryptedExtensionsOk
import Tls.Spec.ZeroRtt
import Tls.Spec.ServerReply
import Tls.Spec.CertificateSendOk
import Tls.Spec.FlightsOk
import Tls.Spec.KeyChangesByState
import Tls.Spec.SendEvents
import Tls.Spec.RecordKeys
import Tls.Spec.SentRecords
import Tls.Spec.HandshakeHistory
import Tls.Spec.HandshakeEnvironment
import Tls.Spec.HandshakeReceivers
import Tls.Spec.HandshakeNext
import Tls.Spec.ReceiveFrames
import Tls.Spec.ReceivePolicy
import Tls.Spec.ReceiveRunOk
import Tls.Spec.RfcExamples
import Tls.Spec.EndpointStop

section

/-!
# TLS 1.3 wire specification (RFC 8446)

## MUST table

Section numbers are RFC 8446 unless another RFC is named. Names are in
`Tls` unless qualified. Sender predicates end in `Ok`; a `Fault` constructor
states the rejected condition and required alert, with `Receive` applying
the section 6.2 permission to close without sending an alert. Section
4.6.2's explicit MUST-send response is handled by `ReceiveBoundHandshake`.
This table includes the in-scope SHALL and REQUIRED rules. The scope below
continues to exclude primitive security proofs, older-version negotiation,
and extension algorithms beyond their stated
wire formats. State rules already present here are retained for the later
move unit; this addition does not move them.

| RFC section | Mandatory rule | Definition |
| --- | --- | --- |
| 2, 4 | Send the protocol flights in order; abort unexpected handshake messages. | `ClientFlight`, `ServerFlight`, `ClientExpects`, `ServerExpects`, `HeaderFault`, `HandshakeProgress.Next` |
| 2, 4.4.4 | Application Data MUST NOT be sent before the sender's Finished except 0-RTT (Section 2.3). Once a side has sent its Finished and validated the peer's it "may begin to send and receive Application Data" (a permission; no rule holds received data back from the application). | `TraceOk`, `HistoryAllowsApplication`, `AcceptedReceiveRunOk`, `RuntimeTraceOk` |
| 2, 4.2.8 | A server's share uses a group supported by the client. | `ServerHelloOk`, `ClientShareValid`, `ServerHelloFault.shareNotOffered` |
| 2.1, 4.1.1 | Abort when no cryptographic parameters work; retry when the selected group has no client share. | `ServerAbort`, `KeyChoiceOk`, `MustRetryFor`, `ServerReplyOk` |
| 2.2, 4.2.11 | An external PSK has its provisioned hash, defaulting to SHA-256 when none is defined. | `PskOrigin.info`, `ClientPskOriginsOk`, `KeyChoiceOk` |
| 3.3, 3.4 | Numbers are network byte order; vectors have the specified length-prefix width and legal bounds. | `be`, `vec`, `Bound.Holds`, `Grammar.Parses` |
| 3.5, 9.3 | Parse and ignore unknown offered values rather than rejecting extensible lists. | `clientHelloG`, `supportedVersionsCH`, `signatureSchemeListG`, `namedGroupListG`, `pskModesG`, `ClientHelloFault` |
| 4.1.1 | Select a supported offered suite; selected PSK mode is offered; retry a missing selected-group share. | `KeyChoiceOk`, `ServerReplyOk`, `ServerAbort` |
| 4.1.2 | After HRR send the same ClientHello except permitted share, cookie, PSK age/binder, early-data and padding changes. | `RetryHelloOk`, `PsksKept`, `SecondClientHelloOk`, `ClientHelloFault.badRetry` |
| 4.1.2 | A ClientHello outside the initial/retry position terminates with unexpected_message. | `ServerExpects`, `HeaderFault.unexpected`, `HistoryExpects` |
| 4.1.2 | TLS 1.3 legacy_version is 0303; legacy compression is exactly one zero; malformed compression is illegal_parameter. | `ClientHelloOk`, `ClientHelloFault.compression` |
| 4.1.2 | Legacy session ID is empty or cached; compatibility mode generates a new thirty-two-octet ID. | `clientHelloG`, `ClientHelloOk` |
| 4.1.2 | Ignore unsupported suites and unrecognized extensions; check the complete extension block with no trailing bytes. | `clientHelloG`, `ExtBlockFault`, `KeyChoiceOk`, `ServerAbort` |
| 4.1.3 | ServerHello echoes the session ID, selects an offered TLS 1.3 suite, uses zero compression and 0303 legacy_version. | `ServerHelloOk`, `HelloCommonFault`, `HelloVersionFault` |
| 4.1.3 | Recognize HRR by its fixed random; ServerHello contains supported_versions and only cryptographic-context extensions. | `helloRetryRequestRandom`, `ServerHello.IsRetry`, `ServerHelloOk`, `ServerHelloFault`, `extTable` |
| 4.1.3 | Check downgrade sentinels in an older-version reply and abort with illegal_parameter. | `downgradeTls12`, `downgradeTls11`, `HelloVersionFault.downgrade`, `ServerHelloFault.downgradeSentinel` |
| 4.1.4 | HRR has supported_versions and no unsolicited extensions except cookie. | `HelloRetryRequestOk`, `RetryFault`, `ExtBlockFault.unsolicited` |
| 4.1.4 | Reject a second HRR or one making no change; process extensions and send the updated ClientHello. | `RetryFault.second`, `RetryFault.noChange`, `SecondClientHelloOk`, `HandshakeProgress.Next.retry` |
| 4.1.4 | HRR suite was offered; retain the suite and selected version in ServerHello and reject changes. | `HelloCommonFault.suiteNotOffered`, `ServerHelloOk`, `ServerHelloFault.suiteChanged`, `ServerHelloFault.versionChanged` |
| 4.2 | Never send unsolicited responses except HRR cookie; reject them with unsupported_extension. | `ExtBlockFault.unsolicited`, `ServerHelloOk`, `HelloRetryRequestOk`, `EncryptedExtensionsOk`, `ServerCertificateOk`, `ClientCertificateOk` |
| 4.2 | Recognized extensions appear only in allowed messages; no duplicate extension types. | `extTable`, `AllowedIn`, `NoDupExts`, `ExtBlockFault.notSpecifiedForMessage`, `ExtBlockFault.duplicate` |
| 4.2, 4.2.11 | ClientHello pre_shared_key is last, checked by the server. | `ClientHelloOk`, `SecondClientHelloOk`, `ClientHelloFault.pskNotLast` |
| 4.2.1 | ClientHello advertises supported_versions including TLS 1.3; negotiate only from that list, ignoring legacy_version and unknown offered versions. | `ClientHelloOk`, `OffersVersion`, `ClientHelloFault.noTls13`, `KeyChoiceOk` |
| 4.2.1 | A TLS 1.3 ServerHello selects 0304 and sends supported_versions with legacy_version 0303; client checks version before other fields. | `ServerHelloOk`, `HelloVersionFault`, `ClientReceivesServerHello` |
| 4.2.1, Appendix D.1, D.2 | A client rejects a supported_versions selected_version that it did not offer or that is prior to TLS 1.3 with illegal_parameter (4.2.1); a TLS 1.3-only endpoint rejects a peer hello that chooses no acceptable version (no supported_versions) with protocol_version (D.1, D.2), ignoring obsolete hello fields except the SSL 3.0 prohibition. | `HelloVersionFault.selected`, `HelloVersionFault.absent`, `ClientHelloFault.noTls13`, `ClientHelloFault.legacySsl3` |
| 4.2.2 | Do not send an initial cookie; copy the HRR cookie into ClientHello2. | `ClientHelloOk`, `RetryHelloOk`, `ClientHelloFault.unrequestedCookie` |
| 4.2.2 | A stateless server at startup ignores an unprotected CCS containing 01 even without saved ClientHello history. This is the stateless-start exception to section 5's usual CCS window; it does not enable skipping early ciphertext. | `RecordCtx.statelessServerStart`, `ReceiveContextBound`, `ReceiveRecord`, `PlainRecordFault.ccsOutsideWindow`, `PlainRecordFault.ccsValue`, `PlainRecordFault.interleaved` |
| 4.2.3 | Certificate-authentication clients send signature_algorithms; a server receiving none aborts with missing_extension. | `ClientHelloOk`, `ClientHelloFault.missingSigOrGroups`, `ServerAbort` |
| 4.2.3 | Certificate keys and CertificateVerify schemes are compatible; both PSS families use the scheme's digest for signing and MGF1 with digest-sized salt and the matching key OID; PSS certificate parameters are DER, with exact signing-key parameter equality for PSS keys when present. | `TlsSignatureVerifies`, `signatureParameters`, `SchemeKey`, `EntryKey`, `CertFacts.keyCompatibleKey`, `PssCertificateParametersOk`, `CertFacts.CertificateSignatureOk`, `CertificateVerifyOk` |
| 4.2.3, 4.4.3; RFC 8017 8.1.2, 8.2.2; RFC 8032 5.1.7, 5.2.7 | A signature verifies exactly when the scheme's algorithm accepts it under the entry's key: RSASSA-PKCS1-v1_5 or RSASSA-PSS (MGF1 and salt from the scheme's digest), ECDSA on the scheme's curve with its hash over the DER ECDSA-Sig-Value, pure Ed25519 or Ed448. | `TlsSignatureVerifies`, `SignatureParameters.algorithm`, `SignatureHash.digest`, `SignaturePrimitives`, `X509Spec.Algorithms.ReferenceAccepts`, `X509Spec.Algorithms.PublicKey.Of`, `X509Spec.Algorithms.KeyFits` |
| 4.2.3; RFC 4055 1.2, 3.3 | An id-RSASSA-PSS key with RSASSA-PSS-params is compatible with an rsa_pss_pss scheme only when its hash and MGF1 hash are the scheme's digest and its salt length is at most the digest length. | `PssKeyParametersFit`, `SchemeKeyParameters`, `CertFacts.keyCompatibleKey`, `X509Spec.Algorithms.KeyFits` |
| 4.2.3 | SHA-1 offer values have lowest priority; a server sends SHA-1 certificates only if no valid alternative chain exists. | `ClientHelloOk`, `ServerCertificateOk`, `CertFacts.availableChains` |
| 4.2.3 | Do not offer or negotiate unallocated legacy signature pairs, including MD5, SHA-224 and DSA. | `Sig.IsUnallocatedLegacyPair`, `ClientHelloOk`, `CertificateRequestOk`, `CertificateVerifyOk`, `CertificateVerifyFault.unallocatedLegacy` |
| 4.2.3, 4.4.2.4 | Certificate signature schemes are advertised apart from CertificateVerify schemes (RSASSA-PKCS1-v1_5 values "refer solely to signatures which appear in certificates"); a certificate containing a key for one signature algorithm "MAY be signed using a different signature algorithm" (a permission; no rule rejects such a certificate). | `Implementation.certSchemes`, `Implementation.cvSchemes`, `CertSigAdvertised`, `CertificateFault` |
| 4.2.5 | OID filters occur only in CertificateRequest; each OID is unique; anyExtendedKeyUsage is prohibited. | `AllowedIn`, `CertificateRequestOk`, `CertificateRequestFault.duplicateOid`, `CertificateRequestFault.anyEku` |
| 4.2.5 | Client certificates contain recognized requested OIDs and every requested value; ignore unknown filters, reject an unmet recognized filter if rejecting. | `ClientCertificateOk`, `CertificateFault.oidFilterUnmet`, `CertFacts.keyUsageMatching`, `CertFacts.extendedKeyUsageMatching` |
| 4.2.6 | Post-handshake authentication must have been offered; servers never send post_handshake_auth. | `CertificateRequestOk`, `CertificateRequestFault.postWithoutAuth`, `AllowedIn` |
| 4.2.7 | Do not act on server group preferences before handshake completion. | `RuntimeTraceOk` |
| 4.2.8 | Shares have distinct groups, follow supported_groups order, and never name an unoffered group. | `SharesFollowGroups`, `ClientHelloOk`, `ClientHelloFault.shareRules`, `ServerHelloOk` |
| 4.2.8 | HRR selects an offered group without a prior share; ClientHello2 replaces the share list with exactly that group's share; ServerHello retains it. | `RetryFault.badSelectedGroup`, `RetryHelloOk`, `ServerHelloFault.groupChanged`, `ServerHelloOk` |
| 4.2.8 | ServerHello contains exactly one selected-group share for DHE, and none for psk_ke. | `keyShareSH`, `KeyChoiceOk`, `ServerHelloOk`, `ServerHelloFault.pskShareNotAllowed` |
| 4.2.8.1 | FFDHE public values are full-width big endian and satisfy 1 < Y < p-1. | `FfdheShare`, `ShareValid`, `SentShareValid`, `ServerHelloFault.invalidShare` |
| 4.2.8.2 | P-curve points are uncompressed, finite, in range and on-curve; Montgomery public values have their fixed widths. | `UncompressedPoint`, `OnCurve`, `ShareValid`, `SentShareValid` |
| 7.4.1, 7.4.2 | A finite-field shared secret is left-padded to the size of the prime; an ECDHE shared secret keeps its constant field length; an all-zero X25519 or X448 shared secret aborts. | `SharedSecretOk`, met by the agreement `DheOk` fixes (`TlsDheAgreement.dheOk_sharedSecretOk`; the algorithms: `CryptoSpec.KeyAgreement`) |
| 4.2.9 | PSK offers include modes; servers select only offered modes and never send the modes extension; psk_ke forbids shares and psk_dhe_ke requires both shares. | `ClientHelloFault.pskWithoutModes`, `ClientHelloOk`, `KeyChoiceOk`, `ServerHelloOk`, `ServerHelloFault.pskNeedsShare`, `AllowedIn` |
| 4.2.10 | Early-data clients offer early_data and PSK; early keys use the first PSK. | `ClientHelloOk`, `ClientEarlyDataOk`, `EarlyTrafficBound`, `EncryptedExtensionsFault.earlyDataIdentity` |
| 4.2.10 | Validate ticket age before accepting early data; accepted early data uses the PSK's version, suite and ALPN. | `ServerTicketAgeOk`, `ServerPolicy.Bound`, `EncryptedExtensionsOk`, `PskOrigin.EarlyParameters`, `EarlyTrafficBound` |
| 4.2.10 | Accept with early_data, reject and skip the flight, or retry; ClientHello2 omits early_data. | `ServerReplyOk`, `RetryHelloOk`, `ReceiveContextBound`, `RecordCtx.afterRecord` |
| 4.2.10 | Never acknowledge early data if PSK, identity zero or parameter checks fail; client rejects an inconsistent acknowledgement. | `EncryptedExtensionsOk`, `EncryptedExtensionsFault.earlyDataIdentity`, `EncryptedExtensionsFault.earlyDataWithoutPsk` |
| 4.2.10 | Accepted early records use ordinary record error handling and no alert-level bypass. | `ReceiveRecord`, `AcceptedReceiveRunOk` |
| 4.2.10 | Do not automatically resend early data without checking the negotiated ALPN. | `RuntimeTraceOk` |
| 4.2.11 | PSKs bind a single compatible hash; ignore external obfuscated ages. | `PskOrigin.info`, `PskOfferOk`, `KeyChoiceOk`, `ServerHelloFault.pskHash` |
| 4.2.11 | Validate the selected PSK's binder before accepting PSK establishment; any validated binder that is absent or invalid aborts. | `ServerPolicy.binderValid`, `ServerPolicy.checkedBinders`, `ServerPolicy.selectedChecked`, `KeyChoiceOk`, `ServerReplyOk`, `ServerAbort.badBinder` |
| 4.2.11 | Client checks selected_identity range, PSK hash and required share; an early-data selection must be identity zero. | `ServerHelloFault.pskIndex`, `ServerHelloFault.pskHash`, `ServerHelloFault.pskNeedsShare`, `EncryptedExtensionsFault.earlyDataIdentity` |
| 4.2.11.1 | Never use a ticket after its lifetime; obfuscate millisecond age modulo 2^32. | `obfuscatedAge`, `PskOfferOk`, `ClientPskOriginsOk` |
| 4.2.11.2 | Binders hash the truncated ClientHello with full original length fields; HRR replaces ClientHello1 by message_hash. | `truncateClientHello`, `expectedBinder`, `BindersOk`, `transcriptBytes` |
| 4.2.11.3 | Accepting early data requires sending the server flight before waiting for EndOfEarlyData. | `RuntimeTraceOk`, `ServerFlight`, `HandshakeProgress.Next` |
| 4.2.11.3 | Clients stream 0-RTT data only until they receive the server's Finished, whether 0-RTT was accepted or rejected. | `TraceOk`, `RecordKeyOk` |
| 4.3.1 | Send EncryptedExtensions immediately after ServerHello, encrypted with handshake keys; client rejects forbidden extensions. | `ServerFlight`, `HandshakeProgress.Next`, `RecordKeyOk`, `EncryptedExtensionsFault.forbidden` |
| 4.3.2 | CertificateRequest follows EE; main context is empty, every request context is unique, and signature_algorithms is present. | `ServerFlight`, `CertificateRequestOk`, `CertificateRequestFault.mainContext`, `CertificateRequestFault.repeatedContext`, `CertificateRequestFault.noSigAlgs` |
| 4.3.2 | Ignore unknown CertificateRequest extensions; do not send a main-handshake request with PSK authentication. | `ExtBlockFault`, `CertificateRequestOk`, `CertificateRequestFault.pskMain` |
| 4.4.1 | Transcript hashes complete handshake encodings in the prescribed order, excluding record headers, using message_hash after HRR. | `transcriptBytes`, `transcriptHash`, `AuthContext.Ordered`, `AuthContext.Bound` |
| RFC 9001 sections 8.2, 8.3 | Over QUIC (quic_transport_parameters negotiated) clients MUST NOT send EndOfEarlyData: it is in no client flight, server state, transcript or key rule, and the client's handshake messages use its handshake key. | `HandshakeProgress.afterServerFinished`, `HandshakeProgress.Next`, `ClientFlight`, `ServerReadKey`, `TranscriptQuic`, `AuthContext.Ordered`, `ClientMainKey`, `ClientAlertKey`, `RecordKeyOk`, `SendEv.recvEncryptedExtensions`, `HistoryQuic`, `historyReadKey`, `runReadKey`, `HistoryAllowsApplication`, `TraceOk` |
| 4.4.2 | Certificate authentication sends a Certificate; client sends one iff requested, empty if none is suitable, and always sends Finished. | `ClientFlight`, `ServerFlight`, `HandshakeProgress.Next`, `ClientCertificateOk` |
| 4.4.2 | Certificate context echoes the request, server context is empty, sender's own certificate is first, and the server list is nonempty. | `ServerCertificateOk`, `ClientCertificateOk`, `CertificateFault.serverContext`, `CertificateFault.clientContext`, `CertificateFault.serverEmpty` |
| 4.4.2 | Certificate-entry extensions respond to the matching request; raw public keys have at most one DER SPKI; do not use OpenPGP. | `ServerCertificateOk`, `ClientCertificateOk`, `CertificateFault.rawPublicKeyCount`, `CertificateFault.openPgp`, `CertFacts.subjectPublicKeyInfo` |
| 4.4.2.1 | OCSP status bodies use CertificateStatus; a server's CertificateRequest asks for the client's OCSP response with an empty status_request; ignore status_request_v2 and never send it in EE/CR/Certificate. | `certificateStatusG`, `statusRequestCR`, `ExtBlockFault.statusRequestV2`, `AllowedIn` |
| 4.4.2.2 | Server certificate is X.509v3 unless negotiated otherwise, key permits signing, algorithms fit the peer's offers when a valid matching chain exists, and SHA-1 fallback needs the permitted offer; a server with no such chain may abort (it SHOULD continue). | `ServerCertificateOk`, `CertFacts`, `CertSigAdvertised`, `AdvertisedChainAvailable`, `ServerPolicy.certFacts`, `ServerAbort.noAdvertisedChain`, `ServerAbort.noAdvertisedChainOtherAlert` |
| 4.4.2.3 | Client certificate is X.509v3 unless negotiated otherwise, signatures are acceptable and recognized filters match. | `ClientCertificateOk`, `CertSigAdvertised`, `CertFacts` |
| 4.4.2.4 | Reject an empty server certificate; abort a path needing MD5; certificate failures use the specified certificate alerts. | `CertificateFault.serverEmpty`, `CertificateFault.md5`, `CertificateFault.unacceptable`, `CertificateAlert` |
| 4.4.3 | CertificateVerify follows a nonempty certificate, uses a compatible scheme offered by the peer unless a server cannot produce a valid chain without unsupported algorithms, uses RSA-PSS for RSA with no PKCS#1 v1.5 or SHA-1, and verifies the exact side-specific transcript content. | `CertificateVerifyOk`, `CertificateVerifyFault`, `TlsSignatureVerifies`, `signedContent`, `serverCvContext`, `clientCvContext` |
| 4.4.3 | Signature verification failure terminates with decrypt_error. | `CertificateVerifyFault.badSignature` |
| 4.4.4 | Verify Finished's hash-sized HMAC over the actual transcript and side's BaseKey; mismatch is decrypt_error. | `finishedG`, `verifyData`, `baseKeyFor`, `FinishedOk`, `FinishedFault.mismatch` |
| 4.4.4 | Every record after Finished uses application keys, excluding the client early-flight transition rules. | `RecordKeyOk`, `ClientMainKey`, `ServerMainKey`, `ReadRunOk`, `SentRecordsOk` |
| 4.5 | Client sends EndOfEarlyData after server Finished iff early data was accepted, under early keys; servers never send it. | `ClientFlight`, `ClientMainKey`, `RuntimeTraceOk`, `ClientExpects`, `HeaderFault.unexpected` |
| 4.6.1 | Resume only with the PSK's hash and a new SNI valid for the original certificate; applications see the resumption SNI. | `ClientPskOriginsOk`, `KeyChoiceOk`, `RuntimeTraceOk` |
| 4.6.1 | Ticket lifetime is at most seven days; clients cache for at most seven days; ticket nonces are unique. | `NewSessionTicketOk`, `PskOfferOk`, `RuntimeTraceOk` |
| 4.6.1 | Ignore unrecognized NewSessionTicket extensions. | `NewSessionTicketFault`, `ExtBlockFault`, `ClientReceivesNewSessionTicket` |
| 4.6.1 | Early-data byte accounting excludes padding and type bytes and obeys the ticket's allowance. | `earlyAppDataBytes`, `TraceOk`, `EarlyTrafficBound`, `AppDataFault` |
| 4.6.2 | Answer each post-handshake request with consecutive Certificate, optional CertificateVerify and Finished; decline with empty Certificate plus Finished. | `PostAuthResponse`, `HandshakeProgress.Next`, `AuthContext.Ordered` |
| 4.6.2 | A request without prior post_handshake_auth requires an unexpected_message response; accept delayed/out-of-order responses by unique context. | `RequiredPostAuthAlert`, `ReceiveBoundHandshake`, `outstandingRequests`, `CertificateFault.clientContext`, `PostAuth` |
| 4.6.3 | KeyUpdate is allowed only after Finished; invalid request_update is illegal_parameter. | `ClientExpects`, `ServerExpects`, `TraceOk`, `KeyUpdateFault.badRequest` |
| 4.6.3 | Encrypt KeyUpdate with old keys, update the receiving key, and respond with update_not_requested before sending application data. | `RecordKeyOk`, `ReadRunOk`, `HistoryKeyUpdateResponses`, `TraceOk` |
| 5 | Ignore unprotected CCS value 01 after the first ClientHello and before peer Finished, also at stateless-server startup under section 4.2.2; other CCS is unexpected_message. | `ReceiveRecord`, `RecordCtx.statelessServerStart`, `PlainRecordFault.ccsValue`, `PlainRecordFault.ccsOutsideWindow`, `PlainRecordFault.interleaved`, `ProtectedRecordFault.ccs` |
| 5 | Do not send undefined record types; reject unexpected record types. | `PlainRecordOk`, `ProtectedRecordOk`, `PlainRecordFault.undefinedType`, `ProtectedRecordFault.innerType` |
| 5.1 | Do not interleave records inside fragmented handshakes or span key changes; key-changing messages end records. | `FragmentationOk`, `SentHandshakeLayout`, `KeyChangeFault`, `MustEndRecord`, `AcceptedReceiveRunOk` |
| 5.1 | No empty handshake fragment; alerts are exactly one complete message per record. | `PlainRecordOk`, `ProtectedRecordOk`, `PlainRecordFault.emptyHandshake`, `PlainRecordFault.alertLength`, `ProtectedRecordFault.alertLength` |
| 5.1 | Sent legacy_record_version is 0303 except initial ClientHello may use 0301; plaintext receivers ignore it. | `PlainRecordOk`, `PlainRecordFault`, `tlsPlaintextG` |
| 5.1 | Plaintext length is at most 2^14; reject overflow; never send unprotected application data. | `PlainRecordOk`, `PlainRecordFault.overflow`, `PlainRecordFault.plainApplicationData`, `RecordKeyOk` |
| 5.2 | Ciphertext length is at most 2^14+256; AEAD expansion is at most 255; authenticate the complete header as additional data. | `ProtectedRecordOk`, `ProtectedRecordFault.overflow`, `additionalData`, `deprotectWith` |
| 5.2 | Failed decryption terminates with bad_record_mac. | `ProtectedRecordFault.badMac` |
| 5.3 | Sequence starts at zero per key, increments per protected record, and rekeys or closes before wrap. | `SequenceOk`, `ReadRunOk`, `seqBefore`, `SentRecordsWitnessOk`, `ProtectedRecordFault.seqWrap` |
| 5.3 | Reject nonce ranges whose maximum is below eight; XOR the full-width padded sequence with the static IV. | `AeadNonceParametersOk`, `recordNonce`, `ivLength`, `ProtectedRecordOk` |
| 5.4 | Padding octets are zero; no empty protected handshake or alert content; scan only decrypted bytes and reject all-zero plaintext. | `innerPlaintext`, `splitInner`, `ProtectedRecordOk`, `ProtectedRecordFault.emptyContent`, `ProtectedRecordFault.allZero` |
| 5.4 | Full inner plaintext is at most 2^14+1. | `ProtectedRecordOk`, `ProtectedRecordFault.innerOverflow` |
| 6 | Alerts listed in section 6.2 and unknown alerts are error alerts irrespective of the received level; the section 6.2 alerts are sent with fatal level. | `Alert.IsError`, `alertMeaning`, `AlertSendOk` |
| 6 | Malformed messages terminate with decode_error; semantic invalidity terminates with illegal_parameter. | `Receive`, `ExtBlockFault.malformedBody`, `HeaderFault`, `ReceiveBoundHandshake` |
| 6 | Error alerts stop further traffic; servers and clients forget the secret values and keys of failed connections. | `TraceOk`, `RuntimeTraceOk`, `RuntimeTerminatedOk` |
| 6.1 | Ignore data received after closure; send close_notify before write close except on error; transport reuse requires peer close_notify before end-of-data. | `TraceOk`, `RuntimeTraceOk`, `PeerClosing`, `AcceptedReceiveRunOk` |
| 6.2 | Fatal send/receive closes immediately; fatal local errors close with no further data; any sent alert has the prescribed code. | `TraceOk`, `Receive`, `RuntimeTerminatedOk` |
| 4, 4.1.1, 4.1.2, 4.1.3, 4.2.11.3, 4.3.1, 4.4, 4.4.2, 4.4.3, 4.5, 4.6.2, 6.2 | The completed messages of a run follow the handshake order. The actions an endpoint must take are owed: the server's answer to a ClientHello and the rest of its flight, the client's second ClientHello after a HelloRetryRequest, its EndOfEarlyData, Certificate, CertificateVerify and Finished, its response to a post-handshake CertificateRequest, and the close after a fatal error. A run stops only where none is owed. | `RuntimeTraceOk`, `HandshakeProgress.Owes`, `RuntimeStep.owes`, `RuntimeStopOk` |
| 8, 8.2 | A server instance accepts 0-RTT for the same 0-RTT handshake at most once; it answers an apparent replay by rejecting 0-RTT; the storage key comes only from validated sections of the ClientHello. | `ReplayRecord`, `ServerPolicy.replay`, `ZeroRttValidatedEq`, `EncryptedExtensionsOk`, `InstanceZeroRttOk`, `instanceZeroRttOk_of_policies` |
| 8 | Clients only send early data which they deem safe to be replayed. | `ClientPolicy.replaySafe`, `RuntimeTraceOk` |
| 9.1 | Implement AES-128-GCM/SHA-256, required RSA/ECDSA signature schemes and secp256r1. | `Implementation` |
| 9.2 | Implement mandatory extensions; every non-PSK hello has signatures and groups; groups and shares occur together; violations are missing_extension. | `Implementation.extensions`, `MandatoryExt`, `Recognition`, `ClientPolicy.Bound`, `ServerPolicy.Bound`, `ClientHelloOk`, `ClientHelloFault.missingSigOrGroups`, `ClientHelloFault.groupsSharesMismatch` |
| 9.2 | Support server_name when the application can use it. | `MandatoryExt`, `Recognition` |
| 9.3 | A client supports advertised parameters; a server ignores unknown offers; clients ignore unknown ticket extensions. | `ClientPolicy`, `ClientHelloOk`, `KeyChoiceOk`, `ClientHelloFault`, `NewSessionTicketFault` |
| Appendix D.3 | Early-data clients fail rather than falling back to an older version. | `HelloVersionFault`, `ServerHelloFault.olderVersion` |
| Appendix D.4 | A server sends compatibility CCS when the client uses a nonempty session ID. | `ServerCompatCcsOk` |
| Appendix D.5, Appendix B | Do not send obsolete algorithms/record types, SSLv2-compatible hello, SSL3 hello version, record versions below 0300 or truncated HMAC; reject SSL3 hello versions. | `ClientHelloOk`, `ServerHelloOk`, `PlainRecordOk`, `Sig.IsUnallocatedLegacyPair`, `Suite`, `HelloVersionFault.ssl3`, `ClientHelloFault.legacySsl3` |
| RFC 6066 section 3 | ServerNameList has one name per type, length-framed names, host_name without a trailing dot or IP literal; an SNI acknowledgement is empty. | `serverNameG`, `DnsHostName`, `ClientHelloOk`, `ClientHelloFault.duplicateNameType`, `ClientHelloFault.badHostName`, `serverNameEE`, `EncryptedExtensionsOk` |
| RFC 6066 section 8; RFC 6960 sections 4.2.1, B.1 | OCSP request values are DER; a byKey ResponderID's KeyHash is a SHA-1 hash; nonce has two OCTET STRING layers; an ocsp_response is one complete DER OCSPResponse; check stapled OCSP and abort an unsatisfactory response. | `OcspResponderId`, `X509Spec.Ocsp.KeyHashSyntax`, `OcspRequestExtensions`, `statusRequestCH`, `certificateStatusG`, `X509Spec.Ocsp.OcspResponseDer`, `CertificateFault.ocspUnsatisfactory` |
| RFC 7301 sections 3.1, 3.2 | Protocol names are nonempty, length-delimited and untruncated; the server selects exactly one offered supported protocol, and a server that supports none of the advertised protocols responds with a fatal no_application_protocol alert. | `protocolNameListG`, `EncryptedExtensionsOk`, `EncryptedExtensionsFault.alpnCount`, `EncryptedExtensionsFault.alpnNotOffered`, `ServerAbort` |
| RFC 6962 section 3.3.1 | Send SCTs only when requested and encode a nonempty SignedCertificateTimestampList. | `sctListG`, `ServerCertificateOk`, `ExtBlockFault.unsolicited` |
| RFC 7685 section 3 | Client padding is all zero and the server never echoes it. | `PaddingBody`, `ClientHelloOk`, `ClientHelloFault.paddingNotZero`, `AllowedIn` |
| RFC 9001 section 8.2 | quic_transport_parameters is sent in ClientHello and EncryptedExtensions exactly over QUIC; missing over QUIC is missing_extension; received over a stream by an implementation that supports it is unsupported_extension. | `Transport`, `QuicExt`, `ExtSendOk`, `ClientHelloOk`, `SecondClientHelloOk`, `EncryptedExtensionsOk`, `ClientHelloFault.quicParametersMissing`, `ClientHelloFault.quicParametersOnStream`, `EncryptedExtensionsFault.quicParametersMissing`, `EncryptedExtensionsFault.quicParametersOnStream` |
| RFC 7250 section 3 | Raw public-key payload is DER SubjectPublicKeyInfo; a received entry that is not is rejected with decode_error (Section 6). | `CertFacts.subjectPublicKeyInfo`, `ServerCertificateOk`, `ClientCertificateOk`, `CertificateFault.rawPublicKeyMalformed` |
| RFC 7250 section 4.2 | A server that does not support a certificate type extension sends none; one requesting a client certificate with a client type in common includes client_certificate_type in EncryptedExtensions, and omits it otherwise; with no server certificate type in common it terminates with unsupported_certificate. | `ServerPolicy.clientCertificateTypes`, `ServerPolicy.serverCertificateTypes`, `ServerPolicy.requestsClientCertificate`, `EncryptedExtensionsOk`, `ServerReplyOk`, `ServerAbort.noCommonServerCertificateType`, `ServerAbort.noCommonClientCertificateType`, `SentHandshakeEventOk` |
| RFC 8701 section 2 | The GREASE values for cipher suites, ALPN, extensions, groups, signature algorithms, versions and PSK modes. | `Grease.values`, `Grease.pskModes`, `IsGrease`, `IsGreasePskMode`, `IsGreaseAlpn` |
| RFC 8701 sections 3.1, 5 | A client may advertise GREASE suites, extensions, groups with shares of any value, signature schemes, versions, PSK modes and ALPN identifiers, honoring the other rules (no duplicate extension types). | `ClientHelloOk`, `SecondClientHelloOk`, `sentShareValid_grease` |
| RFC 8701 section 3.1 | A client fails on a GREASE version, suite, group or extension in a ServerHello or HelloRetryRequest, a GREASE extension or ALPN identifier in EncryptedExtensions, a GREASE extension in a Certificate, and a GREASE scheme in the server's CertificateVerify. | `HelloVersionFault.grease`, `HelloCommonFault.greaseVersion`, `suiteNotTls13_of_grease`, `RetryFault.greaseGroup`, `ServerHelloFault.greaseGroup`, `ExtBlockFault.grease`, `EncryptedExtensionsFault.greaseAlpn`, `CertificateVerifyFault.grease` |
| RFC 8701 sections 3.2, 4.2 | GREASE values in a ClientHello, CertificateRequest or NewSessionTicket are treated as unknown; no GREASE value is negotiated. | `grease_not_inScope`, `Recognition.not_grease`, `KeyChoiceOk`, `HelloRetryRequestOk`, `EncryptedExtensionsOk`, `CertificateVerifyOk`, `ServerHelloOk_suite_not_grease` |
| RFC 8701 section 4.1 | A server may advertise GREASE extensions and signature schemes in a CertificateRequest and GREASE extensions in a NewSessionTicket; it fails on a GREASE extension in the client's Certificate and a GREASE scheme in its CertificateVerify. | `CertificateRequestOk`, `NewSessionTicketOk`, `ExtBlockFault.grease`, `CertificateVerifyFault.grease` |

The rows below are stated in the files that bind this file's inputs
(`TlsRandom`, `TlsCertificateValidation`, `TlsKeySchedule`), combined in
`ConnectionRunOk` (`TlsConnectionRun`), the relation of a connection run.

| RFC section | Mandatory rule | Definition |
| --- | --- | --- |
| 4.1.2, 4.1.3, Appendix C.1 | ClientHello.random and ServerHello.random are 32 bytes from the secure random number generator; ServerHello.random is generated independently of ClientHello.random. | `SecureRandom`, `randomFields`, `SentRandomOk` |
| 4.6.1 | ticket_age_add is securely generated, a fresh value for each ticket. | `randomFields`, `SentRandomOk` |
| 4.4.2.4; RFC 5280 section 6.1 | A received X.509 chain is acceptable only if X.509 path processing validates it from a trust anchor; the end-entity certificate allows signing (4.4.2.2). | `CertificateValidation`, `AuthenticatedPath`, `ChainResultOk`, `ChainResultBound` |
| RFC 9525 sections 6.1.1, 6.2; RFC 6066 section 3 | A client's reference identifier is constructed independently of the server's identifiers, and the server's end-entity certificate matches it. | `ReferenceIdentifier`, `CertificateValidation`, `AuthenticatedPath` |
| RFC 9525 section 6.6 | A client uses the matched reference identifier as the validated identity of the application service. | `ValidatedIdentityOk`, `ConnectionRunOk` |
| 4.4.2.4 | A certificate needing a signature algorithm using MD5 gives `needsMd5`, SHA-1 `needsSha1`; self-signed certificates and trust anchors are exempt. | `UsesHash`, `SelfSigned`, `NeedsHash`, `ChainResultOk` |
| 4.6.1 | A client resumes only if the new SNI value is valid for the original server certificate. | `ResumptionNameBound` |
| 7.1, 4.2.11.2 | Early, Handshake and Master Secrets from the PSK and (EC)DHE inputs; binder keys with "ext binder" or "res binder". | `hkdfExtract`, `deriveSecret`, `earlySecret`, `handshakeSecret`, `masterSecret`, `binderKey`, `SelectedPsk`, `DheOk`, `KeyScheduleBound` |
| 7.1, 4.4 | Early, handshake and application traffic secrets over their transcripts; they are the Base Keys of Finished. | `earlyTrafficSecret`, `throughServerHello`, `throughServerFinished`, `KeyScheduleBound` |
| 7.2, 7.3, 5.2 | Application traffic secret updates; write_key and write_iv of each record type protect its records. | `nextTrafficSecret`, `applicationSecret`, `writeKey`, `writeIv`, `TrafficKeysOk`, `KeyScheduleBound` |
| 7.5 | Exporters use exporter_master_secret unless the application asks for the early one; no context equals an empty context. | `ExporterSecret`, `exporterValue`, `ExporterOk` |
| 4.6.1 | A ticket's PSK is derived from resumption_master_secret and the ticket nonce. | `ticketPsk`, `throughClientFinished`, `TicketPskOk` |
| 4–7 | A connection run: the wire rules with those inputs fixed. | `ConnectionRunOk` |

This file states, in Lean, what RFC 8446 says about the bytes of TLS 1.3:
which byte strings are valid handshake messages, records and alerts, what
each valid one means, which inputs a receiver must reject and with which
alert, and what a sender must produce. It is written from the RFC text alone
and imports no translation of any implementation, so it can judge one.

## How the spec is built

* **Syntax.** Every structure of the presentation language (RFC 8446 §3) is
  a Lean structure with an encoder and a predicate `syn` holding the vector
  length ranges. A byte string `b` is a valid encoding of value `v` exactly
  when `syn v ∧ enc v = b` (`Grammar.Parses`). So the set of valid byte
  strings is the image of the encoder on values in range, and the meaning of
  a valid string is the value it encodes. Length prefixes are computed from
  the contents, never stored, so no value can carry a wrong length, and
  trailing bytes are never part of a valid string.
* **Receiver rules.** For each message there is an inductive relation
  `…Fault ctx msg strength alert`. One constructor per RFC rule, each citing
  its section. Strength `must` is a rule the RFC phrases as "MUST abort /
  terminate", or a value the RFC fixes, which §6 makes an
  "illegal_parameter" error ("Peers which receive a message which is
  syntactically correct but semantically invalid ... MUST terminate the
  connection with an illegal_parameter alert"). Strength `may` is a check
  the RFC leaves to the receiver ("MAY check", "MAY at its discretion").
  Strength `should` is a rejection the RFC recommends (SHOULD,
  RECOMMENDED); strength `shouldNot` a rejection or alert the RFC allows
  but recommends against (SHOULD NOT, NOT RECOMMENDED, and the alerts
  other than the one §6.2 indicates for an abort with no named alert).
  `Receive` is conformance to the MUST rules, so `should` and `shouldNot`
  rules allow a rejection there and never require one; `ReceiveShould`
  (TlsShould) is conformance to the SHOULD rules as well.
  `Receive` turns these into the allowed outcomes: a byte string that does
  not parse may only be rejected with `decode_error` (§6: "Peers which
  receive a message which cannot be parsed according to the syntax ... MUST
  terminate the connection with a decode_error alert"); a parsed message
  may be accepted exactly when no `must` rule fires, and may be rejected
  with alert `a` exactly when some rule (`must` or `may`) with alert `a`
  fires. When several rules fire the RFC gives no priority, so any of their
  alerts is allowed unless a section specifies processing precedence.
  Normally closing the connection without any alert is allowed too
  (§6.2: an endpoint "SHOULD send an
  appropriate fatal alert and MUST close the connection"). The explicit
  MUST-send rule of §4.6.2 is enforced by its receive relation.
  The §6 "illegal_parameter" rule is applied to fields
  whose value the RFC fixes or constrains; it is not applied to offer lists
  (cipher suites, groups, signature schemes, versions, PSK modes), where
  §3.5 ("Implementations need to be able to parse and ignore unknown
  values"), §4.1.2 and §9.3 make the receiver ignore what it does not use,
  nor to ClientHello.legacy_version, which §4.2.1 forbids servers to use.
  ServerHello.legacy_version is likewise ignored in a hello carrying
  "supported_versions" (§4.2.1); Appendix D.5 separately requires rejection
  of the SSL 3.0 value.
* **Sender rules.** `…Ok` predicates state every MUST and MUST NOT on what
  an endpoint sends.
* **Choices.** Where the RFC allows choices (which alert, which cipher
  suite, whether to pad, whether to retry), the spec is a relation that
  admits every allowed answer.
* **Cryptography.** The Hash, HMAC and HKDF-Expand-Label of each hash
  algorithm are those of the shared crypto specification (`HashAlg.fns`;
  the `HashFns` an endpoint uses must be them, `HashFns.Valid`), and so is
  the AEAD of each cipher suite (`suiteAead`). The traffic secrets and
  binder keys of the key schedule (§7) and the AEAD of each traffic key
  enter as inputs, fixed by the key schedule in `TlsKeySchedule`. Signature verification with a certificate's key is not an
  input for the schemes of §4.2.3: it is the reference algorithm of the
  shared crypto specification (`TlsSignatureVerifies`; RSASSA-PKCS1-v1_5
  and RSASSA-PSS of RFC 8017, ECDSA of FIPS 186-4, Ed25519 and Ed448 of
  RFC 8032), with the choices RFC 8032 and RFC 5480 leave to a verifier
  (`SignaturePrimitives`); only private and future schemes are inputs.
  What they are applied to is stated here, because §4.2.11.2, §4.4.1,
  §4.4.3, §4.4.4, §5.2 and §5.3 fix it: each Finished, binder and
  CertificateVerify signature is computed over the Transcript-Hash of the
  exact messages §4.4 names (`transcriptBytes`, `AuthContext`), with the
  side's context string and Base Key, and each record is opened with the
  receiver's current read key and the nonce of its read sequence number
  (`deprotectWith`, `ReadRunOk`). The connection relations bind these
  inputs to actual message history; isolated message predicates describe
  a check relative to their explicitly supplied context. `TlsKeySchedule`
  states what §7 makes the traffic secrets, binder keys and record keys,
  and `ConnectionRunOk` (`TlsConnectionRun`) holds a run to those values.
* **Observable state.** `RuntimeTraceOk` includes API effects and secret
  storage snapshots. `RuntimeTerminatedOk` additionally requires a completed
  failed execution to close, rather than merely allowing finite prefixes.

## Scope

RFC 8446 §4 (handshake messages, all of them), every extension of §4.2,
§5 (record layer, record protection framing, nonce, padding, limits, and
which traffic key protects each record), §6 (alerts and closure), §7.1 to
§7.3 and §7.5 over the connection's transcript (`TlsKeySchedule`), §8
(0-RTT anti-replay), with
the parts of §2, §9.1, §9.2, §9.3 and Appendix D that those sections point
to. TLS 1.3 only: the endpoint here implements RFC 8446 and no earlier
version, so every rule for negotiating TLS 1.2 or older is the rule for a
TLS 1.3-only endpoint (abort with "protocol_version", plus the downgrade
sentinel check of §4.1.3).

Extensions from other RFCs in the §4.2 table that stock clients send are in
scope with their wire formats: server_name (RFC 6066 §3),
status_request (RFC 6066 §8), application_layer_protocol_negotiation
(RFC 7301 §3), signed_certificate_timestamp (RFC 6962 §3.3.1) and padding
(RFC 7685 §3), and certificate type negotiation (RFC 7250 §3, §4.2).
RawPublicKey's entry count and representation are included (§4.4.2). A
stapled OCSP response is one DER OCSPResponse, whose syntax (RFC 6960
§4.2.1) is stated in `X509OcspResponse`; checking it is OCSP processing,
an input (`CertificateCtx.ocspSatisfactory`). Over QUIC (RFC 9001 §8.2,
§8.3) EndOfEarlyData is removed from the handshake.
The curve and group constants come from RFC 5903 §3 and
RFC 7919 Appendix A.

## Left out, with reasons

* The algorithms under RFC 8446 §7: the hashes, HMAC, HKDF-Expand-Label,
  the AEAD algorithms and the (EC)DHE computation of §7.4. They are stated
  in the shared crypto specification (`CryptoSpec.Hash`, `CryptoSpec.Hmac`,
  `CryptoSpec.Tls13`, `CryptoSpec.Aead`, `CryptoSpec.KeyAgreement`). The
  hash functions in use are bound to them (`HashAlg.fns`,
  `HashFns.Valid`), and so is each cipher suite's AEAD (`suiteAead` in
  `TlsKeySchedule`); the (EC)DHE secret is their agreement
  of the endpoint's private key with the peer's share (`DheOk` in
  `TlsKeySchedule`). The form §7.4 gives the shared secret (its width
  and the all-zero check) is stated here as `SharedSecretOk`, and
  `TlsDheAgreement` proves the agreement gives it. What §7.1 to
  §7.3 and §7.5 compute from them over the connection's transcript (the key
  schedule, traffic keys, exporters and ticket PSKs) is stated in
  `TlsKeySchedule`.
* Negotiating TLS 1.2 or older (Appendix D procedures, RFC 5246): they are
  the procedures of an endpoint that also implements those versions. What a
  TLS 1.3-only endpoint must do on meeting them is in scope and stated.
* max_fragment_length, use_srtp and heartbeat: their protocol behavior is
  defined in other RFCs, rather than RFC 8446 §§4–6. An endpoint
  following this spec treats them as unrecognized: a server ignores them
  (§4.1.2 "Servers MUST ignore unrecognized extensions"), and a client,
  never having offered them, rejects them in any server message with
  "unsupported_extension" (§4.2), which this spec states.
* X.509 certificate contents and path validation (RFC 5280): RFC 8446 §4.4.2.4
  puts "detailed certificate validation procedures" out of scope for TLS; the
  certificate bytes are opaque here, and the outcomes the RFC gives for
  validation results are stated over a validation result input
  (`ChainResult`). What that input is for an X.509 chain (RFC 5280 §6.1 path
  validation, RFC 9525 §6 reference identity, and §4.4.2.4's MD5 and SHA-1
  cases) is stated in `TlsCertificateValidation`. The TLS rules on which
  certificates an endpoint sends (§4.4.2, §4.4.2.2, §4.4.2.3, §4.2.5) are in
  scope and stated over the facts about certificate contents they refer to
  (`CertFacts`).
* Key generation and the internal scalar multiplication and clamping of
  RFC 7748 remain obligations of the supplied cryptographic primitives:
  independently generated key shares cannot be certified by checking one
  observed byte sequence. Sender public-value constraints are stated by
  SentShareValid, but are not a proof that a primitive securely generated
  its private key or computed its public key. ClientHello.random,
  ServerHello.random and ticket_age_add are stated as draws of the secure
  random number generator, an input, in `TlsRandom`.
* RFC 8449 record_size_limit negotiation is defined by a separate RFC.
  Unknown incoming offer values and extensions retain the RFC 8446 ignore
  rules. Future or private algorithm semantics are supplied by their own
  cryptographic primitives.
* RFC 8701 GREASE is in scope (the section titled RFC 8701 GREASE below and the
  rows of the MUST table that cite it). The values are `IsGrease`,
  `IsGreasePskMode` and `IsGreaseAlpn` (§2). Senders: a ClientHello may
  carry GREASE cipher suites, extensions, groups (with shares of any
  value), signature schemes, versions, PSK modes and ALPN identifiers
  (§3.1); a CertificateRequest GREASE extensions and signature schemes,
  and a NewSessionTicket GREASE extensions (§4.1); no endpoint negotiates
  a GREASE value (§3.2, §4.2). Receivers: a server ignores GREASE in a
  ClientHello and a client in a CertificateRequest or NewSessionTicket,
  as any unknown value (§3.2, §4.2: GREASE types are outside `InScope`
  and the §4.2 table, so no `Recognition` knows them); a client fails on
  a GREASE version, group or extension in a ServerHello or
  HelloRetryRequest, a GREASE extension or ALPN identifier in
  EncryptedExtensions, and a GREASE scheme in the server's
  CertificateVerify; a server fails on a GREASE scheme in the client's
  CertificateVerify; both fail on a GREASE extension in a Certificate
  (§3.1, §4.1). A GREASE cipher suite in a ServerHello or
  HelloRetryRequest is already rejected, as a suite with no TLS 1.3 hash
  (`suiteNotTls13_of_grease`). The TLS 1.2 ServerKeyExchange rules of
  §3.1 are outside this TLS 1.3 spec.
* RFC 8879 certificate compression (compress_certificate, extension 27,
  and CompressedCertificate, handshake type 25). Compression is optional
  on both sides ("server and client MAY compress"), and a peer may use it
  only with an algorithm "listed in the peer's compress_certificate
  extension" (RFC 8879 §4). An endpoint following this spec never sends
  extension 27: it is outside `InScope` and the §4.2 table, so `ExtSendOk`
  and the CertificateRequest rule exclude it
  (`compressCertificate_notSent`, `clientHelloOk_noCompressCertificate`).
  So no conforming peer of such an endpoint sends type 25, and a received
  type 25 is an unknown handshake type, rejected under §4 with
  unexpected_message (`compressedCertificate_rejected`). Adding it would
  mean stating Brotli, zlib and zstd decompression as primitives and a
  second Certificate path through every authentication rule, for a
  feature the endpoint does not need. A trace in which the client
  advertises extension 27 is outside this relation from its ClientHello on.

## SHOULD and RECOMMENDED

The SHOULD, SHOULD NOT, RECOMMENDED and NOT RECOMMENDED rules are stated
with their own strength, apart from the MUST rules, so that conformance to
the MUST rules and conformance to the SHOULD rules are two relations. In
this file: the receiver strengths `should` and `shouldNot` (`Strength`),
used by `CertificateFault.sha1`, `CertificateFault.keySize`,
`AppDataFault.tooMuchEarlyData`, `ClientHelloFault.pskWithoutModesOtherAlert`,
`ServerAbort.badBinderOtherAlert`, `ServerAbort.unknownPskAvoidable`,
`ServerAbort.requireSniOtherAlert`, `ServerAbort.noAdvertisedChain` and
`ServerAbort.noAdvertisedChainOtherAlert`. Every other SHOULD rule, the SHOULD-level
receive, sender, run and runtime relations, the SHOULD table and the list
of SHOULD sentences not stated, with reasons, are in `TlsShould`. The MUST
relations here are unchanged in strength: each split constructor allows at
the MUST level exactly what the single constructor it replaced allowed.
-/

end

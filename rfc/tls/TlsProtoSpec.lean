import Charsets.Repertoire
import X509ProtoSpec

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
| 2, 4.4.4 | No application data before sending Finished except offered 0-RTT; buffer ordinary peer data until handshake completion. | `TraceOk`, `HistoryAllowsApplication`, `AcceptedReceiveRunOk`, `RuntimeTraceOk` |
| 2, 4.2.8 | A server's share uses a group supported by the client. | `ServerHelloOk`, `ClientShareValid`, `ServerHelloFault.shareNotOffered` |
| 2.1, 4.1.1 | Abort when no cryptographic parameters work; retry when the selected group has no client share. | `ServerAbort`, `KeyChoiceOk`, `MustRetryFor`, `ServerReplyOk` |
| 2.2, 4.2.11 | An external PSK has its provisioned hash, defaulting to SHA-256 when none is defined. | `PskOrigin.info`, `ClientPskOriginsOk`, `KeyChoiceOk` |
| 3.3, 3.4 | Numbers are network byte order; vectors have the specified length-prefix width and legal bounds. | `be`, `vec`, `Bound.Holds`, `Grammar.Parses` |
| 3.5, 9.3 | Parse and ignore unknown offered values rather than rejecting extensible lists. | `clientHelloG`, `supportedVersionsCH`, `signatureSchemeListG`, `namedGroupListG`, `pskModesG`, `ClientHelloFault` |
| 4.1.1 | Select a supported offered suite; selected PSK mode is offered; retry a missing selected-group share. | `KeyChoiceOk`, `ServerReplyOk`, `ServerAbort` |
| 4.1.2 | After HRR send the same ClientHello except permitted share, cookie, PSK age/binder, early-data and padding changes. | `RetryHelloOk`, `PsksKept`, `SecondClientHelloOk`, `ClientHelloFault.badRetry` |
| 4.1.2 | A ClientHello outside the initial/retry position terminates with unexpected_message. | `ServerExpects`, `HeaderFault.unexpected`, `HistoryExpects` |
| 4.1.2 | TLS 1.3 legacy_version is 0303; legacy compression is exactly one zero; malformed compression is illegal_parameter. | `ClientHelloOk`, `ClientHelloFault.compression` |
| 4.1.2 | Legacy session ID is empty or cached; compatibility mode generates a new thirty-two-octet ID. | `clientHelloG`, `ClientHelloOk`, `TlsEngine.SentHello` |
| 4.1.2 | Ignore unsupported suites and unrecognized extensions; check the complete extension block with no trailing bytes. | `clientHelloG`, `ExtBlockFault`, `KeyChoiceOk`, `ServerAbort` |
| 4.1.3 | ServerHello echoes the session ID, selects an offered TLS 1.3 suite, uses zero compression and 0303 legacy_version. | `ServerHelloOk`, `HelloCommonFault`, `HelloVersionFault` |
| 4.1.3 | Recognize HRR by its fixed random; ServerHello contains supported_versions and only cryptographic-context extensions. | `helloRetryRequestRandom`, `ServerHello.IsRetry`, `ServerHelloOk`, `ServerHelloFault`, `extTable` |
| 4.1.3 | Check downgrade sentinels in an older-version reply and abort with illegal_parameter. | `downgradeTls12`, `downgradeTls11`, `HelloVersionFault.downgrade`, `ServerHelloFault.downgradeSentinel` |
| 4.1.4 | HRR has supported_versions and no unsolicited extensions except cookie. | `HelloRetryRequestOk`, `RetryFault`, `ExtBlockFault.unsolicited` |
| 4.1.4 | Reject a second HRR or one making no change; process extensions and send the updated ClientHello. | `RetryFault.second`, `RetryFault.noChange`, `SecondClientHelloOk`, `ClientNext.retry` |
| 4.1.4 | HRR suite was offered; retain the suite and selected version in ServerHello and reject changes. | `HelloCommonFault.suiteNotOffered`, `ServerHelloOk`, `ServerHelloFault.suiteChanged`, `ServerHelloFault.versionChanged` |
| 4.2 | Never send unsolicited responses except HRR cookie; reject them with unsupported_extension. | `ExtBlockFault.unsolicited`, `ServerHelloOk`, `HelloRetryRequestOk`, `EncryptedExtensionsOk`, `ServerCertificateOk`, `ClientCertificateOk` |
| 4.2 | Recognized extensions appear only in allowed messages; no duplicate extension types. | `extTable`, `AllowedIn`, `NoDupExts`, `ExtBlockFault.notSpecifiedForMessage`, `ExtBlockFault.duplicate` |
| 4.2, 4.2.11 | ClientHello pre_shared_key is last, checked by the server. | `ClientHelloOk`, `SecondClientHelloOk`, `ClientHelloFault.pskNotLast` |
| 4.2.1 | ClientHello advertises supported_versions including TLS 1.3; negotiate only from that list, ignoring legacy_version and unknown offered versions. | `ClientHelloOk`, `OffersVersion`, `ClientHelloFault.noTls13`, `KeyChoiceOk` |
| 4.2.1 | A TLS 1.3 ServerHello selects 0304 and sends supported_versions with legacy_version 0303; client checks version before other fields. | `ServerHelloOk`, `HelloVersionFault`, `ClientReceivesServerHello` |
| 4.2.1, Appendix D.1, D.2 | A TLS 1.3-only endpoint rejects an absent/unacceptable selected version with protocol_version, ignoring obsolete hello fields except the SSL 3.0 prohibition. | `HelloVersionFault`, `ClientHelloFault.noTls13`, `ClientHelloFault.legacySsl3` |
| 4.2.2 | Do not send an initial cookie; copy the HRR cookie into ClientHello2. | `ClientHelloOk`, `RetryHelloOk`, `ClientHelloFault.unrequestedCookie` |
| 4.2.2 | A stateless server at startup ignores an unprotected CCS containing 01 even without saved ClientHello history. This is the stateless-start exception to section 5's usual CCS window; it does not enable skipping early ciphertext. | `RecordCtx.statelessServerStart`, `ReceiveContextBound`, `ReceiveRecord`, `PlainRecordFault.ccsOutsideWindow`, `PlainRecordFault.ccsValue`, `PlainRecordFault.interleaved` |
| 4.2.3 | Certificate-authentication clients send signature_algorithms; a server receiving none aborts with missing_extension. | `ClientHelloOk`, `ClientHelloFault.missingSigOrGroups`, `ServerAbort` |
| 4.2.3 | Certificate keys and CertificateVerify schemes are compatible; both PSS families use the scheme's digest for signing and MGF1 with digest-sized salt and the matching key OID; PSS certificate parameters are DER, with exact signing-key parameter equality for PSS keys when present. | `TlsSignatureVerifies`, `signatureParameters`, `SchemeKey`, `EntryKey`, `CertFacts.keyCompatibleKey`, `PssCertificateParametersOk`, `CertFacts.CertificateSignatureOk`, `CertificateVerifyOk` |
| 4.2.3 | SHA-1 offer values have lowest priority; a server sends SHA-1 certificates only if no valid alternative chain exists. | `ClientHelloOk`, `ServerCertificateOk`, `CertFacts.availableChains` |
| 4.2.3 | Do not offer or negotiate unallocated legacy signature pairs, including MD5, SHA-224 and DSA. | `Sig.IsUnallocatedLegacyPair`, `ClientHelloOk`, `CertificateRequestOk`, `CertificateVerifyOk`, `CertificateVerifyFault.unallocatedLegacy` |
| 4.2.3 | Accept certificate signatures using a supported key type even when no corresponding CertificateVerify scheme exists. | `Implementation`, `CertSigAdvertised`, `CertFacts`, `CertificateFault` |
| 4.2.5 | OID filters occur only in CertificateRequest; each OID is unique; anyExtendedKeyUsage is prohibited. | `AllowedIn`, `CertificateRequestOk`, `CertificateRequestFault.duplicateOid`, `CertificateRequestFault.anyEku` |
| 4.2.5 | Client certificates contain recognized requested OIDs and every requested value; ignore unknown filters, reject an unmet recognized filter if rejecting. | `ClientCertificateOk`, `CertificateFault.oidFilterUnmet`, `CertFacts.keyUsageMatching`, `CertFacts.extendedKeyUsageMatching` |
| 4.2.6 | Post-handshake authentication must have been offered; servers never send post_handshake_auth. | `CertificateRequestOk`, `CertificateRequestFault.postWithoutAuth`, `AllowedIn` |
| 4.2.7 | Do not act on server group preferences before handshake completion. | `RuntimeTraceOk` |
| 4.2.8 | Shares have distinct groups, follow supported_groups order, and never name an unoffered group. | `SharesFollowGroups`, `ClientHelloOk`, `ClientHelloFault.shareRules`, `ServerHelloOk` |
| 4.2.8 | HRR selects an offered group without a prior share; ClientHello2 replaces the share list with exactly that group's share; ServerHello retains it. | `RetryFault.badSelectedGroup`, `RetryHelloOk`, `ServerHelloFault.groupChanged`, `ServerHelloOk` |
| 4.2.8 | ServerHello contains exactly one selected-group share for DHE, and none for psk_ke. | `keyShareSH`, `KeyChoiceOk`, `ServerHelloOk`, `ServerHelloFault.pskShareNotAllowed` |
| 4.2.8.1 | FFDHE public values are full-width big endian and satisfy 1 < Y < p-1. | `FfdheShare`, `ShareValid`, `SentShareValid`, `ServerHelloFault.invalidShare` |
| 4.2.8.2 | P-curve points are uncompressed, finite, in range and on-curve; Montgomery public values have their fixed widths. | `UncompressedPoint`, `OnCurve`, `ShareValid`, `SentShareValid` |
| 4.2.9 | PSK offers include modes; servers select only offered modes and never send the modes extension; psk_ke forbids shares and psk_dhe_ke requires both shares. | `ClientHelloFault.pskWithoutModes`, `ClientHelloOk`, `KeyChoiceOk`, `ServerHelloOk`, `ServerHelloFault.pskNeedsShare`, `AllowedIn` |
| 4.2.10 | Early-data clients offer early_data and PSK; early keys use the first PSK. | `ClientHelloOk`, `ClientEarlyDataOk`, `EarlyTrafficBound`, `EncryptedExtensionsFault.earlyDataIdentity` |
| 4.2.10 | Validate ticket age before accepting early data; accepted early data uses the PSK's version, suite and ALPN. | `ServerTicketAgeOk`, `ServerPolicy.Bound`, `EncryptedExtensionsOk`, `PskOrigin.EarlyParameters`, `EarlyTrafficBound` |
| 4.2.10 | Accept with early_data, reject and skip the flight, or retry; ClientHello2 omits early_data. | `ServerReplyOk`, `RetryHelloOk`, `ReceiveContextBound`, `RecordCtx.afterRecord` |
| 4.2.10 | Never acknowledge early data if PSK, identity zero or parameter checks fail; client rejects an inconsistent acknowledgement. | `EncryptedExtensionsOk`, `EncryptedExtensionsFault.earlyDataIdentity`, `EncryptedExtensionsFault.earlyDataWithoutPsk` |
| 4.2.10 | Accepted early records use ordinary record error handling and no alert-level bypass. | `ReceiveRecord`, `AcceptedReceiveRunOk` |
| 4.2.10 | Do not automatically resend early data without checking the negotiated ALPN. | `RuntimeTraceOk` |
| 4.2.11 | PSKs bind a single compatible hash; ignore external obfuscated ages. | `PskOrigin.info`, `PskOfferOk`, `KeyChoiceOk`, `ServerHelloFault.pskHash` |
| 4.2.11 | Validate the selected binder before accepting PSK establishment; absent or invalid binder aborts. | `ServerPolicy.binderValid`, `KeyChoiceOk`, `ServerAbort` |
| 4.2.11 | Client checks selected_identity range, PSK hash and required share; an early-data selection must be identity zero. | `ServerHelloFault.pskIndex`, `ServerHelloFault.pskHash`, `ServerHelloFault.pskNeedsShare`, `EncryptedExtensionsFault.earlyDataIdentity` |
| 4.2.11.1 | Never use a ticket after its lifetime; obfuscate millisecond age modulo 2^32. | `obfuscatedAge`, `PskOfferOk`, `ClientPskOriginsOk` |
| 4.2.11.2 | Binders hash the truncated ClientHello with full original length fields; HRR replaces ClientHello1 by message_hash. | `truncateClientHello`, `expectedBinder`, `BindersOk`, `transcriptBytes` |
| 4.2.11.3 | Accepting early data requires sending the server flight before waiting for EndOfEarlyData. | `RuntimeTraceOk`, `ServerFlight`, `HandshakeProgress.Next` |
| 4.3.1 | Send EncryptedExtensions immediately after ServerHello, encrypted with handshake keys; client rejects forbidden extensions. | `ServerFlight`, `HandshakeProgress.Next`, `RecordKeyOk`, `EncryptedExtensionsFault.forbidden` |
| 4.3.2 | CertificateRequest follows EE; main context is empty, every request context is unique, and signature_algorithms is present. | `ServerFlight`, `CertificateRequestOk`, `CertificateRequestFault.mainContext`, `CertificateRequestFault.repeatedContext`, `CertificateRequestFault.noSigAlgs` |
| 4.3.2 | Ignore unknown CertificateRequest extensions; do not send a main-handshake request with PSK authentication. | `ExtBlockFault`, `CertificateRequestOk`, `CertificateRequestFault.pskMain` |
| 4.4.1 | Transcript hashes complete handshake encodings in the prescribed order, excluding record headers, using message_hash after HRR. | `transcriptBytes`, `transcriptHash`, `AuthContext.Ordered`, `AuthContext.Bound` |
| 4.4.2 | Certificate authentication sends a Certificate; client sends one iff requested, empty if none is suitable, and always sends Finished. | `ClientFlight`, `ServerFlight`, `HandshakeProgress.Next`, `ClientCertificateOk` |
| 4.4.2 | Certificate context echoes the request, server context is empty, sender's own certificate is first, and the server list is nonempty. | `ServerCertificateOk`, `ClientCertificateOk`, `CertificateFault.serverContext`, `CertificateFault.clientContext`, `CertificateFault.serverEmpty` |
| 4.4.2 | Certificate-entry extensions respond to the matching request; raw public keys have at most one DER SPKI; do not use OpenPGP. | `ServerCertificateOk`, `ClientCertificateOk`, `CertificateFault.rawPublicKeyCount`, `CertificateFault.openPgp`, `CertFacts.subjectPublicKeyInfo` |
| 4.4.2.1 | OCSP status bodies use CertificateStatus; client requests use empty status_request; ignore status_request_v2 and never send it in EE/CR/Certificate. | `certificateStatusG`, `statusRequestCR`, `ExtBlockFault.statusRequestV2`, `AllowedIn` |
| 4.4.2.2 | Server certificate is X.509v3 unless negotiated otherwise, key permits signing, algorithms fit the peer's offers when a valid matching chain exists, and SHA-1 fallback needs the permitted offer. | `ServerCertificateOk`, `CertFacts`, `CertSigAdvertised`, `ServerAbort` |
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
| 4.6.2 | Answer each post-handshake request with consecutive Certificate, optional CertificateVerify and Finished; decline with empty Certificate plus Finished. | `PostAuthResponse`, `HandshakeProgress.Next`, `AuthContext.Ordered`, `ServerNext` |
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
| 6 | Fatal and unknown alerts are errors irrespective of received level; sent error alerts have fatal level. | `Alert.IsError`, `alertMeaning`, `AlertSendOk` |
| 6 | Malformed messages terminate with decode_error; semantic invalidity terminates with illegal_parameter. | `Receive`, `ExtBlockFault.malformedBody`, `HeaderFault`, `ReceiveBoundHandshake` |
| 6 | Error alerts stop further traffic; clients erase failed-handshake secrets. | `TraceOk`, `RuntimeTraceOk`, `RuntimeTerminatedOk` |
| 6.1 | Ignore data received after closure; send close_notify before write close except on error; transport reuse requires peer close_notify before end-of-data. | `TraceOk`, `RuntimeTraceOk`, `PeerClosing`, `AcceptedReceiveRunOk` |
| 6.2 | Fatal send/receive closes immediately; fatal local errors close with no further data; any sent alert has the prescribed code. | `TraceOk`, `Receive`, `RuntimeTerminatedOk` |
| 8, 8.2 | A server instance accepts 0-RTT for the same 0-RTT handshake at most once; it answers an apparent replay by rejecting 0-RTT; the storage key comes only from validated sections of the ClientHello. | `ServerPolicy.zeroRttAccepted`, `ServerPolicy.apparentReplay`, `ServerPolicy.replayRecorded`, `ServerPolicy.replayKeyValidated`, `ZeroRttValidatedEq`, `EncryptedExtensionsOk`, `InstanceZeroRttOk`, `instanceZeroRttOk_of_policies` |
| 9.1 | Implement AES-128-GCM/SHA-256, required RSA/ECDSA signature schemes and secp256r1. | `Implementation` |
| 9.2 | Implement mandatory extensions; every non-PSK hello has signatures and groups; groups and shares occur together; violations are missing_extension. | `MandatoryExt`, `Recognition`, `ClientHelloOk`, `ClientHelloFault.missingSigOrGroups`, `ClientHelloFault.groupsSharesMismatch` |
| 9.2 | Support server_name when the application can use it. | `MandatoryExt`, `Recognition` |
| 9.3 | A client supports advertised parameters; a server ignores unknown offers; clients ignore unknown ticket extensions. | `ClientPolicy`, `ClientHelloOk`, `KeyChoiceOk`, `ClientHelloFault`, `NewSessionTicketFault` |
| Appendix D.3 | Early-data clients fail rather than falling back to an older version. | `HelloVersionFault`, `ServerHelloFault.olderVersion` |
| Appendix D.4 | A server sends compatibility CCS when the client uses a nonempty session ID. | `ServerCompatCcsOk` |
| Appendix D.5, Appendix B | Do not send obsolete algorithms/record types, SSLv2-compatible hello, SSL3 hello version, record versions below 0300 or truncated HMAC; reject SSL3 hello versions. | `ClientHelloOk`, `ServerHelloOk`, `PlainRecordOk`, `Sig.IsUnallocatedLegacyPair`, `Suite`, `HelloVersionFault.ssl3`, `ClientHelloFault.legacySsl3` |
| RFC 6066 section 3 | ServerNameList has one name per type, length-framed names, host_name without a trailing dot or IP literal; an SNI acknowledgement is empty. | `serverNameG`, `DnsHostName`, `ClientHelloOk`, `ClientHelloFault.duplicateNameType`, `ClientHelloFault.badHostName`, `serverNameEE`, `EncryptedExtensionsOk` |
| RFC 6066 section 8 | OCSP request values are DER; nonce has two OCTET STRING layers; check stapled OCSP and abort an unsatisfactory response. | `OcspResponderId`, `OcspRequestExtensions`, `statusRequestCH`, `certificateStatusG`, `CertificateFault.ocspUnsatisfactory` |
| RFC 7301 sections 3.1, 3.2 | Protocol names are nonempty, length-delimited and untruncated; the server selects exactly one offered supported protocol or fails when no common protocol exists. | `protocolNameListG`, `EncryptedExtensionsOk`, `EncryptedExtensionsFault.alpnCount`, `EncryptedExtensionsFault.alpnNotOffered`, `ServerAbort` |
| RFC 6962 section 3.3.1 | Send SCTs only when requested and encode a nonempty SignedCertificateTimestampList. | `sctListG`, `ServerCertificateOk`, `ExtBlockFault.unsolicited` |
| RFC 7685 section 3 | Client padding is all zero and the server never echoes it. | `PaddingBody`, `ClientHelloOk`, `ClientHelloFault.paddingNotZero`, `AllowedIn` |
| RFC 9001 section 8.2 | quic_transport_parameters is sent in ClientHello and EncryptedExtensions exactly over QUIC; missing over QUIC is missing_extension; received over a stream by an implementation that supports it is unsupported_extension. | `Transport`, `QuicExt`, `ExtSendOk`, `ClientHelloOk`, `SecondClientHelloOk`, `EncryptedExtensionsOk`, `ClientHelloFault.quicParametersMissing`, `ClientHelloFault.quicParametersOnStream`, `EncryptedExtensionsFault.quicParametersMissing`, `EncryptedExtensionsFault.quicParametersOnStream` |
| RFC 7250 section 3 | Raw public-key payload is DER SubjectPublicKeyInfo. | `CertFacts.subjectPublicKeyInfo`, `ServerCertificateOk`, `ClientCertificateOk` |
| RFC 8701 section 2 | The GREASE values for cipher suites, ALPN, extensions, groups, signature algorithms, versions and PSK modes. | `Grease.values`, `Grease.pskModes`, `IsGrease`, `IsGreasePskMode`, `IsGreaseAlpn` |
| RFC 8701 sections 3.1, 5 | A client may advertise GREASE suites, extensions, groups with shares of any value, signature schemes, versions, PSK modes and ALPN identifiers, honoring the other rules (no duplicate extension types). | `ClientHelloOk`, `SecondClientHelloOk`, `sentShareValid_grease` |
| RFC 8701 section 3.1 | A client fails on a GREASE version, suite, group or extension in a ServerHello or HelloRetryRequest, a GREASE extension or ALPN identifier in EncryptedExtensions, a GREASE extension in a Certificate, and a GREASE scheme in the server's CertificateVerify. | `HelloVersionFault.grease`, `HelloCommonFault.greaseVersion`, `suiteNotTls13_of_grease`, `RetryFault.greaseGroup`, `ServerHelloFault.greaseGroup`, `ExtBlockFault.grease`, `EncryptedExtensionsFault.greaseAlpn`, `CertificateVerifyFault.grease` |
| RFC 8701 sections 3.2, 4.2 | GREASE values in a ClientHello, CertificateRequest or NewSessionTicket are treated as unknown; no GREASE value is negotiated. | `grease_not_inScope`, `Recognition.not_grease`, `KeyChoiceOk`, `HelloRetryRequestOk`, `EncryptedExtensionsOk`, `CertificateVerifyOk`, `ServerHelloOk_suite_not_grease` |
| RFC 8701 section 4.1 | A server may advertise GREASE extensions and signature schemes in a CertificateRequest and GREASE extensions in a NewSessionTicket; it fails on a GREASE extension in the client's Certificate and a GREASE scheme in its CertificateVerify. | `CertificateRequestOk`, `NewSessionTicketOk`, `ExtBlockFault.grease`, `CertificateVerifyFault.grease` |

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
* **Cryptography.** The primitives are inputs: the Hash, HMAC and
  HKDF-Expand-Label of each hash algorithm (`HashFns`), the traffic
  secrets and binder keys of the key schedule (§7), signature
  verification with a certificate's key, and the AEAD of each traffic key.
  What they are applied to is stated here, because §4.2.11.2, §4.4.1,
  §4.4.3, §4.4.4, §5.2 and §5.3 fix it: each Finished, binder and
  CertificateVerify signature is computed over the Transcript-Hash of the
  exact messages §4.4 names (`transcriptBytes`, `AuthContext`), with the
  side's context string and Base Key, and each record is opened with the
  receiver's current read key and the nonce of its read sequence number
  (`deprotectWith`, `ReadRunOk`). The connection relations bind these
  inputs to actual message history; isolated message predicates describe
  a check relative to their explicitly supplied context.
* **Observable state.** `RuntimeTraceOk` includes API effects and secret
  storage snapshots. `RuntimeTerminatedOk` additionally requires a completed
  failed execution to close, rather than merely allowing finite prefixes.

## Scope

RFC 8446 §4 (handshake messages, all of them), every extension of §4.2,
§5 (record layer, record protection framing, nonce, padding, limits, and
which traffic key protects each record), §6 (alerts and closure), §8 (0-RTT
anti-replay), with
the parts of §2, §9.1, §9.2, §9.3 and Appendix D that those sections point
to. TLS 1.3 only: a Fictionet TLS stack speaks
TLS 1.3, so every rule for negotiating TLS 1.2 or older is reduced to the
rule for a TLS 1.3-only endpoint (abort with "protocol_version", plus the
downgrade sentinel check of §4.1.3).

Extensions from other RFCs in the §4.2 table that stock clients send are in
scope with their wire formats: server_name (RFC 6066 §3),
status_request (RFC 6066 §8), application_layer_protocol_negotiation
(RFC 7301 §3), signed_certificate_timestamp (RFC 6962 §3.3.1) and padding
(RFC 7685 §3), and certificate type negotiation (RFC 7250 §3).
RawPublicKey's entry count and representation are included (§4.4.2).
The curve and group constants come from RFC 5903 §3 and
RFC 7919 Appendix A.

## Left out, with reasons

* RFC 8446 §7 (key schedule, HKDF, traffic key derivation, exporters) and
  the AEAD algorithms: separate sections of the RFC from the wire format.
  They are stated in the shared crypto specification (`CryptoSpec.Tls13`,
  `CryptoSpec.KeyAgreement`, `CryptoSpec.Aead`); their outputs enter here
  as inputs (see "Cryptography").
* Negotiating TLS 1.2 or older (Appendix D procedures, RFC 5246): a
  Fictionet stack does not speak them. What a TLS 1.3-only endpoint must do
  on meeting them is in scope and stated.
* max_fragment_length, use_srtp and heartbeat: their protocol behavior is
  defined in other RFCs, rather than RFC 8446 §§4–6. An endpoint
  following this spec treats them as unrecognized: a server ignores them
  (§4.1.2 "Servers MUST ignore unrecognized extensions"), and a client,
  never having offered them, rejects them in any server message with
  "unsupported_extension" (§4.2), which this spec states.
* X.509 certificate contents and path validation (RFC 5280): §4.4.2.4 puts
  "detailed certificate validation procedures" out of scope for TLS; the
  certificate bytes are opaque here, and the outcomes the RFC gives for
  validation results are stated over a validation result input. The TLS
  rules on which certificates an endpoint sends (§4.4.2, §4.4.2.2,
  §4.4.2.3, §4.2.5) are in scope and stated over the facts about
  certificate contents they refer to (`CertFacts`).
* Secure random generation, independent key generation, and the internal
  scalar multiplication and clamping of RFC 7748 remain obligations of
  the supplied cryptographic primitives. Random and ticket_age_add must
  come from a secure generator; independently generated key shares cannot
  be certified by checking one observed byte sequence. Sender public-value
  constraints are stated by SentShareValid, but are not a proof that a
  primitive securely generated its private key or computed its public key.
* RFC 8449 record_size_limit negotiation is defined by a separate RFC.
  Unknown incoming offer values and extensions retain the RFC 8446 ignore
  rules. Future or private algorithm semantics are supplied by their own
  cryptographic primitives.
* RFC 8701 GREASE is in scope (section "RFC 8701 GREASE" below and the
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
* SHOULD and RECOMMENDED statements: not requirements. They are noted where
  they sit next to a MUST.
-/

namespace Tls

/-! ## §3 Presentation language -/

/-- §3.1: the basic data block is one byte. -/
abbrev Bytes := List UInt8

/-- §3.1, §3.3: an unsigned number of `w` bytes in network byte order. The
value is reduced modulo 2^(8w); every caller keeps it in range. -/
def be (w n : Nat) : Bytes :=
  (List.range w).reverse.map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/-- §3.3: the value of a big-endian byte string. -/
def beNat (b : Bytes) : Nat :=
  b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- §3.3 `uint8`. -/
def u8 (x : UInt8) : Bytes := [x]
/-- §3.3 `uint16`. -/
def u16 (x : UInt16) : Bytes := be 2 x.toNat
/-- §3.3 `uint32`. -/
def u32 (x : UInt32) : Bytes := be 4 x.toNat

/-- §3.4: the length field of a variable-length vector takes "as many bytes
as required to hold the vector's specified maximum (ceiling) length". -/
def lenWidth (ceiling : Nat) : Nat :=
  if ceiling < 2 ^ 8 then 1
  else if ceiling < 2 ^ 16 then 2
  else if ceiling < 2 ^ 24 then 3
  else 4

/-- §3.4: the legal range `<floor..ceiling>` of a variable-length vector,
counted in bytes. -/
structure Bound where
  floor : Nat
  ceiling : Nat

/-- §3.4: the actual length must lie in the declared range. -/
def Bound.Holds (r : Bound) (body : Bytes) : Prop :=
  r.floor ≤ body.length ∧ body.length ≤ r.ceiling

/-- §3.4: "the actual length precedes the vector's contents in the byte
stream". The element encoding is concatenated by the caller, so the length
is always a whole number of elements. -/
def vec (r : Bound) (body : Bytes) : Bytes :=
  be (lenWidth r.ceiling) body.length ++ body

/-- A grammar: an encoder and the range conditions of its fields. -/
structure Grammar (α : Type) where
  enc : α → Bytes
  syn : α → Prop

/-- `b` is a valid encoding of `v`: the meaning of a valid byte string. -/
def Grammar.Parses {α : Type} (g : Grammar α) (b : Bytes) (v : α) : Prop :=
  g.syn v ∧ g.enc v = b

/-- `b` is a valid byte string of the grammar. -/
def Grammar.Valid {α : Type} (g : Grammar α) (b : Bytes) : Prop :=
  ∃ v, g.Parses b v

/-- A vector of opaque bytes `opaque x<floor..ceiling>`. -/
def opaqueVec (r : Bound) : Grammar Bytes where
  enc := vec r
  syn := r.Holds

/-- A vector of `uint16` values `uint16 x<floor..ceiling>`. -/
def u16Vec (r : Bound) : Grammar (List UInt16) where
  enc xs := vec r (xs.flatMap u16)
  syn xs := r.Holds (xs.flatMap u16)

/-- A vector of `uint8` values. -/
def u8Vec (r : Bound) : Grammar (List UInt8) where
  enc xs := vec r xs
  syn xs := r.Holds xs

/-- A vector of structures, each with its own grammar. -/
def listVec {α : Type} (r : Bound) (g : Grammar α) : Grammar (List α) where
  enc xs := vec r (xs.flatMap g.enc)
  syn xs := (∀ x ∈ xs, g.syn x) ∧ r.Holds (xs.flatMap g.enc)

/-- A single `uint16`. -/
def u16G : Grammar UInt16 where
  enc := u16
  syn _ := True

/-- A single `uint32`. -/
def u32G : Grammar UInt32 where
  enc := u32
  syn _ := True

/-- `struct {}`: the empty structure, encoded as no bytes. -/
def emptyG : Grammar Unit where
  enc _ := []
  syn _ := True

/-- An unstructured remainder: any bytes. -/
def anyG : Grammar Bytes where
  enc b := b
  syn _ := True

/-! ## Code points -/

/-! `ProtocolVersion` values (§4.1.2, §4.2.1, §5.1, Appendix D). -/
namespace Version
def ssl30 : UInt16 := 0x0300
def tls10 : UInt16 := 0x0301
def tls11 : UInt16 := 0x0302
def tls12 : UInt16 := 0x0303
def tls13 : UInt16 := 0x0304
end Version

/-! §5.1 `ContentType`. -/
namespace ContentType
def invalid : UInt8 := 0
def changeCipherSpec : UInt8 := 20
def alert : UInt8 := 21
def handshake : UInt8 := 22
def applicationData : UInt8 := 23
/-- The content types this document defines (§5: "This document specifies
four content types"). `invalid(0)` is a value of the enum but not a content
type that may be sent. -/
def Defined (t : UInt8) : Prop :=
  t = changeCipherSpec ∨ t = alert ∨ t = handshake ∨ t = applicationData
end ContentType

/-! §4 `HandshakeType`. -/
namespace HsType
def clientHello : UInt8 := 1
def serverHello : UInt8 := 2
def newSessionTicket : UInt8 := 4
def endOfEarlyData : UInt8 := 5
def encryptedExtensions : UInt8 := 8
def certificate : UInt8 := 11
def certificateRequest : UInt8 := 13
def certificateVerify : UInt8 := 15
def finished : UInt8 := 20
def keyUpdate : UInt8 := 24
def messageHash : UInt8 := 254
end HsType

/-! §4.2 `ExtensionType`. -/
namespace ExtType
def serverName : UInt16 := 0
def maxFragmentLength : UInt16 := 1
def statusRequest : UInt16 := 5
def supportedGroups : UInt16 := 10
def signatureAlgorithms : UInt16 := 13
def useSrtp : UInt16 := 14
def heartbeat : UInt16 := 15
def alpn : UInt16 := 16
def signedCertificateTimestamp : UInt16 := 18
def clientCertificateType : UInt16 := 19
def serverCertificateType : UInt16 := 20
def padding : UInt16 := 21
def preSharedKey : UInt16 := 41
def earlyData : UInt16 := 42
def supportedVersions : UInt16 := 43
def cookie : UInt16 := 44
def pskKeyExchangeModes : UInt16 := 45
def certificateAuthorities : UInt16 := 47
def oidFilters : UInt16 := 48
def postHandshakeAuth : UInt16 := 49
def signatureAlgorithmsCert : UInt16 := 50
def keyShare : UInt16 := 51
/-- RFC 6961 `status_request_v2`, named in §4.4.2.1. -/
def statusRequestV2 : UInt16 := 17
/-- RFC 9001 §8.2 `quic_transport_parameters`. -/
def quicTransportParameters : UInt16 := 57
end ExtType

/-! §6 `AlertLevel`. -/
namespace AlertLevel
def warning : UInt8 := 1
def fatal : UInt8 := 2
end AlertLevel

/-! §6 `AlertDescription`. -/
namespace Alert
def closeNotify : UInt8 := 0
def unexpectedMessage : UInt8 := 10
def badRecordMac : UInt8 := 20
def recordOverflow : UInt8 := 22
def handshakeFailure : UInt8 := 40
def badCertificate : UInt8 := 42
def unsupportedCertificate : UInt8 := 43
def certificateRevoked : UInt8 := 44
def certificateExpired : UInt8 := 45
def certificateUnknown : UInt8 := 46
def illegalParameter : UInt8 := 47
def unknownCa : UInt8 := 48
def accessDenied : UInt8 := 49
def decodeError : UInt8 := 50
def decryptError : UInt8 := 51
def protocolVersion : UInt8 := 70
def insufficientSecurity : UInt8 := 71
def internalError : UInt8 := 80
def inappropriateFallback : UInt8 := 86
def userCanceled : UInt8 := 90
def missingExtension : UInt8 := 109
def unsupportedExtension : UInt8 := 110
def unrecognizedName : UInt8 := 112
def badCertificateStatusResponse : UInt8 := 113
def unknownPskIdentity : UInt8 := 115
def certificateRequired : UInt8 := 116
def noApplicationProtocol : UInt8 := 120
/-- §6.1: the closure alerts. -/
def IsClosure (d : UInt8) : Prop := d = closeNotify ∨ d = userCanceled
/-- §6: every alert of §6.2 "as well as all unknown alerts" is an error
alert ("Unknown Alert types MUST be treated as error alerts"). So an alert is
an error alert exactly when it is not a closure alert. -/
def IsError (d : UInt8) : Prop := ¬ IsClosure d
/-- The alerts listed in §6.2 (sent with AlertLevel=fatal). -/
def ListedInErrorSection : List UInt8 :=
  [unexpectedMessage, badRecordMac, recordOverflow, handshakeFailure,
   badCertificate, unsupportedCertificate, certificateRevoked,
   certificateExpired, certificateUnknown, illegalParameter, unknownCa,
   accessDenied, decodeError, decryptError, protocolVersion,
   insufficientSecurity, internalError, inappropriateFallback,
   missingExtension, unsupportedExtension, unrecognizedName,
   badCertificateStatusResponse, unknownPskIdentity, certificateRequired,
   noApplicationProtocol]
end Alert

/-! Appendix B.4 cipher suites. -/
namespace Suite
def aes128GcmSha256 : UInt16 := 0x1301
def aes256GcmSha384 : UInt16 := 0x1302
def chacha20Poly1305Sha256 : UInt16 := 0x1303
def aes128CcmSha256 : UInt16 := 0x1304
def aes128Ccm8Sha256 : UInt16 := 0x1305
end Suite

/-- The hash functions TLS 1.3 cipher suites name (Appendix B.4). -/
inductive HashAlg where
  | sha256
  | sha384
  deriving DecidableEq

/-- Output length in bytes of each hash (`Hash.length`). -/
def HashAlg.length : HashAlg → Nat
  | .sha256 => 32
  | .sha384 => 48

/-- Appendix B.4: the HKDF hash of each TLS 1.3 cipher suite; `none` for
code points that are not TLS 1.3 cipher suites ("cipher suites for TLS 1.2
and lower cannot be used with TLS 1.3"). -/
def suiteHash (s : UInt16) : Option HashAlg :=
  if s = Suite.aes128GcmSha256 then some .sha256
  else if s = Suite.aes256GcmSha384 then some .sha384
  else if s = Suite.chacha20Poly1305Sha256 then some .sha256
  else if s = Suite.aes128CcmSha256 then some .sha256
  else if s = Suite.aes128Ccm8Sha256 then some .sha256
  else none

/-! §4.2.7 `NamedGroup`. -/
namespace Group
def secp256r1 : UInt16 := 0x0017
def secp384r1 : UInt16 := 0x0018
def secp521r1 : UInt16 := 0x0019
def x25519 : UInt16 := 0x001D
def x448 : UInt16 := 0x001E
def ffdhe2048 : UInt16 := 0x0100
def ffdhe3072 : UInt16 := 0x0101
def ffdhe4096 : UInt16 := 0x0102
def ffdhe6144 : UInt16 := 0x0103
def ffdhe8192 : UInt16 := 0x0104
end Group

/-! §4.2.3 `SignatureScheme`. -/
namespace Sig
def rsaPkcs1Sha256 : UInt16 := 0x0401
def rsaPkcs1Sha384 : UInt16 := 0x0501
def rsaPkcs1Sha512 : UInt16 := 0x0601
def ecdsaSecp256r1Sha256 : UInt16 := 0x0403
def ecdsaSecp384r1Sha384 : UInt16 := 0x0503
def ecdsaSecp521r1Sha512 : UInt16 := 0x0603
def rsaPssRsaeSha256 : UInt16 := 0x0804
def rsaPssRsaeSha384 : UInt16 := 0x0805
def rsaPssRsaeSha512 : UInt16 := 0x0806
def ed25519 : UInt16 := 0x0807
def ed448 : UInt16 := 0x0808
def rsaPssPssSha256 : UInt16 := 0x0809
def rsaPssPssSha384 : UInt16 := 0x080a
def rsaPssPssSha512 : UInt16 := 0x080b
def rsaPkcs1Sha1 : UInt16 := 0x0201
def ecdsaSha1 : UInt16 := 0x0203
/-- §4.2.3 "Legacy algorithms" (SHA-1). -/
def IsLegacySha1 (s : UInt16) : Prop := s = rsaPkcs1Sha1 ∨ s = ecdsaSha1
/-- §4.2.3 RSASSA-PKCS1-v1_5 code points (legacy SHA-1 one included). -/
def IsPkcs1 (s : UInt16) : Prop :=
  s = rsaPkcs1Sha256 ∨ s = rsaPkcs1Sha384 ∨ s = rsaPkcs1Sha512 ∨ s = rsaPkcs1Sha1
/-- §4.2.3: the TLS 1.2 hash/signature pairs (hash 0..6, signature 0..3,
RFC 5246 §7.4.1.4.1) that TLS 1.3 left unallocated: "These algorithms are
deprecated as of TLS 1.3. They MUST NOT be offered or negotiated by any
implementation. In particular, MD5 [SLOTH], SHA-224, and DSA MUST NOT be
used." The allocated pairs are the PKCS1 and ECDSA code points above. -/
def IsUnallocatedLegacyPair (s : UInt16) : Prop :=
  s.toNat / 256 ≤ 6 ∧ s.toNat % 256 ≤ 3 ∧
  s ≠ rsaPkcs1Sha1 ∧ s ≠ ecdsaSha1 ∧ s ≠ rsaPkcs1Sha256 ∧
  s ≠ ecdsaSecp256r1Sha256 ∧ s ≠ rsaPkcs1Sha384 ∧ s ≠ ecdsaSecp384r1Sha384 ∧
  s ≠ rsaPkcs1Sha512 ∧ s ≠ ecdsaSecp521r1Sha512
end Sig

/-! §4.2.9 `PskKeyExchangeMode`. -/
namespace PskMode
def pskKe : UInt8 := 0
def pskDheKe : UInt8 := 1
end PskMode

/-! §4.6.3 `KeyUpdateRequest`. -/
namespace KeyUpdateRequest
def updateNotRequested : UInt8 := 0
def updateRequested : UInt8 := 1
end KeyUpdateRequest

/-! RFC 8701 §2 GREASE values. -/
namespace Grease
/-- RFC 8701 §2: "The following values are reserved as GREASE values for
extensions, named groups, signature algorithms, and versions". The values
reserved "for cipher suites and Application-Layer Protocol Negotiation
(ALPN) identifiers", {0x0A,0x0A} to {0xFA,0xFA}, are the same two octets. -/
def values : List UInt16 :=
  [0x0A0A, 0x1A1A, 0x2A2A, 0x3A3A, 0x4A4A, 0x5A5A, 0x6A6A, 0x7A7A,
   0x8A8A, 0x9A9A, 0xAAAA, 0xBABA, 0xCACA, 0xDADA, 0xEAEA, 0xFAFA]
/-- RFC 8701 §2: "The following values are reserved as GREASE values for
PskKeyExchangeModes". -/
def pskModes : List UInt8 := [0x0B, 0x2A, 0x49, 0x68, 0x87, 0xA6, 0xC5, 0xE4]
end Grease

/-- RFC 8701 §2: a GREASE cipher suite, extension type, named group,
signature scheme or version. -/
def IsGrease (v : UInt16) : Prop := v ∈ Grease.values

instance (v : UInt16) : Decidable (IsGrease v) := by unfold IsGrease; infer_instance

/-- RFC 8701 §2: a GREASE PskKeyExchangeMode. -/
def IsGreasePskMode (m : UInt8) : Prop := m ∈ Grease.pskModes

instance (m : UInt8) : Decidable (IsGreasePskMode m) := by unfold IsGreasePskMode; infer_instance

/-- RFC 8701 §2: a GREASE ALPN identifier, one of the two-octet strings
{0x0A,0x0A} to {0xFA,0xFA}. -/
def IsGreaseAlpn (n : Bytes) : Prop := ∃ v ∈ Grease.values, n = u16 v

instance (n : Bytes) : Decidable (IsGreaseAlpn n) := by unfold IsGreaseAlpn; infer_instance

/-- §4.1.3: the Random of a HelloRetryRequest, SHA-256 of
"HelloRetryRequest". -/
def helloRetryRequestRandom : Bytes :=
  [0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C, 0x02,
   0x1E, 0x65, 0xB8, 0x91, 0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E,
   0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C]

/-- §4.1.3: last 8 bytes of ServerHello.random when negotiating TLS 1.2. -/
def downgradeTls12 : Bytes := [0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]
/-- §4.1.3: last 8 bytes when negotiating TLS 1.1 or below. -/
def downgradeTls11 : Bytes := [0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]

/-! ## §4.2 Extensions: the generic container -/

/-- §4.2 `Extension`. -/
structure Extension where
  etype : UInt16
  data : Bytes

/-- §4.2 `opaque extension_data<0..2^16-1>`. -/
def extensionG : Grammar Extension where
  enc e := u16 e.etype ++ vec ⟨0, 2 ^ 16 - 1⟩ e.data
  syn e := (Bound.mk 0 (2 ^ 16 - 1)).Holds e.data

/-- An extension block `Extension extensions<floor..ceiling>`. -/
def extsG (r : Bound) : Grammar (List Extension) := listVec r extensionG

/-- The data of the first extension of type `t`. Duplicates are a fault of
their own (§4.2), so "the first" is "the only" in an accepted message. -/
def findExt (es : List Extension) (t : UInt16) : Option Bytes :=
  (es.find? fun e => e.etype == t).map (·.data)

/-- An extension of type `t` is present. -/
def HasExt (es : List Extension) (t : UInt16) : Prop :=
  ∃ e ∈ es, e.etype = t

/-- The extension of type `t` is present and its data parses as `v`. -/
def ExtIs {α : Type} (es : List Extension) (t : UInt16) (g : Grammar α)
    (v : α) : Prop :=
  ∃ d, findExt es t = some d ∧ g.Parses d v

/-- §4.2: "There MUST NOT be more than one extension of the same type in a
given extension block." -/
def NoDupExts (es : List Extension) : Prop :=
  (es.map (·.etype)).Nodup

/-- The messages that carry extensions (§4.2 table notation). -/
inductive MsgKind where
  | ch | sh | hrr | ee | ct | cr | nst
  deriving DecidableEq

/-- §4.2: the table of where each extension may appear. -/
def extTable : List (UInt16 × List MsgKind) :=
  [ (ExtType.serverName, [.ch, .ee]),
    (ExtType.maxFragmentLength, [.ch, .ee]),
    (ExtType.statusRequest, [.ch, .cr, .ct]),
    (ExtType.supportedGroups, [.ch, .ee]),
    (ExtType.signatureAlgorithms, [.ch, .cr]),
    (ExtType.useSrtp, [.ch, .ee]),
    (ExtType.heartbeat, [.ch, .ee]),
    (ExtType.alpn, [.ch, .ee]),
    (ExtType.signedCertificateTimestamp, [.ch, .cr, .ct]),
    (ExtType.clientCertificateType, [.ch, .ee]),
    (ExtType.serverCertificateType, [.ch, .ee]),
    (ExtType.padding, [.ch]),
    (ExtType.keyShare, [.ch, .sh, .hrr]),
    (ExtType.preSharedKey, [.ch, .sh]),
    (ExtType.pskKeyExchangeModes, [.ch]),
    (ExtType.earlyData, [.ch, .ee, .nst]),
    (ExtType.cookie, [.ch, .hrr]),
    (ExtType.supportedVersions, [.ch, .sh, .hrr]),
    (ExtType.certificateAuthorities, [.ch, .cr]),
    (ExtType.oidFilters, [.cr]),
    (ExtType.postHandshakeAuth, [.ch]),
    (ExtType.signatureAlgorithmsCert, [.ch, .cr]) ]

/-- The extension type is in the §4.2 table. -/
def InTable (t : UInt16) : Prop := ∃ row ∈ extTable, row.1 = t

/-- §4.2 table: extension type `t` may appear in message kind `k`. -/
def AllowedIn (k : MsgKind) (t : UInt16) : Prop :=
  ∃ row ∈ extTable, row.1 = t ∧ k ∈ row.2

/-- The extensions whose wire formats this spec states (see "Scope"). -/
def InScope (t : UInt16) : Prop :=
  t = ExtType.serverName ∨ t = ExtType.statusRequest ∨
  t = ExtType.supportedGroups ∨ t = ExtType.signatureAlgorithms ∨
  t = ExtType.alpn ∨ t = ExtType.signedCertificateTimestamp ∨
  t = ExtType.padding ∨ t = ExtType.keyShare ∨ t = ExtType.preSharedKey ∨
  t = ExtType.pskKeyExchangeModes ∨ t = ExtType.earlyData ∨
  t = ExtType.cookie ∨ t = ExtType.supportedVersions ∨
  t = ExtType.certificateAuthorities ∨ t = ExtType.oidFilters ∨
  t = ExtType.postHandshakeAuth ∨ t = ExtType.signatureAlgorithmsCert ∨
  t = ExtType.clientCertificateType ∨ t = ExtType.serverCertificateType

/-- RFC 9001 §8.2: what carries the handshake. Over QUIC the TLS records
are replaced by QUIC's CRYPTO frames, and the quic_transport_parameters
extension is exchanged; over a byte stream it is not. -/
inductive Transport where
  | stream | quic
  deriving DecidableEq, Repr

/-- RFC 9001 §8.2: "endpoints MUST send the quic_transport_parameters
extension" in the ClientHello and EncryptedExtensions when the handshake is
carried by QUIC, and "MUST NOT send this extension" otherwise. Its
extension_data is "defined by the version of QUIC", so this spec states no
grammar for it; QUIC validates it. It is outside the §4.2 table and
`InScope`. -/
def QuicExt (mode : Transport) (k : MsgKind) (t : UInt16) : Prop :=
  mode = .quic ∧ t = ExtType.quicTransportParameters ∧ (k = .ch ∨ k = .ee)

instance (mode : Transport) (k : MsgKind) (t : UInt16) : Decidable (QuicExt mode k t) := by
  unfold QuicExt; infer_instance

/-- §9.2: the extensions every TLS-compliant application MUST implement. -/
def MandatoryExt (t : UInt16) : Prop :=
  t = ExtType.supportedVersions ∨ t = ExtType.cookie ∨
  t = ExtType.signatureAlgorithms ∨ t = ExtType.signatureAlgorithmsCert ∨
  t = ExtType.supportedGroups ∨ t = ExtType.keyShare ∨
  t = ExtType.serverName

/-- The extension types an endpoint recognizes. This is a choice of the
implementation; §9.2 fixes a floor, and this spec's scope fixes a ceiling
(an extension recognized outside the scope would need its own RFC's
rules). The extensions an endpoint sent itself are recognized in any
response to them, whatever this set says (`ExtBlockFault`). -/
structure Recognition where
  recognized : UInt16 → Prop
  mandatory : ∀ t, MandatoryExt t → recognized t
  withinScope : ∀ t, recognized t → InScope t

/-! ## §4.2.x Extension bodies -/

/-- §4.2.1 `SupportedVersions` in a ClientHello:
`ProtocolVersion versions<2..254>`. -/
def supportedVersionsCH : Grammar (List UInt16) := u16Vec ⟨2, 254⟩
/-- §4.2.1 `SupportedVersions` in a ServerHello or HelloRetryRequest:
`ProtocolVersion selected_version`. -/
def supportedVersionsSH : Grammar UInt16 := u16G

/-- §4.2.2 `opaque cookie<1..2^16-1>`. -/
def cookieG : Grammar Bytes := opaqueVec ⟨1, 2 ^ 16 - 1⟩

/-- §4.2.3 `SignatureScheme supported_signature_algorithms<2..2^16-2>`. -/
def signatureSchemeListG : Grammar (List UInt16) := u16Vec ⟨2, 2 ^ 16 - 2⟩

/-- §4.2.4 `opaque DistinguishedName<1..2^16-1>;
DistinguishedName authorities<3..2^16-1>`. -/
def certificateAuthoritiesG : Grammar (List Bytes) :=
  listVec ⟨3, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)

/-- §4.2.5 `OIDFilter`. -/
structure OidFilter where
  oid : Bytes
  values : Bytes

/-- §4.2.5 `opaque certificate_extension_oid<1..2^8-1>;
opaque certificate_extension_values<0..2^16-1>`. -/
def oidFilterG : Grammar OidFilter where
  enc f := vec ⟨1, 2 ^ 8 - 1⟩ f.oid ++ vec ⟨0, 2 ^ 16 - 1⟩ f.values
  syn f := (Bound.mk 1 (2 ^ 8 - 1)).Holds f.oid ∧
    (Bound.mk 0 (2 ^ 16 - 1)).Holds f.values

/-- §4.2.5 `OIDFilter filters<0..2^16-1>`. -/
def oidFiltersG : Grammar (List OidFilter) := listVec ⟨0, 2 ^ 16 - 1⟩ oidFilterG

/-- §4.2.6 `struct {} PostHandshakeAuth`: "The extension_data field ... is
zero length." -/
def postHandshakeAuthG : Grammar Unit := emptyG

/-- §4.2.7 `NamedGroup named_group_list<2..2^16-1>`. -/
def namedGroupListG : Grammar (List UInt16) := u16Vec ⟨2, 2 ^ 16 - 1⟩

/-- §4.2.8 `KeyShareEntry`. -/
structure KeyShareEntry where
  group : UInt16
  keyExchange : Bytes

/-- §4.2.8 `NamedGroup group; opaque key_exchange<1..2^16-1>`. -/
def keyShareEntryG : Grammar KeyShareEntry where
  enc e := u16 e.group ++ vec ⟨1, 2 ^ 16 - 1⟩ e.keyExchange
  syn e := (Bound.mk 1 (2 ^ 16 - 1)).Holds e.keyExchange

/-- §4.2.8 `KeyShareClientHello`: `KeyShareEntry client_shares<0..2^16-1>`. -/
def keyShareCH : Grammar (List KeyShareEntry) :=
  listVec ⟨0, 2 ^ 16 - 1⟩ keyShareEntryG
/-- §4.2.8 `KeyShareHelloRetryRequest`: `NamedGroup selected_group`. -/
def keyShareHRR : Grammar UInt16 := u16G
/-- §4.2.8 `KeyShareServerHello`: `KeyShareEntry server_share`. -/
def keyShareSH : Grammar KeyShareEntry := keyShareEntryG

/-- §4.2.9 `PskKeyExchangeMode ke_modes<1..255>`. -/
def pskModesG : Grammar (List UInt8) := u8Vec ⟨1, 255⟩

/-- §4.2.10 `EarlyDataIndication` in ClientHello and EncryptedExtensions:
`Empty`. -/
def earlyDataEmpty : Grammar Unit := emptyG
/-- §4.2.10 `EarlyDataIndication` in NewSessionTicket:
`uint32 max_early_data_size`. -/
def earlyDataNST : Grammar UInt32 := u32G

/-- §4.4.2 and RFC 7250 §3: certificate type negotiation uses a vector
of uint8 offers and a single uint8 selection. -/
def certificateTypesG : Grammar (List UInt8) := u8Vec ⟨1, 255⟩
def certificateTypeG : Grammar UInt8 where
  enc := u8
  syn _ := True

/-! §4.4.2: X.509 is the default; RawPublicKey is explicitly negotiated.
OpenPGP MUST NOT be used in TLS 1.3. -/
namespace CertificateType
def x509 : UInt8 := 0
def openPgp : UInt8 := 1
def rawPublicKey : UInt8 := 2
end CertificateType

/-- §4.4.2: the type in the matching EE extension, or X.509 when absent. -/
def NegotiatedCertificateType (ee : List Extension) (fromServer : Bool) (t : UInt8) : Prop :=
  let ext := if fromServer then ExtType.serverCertificateType else ExtType.clientCertificateType
  ExtIs ee ext certificateTypeG t ∨ (¬ HasExt ee ext ∧ t = CertificateType.x509)

/-- §4.2.11 `PskIdentity`. -/
structure PskIdentity where
  identity : Bytes
  obfuscatedTicketAge : UInt32

/-- §4.2.11 `opaque identity<1..2^16-1>; uint32 obfuscated_ticket_age`. -/
def pskIdentityG : Grammar PskIdentity where
  enc i := vec ⟨1, 2 ^ 16 - 1⟩ i.identity ++ u32 i.obfuscatedTicketAge
  syn i := (Bound.mk 1 (2 ^ 16 - 1)).Holds i.identity

/-- §4.2.11 `OfferedPsks`. -/
structure OfferedPsks where
  identities : List PskIdentity
  binders : List Bytes

/-- §4.2.11 `PskIdentity identities<7..2^16-1>;
PskBinderEntry binders<33..2^16-1>` with
`opaque PskBinderEntry<32..255>`. -/
def identitiesG : Grammar (List PskIdentity) := listVec ⟨7, 2 ^ 16 - 1⟩ pskIdentityG
def bindersG : Grammar (List Bytes) := listVec ⟨33, 2 ^ 16 - 1⟩ (opaqueVec ⟨32, 255⟩)

def offeredPsksG : Grammar OfferedPsks where
  enc o := identitiesG.enc o.identities ++ bindersG.enc o.binders
  syn o := identitiesG.syn o.identities ∧ bindersG.syn o.binders

/-- §4.2.11 `PreSharedKeyExtension` in ServerHello: `uint16 selected_identity`. -/
def preSharedKeySH : Grammar UInt16 := u16G

/-- RFC 6066 §3 `ServerName`. -/
structure ServerName where
  nameType : UInt8
  name : Bytes

/-- RFC 6066 §3 `NameType`: `host_name(0)`. -/
def hostNameType : UInt8 := 0

/-- RFC 6066 §3: `opaque HostName<1..2^16-1>` for `host_name`. For other
name types RFC 6066 says only that "all future data structures associated
with new NameTypes MUST begin with a 16-bit length field"; since the list
has no other framing, that length is the only way to delimit the entry, so
an entry of another type is a 16-bit-length opaque value. -/
def serverNameG : Grammar ServerName where
  enc n := u8 n.nameType ++ vec ⟨0, 2 ^ 16 - 1⟩ n.name
  syn n := (Bound.mk 0 (2 ^ 16 - 1)).Holds n.name ∧
    (n.nameType = hostNameType → 1 ≤ n.name.length)

/-- RFC 6066 §3 `ServerName server_name_list<1..2^16-1>`. -/
def serverNameListG : Grammar (List ServerName) :=
  listVec ⟨1, 2 ^ 16 - 1⟩ serverNameG

/-- RFC 6066 §3: the server's "server_name" extension: "The extension_data
field of this extension SHALL be empty." -/
def serverNameEE : Grammar Unit := emptyG

/-- RFC 7301 §3.1 `opaque ProtocolName<1..2^8-1>;
ProtocolName protocol_name_list<2..2^16-1>`. -/
def protocolNameListG : Grammar (List Bytes) :=
  listVec ⟨2, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 8 - 1⟩)

/-- RFC 6066 §8 `CertificateStatusType`: `ocsp(1)`. -/
def statusTypeOcsp : UInt8 := 1

/-- RFC 6066 section 8, importing RFC 2560's EXPLICIT ResponderID:
byName wraps a DER Name; byKey wraps a DER OCTET STRING KeyHash. This is
the wire syntax; responder identification is part of OCSP processing. -/
def OcspResponderId (bytes : Bytes) : Prop :=
  (∃ name : X509Spec.DName, name.Syntax ∧ name.der.WF ∧
    (X509Spec.Der.cons (X509Spec.tC 1) [name.der]).encode = bytes) ∨
  (∃ hash : Bytes,
    (X509Spec.Der.cons (X509Spec.tC 2) [X509Spec.octetsDer hash]).encode = bytes)

/-- RFC 6066 section 8: an empty field means no request extensions;
otherwise it is a nonempty DER Extensions sequence. The OCSP nonce MUST
be an inner DER OCTET STRING inside extnValue's OCTET STRING. -/
def OcspRequestExtensions (bytes : Bytes) : Prop :=
  bytes = [] ∨ ∃ extensions : List X509Spec.Extension,
    extensions ≠ [] ∧
    (X509Spec.seqDer (extensions.map X509Spec.Extension.der)).WF ∧
    (X509Spec.seqDer (extensions.map X509Spec.Extension.der)).encode = bytes ∧
    ∀ extension ∈ extensions,
      X509Spec.OidValid extension.extnID ∧
      (extension.extnID = [1, 3, 6, 1, 5, 5, 7, 48, 1, 2] →
        ∃ nonce : Bytes, (X509Spec.octetsDer nonce).encode = extension.extnValue)

/-- RFC 6066 §8 `CertificateStatusRequest`. For `ocsp` the request is an
`OCSPStatusRequest`: `ResponderID responder_id_list<0..2^16-1>` with
`opaque ResponderID<1..2^16-1>`, then `opaque Extensions<0..2^16-1>`. For
other status types the select has no arm, so the request is uninterpreted
(§3.5: "parse and ignore unknown values"). -/
inductive StatusRequest where
  | ocsp (responderIds : List Bytes) (requestExtensions : Bytes)
  | other (statusType : UInt8) (request : Bytes)

def statusRequestCH : Grammar StatusRequest where
  enc
    | .ocsp ids exts =>
      u8 statusTypeOcsp ++
        (listVec ⟨0, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)).enc ids ++
        vec ⟨0, 2 ^ 16 - 1⟩ exts
    | .other t r => u8 t ++ r
  syn
    | .ocsp ids exts =>
      (listVec ⟨0, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)).syn ids ∧
        (Bound.mk 0 (2 ^ 16 - 1)).Holds exts ∧
        (∀ id ∈ ids, OcspResponderId id) ∧ OcspRequestExtensions exts
    | .other t _ => t ≠ statusTypeOcsp

/-- RFC 8446 §4.4.2.1: in a CertificateRequest the server asks for OCSP "by
sending an empty status_request extension". -/
def statusRequestCR : Grammar Unit := emptyG

/-- RFC 8446 §4.4.2.1 and RFC 6066 §8: in a CertificateEntry the body is a
`CertificateStatus`: `CertificateStatusType status_type` (ocsp) then
`opaque OCSPResponse<1..2^24-1>`. -/
def certificateStatusG : Grammar Bytes where
  enc r := u8 statusTypeOcsp ++ vec ⟨1, 2 ^ 24 - 1⟩ r
  syn r := (Bound.mk 1 (2 ^ 24 - 1)).Holds r

/-- RFC 6962 §3.3: `opaque SerializedSCT<1..2^16-1>;
SerializedSCT sct_list <1..2^16-1>`, the body in a CertificateEntry
(RFC 8446 §4.4.2.1: "the server's SCT information is carried in an
extension in the CertificateEntry"). -/
def sctListG : Grammar (List Bytes) :=
  listVec ⟨1, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)

/-- RFC 7685 §3: "The extension_data for the extension consists of an
arbitrary number of zero bytes." -/
def PaddingBody (d : Bytes) : Prop := ∀ x ∈ d, x = 0

/-- The body grammar of every in-scope extension in every message where the
§4.2 table allows it. `ExtBodyValid k t d` says `d` is a valid
`extension_data` for type `t` in message kind `k`. RFC 6962 §3.3.1 says the
ClientHello and (by RFC 8446 §4.2 for TLS 1.3) CertificateRequest
"signed_certificate_timestamp" body SHOULD be empty; that is a SHOULD, so
any body is accepted there and its contents carry no meaning. -/
def ExtBodyValid (k : MsgKind) (t : UInt16) (d : Bytes) : Prop :=
  ((t = ExtType.clientCertificateType ∨ t = ExtType.serverCertificateType) ∧
    ((k = .ch ∧ certificateTypesG.Valid d) ∨ (k = .ee ∧ certificateTypeG.Valid d))) ∨
  (t = ExtType.serverName ∧ k = .ch ∧ serverNameListG.Valid d) ∨
  (t = ExtType.serverName ∧ k = .ee ∧ serverNameEE.Valid d) ∨
  (t = ExtType.statusRequest ∧ k = .ch ∧ statusRequestCH.Valid d) ∨
  (t = ExtType.statusRequest ∧ k = .cr ∧ statusRequestCR.Valid d) ∨
  (t = ExtType.statusRequest ∧ k = .ct ∧ certificateStatusG.Valid d) ∨
  (t = ExtType.supportedGroups ∧ (k = .ch ∨ k = .ee) ∧ namedGroupListG.Valid d) ∨
  (t = ExtType.signatureAlgorithms ∧ (k = .ch ∨ k = .cr) ∧
    signatureSchemeListG.Valid d) ∨
  (t = ExtType.signatureAlgorithmsCert ∧ (k = .ch ∨ k = .cr) ∧
    signatureSchemeListG.Valid d) ∨
  (t = ExtType.alpn ∧ (k = .ch ∨ k = .ee) ∧ protocolNameListG.Valid d) ∨
  (t = ExtType.signedCertificateTimestamp ∧ (k = .ch ∨ k = .cr)) ∨
  (t = ExtType.signedCertificateTimestamp ∧ k = .ct ∧ sctListG.Valid d) ∨
  (t = ExtType.padding ∧ k = .ch) ∨
  (t = ExtType.keyShare ∧ k = .ch ∧ keyShareCH.Valid d) ∨
  (t = ExtType.keyShare ∧ k = .hrr ∧ keyShareHRR.Valid d) ∨
  (t = ExtType.keyShare ∧ k = .sh ∧ keyShareSH.Valid d) ∨
  (t = ExtType.preSharedKey ∧ k = .ch ∧ offeredPsksG.Valid d) ∨
  (t = ExtType.preSharedKey ∧ k = .sh ∧ preSharedKeySH.Valid d) ∨
  (t = ExtType.pskKeyExchangeModes ∧ k = .ch ∧ pskModesG.Valid d) ∨
  (t = ExtType.earlyData ∧ (k = .ch ∨ k = .ee) ∧ earlyDataEmpty.Valid d) ∨
  (t = ExtType.earlyData ∧ k = .nst ∧ earlyDataNST.Valid d) ∨
  (t = ExtType.cookie ∧ (k = .ch ∨ k = .hrr) ∧ cookieG.Valid d) ∨
  (t = ExtType.supportedVersions ∧ k = .ch ∧ supportedVersionsCH.Valid d) ∨
  (t = ExtType.supportedVersions ∧ (k = .sh ∨ k = .hrr) ∧
    supportedVersionsSH.Valid d) ∨
  (t = ExtType.certificateAuthorities ∧ (k = .ch ∨ k = .cr) ∧
    certificateAuthoritiesG.Valid d) ∨
  (t = ExtType.oidFilters ∧ k = .cr ∧ oidFiltersG.Valid d) ∨
  (t = ExtType.postHandshakeAuth ∧ k = .ch ∧ postHandshakeAuthG.Valid d)

/-- §4.2 and RFC 9001 §8.2: an extension a sender over `mode` may put in a
message of kind `k`: quic_transport_parameters over QUIC, or one this spec
states that the §4.2 table allows there, with a valid body. -/
def ExtSendOk (mode : Transport) (k : MsgKind) (e : Extension) : Prop :=
  QuicExt mode k e.etype ∨ (InScope e.etype ∧ AllowedIn k e.etype ∧ ExtBodyValid k e.etype e.data)

/-! ## §4.1 – §4.6 Handshake message structures -/

/-- §4.1.2 `ClientHello`. `extensions = none` is a ClientHello with no bytes
after `legacy_compression_methods` (§4.1.2: "The presence of extensions can
be detected by determining whether there are bytes following the
compression_methods field"); such a hello is a TLS 1.2-or-older hello. -/
structure ClientHello where
  legacyVersion : UInt16
  random : Bytes
  legacySessionId : Bytes
  cipherSuites : List UInt16
  legacyCompressionMethods : Bytes
  extensions : Option (List Extension)

/-- The extensions of a ClientHello, empty when the block is absent. -/
def ClientHello.exts (ch : ClientHello) : List Extension :=
  ch.extensions.getD []

/-- §4.1.2. The extension block is parsed with the range every TLS version
shares (`<0..2^16-1>`), because a TLS 1.3 server must first decide whether
the hello is a TLS 1.3 hello (§4.1.2: "TLS 1.3 servers will need to
perform this check first"); the TLS 1.3 floor of 8 is a rule on TLS 1.3
hellos (`ClientHelloFault.extensionsTooShort`). -/
def clientHelloG : Grammar ClientHello where
  enc ch :=
    u16 ch.legacyVersion ++ ch.random ++ vec ⟨0, 32⟩ ch.legacySessionId ++
      vec ⟨2, 2 ^ 16 - 2⟩ (ch.cipherSuites.flatMap u16) ++
      vec ⟨1, 2 ^ 8 - 1⟩ ch.legacyCompressionMethods ++
      (match ch.extensions with
       | none => []
       | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).enc es)
  syn ch :=
    ch.random.length = 32 ∧
    (Bound.mk 0 32).Holds ch.legacySessionId ∧
    (Bound.mk 2 (2 ^ 16 - 2)).Holds (ch.cipherSuites.flatMap u16) ∧
    (Bound.mk 1 (2 ^ 8 - 1)).Holds ch.legacyCompressionMethods ∧
    (match ch.extensions with
     | none => True
     | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).syn es)

/-- §4.1.3 `ServerHello`, also the HelloRetryRequest (same structure,
§4.1.3, §4.1.4). `extensions = none` is a pre-TLS 1.3 ServerHello with no
extension block. -/
structure ServerHello where
  legacyVersion : UInt16
  random : Bytes
  legacySessionIdEcho : Bytes
  cipherSuite : UInt16
  legacyCompressionMethod : UInt8
  extensions : Option (List Extension)

def ServerHello.exts (sh : ServerHello) : List Extension :=
  sh.extensions.getD []

/-- §4.1.3. As for the ClientHello, the block is parsed with the range all
versions share; the TLS 1.3 floor (`<6..2^16-1>`) is a rule on TLS 1.3
ServerHellos. -/
def serverHelloG : Grammar ServerHello where
  enc sh :=
    u16 sh.legacyVersion ++ sh.random ++ vec ⟨0, 32⟩ sh.legacySessionIdEcho ++
      u16 sh.cipherSuite ++ u8 sh.legacyCompressionMethod ++
      (match sh.extensions with
       | none => []
       | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).enc es)
  syn sh :=
    sh.random.length = 32 ∧
    (Bound.mk 0 32).Holds sh.legacySessionIdEcho ∧
    (match sh.extensions with
     | none => True
     | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).syn es)

/-- §4.1.3: "Upon receiving a message with type server_hello,
implementations MUST first examine the Random value and, if it matches this
value, process it as described in Section 4.1.4". -/
def ServerHello.IsRetry (sh : ServerHello) : Prop :=
  sh.random = helloRetryRequestRandom

/-- §4.3.1 `EncryptedExtensions`: `Extension extensions<0..2^16-1>`. -/
def encryptedExtensionsG : Grammar (List Extension) := extsG ⟨0, 2 ^ 16 - 1⟩

/-- §4.3.2 `CertificateRequest`. -/
structure CertificateRequest where
  context : Bytes
  extensions : List Extension

/-- §4.3.2 `opaque certificate_request_context<0..2^8-1>;
Extension extensions<2..2^16-1>`. -/
def certificateRequestG : Grammar CertificateRequest where
  enc cr := vec ⟨0, 2 ^ 8 - 1⟩ cr.context ++ (extsG ⟨2, 2 ^ 16 - 1⟩).enc cr.extensions
  syn cr := (Bound.mk 0 (2 ^ 8 - 1)).Holds cr.context ∧
    (extsG ⟨2, 2 ^ 16 - 1⟩).syn cr.extensions

/-- §4.4.2 `CertificateEntry` with `certificate_type` X509 (the type when
no certificate type extension was negotiated). -/
structure CertificateEntry where
  certData : Bytes
  extensions : List Extension

/-- §4.4.2 `opaque cert_data<1..2^24-1>; Extension extensions<0..2^16-1>`. -/
def certificateEntryG : Grammar CertificateEntry where
  enc e := vec ⟨1, 2 ^ 24 - 1⟩ e.certData ++ (extsG ⟨0, 2 ^ 16 - 1⟩).enc e.extensions
  syn e := (Bound.mk 1 (2 ^ 24 - 1)).Holds e.certData ∧
    (extsG ⟨0, 2 ^ 16 - 1⟩).syn e.extensions

/-- §4.4.2 `Certificate`. -/
structure Certificate where
  context : Bytes
  certificateList : List CertificateEntry

/-- §4.4.2 `opaque certificate_request_context<0..2^8-1>;
CertificateEntry certificate_list<0..2^24-1>`. -/
def certificateG : Grammar Certificate where
  enc c := vec ⟨0, 2 ^ 8 - 1⟩ c.context ++
    (listVec ⟨0, 2 ^ 24 - 1⟩ certificateEntryG).enc c.certificateList
  syn c := (Bound.mk 0 (2 ^ 8 - 1)).Holds c.context ∧
    (listVec ⟨0, 2 ^ 24 - 1⟩ certificateEntryG).syn c.certificateList

/-- §4.4.3 `CertificateVerify`. -/
structure CertificateVerify where
  algorithm : UInt16
  signature : Bytes

/-- §4.4.3 `SignatureScheme algorithm; opaque signature<0..2^16-1>`. -/
def certificateVerifyG : Grammar CertificateVerify where
  enc cv := u16 cv.algorithm ++ vec ⟨0, 2 ^ 16 - 1⟩ cv.signature
  syn cv := (Bound.mk 0 (2 ^ 16 - 1)).Holds cv.signature

/-- §4.4.4 `opaque verify_data[Hash.length]`: a fixed-length vector whose
length is the negotiated hash's output length. -/
def finishedG (h : HashAlg) : Grammar Bytes where
  enc v := v
  syn v := v.length = h.length

/-- §4.5 `struct {} EndOfEarlyData`. -/
def endOfEarlyDataG : Grammar Unit := emptyG

/-- §4.6.1 `NewSessionTicket`. -/
structure NewSessionTicket where
  ticketLifetime : UInt32
  ticketAgeAdd : UInt32
  ticketNonce : Bytes
  ticket : Bytes
  extensions : List Extension

/-- §4.6.1 `uint32 ticket_lifetime; uint32 ticket_age_add;
opaque ticket_nonce<0..255>; opaque ticket<1..2^16-1>;
Extension extensions<0..2^16-2>`. -/
def newSessionTicketG : Grammar NewSessionTicket where
  enc t := u32 t.ticketLifetime ++ u32 t.ticketAgeAdd ++ vec ⟨0, 255⟩ t.ticketNonce ++
    vec ⟨1, 2 ^ 16 - 1⟩ t.ticket ++ (extsG ⟨0, 2 ^ 16 - 2⟩).enc t.extensions
  syn t := (Bound.mk 0 255).Holds t.ticketNonce ∧
    (Bound.mk 1 (2 ^ 16 - 1)).Holds t.ticket ∧
    (extsG ⟨0, 2 ^ 16 - 2⟩).syn t.extensions

/-- §4.6.3 `KeyUpdateRequest request_update`. -/
def keyUpdateG : Grammar UInt8 where
  enc r := u8 r
  syn _ := True

/-- §4: the body selected by `Handshake.msg_type`. -/
inductive Body where
  | clientHello (m : ClientHello)
  | serverHello (m : ServerHello)
  | endOfEarlyData
  | encryptedExtensions (exts : List Extension)
  | certificateRequest (m : CertificateRequest)
  | certificate (m : Certificate)
  | certificateVerify (m : CertificateVerify)
  | finished (verifyData : Bytes)
  | newSessionTicket (m : NewSessionTicket)
  | keyUpdate (requestUpdate : UInt8)

/-- §4: the `HandshakeType` of each body. -/
def Body.msgType : Body → UInt8
  | .clientHello _ => HsType.clientHello
  | .serverHello _ => HsType.serverHello
  | .endOfEarlyData => HsType.endOfEarlyData
  | .encryptedExtensions _ => HsType.encryptedExtensions
  | .certificateRequest _ => HsType.certificateRequest
  | .certificate _ => HsType.certificate
  | .certificateVerify _ => HsType.certificateVerify
  | .finished _ => HsType.finished
  | .newSessionTicket _ => HsType.newSessionTicket
  | .keyUpdate _ => HsType.keyUpdate

/-- The encoding of each body. -/
def Body.enc : Body → Bytes
  | .clientHello m => clientHelloG.enc m
  | .serverHello m => serverHelloG.enc m
  | .endOfEarlyData => endOfEarlyDataG.enc ()
  | .encryptedExtensions m => encryptedExtensionsG.enc m
  | .certificateRequest m => certificateRequestG.enc m
  | .certificate m => certificateG.enc m
  | .certificateVerify m => certificateVerifyG.enc m
  | .finished v => v
  | .newSessionTicket m => newSessionTicketG.enc m
  | .keyUpdate r => keyUpdateG.enc r

/-- The range conditions of each body. Finished depends on the negotiated
hash (`Hash.length`, §4.4.4). -/
def Body.syn (h : HashAlg) : Body → Prop
  | .clientHello m => clientHelloG.syn m
  | .serverHello m => serverHelloG.syn m
  | .endOfEarlyData => True
  | .encryptedExtensions m => encryptedExtensionsG.syn m
  | .certificateRequest m => certificateRequestG.syn m
  | .certificate m => certificateG.syn m
  | .certificateVerify m => certificateVerifyG.syn m
  | .finished v => (finishedG h).syn v
  | .newSessionTicket m => newSessionTicketG.syn m
  | .keyUpdate r => keyUpdateG.syn r

/-- The message types that §4 gives a body to (`message_hash` is only a
transcript construct, §4.4.1, never sent). -/
def KnownHsType (t : UInt8) : Prop :=
  t = HsType.clientHello ∨ t = HsType.serverHello ∨
  t = HsType.newSessionTicket ∨ t = HsType.endOfEarlyData ∨
  t = HsType.encryptedExtensions ∨ t = HsType.certificate ∨
  t = HsType.certificateRequest ∨ t = HsType.certificateVerify ∨
  t = HsType.finished ∨ t = HsType.keyUpdate

/-- §4 `Handshake`: `HandshakeType msg_type; uint24 length;` then the body.
`length` is "remaining bytes in message". -/
structure Handshake where
  msgType : UInt8
  body : Bytes

def handshakeG : Grammar Handshake where
  enc m := u8 m.msgType ++ be 3 m.body.length ++ m.body
  syn m := m.body.length < 2 ^ 24

/-- The body bytes of a handshake message of type `t` parse as `b`. -/
def BodyParses (h : HashAlg) (t : UInt8) (bytes : Bytes) (b : Body) : Prop :=
  b.msgType = t ∧ b.syn h ∧ b.enc = bytes

/-- §5.1: the handshake byte stream is a concatenation of handshake
messages ("Handshake messages MAY be coalesced into a single TLSPlaintext
record or fragmented across several records"). The stream received so far
splits into complete messages followed by a strict prefix of one more
message (possibly empty). -/
def StreamSplits (stream : Bytes) (msgs : List Handshake) (pending : Bytes) : Prop :=
  (∀ m ∈ msgs, handshakeG.syn m) ∧
  stream = msgs.flatMap handshakeG.enc ++ pending ∧
  ¬ ∃ m rest, handshakeG.syn m ∧ pending = handshakeG.enc m ++ rest

/-! ## §4.4.1 Transcript, §4.4.3 signed content, §4.2.11.2 Truncate -/

/-- §4.4.1: the synthetic `message_hash` message that replaces ClientHello1
after a HelloRetryRequest: `message_hash || 00 00 Hash.length ||
Hash(ClientHello1)`. `digest` is `Hash(ClientHello1)`. -/
def messageHash (digest : Bytes) : Bytes :=
  handshakeG.enc ⟨HsType.messageHash, digest⟩

/-- §4.1.3, §4.1.4: an encoded handshake message is a HelloRetryRequest:
type server_hello whose Random (body bytes 2 to 33, after the two-byte
legacy_version) is the special value. -/
def Handshake.isRetry (m : Handshake) : Bool :=
  m.msgType == HsType.serverHello && (m.body.drop 2).take 32 == helloRetryRequestRandom

/-- §4.4.1: the bytes hashed by `Transcript-Hash(M1, ..., Mn)` for the
messages `msgs`, in order from the first ClientHello on: "the
concatenation of each included handshake message, including the handshake
message header carrying the handshake message type and length fields, but
not including record layer headers". `hash` is the Hash of the handshake.
"As an exception to this general rule, when the server responds to a
ClientHello with a HelloRetryRequest, the value of ClientHello1 is replaced
with a special synthetic handshake message of handshake type
"message_hash" containing Hash(ClientHello1)". -/
def transcriptBytes (hash : Bytes → Bytes) : List Handshake → Bytes
  | ch1 :: hrr :: rest =>
    if hrr.isRetry then
      messageHash (hash (handshakeG.enc ch1)) ++ (hrr :: rest).flatMap handshakeG.enc
    else (ch1 :: hrr :: rest).flatMap handshakeG.enc
  | msgs => msgs.flatMap handshakeG.enc

/-- §4.4.1 `Transcript-Hash(M1, ..., Mn) = Hash(M1 || M2 || ... || Mn)`,
with the message_hash exception (`transcriptBytes`). -/
def transcriptHash (hash : Bytes → Bytes) (msgs : List Handshake) : Bytes :=
  hash (transcriptBytes hash msgs)

/-- §4.4.1: the order of messages in the transcript: "the transcript hash
is always taken from the following sequence of handshake messages,
starting at the first ClientHello and including only those messages that
were sent: ClientHello, HelloRetryRequest, ClientHello, ServerHello,
EncryptedExtensions, server CertificateRequest, server Certificate, server
CertificateVerify, server Finished, EndOfEarlyData, client Certificate,
client CertificateVerify, client Finished". -/
def transcriptOrder : List UInt8 :=
  [HsType.clientHello, HsType.serverHello, HsType.clientHello,
   HsType.serverHello, HsType.encryptedExtensions, HsType.certificateRequest,
   HsType.certificate, HsType.certificateVerify, HsType.finished,
   HsType.endOfEarlyData, HsType.certificate, HsType.certificateVerify,
   HsType.finished]

/-- §4.4: the messages an authentication message (CertificateVerify,
Finished) covers before itself. The §4.4 table: the Handshake Context is
"ClientHello ... later of EncryptedExtensions/CertificateRequest" for the
server, "ClientHello ... later of server Finished/EndOfEarlyData" for the
client, and "ClientHello ... client Finished + CertificateRequest" after the
handshake; then come the Certificate (for CertificateVerify, "A signature
over the value Transcript-Hash(Handshake Context, Certificate)") and the
Certificate and CertificateVerify (for Finished, "Transcript-Hash(Handshake
Context, Certificate*, CertificateVerify*)").

* `main msgs`: in the main handshake, every main-handshake message of the
  connection before this one, sent or received, in order. These are
  exactly the messages before it in the §4.4.1 sequence, and the four
  Handshake Contexts of the table followed by Certificate and
  CertificateVerify are such prefixes. KeyUpdate and NewSessionTicket are
  never in it (they are in no §4.4.1 sequence).
* `post main request answer`: a post-handshake authentication: the main
  handshake's messages through the client Finished, then the
  CertificateRequest it answers, then the client's messages of this answer
  before this one ("subsequent post-handshake authentications do not
  include each other, just the messages through the end of the main
  handshake", §4.4.1). -/
inductive AuthContext where
  | main (msgs : List Handshake)
  | post (main : List Handshake) (request : Handshake) (answer : List Handshake)

/-- The messages `Transcript-Hash` covers for this context. -/
def AuthContext.msgs : AuthContext → List Handshake
  | .main m => m
  | .post m r a => m ++ [r] ++ a

/-- §4.4.1: the messages follow the §4.4.1 sequence; a post-handshake
context has a complete main handshake (ending at the client Finished), a
CertificateRequest, and an answer of Certificate then CertificateVerify
(§4.6.2). -/
def AuthContext.Ordered : AuthContext → Prop
  | .main m =>
    (m.map (·.msgType)).Sublist transcriptOrder ∧
    (m.map (·.msgType)).head? = some HsType.clientHello ∧
    (∀ x ∈ m, handshakeG.syn x)
  | .post m r a =>
    (m.map (·.msgType)).Sublist transcriptOrder ∧
    (m.map (·.msgType)).head? = some HsType.clientHello ∧
    (m.map (·.msgType)).getLast? = some HsType.finished ∧
    ((m.map (·.msgType)).filter (· == HsType.finished)).length = 2 ∧
    (∀ x ∈ m, handshakeG.syn x) ∧ handshakeG.syn r ∧
    r.msgType = HsType.certificateRequest ∧
    ((a.map (·.msgType)) = [HsType.certificate] ∨
      (a.map (·.msgType)) = [HsType.certificate, HsType.certificateVerify]) ∧
    (∀ x ∈ a, handshakeG.syn x)

/-- The Hash, HMAC [RFC 2104] and HKDF-Expand-Label (§7.1) of one hash
algorithm, inputs to this spec. -/
structure HashFns where
  hash : Bytes → Bytes
  /-- `hmac key message`. -/
  hmac : Bytes → Bytes → Bytes
  /-- `expandLabel Secret Label Context Length`, §7.1
  `HKDF-Expand-Label(Secret, Label, Context, Length)`. -/
  expandLabel : Bytes → Bytes → Bytes → Nat → Bytes

/-- §4.2.11.2, §4.4.1 and §4.4.4: primitive outputs have the selected
digest's length; HKDF expansion has the requested length. -/
def HashFns.Valid (f : HashFns) (h : HashAlg) : Prop :=
  (∀ input, (f.hash input).length = h.length) ∧
  (∀ key input, (f.hmac key input).length = h.length) ∧
  (∀ secret label context n, n ≤ 255 * h.length →
    (f.expandLabel secret label context n).length = n)

/-- §4.4.4: "finished_key = HKDF-Expand-Label(BaseKey, "finished", "",
Hash.length)". -/
def finishedKey (h : HashAlg) (f : HashFns) (baseKey : Bytes) : Bytes :=
  f.expandLabel baseKey "finished".toUTF8.toList [] h.length

/-- §4.4.4: "verify_data = HMAC(finished_key, Transcript-Hash(Handshake
Context, Certificate*, CertificateVerify*))". `msgs` are the messages the
transcript covers. -/
def verifyData (h : HashAlg) (f : HashFns) (baseKey : Bytes) (msgs : List Handshake) : Bytes :=
  f.hmac (finishedKey h f baseKey) (transcriptHash f.hash msgs)

/-- The traffic secrets that serve as Base Keys (§4.4 table), inputs from
§7.1. -/
structure BaseKeys where
  /-- client_handshake_traffic_secret. -/
  clientHandshake : Bytes
  /-- server_handshake_traffic_secret. -/
  serverHandshake : Bytes
  /-- client_application_traffic_secret_N. -/
  clientApplication : Nat → Bytes

/-- §4.4 table, Base Key column: "server_handshake_traffic_secret" for the
server, "client_handshake_traffic_secret" for the client in the main
handshake, "client_application_traffic_secret_N" after the handshake (`n`
is the client's current generation, §7.2). -/
def baseKeyFor (keys : BaseKeys) (fromServer : Bool) (n : Nat) : AuthContext → Bytes
  | .main _ => if fromServer then keys.serverHandshake else keys.clientHandshake
  | .post _ _ _ => keys.clientApplication n

/-- §4.4.3 context strings. -/
def serverCvContext : Bytes := "TLS 1.3, server CertificateVerify".toUTF8.toList
def clientCvContext : Bytes := "TLS 1.3, client CertificateVerify".toUTF8.toList

/-- §4.4.3: "The digital signature is then computed over the concatenation
of: A string that consists of octet 32 (0x20) repeated 64 times; The context
string; A single 0 byte which serves as the separator; The content to be
signed" (the transcript hash). -/
def signedContent (context transcriptHash : Bytes) : Bytes :=
  List.replicate 64 0x20 ++ context ++ [0] ++ transcriptHash

/-- §4.2.11.2: `Truncate()` "removes the binders list from the
ClientHello": the encoded handshake message up to and including
`PreSharedKeyExtension.identities`, with every length field still as if
the binders were present. Since "pre_shared_key" is the last extension and
`binders` its last field, that is the encoded message without its final
`bindersG.enc binders` bytes. -/
def truncateClientHello (encodedCh : Bytes) (binders : List Bytes) : Bytes :=
  encodedCh.take (encodedCh.length - (bindersG.enc binders).length)

/-- §4.2.11.1: the obfuscated age: "taking the age in milliseconds and
adding the ticket_age_add value that was included with the ticket ...
modulo 2^32". -/
def obfuscatedAge (ageMs : Nat) (ticketAgeAdd : UInt32) : UInt32 :=
  UInt32.ofNat ((ageMs + ticketAgeAdd.toNat) % 2 ^ 32)

/-- The encoded handshake message of a ClientHello. -/
def clientHelloMsg (ch : ClientHello) : Handshake := ⟨HsType.clientHello, clientHelloG.enc ch⟩

/-- The encoded handshake message of a ServerHello or HelloRetryRequest. -/
def serverHelloMsg (sh : ServerHello) : Handshake := ⟨HsType.serverHello, serverHelloG.enc sh⟩

/-- §4.2.11.2: the binder of a PSK in ClientHello `ch` whose binders list
is `binders`. "The PskBinderEntry is computed in the same way as the
Finished message (Section 4.4.4) but with the BaseKey being the binder_key
derived via the key schedule from the corresponding PSK" (`binderKey`, an
input from §7.1), over "Transcript-Hash(Truncate(ClientHello1))", or, after
a HelloRetryRequest, "Transcript-Hash(ClientHello1, HelloRetryRequest,
Truncate(ClientHello2))", where "ClientHello1 is hashed and then reinjected
as a "message_hash" message, as described in Section 4.4.1". `prior` is
ClientHello1 and the HelloRetryRequest when `ch` is ClientHello2. `h` and
`f` are the PSK's hash ("Each PSK is associated with a single Hash
algorithm", §4.2.11). -/
def expectedBinder (h : HashAlg) (f : HashFns) (binderKey : Bytes)
    (prior : Option (Handshake × Handshake)) (ch : ClientHello) (binders : List Bytes) : Bytes :=
  let trunc := truncateClientHello (handshakeG.enc (clientHelloMsg ch)) binders
  let input := match prior with
    | none => trunc
    | some (ch1, hrr) => messageHash (f.hash (handshakeG.enc ch1)) ++ handshakeG.enc hrr ++ trunc
  f.hmac (finishedKey h f binderKey) (f.hash input)

/-! ## §4.2.8.1, §4.2.8.2 Key share values -/

/-- RFC 5903 §3.1 P-256 prime. -/
def p256P : Nat := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
/-- RFC 5903 §3.1 P-256 curve b. -/
def p256B : Nat := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
/-- RFC 5903 §3.2 P-384 prime. -/
def p384P : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
/-- RFC 5903 §3.2 P-384 curve b. -/
def p384B : Nat :=
  0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF
/-- RFC 5903 §3.3 P-521 prime. -/
def p521P : Nat := 2 ^ 521 - 1
/-- RFC 5903 §3.3 P-521 curve b. -/
def p521B : Nat :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- §4.2.8.2: a valid P-curve public value: "(1) verify that Q is not the
point at infinity (O), (2) verify that for Q = (x, y) both integers x and y
are in the correct interval, and (3) ensure that (x, y) is a correct
solution to the elliptic curve equation" `y^2 = x^3 - 3x + b` (RFC 5903 §3).
The uncompressed form cannot encode the point at infinity, so (1) holds of
every decoded point. -/
def OnCurve (p b x y : Nat) : Prop :=
  x < p ∧ y < p ∧ (y * y) % p = (x * x * x + 3 * (p - 1) * x + b) % p

/-- §4.2.8.2 `UncompressedPointRepresentation`: `uint8 legacy_form = 4;
opaque X[coordinate_length]; opaque Y[coordinate_length]`, with each
coordinate "padded on the left by zeros if necessary". -/
def UncompressedPoint (coord p b : Nat) (k : Bytes) : Prop :=
  k.length = 1 + 2 * coord ∧ k.head? = some 4 ∧
  OnCurve p b (beNat ((k.drop 1).take coord)) (beNat (k.drop (1 + coord)))

/-- RFC 7919 Appendix A: the prime p of ffdhe2048. -/
def ffdhe2048P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B423861285C97FFFFFFFFFFFFFFFF
/-- RFC 7919 Appendix A: the prime p of ffdhe3072. -/
def ffdhe3072P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B66C62E37FFFFFFFFFFFFFFFF
/-- RFC 7919 Appendix A: the prime p of ffdhe4096. -/
def ffdhe4096P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E655F6AFFFFFFFFFFFFFFFF
/-- RFC 7919 Appendix A: the prime p of ffdhe6144. -/
def ffdhe6144P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E0DD9020BFD64B645036C7A4E677D2C38532A3A23BA4442CAF53EA63BB454329B7624C8917BDD64B1C0FD4CB38E8C334C701C3ACDAD0657FCCFEC719B1F5C3E4E46041F388147FB4CFDB477A52471F7A9A96910B855322EDB6340D8A00EF092350511E30ABEC1FFF9E3A26E7FB29F8C183023C3587E38DA0077D9B4763E4E4B94B2BBC194C6651E77CAF992EEAAC0232A281BF6B3A739C1226116820AE8DB5847A67CBEF9C9091B462D538CD72B03746AE77F5E62292C311562A846505DC82DB854338AE49F5235C95B91178CCF2DD5CACEF403EC9D1810C6272B045B3B71F9DC6B80D63FDD4A8E9ADB1E6962A69526D43161C1A41D570D7938DAD4A40E329CD0E40E65FFFFFFFFFFFFFFFF
/-- RFC 7919 Appendix A: the prime p of ffdhe8192. -/
def ffdhe8192P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E0DD9020BFD64B645036C7A4E677D2C38532A3A23BA4442CAF53EA63BB454329B7624C8917BDD64B1C0FD4CB38E8C334C701C3ACDAD0657FCCFEC719B1F5C3E4E46041F388147FB4CFDB477A52471F7A9A96910B855322EDB6340D8A00EF092350511E30ABEC1FFF9E3A26E7FB29F8C183023C3587E38DA0077D9B4763E4E4B94B2BBC194C6651E77CAF992EEAAC0232A281BF6B3A739C1226116820AE8DB5847A67CBEF9C9091B462D538CD72B03746AE77F5E62292C311562A846505DC82DB854338AE49F5235C95B91178CCF2DD5CACEF403EC9D1810C6272B045B3B71F9DC6B80D63FDD4A8E9ADB1E6962A69526D43161C1A41D570D7938DAD4A40E329CCFF46AAA36AD004CF600C8381E425A31D951AE64FDB23FCEC9509D43687FEB69EDD1CC5E0B8CC3BDF64B10EF86B63142A3AB8829555B2F747C932665CB2C0F1CC01BD70229388839D2AF05E454504AC78B7582822846C0BA35C35F5C59160CC046FD8251541FC68C9C86B022BB7099876A460E7451A8A93109703FEE1C217E6C3826E52C51AA691E0E423CFC99E9E31650C1217B624816CDAD9A95F9D5B8019488D9C0A0A1FE3075A577E23183F81D4A3F2FA4571EFC8CE0BA8A4FE8B6855DFE72B0A66EDED2FBABFBE58A30FAFABE1C5D71A87E2F741EF8C1FE86FEA6BBFDE530677F0D97D11D49F7A8443D0822E506A9F4614E011E2A94838FF88CD68C8BB7C5C6424CFFFFFFFFFFFFFFFF

/-- §4.2.8.1: a finite field share is "the Diffie-Hellman public value
(Y = g^X mod p) ... encoded as a big-endian integer and padded to the left
with zeros to the size of p in bytes", and "Peers MUST validate each
other's public key Y by ensuring that 1 < Y < p-1". -/
def FfdheShare (p : Nat) (k : Bytes) : Prop :=
  k.length = (Nat.log2 p + 8) / 8 ∧ 1 < beNat k ∧ beNat k < p - 1

/-- §4.2.8.1, §4.2.8.2: the key_exchange value is well formed and valid for
its group: P-256/384/521 points of 32/48/66-byte coordinates, X25519 32
bytes and X448 56 bytes ("32 bytes for X25519 and 56 bytes for X448"), and
FFDHE values in range. For groups outside §4.2.7 the RFC states nothing,
and an endpoint never uses a share of a group it does not support. -/
def ShareValid (group : UInt16) (k : Bytes) : Prop :=
  (group = Group.secp256r1 → UncompressedPoint 32 p256P p256B k) ∧
  (group = Group.secp384r1 → UncompressedPoint 48 p384P p384B k) ∧
  (group = Group.secp521r1 → UncompressedPoint 66 p521P p521B k) ∧
  (group = Group.x25519 → k.length = 32) ∧
  (group = Group.x448 → k.length = 56) ∧
  (group = Group.ffdhe2048 → FfdheShare ffdhe2048P k) ∧
  (group = Group.ffdhe3072 → FfdheShare ffdhe3072P k) ∧
  (group = Group.ffdhe4096 → FfdheShare ffdhe4096P k) ∧
  (group = Group.ffdhe6144 → FfdheShare ffdhe6144P k) ∧
  (group = Group.ffdhe8192 → FfdheShare ffdhe8192P k)

/-- §4.2.8.1, §4.2.8.2: outgoing finite-field shares are powers of the
group generator (RFC 7919 Appendix A fixes g = 2). X25519 and X448 output
canonical little-endian field elements (RFC 7748 §5). The receiver's
range and encoding checks deliberately remain weaker: it accepts
noncanonical Montgomery inputs and need not test finite-field subgroup
membership. Private-key generation and scalar multiplication are supplied
by the cryptographic primitive implementation. -/
def SentShareValid (group : UInt16) (k : Bytes) : Prop :=
  ShareValid group k ∧
  (group = Group.x25519 → beNat k.reverse < 2 ^ 255 - 19) ∧
  (group = Group.x448 → beNat k.reverse < 2 ^ 448 - 2 ^ 224 - 1) ∧
  (group = Group.ffdhe2048 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe2048P) ∧
  (group = Group.ffdhe3072 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe3072P) ∧
  (group = Group.ffdhe4096 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe4096P) ∧
  (group = Group.ffdhe6144 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe6144P) ∧
  (group = Group.ffdhe8192 → ∃ x : Nat, 0 < x ∧ beNat k = 2 ^ x % ffdhe8192P)

/-! ## Receiver outcomes -/

/-- How binding a receiver rule is (see the module header). -/
inductive Strength where
  | must
  | may

/-- What a receiver does with one message. -/
inductive Outcome (α : Type) where
  | accept (v : α)
  /-- Send this fatal alert and close the connection. -/
  | reject (alert : UInt8)
  /-- Close the connection without sending an alert. -/
  | close

/-- §6: the allowed outcomes of receiving the bytes `b` of a message with
grammar `parses` and receiver rules `fault`.

* Unparseable bytes: reject with "decode_error" only.
* Parsed value: accept exactly when no `must` rule fires; reject with alert
  `a` exactly when a rule with alert `a` fires.
* Closing without an alert is allowed exactly when rejecting is allowed:
  §6.2 "Whenever an implementation encounters a fatal error condition, it
  SHOULD send an appropriate fatal alert and MUST close the connection",
  and "The phrases "terminate the connection with an X alert" and "abort
  the handshake with an X alert" mean that the implementation MUST send
  alert X if it sends any alert." So every rule fixes which alert may be
  sent, and none forces an alert to be sent.

Rules phrased "abort the handshake" with no named alert are stated with a
free alert argument: §6.2 says the implementation then only "SHOULD send
the alert indicated by the descriptions below", so the abort is required
and the alert is not. -/
def Receive {α : Type} (parses : Bytes → α → Prop)
    (fault : α → Strength → UInt8 → Prop) (b : Bytes) : Outcome α → Prop
  | .accept v => parses b v ∧ ∀ a, ¬ fault v .must a
  | .reject a =>
    Alert.IsError a ∧
      (((¬ ∃ v, parses b v) ∧ a = Alert.decodeError) ∨
       (∃ v, parses b v ∧ ∃ s, fault v s a))
  | .close =>
    (¬ ∃ v, parses b v) ∨ (∃ v, parses b v ∧ ∃ s a, fault v s a)

/-! ## §4.2 Rules on every extension block -/

/-- The bytes of an extension block, without its length field. -/
def extBlockBytes (es : List Extension) : Bytes := es.flatMap extensionG.enc

/-- §4.2, §6: rules on an extension block of message kind `k`. `offered`
is the list of extension types the peer sent in the matching request (the
ClientHello for ServerHello, HelloRetryRequest, EncryptedExtensions and the
server's Certificate; the CertificateRequest for the client's Certificate),
or `none` for messages that are not responses (ClientHello,
CertificateRequest, NewSessionTicket). -/
inductive ExtBlockFault (recog : Recognition) (k : MsgKind)
    (offered : Option (List UInt16)) (es : List Extension) :
    Strength → UInt8 → Prop where
  /-- §4.2: "There MUST NOT be more than one extension of the same type in
  a given extension block." A violation is a syntactically correct but
  semantically invalid message (§6). -/
  | duplicate :
      ¬ NoDupExts es →
      ExtBlockFault recog k offered es .must Alert.illegalParameter
  /-- §4.2: "If an implementation receives an extension which it
  recognizes and which is not specified for the message in which it
  appears, it MUST abort the handshake with an illegal_parameter alert."
  An endpoint recognizes every extension type it sent itself in the
  request this message answers (`offered`), whatever its `Recognition`
  says, so such a type counts as recognized here. -/
  | notSpecifiedForMessage (e : Extension) :
      e ∈ es → InTable e.etype →
      (recog.recognized e.etype ∨ ∃ ts, offered = some ts ∧ e.etype ∈ ts) →
      ¬ AllowedIn k e.etype →
      ExtBlockFault recog k offered es .must Alert.illegalParameter
  /-- §6: an extension body that does not parse by its grammar is a message
  that "cannot be parsed according to the syntax". As above, an in-scope
  type the endpoint sent itself is one it recognizes. -/
  | malformedBody (e : Extension) :
      e ∈ es →
      (recog.recognized e.etype ∨
        ∃ ts, offered = some ts ∧ e.etype ∈ ts ∧ InScope e.etype) →
      AllowedIn k e.etype →
      ¬ ExtBodyValid k e.etype e.data →
      ExtBlockFault recog k offered es .must Alert.decodeError
  /-- §4.2: "Implementations MUST NOT send extension responses if the
  remote endpoint did not send the corresponding extension requests, with
  the exception of the "cookie" extension in the HelloRetryRequest. Upon
  receiving such an extension, an endpoint MUST abort the handshake with an
  unsupported_extension alert." -/
  | unsolicited (ts : List UInt16) (e : Extension) :
      offered = some ts → e ∈ es → e.etype ∉ ts →
      ¬ (k = .hrr ∧ e.etype = ExtType.cookie) →
      ExtBlockFault recog k offered es .must Alert.unsupportedExtension
  /-- §4.4.2.1: TLS 1.3 servers "MUST NOT send the status_request_v2
  extension in the EncryptedExtensions, CertificateRequest, or Certificate
  messages". A client receiving it there has a semantically invalid
  message (§6). -/
  | statusRequestV2 (e : Extension) :
      (k = .ee ∨ k = .cr ∨ k = .ct) → e ∈ es → e.etype = ExtType.statusRequestV2 →
      ExtBlockFault recog k offered es .must Alert.illegalParameter
  /-- RFC 8701 §3.1: "the client MUST fail the connection if a GREASE value
  appears in any of the following: ... Any ServerHello extension; Any
  HelloRetryRequest, EncryptedExtensions, or Certificate extension in TLS
  1.3"; §4.1: "the server MUST fail the connection if a GREASE value
  appears in any of the following: Any Certificate extension in TLS 1.3".
  This holds even when the receiver sent that GREASE type itself (§3.1, §4.1
  let it), where the §4.2 unsolicited rule would not fire. RFC 8701 names no
  alert, so any error alert may be sent (§6.2 of RFC 8446). -/
  | grease (e : Extension) (a : UInt8) :
      (k = .sh ∨ k = .hrr ∨ k = .ee ∨ k = .ct) → e ∈ es → IsGrease e.etype →
      ExtBlockFault recog k offered es .must a

/-! ## Views of a ClientHello -/

def extTypes (es : List Extension) : List UInt16 := es.map (·.etype)

/-- §4.2.1: the versions the client lists. -/
def OffersVersion (ch : ClientHello) (v : UInt16) : Prop :=
  ∃ vs, ExtIs ch.exts ExtType.supportedVersions supportedVersionsCH vs ∧ v ∈ vs

/-- §9.2: "A client is considered to be attempting to negotiate using this
specification if the ClientHello contains a "supported_versions" extension
with 0x0304 contained in its body." -/
def AttemptsTls13 (ch : ClientHello) : Prop := OffersVersion ch Version.tls13

/-- §4.2.7: groups in "supported_groups". -/
def InClientGroups (ch : ClientHello) (g : UInt16) : Prop :=
  ∃ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs ∧ g ∈ gs

/-- §4.2.8: groups for which the client sent a share. -/
def InClientShares (ch : ClientHello) (g : UInt16) : Prop :=
  ∃ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks ∧ ∃ e ∈ ks, e.group = g

/-- §4.2.9: modes in "psk_key_exchange_modes". -/
def OffersPskMode (ch : ClientHello) (m : UInt8) : Prop :=
  ∃ ms, ExtIs ch.exts ExtType.pskKeyExchangeModes pskModesG ms ∧ m ∈ ms

/-- §4.2.3: schemes in "signature_algorithms". -/
def InSigAlgs (es : List Extension) (s : UInt16) : Prop :=
  ∃ ss, ExtIs es ExtType.signatureAlgorithms signatureSchemeListG ss ∧ s ∈ ss

/-- §4.2.3: schemes in "signature_algorithms_cert". -/
def InSigAlgsCert (es : List Extension) (s : UInt16) : Prop :=
  ∃ ss, ExtIs es ExtType.signatureAlgorithmsCert signatureSchemeListG ss ∧ s ∈ ss

/-- §4.2.3: the schemes advertised for signatures in certificates: "The
"signature_algorithms_cert" extension applies to signatures in
certificates"; "If no "signature_algorithms_cert" extension is present, then
the "signature_algorithms" extension also applies to signatures appearing
in certificates." -/
def CertSigAdvertised (es : List Extension) (s : UInt16) : Prop :=
  (HasExt es ExtType.signatureAlgorithmsCert ∧ InSigAlgsCert es s) ∨
  (¬ HasExt es ExtType.signatureAlgorithmsCert ∧ InSigAlgs es s)

/-- RFC 7301 §3.1: protocols in the client's ALPN list. -/
def OffersAlpn (ch : ClientHello) (n : Bytes) : Prop :=
  ∃ ns, ExtIs ch.exts ExtType.alpn protocolNameListG ns ∧ n ∈ ns

/-- §4.2.11: the offered PSKs. -/
def OfferedPsksOf (ch : ClientHello) (o : OfferedPsks) : Prop :=
  ExtIs ch.exts ExtType.preSharedKey offeredPsksG o

/-- RFC 7301: the single protocol in a server ALPN response. -/
def AlpnSelected (es : List Extension) (n : Bytes) : Prop :=
  ExtIs es ExtType.alpn protocolNameListG [n]

/-! ## §4.1.2 Receiving a ClientHello (server) -/

/-- The server's view when a ClientHello arrives. -/
structure ServerHelloCtx where
  recog : Recognition
  /-- After a HelloRetryRequest: the first ClientHello and the
  HelloRetryRequest, when the server kept them. A server answering
  statelessly (§4.2.2) keeps neither. -/
  retry : Option (ClientHello × ServerHello)
  /-- The server sent HelloRetryRequests statelessly, carrying its state in
  the cookie (§4.2.2), so it cannot tell a first ClientHello from a second
  one by its own state. -/
  stateless : Bool
  /-- The hash of each PSK identity the server knows (§4.2.11: "Each PSK
  is associated with a single Hash algorithm"); `none` for identities it
  does not know. -/
  knownPskHash : Bytes → Option HashAlg
  /-- RFC 9001 §8.2: what carries this connection's handshake. -/
  transport : Transport
  /-- RFC 9001 §8.2: the server implements quic_transport_parameters. -/
  quicCapable : Bool

/-- §4.2.8: the order rule: "Each KeyShareEntry value MUST correspond to a
group offered in the "supported_groups" extension and MUST appear in the
same order." -/
def SharesFollowGroups (ks : List KeyShareEntry) (gs : List UInt16) : Prop :=
  (ks.map (·.group)).Sublist gs

/-- §4.1.2 "(optionally) removing any PSKs which are incompatible with the
server's indicated cipher suite": the identities `ids2` of the second
ClientHello are those of the first (`o1`), in order, with only some
removed. `keep[k]` says identity `k` of the first hello stays, and only an
identity `droppable` (incompatible with the HelloRetryRequest's cipher
suite, as the one judging knows it) may go. Every other PSK must stay: the
RFC allows no other change. -/
def PsksKept (droppable : Nat → PskIdentity → Prop) (o1 : OfferedPsks) (keep : List Bool)
    (ids2 : List PskIdentity) : Prop :=
  keep.length = o1.identities.length ∧
  ids2.map (·.identity) = ((o1.identities.zip keep).filter (·.2)).map (·.1.identity) ∧
  ∀ k i, o1.identities[k]? = some i → keep[k]? = some false → droppable k i

/-- §4.1.2: the second ClientHello is "the same ClientHello without
modification, except as follows". Extensions other than "key_share",
"early_data", "cookie", "pre_shared_key" and "padding" keep their bytes and
their order. `droppable` says which PSKs of the first hello may be removed
(`PsksKept`). When every PSK is removed the "pre_shared_key" extension can
no longer be encoded (`identities<7..2^16-1>` needs at least one), so it
goes too. -/
def RetryHelloOk (droppable : Nat → PskIdentity → Prop)
    (ch1 : ClientHello) (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  ch2.legacyVersion = ch1.legacyVersion ∧
  ch2.random = ch1.random ∧
  ch2.legacySessionId = ch1.legacySessionId ∧
  ch2.cipherSuites = ch1.cipherSuites ∧
  ch2.legacyCompressionMethods = ch1.legacyCompressionMethods ∧
  ch2.extensions.isSome ∧
  -- "Removing the early_data extension (Section 4.2.10) if one was present"
  -- and §4.2.10 "A client MUST NOT include the early_data extension in its
  -- followup ClientHello"; "Including a cookie extension if one was
  -- provided"; "Optionally adding, removing, or changing the length of the
  -- padding extension". The remaining extensions line up one to one.
  (let dropPsk := !(ch2.exts.any fun e => e.etype == ExtType.preSharedKey)
   let keep1 := ch1.exts.filter fun e =>
      e.etype != ExtType.padding && e.etype != ExtType.cookie && e.etype != ExtType.earlyData &&
        !(dropPsk && e.etype == ExtType.preSharedKey)
   let keep2 := ch2.exts.filter fun e =>
      e.etype != ExtType.padding && e.etype != ExtType.cookie
   keep1.length = keep2.length ∧
   ∀ p ∈ keep1.zip keep2,
     p.1.etype = p.2.etype ∧
     (if p.1.etype = ExtType.keyShare then
        -- "If a "key_share" extension was supplied in the
        -- HelloRetryRequest, replacing the list of shares with a list
        -- containing a single KeyShareEntry from the indicated group."
        (∀ g, ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
          ∃ e, keyShareCH.Parses p.2.data [e] ∧ e.group = g) ∧
        ((¬ HasExt hrr.exts ExtType.keyShare) → p.2.data = p.1.data)
      else if p.1.etype = ExtType.preSharedKey then
        -- "Updating the "pre_shared_key" extension if present by
        -- recomputing the "obfuscated_ticket_age" and binder values and
        -- (optionally) removing any PSKs which are incompatible with the
        -- server's indicated cipher suite."
        ∃ o1 o2 keep, offeredPsksG.Parses p.1.data o1 ∧ offeredPsksG.Parses p.2.data o2 ∧
          PsksKept droppable o1 keep o2.identities
      else p.2.data = p.1.data)) ∧
  -- The "pre_shared_key" extension goes only when every PSK may go.
  (HasExt ch1.exts ExtType.preSharedKey → ¬ HasExt ch2.exts ExtType.preSharedKey →
    ∀ o1, OfferedPsksOf ch1 o1 → ∀ k i, o1.identities[k]? = some i → droppable k i) ∧
  -- §4.2.2: "When sending the new ClientHello, the client MUST copy the
  -- contents of the extension received in the HelloRetryRequest into a
  -- "cookie" extension in the new ClientHello."
  (∀ c, findExt hrr.exts ExtType.cookie = some c → findExt ch2.exts ExtType.cookie = some c) ∧
  (findExt hrr.exts ExtType.cookie = none → ¬ HasExt ch2.exts ExtType.cookie) ∧
  -- RFC 7685 §3: "The client MUST fill the padding extension completely
  -- with zero bytes".
  (∀ e ∈ ch2.exts, e.etype = ExtType.padding → PaddingBody e.data)

/-- RFC 6066 §3: a literal IPv4 address (four dotted decimal numbers, each
at most 255) or IPv6 address (any text containing ':', which never occurs
in a DNS hostname). -/
def IsIpLiteral (name : Bytes) : Prop :=
  (0x3A : UInt8) ∈ name ∨
  (∃ a b c d : List UInt8,
    name = a ++ [0x2E] ++ b ++ [0x2E] ++ c ++ [0x2E] ++ d ∧
    ∀ part ∈ [a, b, c, d], part ≠ [] ∧ (∀ x ∈ part, 0x30 ≤ x ∧ x ≤ 0x39) ∧
      (part.foldl (fun acc x => acc * 10 + (x.toNat - 0x30)) 0) ≤ 255)

/-- RFC 6066 §3: HostName is an ASCII DNS hostname without a trailing
dot, rather than arbitrary ASCII text or an address literal. DNS labels
contain letters, digits and interior hyphens (RFC 1034 §3.5, RFC 1123 §2.1). -/
def DnsHostName (name : Bytes) : Prop :=
  let alnum := fun b : UInt8 =>
    (0x30 ≤ b ∧ b ≤ 0x39) ∨ (0x41 ≤ b ∧ b ≤ 0x5A) ∨ (0x61 ≤ b ∧ b ≤ 0x7A)
  ¬ IsIpLiteral name ∧ name.length ≤ 253 ∧
  ∃ labels : List Bytes, labels ≠ [] ∧ name = List.intercalate [0x2E] labels ∧
    ∀ label ∈ labels, 1 ≤ label.length ∧ label.length ≤ 63 ∧
      (∀ b ∈ label, alnum b ∨ b = 0x2D) ∧
      (∃ b, label.head? = some b ∧ alnum b) ∧
      (∃ b, label.getLast? = some b ∧ alnum b)

/-- §4.1.2 and the sections it points to: rules for a server receiving a
ClientHello.

Two fields of a TLS 1.3 ClientHello are fixed by the RFC but are not
receiver checks here. `legacy_version` "MUST be set to 0x0303", but §4.2.1
says "If this extension is present in the ClientHello, servers MUST NOT use
the ClientHello.legacy_version value for version negotiation", so the only
rule on it is Appendix D.5's (0x0300). Offer lists (cipher suites, groups,
signature schemes, versions, PSK modes) may hold values the server does not
know; §3.5, §4.1.2, §4.2.1 and §9.3 make the server ignore those, and the
list order rules (SHA-1 schemes last, shares in group order) are sender
rules, except where §4.2.8 explicitly lets the server check. -/
inductive ClientHelloFault (ctx : ServerHelloCtx) (ch : ClientHello) :
    Strength → UInt8 → Prop where
  /-- Appendix D.5: "Any endpoint receiving a Hello message with
  ClientHello.legacy_version or ServerHello.legacy_version set to 0x0300
  MUST abort the handshake with a "protocol_version" alert." -/
  | legacySsl3 :
      ch.legacyVersion = Version.ssl30 →
      ClientHelloFault ctx ch .must Alert.protocolVersion
  /-- §4.2.1, §4.1.2, Appendix D.2: without "supported_versions" listing
  0x0304 the client is not offering TLS 1.3 (§4.1.2: TLS 1.3 servers "only
  attempt to negotiate TLS 1.3 if the "supported_versions" extension is
  present"; §4.2.1: "Servers MUST only select a version of TLS present in
  that extension"), and a TLS 1.3-only server has no version to offer:
  "protocol_version: The protocol version the peer has attempted to
  negotiate is recognized but not supported" (§6.2; Appendix D.2). -/
  | noTls13 :
      ¬ AttemptsTls13 ch →
      ClientHelloFault ctx ch .must Alert.protocolVersion
  /-- §4.1.2 `Extension extensions<8..2^16-1>` for a TLS 1.3 ClientHello:
  an out-of-range length (§6: decode_error). -/
  | extensionsTooShort :
      AttemptsTls13 ch → (extBlockBytes ch.exts).length < 8 →
      ClientHelloFault ctx ch .must Alert.decodeError
  /-- §4.1.2: "If a TLS 1.3 ClientHello is received with any other value
  in this field, the server MUST abort the handshake with an
  "illegal_parameter" alert." -/
  | compression :
      AttemptsTls13 ch → ch.legacyCompressionMethods ≠ [0] →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /-- §4.2: rules on the extension block. -/
  | block {s a} :
      ExtBlockFault ctx.recog .ch none ch.exts s a →
      ClientHelloFault ctx ch s a
  /-- §4.2.11: "Servers MUST check that it is the last extension and
  otherwise fail the handshake with an "illegal_parameter" alert." -/
  | pskNotLast :
      HasExt ch.exts ExtType.preSharedKey →
      (ch.exts.getLast?.map (·.etype)) ≠ some ExtType.preSharedKey →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /-- §4.2.9: "If clients offer "pre_shared_key" without a
  "psk_key_exchange_modes" extension, servers MUST abort the handshake."
  No alert is named; §6.2 describes "missing_extension". -/
  | pskWithoutModes (a : UInt8) :
      HasExt ch.exts ExtType.preSharedKey → ¬ HasExt ch.exts ExtType.pskKeyExchangeModes →
      ClientHelloFault ctx ch .must a
  /-- §9.2: "If not containing a "pre_shared_key" extension, it MUST
  contain both a "signature_algorithms" extension and a "supported_groups"
  extension." ... "Servers receiving a ClientHello which does not conform
  to these requirements MUST abort the handshake with a
  "missing_extension" alert." -/
  | missingSigOrGroups :
      AttemptsTls13 ch → ¬ HasExt ch.exts ExtType.preSharedKey →
      (¬ HasExt ch.exts ExtType.signatureAlgorithms ∨
        ¬ HasExt ch.exts ExtType.supportedGroups) →
      ClientHelloFault ctx ch .must Alert.missingExtension
  /-- §9.2: "If containing a "supported_groups" extension, it MUST also
  contain a "key_share" extension, and vice versa." -/
  | groupsSharesMismatch :
      AttemptsTls13 ch →
      (HasExt ch.exts ExtType.supportedGroups ↔ ¬ HasExt ch.exts ExtType.keyShare) →
      ClientHelloFault ctx ch .must Alert.missingExtension
  /-- §4.2.10: a client sending early data "MUST supply both the
  "pre_shared_key" and "early_data" extensions". The hello lacks an
  extension mandatory for what it negotiates (§6.2 "missing_extension"),
  and is semantically invalid (§6 "illegal_parameter"). -/
  | earlyDataWithoutPsk (a : UInt8) :
      HasExt ch.exts ExtType.earlyData → ¬ HasExt ch.exts ExtType.preSharedKey →
      (a = Alert.missingExtension ∨ a = Alert.illegalParameter) →
      ClientHelloFault ctx ch .must a
  /-- RFC 9001 §8.2: "If the quic_transport_parameters extension is absent,
  the endpoint MUST close the connection with an error of type 0x016d
  (equivalent to a fatal TLS missing_extension alert" for a handshake
  carried by QUIC. -/
  | quicParametersMissing :
      ctx.transport = .quic → ¬ HasExt ch.exts ExtType.quicTransportParameters →
      ClientHelloFault ctx ch .must Alert.missingExtension
  /-- RFC 9001 §8.2: "A fatal unsupported_extension alert MUST be sent by
  an implementation that supports this extension if the extension is
  received when the transport is not QUIC." -/
  | quicParametersOnStream :
      ctx.transport = .stream → ctx.quicCapable = true →
      HasExt ch.exts ExtType.quicTransportParameters →
      ClientHelloFault ctx ch .must Alert.unsupportedExtension
  /-- §4.2.8: "Clients MUST NOT offer multiple KeyShareEntry values for
  the same group. Clients MUST NOT offer any KeyShareEntry values for
  groups not listed in the client's "supported_groups" extension." and the
  order rule. "Servers MAY check for violations of these rules and abort
  the handshake with an "illegal_parameter" alert if one is violated." -/
  | shareRules (ks : List KeyShareEntry) (gs : List UInt16) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks →
      ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs →
      (¬ (ks.map (·.group)).Nodup ∨ ¬ SharesFollowGroups ks gs) →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /-- §4.2.8 (same "MAY check"), when "supported_groups" is absent: every
  share is for a group not listed. -/
  | sharesWithoutGroups (ks : List KeyShareEntry) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks → ks ≠ [] →
      ¬ HasExt ch.exts ExtType.supportedGroups →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /-- §4.2.8.1 "Peers MUST validate each other's public key Y by ensuring
  that 1 < Y < p-1", §4.2.8.2 "peers MUST validate each other's public
  value Q by ensuring that the point is a valid point on the elliptic
  curve", and the X25519/X448 lengths; §6 gives "a DHE share of p - 1" as
  its example of "illegal_parameter". A server uses only the share of the
  group it selects, and which group that is is its choice (§4.2.8), so
  here, where that choice is not yet made, rejecting an invalid share is
  allowed. That the server never uses an invalid share, and so must abort
  when every choice open to it would, is stated by `ServerHelloOk`
  (`ClientShareValid`) and `ServerAbort.invalidShare`. `ShareValid` holds
  of any value for a group outside §4.2.7, so this fires only for groups
  the RFC defines. -/
  | invalidShare (ks : List KeyShareEntry) (e : KeyShareEntry) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks → e ∈ ks →
      ¬ ShareValid e.group e.keyExchange →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /-- §4.2.11: binders are "one for each value in the identities list";
  a count mismatch is semantically invalid (§6). -/
  | binderCount (o : OfferedPsks) :
      OfferedPsksOf ch o → o.binders.length ≠ o.identities.length →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /-- §4.2.2: "Clients MUST NOT use cookies in their initial ClientHello in
  subsequent connections." A server that sent no HelloRetryRequest on this
  connection and keeps state sees a cookie it never issued. -/
  | unrequestedCookie :
      ctx.retry = none → ctx.stateless = false → HasExt ch.exts ExtType.cookie →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /-- §4.1.2: the second ClientHello must be the first one with only the
  listed changes; a server holding both sees any other change as a
  semantically invalid message (§6). The server can tell a removed PSK
  was compatible with its cipher suite only for an identity it knows, so
  from its view any other identity may have been removed. -/
  | badRetry (ch1 : ClientHello) (hrr : ServerHello) :
      ctx.retry = some (ch1, hrr) →
      ¬ RetryHelloOk
          (fun _ i => ∀ h, ctx.knownPskHash i.identity = some h →
            suiteHash hrr.cipherSuite ≠ some h)
          ch1 hrr ch →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /-- RFC 6066 §3: "The ServerNameList MUST NOT contain more than one name
  of the same name_type." Semantically invalid (§6). -/
  | duplicateNameType (ns : List ServerName) :
      ExtIs ch.exts ExtType.serverName serverNameListG ns →
      ¬ (ns.map (·.nameType)).Nodup →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /-- RFC 6066 §3: "Literal IPv4 and IPv6 addresses are not permitted in
  "HostName""; a HostName is an ASCII DNS hostname with no trailing dot.
  A malformed name is distinct from a valid name that is not configured
  on the server. RFC 6066 explicitly permits treating names as opaque
  data for the application, so this is an optional receiver check. -/
  | badHostName (ns : List ServerName) (n : ServerName) :
      ExtIs ch.exts ExtType.serverName serverNameListG ns → n ∈ ns →
      n.nameType = hostNameType →
      ¬ DnsHostName n.name →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /-- RFC 7685 §3: "The client MUST fill the padding extension completely
  with zero bytes". A server that recognizes "padding" sees a non-zero
  byte as a semantically invalid field (§6). -/
  | paddingNotZero (e : Extension) :
      e ∈ ch.exts → e.etype = ExtType.padding → ctx.recog.recognized e.etype →
      ¬ PaddingBody e.data →
      ClientHelloFault ctx ch .must Alert.illegalParameter

/-- A server receiving the bytes of a ClientHello body. -/
def ServerReceivesClientHello (ctx : ServerHelloCtx) (b : Bytes) :
    Outcome ClientHello → Prop :=
  Receive clientHelloG.Parses (ClientHelloFault ctx) b

/-! ## §4.1.3, §4.1.4 Receiving a ServerHello or HelloRetryRequest (client) -/

/-- The client's view when a server_hello message arrives. -/
structure ClientHelloCtx where
  recog : Recognition
  /-- The ClientHello this message answers. -/
  sent : ClientHello
  /-- The HelloRetryRequest received earlier on this connection, if any;
  then `sent` is the second ClientHello. -/
  retry : Option ServerHello
  /-- The hash associated with each offered PSK, in identity order
  (§4.2.11: "Each PSK is associated with a single Hash algorithm"). -/
  pskHashes : List HashAlg

/-- §4.2.1: the version a server selects. -/
def SelectedVersion (sh : ServerHello) (v : UInt16) : Prop :=
  ExtIs sh.exts ExtType.supportedVersions supportedVersionsSH v

/-- Rules shared by the ServerHello and the HelloRetryRequest: §4.1.4
"Upon receipt of a HelloRetryRequest, the client MUST check the
legacy_version, legacy_session_id_echo, cipher_suite, and
legacy_compression_method as specified in Section 4.1.3". -/
inductive HelloCommonFault (ctx : ClientHelloCtx) (sh : ServerHello) :
    Strength → UInt8 → Prop where
  /-- Appendix D.5 (legacy_version 0x0300). -/
  | legacySsl3 :
      sh.legacyVersion = Version.ssl30 →
      HelloCommonFault ctx sh .must Alert.protocolVersion
  /-- §4.1.3: "A client which receives a legacy_session_id_echo field that
  does not match what it sent in the ClientHello MUST abort the handshake
  with an "illegal_parameter" alert." -/
  | sessionIdEcho :
      sh.legacySessionIdEcho ≠ ctx.sent.legacySessionId →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /-- §4.1.3: "A client which receives a cipher suite that was not offered
  MUST abort the handshake with an "illegal_parameter" alert." -/
  | suiteNotOffered :
      sh.cipherSuite ∉ ctx.sent.cipherSuites →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /-- Appendix B.4: "cipher suites for TLS 1.2 and lower cannot be used
  with TLS 1.3". A TLS 1.3 hello naming one is semantically invalid (§6). -/
  | suiteNotTls13 :
      HasExt sh.exts ExtType.supportedVersions → suiteHash sh.cipherSuite = none →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /-- §4.1.3: "legacy_compression_method: A single byte which MUST have
  the value 0." Semantically invalid otherwise (§6). -/
  | compression :
      sh.legacyCompressionMethod ≠ 0 →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /-- §4.2.1: "If the "supported_versions" extension in the ServerHello
  contains a version not offered by the client or contains a version prior
  to TLS 1.3, the client MUST abort the handshake with an
  "illegal_parameter" alert." -/
  | badSelectedVersion (v : UInt16) :
      SelectedVersion sh v → (¬ OffersVersion ctx.sent v ∨ v.toNat < Version.tls13.toNat) →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /-- §4.1.3 `Extension extensions<6..2^16-1>` for a TLS 1.3 ServerHello
  (out-of-range length, §6). -/
  | extensionsTooShort :
      HasExt sh.exts ExtType.supportedVersions → (extBlockBytes sh.exts).length < 6 →
      HelloCommonFault ctx sh .must Alert.decodeError
  /-- RFC 8701 §3.1: the client "MUST fail the connection if a GREASE value
  appears in ... The "version" value in a ServerHello or
  HelloRetryRequest". In TLS 1.3 that value is the selected_version
  (§4.2.1: the client "MUST ignore the ServerHello.legacy_version value").
  A client may offer GREASE versions (§3.1), so `badSelectedVersion` does
  not cover them. No alert is named. -/
  | greaseVersion (v : UInt16) (a : UInt8) :
      SelectedVersion sh v → IsGrease v →
      HelloCommonFault ctx sh .must a

/-- §4.1.4: rules for a client receiving a HelloRetryRequest. -/
inductive RetryFault (ctx : ClientHelloCtx) (hrr : ServerHello) :
    Strength → UInt8 → Prop where
  | common {s a} : HelloCommonFault ctx hrr s a → RetryFault ctx hrr s a
  /-- §4.1.4: "If a client receives a second HelloRetryRequest in the same
  connection (i.e., where the ClientHello was itself in response to a
  HelloRetryRequest), it MUST abort the handshake with an
  "unexpected_message" alert." -/
  | second :
      ctx.retry.isSome →
      RetryFault ctx hrr .must Alert.unexpectedMessage
  /-- §4.1.4: "The server's extensions MUST contain "supported_versions"."
  Missing, the hello lacks a mandatory extension (§6.2
  "missing_extension"); it also reads as a ServerHello for TLS 1.2 or
  older, which a TLS 1.3-only client rejects with "protocol_version"
  (Appendix D.1). -/
  | noSupportedVersions (a : UInt8) :
      ¬ HasExt hrr.exts ExtType.supportedVersions →
      (a = Alert.missingExtension ∨ a = Alert.protocolVersion) →
      RetryFault ctx hrr .must a
  | block {s a} :
      ExtBlockFault ctx.recog .hrr (some (extTypes ctx.sent.exts)) hrr.exts s a →
      RetryFault ctx hrr s a
  /-- §4.1.4: "Clients MUST abort the handshake with an "illegal_parameter"
  alert if the HelloRetryRequest would not result in any change in the
  ClientHello." The HelloRetryRequest extensions that change the
  ClientHello are "key_share" (new share) and "cookie" (§4.1.2 list);
  "supported_versions" changes nothing. -/
  | noChange :
      ¬ HasExt hrr.exts ExtType.keyShare → ¬ HasExt hrr.exts ExtType.cookie →
      ¬ HasExt ctx.sent.exts ExtType.earlyData →
      ¬ HasExt ctx.sent.exts ExtType.preSharedKey →
      RetryFault ctx hrr .must Alert.illegalParameter
  /-- §4.2.8: "the client MUST verify that (1) the selected_group field
  corresponds to a group which was provided in the "supported_groups"
  extension in the original ClientHello and (2) the selected_group field
  does not correspond to a group which was provided in the "key_share"
  extension in the original ClientHello. If either of these checks fails,
  then the client MUST abort the handshake with an "illegal_parameter"
  alert." -/
  | badSelectedGroup (g : UInt16) :
      ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
      (¬ InClientGroups ctx.sent g ∨ InClientShares ctx.sent g) →
      RetryFault ctx hrr .must Alert.illegalParameter
  /-- RFC 8701 §3.1: "Clients MUST reject GREASE values when negotiated by
  the server." A client may list GREASE groups in "supported_groups" without
  a share (§3.1), so `badSelectedGroup` does not cover a GREASE
  selected_group. No alert is named. -/
  | greaseGroup (g : UInt16) (a : UInt8) :
      ExtIs hrr.exts ExtType.keyShare keyShareHRR g → IsGrease g →
      RetryFault ctx hrr .must a

/-- §4.1.3: rules for a client receiving a ServerHello (Random not the
HelloRetryRequest value). -/
inductive ServerHelloFault (ctx : ClientHelloCtx) (sh : ServerHello) :
    Strength → UInt8 → Prop where
  | common {s a} : HelloCommonFault ctx sh s a → ServerHelloFault ctx sh s a
  /-- §4.2.1, Appendix D.1: without "supported_versions" the ServerHello
  selects TLS 1.2 or older ("A server which negotiates a version of TLS
  prior to TLS 1.3 ... MUST NOT send the "supported_versions" extension"),
  and "If the version chosen by the server is not supported by the client
  (or is not acceptable), the client MUST abort the handshake with a
  "protocol_version" alert." -/
  | olderVersion :
      ¬ HasExt sh.exts ExtType.supportedVersions →
      ServerHelloFault ctx sh .must Alert.protocolVersion
  /-- §4.1.3: "TLS 1.3 clients receiving a ServerHello indicating TLS 1.2
  or below MUST check that the last 8 bytes are not equal to either of
  these values. ... If a match is found, the client MUST abort the
  handshake with an "illegal_parameter" alert." -/
  | downgradeSentinel :
      ¬ HasExt sh.exts ExtType.supportedVersions →
      (sh.random.drop 24 = downgradeTls12 ∨ sh.random.drop 24 = downgradeTls11) →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  | block {s a} :
      ExtBlockFault ctx.recog .sh (some (extTypes ctx.sent.exts)) sh.exts s a →
      ServerHelloFault ctx sh s a
  /-- §4.1.4: "The value of selected_version in the HelloRetryRequest
  "supported_versions" extension MUST be retained in the ServerHello, and
  a client MUST abort the handshake with an "illegal_parameter" alert if
  the value changes." -/
  | versionChanged (hrr : ServerHello) (v w : UInt16) :
      ctx.retry = some hrr → SelectedVersion hrr v → SelectedVersion sh w → v ≠ w →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /-- §4.1.4: "clients MUST check that the cipher suite supplied in the
  ServerHello is the same as that in the HelloRetryRequest and otherwise
  abort the handshake with an "illegal_parameter" alert." -/
  | suiteChanged (hrr : ServerHello) :
      ctx.retry = some hrr → sh.cipherSuite ≠ hrr.cipherSuite →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /-- §4.2.8: "If using (EC)DHE key establishment and a HelloRetryRequest
  containing a "key_share" extension was received by the client, the
  client MUST verify that the selected NamedGroup in the ServerHello is the
  same as that in the HelloRetryRequest. If this check fails, the client
  MUST abort the handshake with an "illegal_parameter" alert." -/
  | groupChanged (hrr : ServerHello) (g : UInt16) (e : KeyShareEntry) :
      ctx.retry = some hrr → ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
      ExtIs sh.exts ExtType.keyShare keyShareSH e → e.group ≠ g →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /-- §4.1.3: TLS 1.3 ServerHellos "contain either the "pre_shared_key"
  extension or the "key_share" extension, or both". Without either the
  hello lacks an extension mandatory for any key exchange (§6.2
  "missing_extension"). -/
  | noKeyExchange :
      HasExt sh.exts ExtType.supportedVersions →
      ¬ HasExt sh.exts ExtType.keyShare → ¬ HasExt sh.exts ExtType.preSharedKey →
      ServerHelloFault ctx sh .must Alert.missingExtension
  /-- §4.2.8: the server share "MUST be in the same group as the
  KeyShareEntry value offered by the client that the server has selected";
  a share for a group the client sent no share for is semantically invalid
  (§6). -/
  | shareNotOffered (e : KeyShareEntry) :
      ExtIs sh.exts ExtType.keyShare keyShareSH e → ¬ InClientShares ctx.sent e.group →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /-- §4.2.8.1, §4.2.8.2: "Peers MUST validate each other's public key";
  §6 gives "a DHE share of p - 1" as its example of "illegal_parameter". -/
  | invalidShare (e : KeyShareEntry) :
      ExtIs sh.exts ExtType.keyShare keyShareSH e → ¬ ShareValid e.group e.keyExchange →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /-- §4.2.11: "Clients MUST verify that the server's selected_identity is
  within the range supplied by the client, that the server selected a
  cipher suite indicating a Hash associated with the PSK, and that a server
  "key_share" extension is present if required by the ClientHello
  "psk_key_exchange_modes" extension. If these values are not consistent,
  the client MUST abort the handshake with an "illegal_parameter" alert." -/
  | pskIndex (i : UInt16) :
      ExtIs sh.exts ExtType.preSharedKey preSharedKeySH i →
      (∀ o, OfferedPsksOf ctx.sent o → o.identities.length ≤ i.toNat) →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  | pskHash (i : UInt16) (h : HashAlg) :
      ExtIs sh.exts ExtType.preSharedKey preSharedKeySH i →
      ctx.pskHashes[i.toNat]? = some h → suiteHash sh.cipherSuite ≠ some h →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  | pskNeedsShare :
      HasExt sh.exts ExtType.preSharedKey → ¬ HasExt sh.exts ExtType.keyShare →
      ¬ OffersPskMode ctx.sent PskMode.pskKe →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /-- §4.2.9: "psk_ke: PSK-only key establishment. In this mode, the server
  MUST NOT supply a "key_share" value." A share with a PSK when the client
  listed only psk_ke is semantically invalid (§6). -/
  | pskShareNotAllowed :
      HasExt sh.exts ExtType.preSharedKey → HasExt sh.exts ExtType.keyShare →
      ¬ OffersPskMode ctx.sent PskMode.pskDheKe →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /-- RFC 8701 §3.1: "Clients MUST reject GREASE values when negotiated by
  the server." A client may send a share for a GREASE group with any
  key_exchange (§3.1), so neither `shareNotOffered` nor `invalidShare`
  covers a server share in a GREASE group. No alert is named. -/
  | greaseGroup (e : KeyShareEntry) (a : UInt8) :
      ExtIs sh.exts ExtType.keyShare keyShareSH e → IsGrease e.group →
      ServerHelloFault ctx sh .must a

/-- §4.2.1: version negotiation is checked before the rest of ServerHello.
Parsing its outer structure is necessary to locate the extension. The
downgrade sentinel check still applies to older-version responses (§4.1.3). -/
inductive HelloVersionFault (ctx : ClientHelloCtx) (sh : ServerHello) :
    Strength → UInt8 → Prop where
  | malformed (d : Bytes) :
      findExt sh.exts ExtType.supportedVersions = some d →
      ¬ supportedVersionsSH.Valid d → HelloVersionFault ctx sh .must Alert.decodeError
  | selected (v : UInt16) :
      SelectedVersion sh v → (¬ OffersVersion ctx.sent v ∨ v.toNat < Version.tls13.toNat) →
      HelloVersionFault ctx sh .must Alert.illegalParameter
  | absent :
      ¬ HasExt sh.exts ExtType.supportedVersions →
      HelloVersionFault ctx sh .must Alert.protocolVersion
  | retryAbsent :
      sh.IsRetry → ¬ HasExt sh.exts ExtType.supportedVersions →
      HelloVersionFault ctx sh .must Alert.missingExtension
  | downgrade :
      ¬ HasExt sh.exts ExtType.supportedVersions → ¬ sh.IsRetry →
      (sh.random.drop 24 = downgradeTls12 ∨ sh.random.drop 24 = downgradeTls11) →
      HelloVersionFault ctx sh .must Alert.illegalParameter
  /-- Appendix D.5 explicitly rejects the SSL 3.0 hello value. -/
  | ssl3 : sh.legacyVersion = Version.ssl30 → HelloVersionFault ctx sh .must Alert.protocolVersion
  /-- RFC 8701 §3.1, as `HelloCommonFault.greaseVersion`. -/
  | grease (v : UInt16) (a : UInt8) :
      SelectedVersion sh v → IsGrease v → HelloVersionFault ctx sh .must a

/-- A client receiving the bytes of a server_hello body: §4.1.3 "Upon
receiving a message with type server_hello, implementations MUST first
examine the Random value and, if it matches this value, process it as
described in Section 4.1.4". -/
def ClientReceivesServerHello (ctx : ClientHelloCtx) (b : Bytes) :
    Outcome ServerHello → Prop :=
  Receive serverHelloG.Parses
    (fun sh s a => HelloVersionFault ctx sh s a ∨
      ((∀ error, ¬ HelloVersionFault ctx sh .must error) ∧
        ((sh.IsRetry ∧ RetryFault ctx sh s a) ∨
         (¬ sh.IsRetry ∧ ServerHelloFault ctx sh s a)))) b

/-! ## §4.3.1 Receiving EncryptedExtensions (client) -/

/-- The client's view after the ServerHello. -/
structure ClientEeCtx where
  recog : Recognition
  sent : ClientHello
  serverHello : ServerHello
  /-- RFC 9001 §8.2: what carries this connection's handshake. -/
  transport : Transport
  /-- RFC 9001 §8.2: the client implements quic_transport_parameters. -/
  quicCapable : Bool

/-- §4.3.1: "The client MUST check EncryptedExtensions for the presence of
any forbidden extensions and if any are found MUST abort the handshake with
an "illegal_parameter" alert." -/
inductive EncryptedExtensionsFault (ctx : ClientEeCtx) (es : List Extension) :
    Strength → UInt8 → Prop where
  /-- §4.4.2 and RFC 7250 §4.2: a selected certificate type was offered,
  and OpenPGP is forbidden in TLS 1.3. -/
  | certificateType (ext : UInt16) (t : UInt8) :
      (ext = ExtType.clientCertificateType ∨ ext = ExtType.serverCertificateType) →
      ExtIs es ext certificateTypeG t →
      (t = CertificateType.openPgp ∨
        ¬ ∃ ts, ExtIs ctx.sent.exts ext certificateTypesG ts ∧ t ∈ ts) →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  | block {s a} :
      ExtBlockFault ctx.recog .ee (some (extTypes ctx.sent.exts)) es s a →
      EncryptedExtensionsFault ctx es s a
  /-- §4.3.1, unconditionally: "The client MUST check EncryptedExtensions
  for the presence of any forbidden extensions and if any are found MUST
  abort the handshake with an "illegal_parameter" alert." The forbidden
  extensions are those the §4.2 table lists but not for EncryptedExtensions.
  This holds whether or not the client recognizes the type or sent it. -/
  | forbidden (e : Extension) :
      e ∈ es → InTable e.etype → ¬ AllowedIn .ee e.etype →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /-- §4.2.11: "If the server supplies an "early_data" extension, the
  client MUST verify that the server's selected_identity is 0. If any other
  value is returned, the client MUST abort the handshake with an
  "illegal_parameter" alert." -/
  | earlyDataIdentity (i : UInt16) :
      HasExt es ExtType.earlyData →
      ExtIs ctx.serverHello.exts ExtType.preSharedKey preSharedKeySH i → i ≠ 0 →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /-- §4.2.10: "In order to accept early data, the server MUST have
  accepted a PSK cipher suite and selected the first key offered".
  Accepting early data without a PSK is semantically invalid (§6). -/
  | earlyDataWithoutPsk :
      HasExt es ExtType.earlyData → ¬ HasExt ctx.serverHello.exts ExtType.preSharedKey →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /-- RFC 7301 §3.1: the server's list "MUST contain exactly one
  ProtocolName", and §3.2: the server "will only select a protocol if the
  client supports it". Otherwise semantically invalid (§6). -/
  | alpnCount (ns : List Bytes) :
      ExtIs es ExtType.alpn protocolNameListG ns → ns.length ≠ 1 →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  | alpnNotOffered (n : Bytes) :
      AlpnSelected es n → ¬ OffersAlpn ctx.sent n →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /-- RFC 8701 §3.1: "Clients MUST reject GREASE values when negotiated by
  the server." A client may offer GREASE ALPN identifiers (§3.1), so
  `alpnNotOffered` does not cover them. No alert is named. -/
  | greaseAlpn (n : Bytes) (a : UInt8) :
      AlpnSelected es n → IsGreaseAlpn n →
      EncryptedExtensionsFault ctx es .must a
  /-- RFC 9001 §8.2: endpoints "that receive ClientHello or
  EncryptedExtensions messages without the quic_transport_parameters
  extension MUST close the connection with an error of type 0x016d
  (equivalent to a fatal TLS missing_extension alert". -/
  | quicParametersMissing :
      ctx.transport = .quic → ¬ HasExt es ExtType.quicTransportParameters →
      EncryptedExtensionsFault ctx es .must Alert.missingExtension
  /-- RFC 9001 §8.2: "A fatal unsupported_extension alert MUST be sent by
  an implementation that supports this extension if the extension is
  received when the transport is not QUIC." -/
  | quicParametersOnStream :
      ctx.transport = .stream → ctx.quicCapable = true →
      HasExt es ExtType.quicTransportParameters →
      EncryptedExtensionsFault ctx es .must Alert.unsupportedExtension

def ClientReceivesEncryptedExtensions (ctx : ClientEeCtx) (b : Bytes) :
    Outcome (List Extension) → Prop :=
  Receive encryptedExtensionsG.Parses (EncryptedExtensionsFault ctx) b

/-! ## §4.3.2, §4.6.2 Receiving a CertificateRequest (client) -/

/-- Main handshake or post-handshake (§4.6.2). -/
inductive Phase where
  | main
  | post

structure ClientCrCtx where
  recog : Recognition
  sent : ClientHello
  phase : Phase
  /-- The server authenticated with a PSK in the main handshake. -/
  pskAuth : Bool
  /-- certificate_request_context values of earlier CertificateRequests on
  this connection. -/
  earlierContexts : List Bytes

/-- id-ce-extKeyUsage 2.5.29.37 (RFC 5280), OID contents. -/
def oidExtKeyUsage : Bytes := [0x55, 0x1D, 0x25]
/-- anyExtendedKeyUsage 2.5.29.37.0 (RFC 5280) as a DER OBJECT IDENTIFIER. -/
def derAnyExtendedKeyUsage : Bytes := [0x06, 0x04, 0x55, 0x1D, 0x25, 0x00]

/-- A DER TLV with a definite length in the minimal form (X.690 §8.1.3,
§10.1). -/
def derTlv (tag : UInt8) (contents : Bytes) : Bytes :=
  let n := contents.length
  if n < 128 then [tag, UInt8.ofNat n] ++ contents
  else
    let w := (Nat.log2 n) / 8 + 1
    [tag, UInt8.ofNat (0x80 + w)] ++ be w n ++ contents

/-- §4.2.5 and X.690 §8.19: DER OBJECT IDENTIFIER contents consist of
minimal, terminated base-128 subidentifiers. The first subidentifier
combines the first two arcs. -/
def OidContentsValid (contents : Bytes) : Prop :=
  ∃ parts : List Bytes, parts ≠ [] ∧ parts.flatten = contents ∧
    ∀ p ∈ parts, ∃ init last, p = init ++ [last] ∧ last.toNat < 128 ∧
      (∀ b ∈ init, 128 ≤ b.toNat) ∧ p.head? ≠ some 0x80

/-- §4.2.5: the field is a DER OBJECT IDENTIFIER, including its tag and
length. Bare contents are not a DER encoding. -/
def OidIs (field : Bytes) (contents : Bytes) : Prop :=
  OidContentsValid contents ∧ field = derTlv 0x06 contents

/-- §4.2.5: a complete DER object identifier. -/
def DerOid (field : Bytes) : Prop := ∃ contents, OidIs field contents

/-- §4.2.5: the Extended Key Usage filter values: a DER
`SEQUENCE OF KeyPurposeId` (RFC 5280 §4.2.1.12) listing `oids`, each a DER
OBJECT IDENTIFIER. -/
def EkuValues (values : Bytes) (oids : List Bytes) : Prop :=
  oids ≠ [] ∧ (∀ oid ∈ oids, DerOid oid) ∧
    values = derTlv 0x30 (oids.flatMap id)

/-- §4.2.3: the digest algorithms of TLS signature schemes. -/
inductive SignatureHash where
  | sha1 | sha256 | sha384 | sha512
  deriving DecidableEq

/-- §4.2.3: digest output lengths fix the RSASSA-PSS salt length. -/
def SignatureHash.length : SignatureHash → Nat
  | .sha1 => 20
  | .sha256 => 32
  | .sha384 => 48
  | .sha512 => 64

/-- §4.2.3: RSA key OID constraints, ECDSA curve constraints, and pure
EdDSA are part of the signature scheme, not implementation choices. -/
inductive SignatureParameters where
  | pkcs1 (hash : SignatureHash)
  | pss (hash : SignatureHash) (pssKeyOid : Bool)
  | ecdsa (hash : SignatureHash) (curve : Option UInt16)
  | ed25519 | ed448

/-- §4.2.3: parameters for every signature scheme allocated here. -/
def signatureParameters (s : UInt16) : Option SignatureParameters :=
  if s = Sig.rsaPkcs1Sha1 then some (.pkcs1 .sha1)
  else if s = Sig.rsaPkcs1Sha256 then some (.pkcs1 .sha256)
  else if s = Sig.rsaPkcs1Sha384 then some (.pkcs1 .sha384)
  else if s = Sig.rsaPkcs1Sha512 then some (.pkcs1 .sha512)
  else if s = Sig.rsaPssRsaeSha256 then some (.pss .sha256 false)
  else if s = Sig.rsaPssRsaeSha384 then some (.pss .sha384 false)
  else if s = Sig.rsaPssRsaeSha512 then some (.pss .sha512 false)
  else if s = Sig.rsaPssPssSha256 then some (.pss .sha256 true)
  else if s = Sig.rsaPssPssSha384 then some (.pss .sha384 true)
  else if s = Sig.rsaPssPssSha512 then some (.pss .sha512 true)
  else if s = Sig.ecdsaSha1 then some (.ecdsa .sha1 none)
  else if s = Sig.ecdsaSecp256r1Sha256 then some (.ecdsa .sha256 (some Group.secp256r1))
  else if s = Sig.ecdsaSecp384r1Sha384 then some (.ecdsa .sha384 (some Group.secp384r1))
  else if s = Sig.ecdsaSecp521r1Sha512 then some (.ecdsa .sha512 (some Group.secp521r1))
  else if s = Sig.ed25519 then some .ed25519
  else if s = Sig.ed448 then some .ed448
  else none

/-- §4.2.3 and X.690: a positive, minimally encoded DER INTEGER. -/
def DerPositiveInteger (b : Bytes) : Prop :=
  b ≠ [] ∧ beNat b > 0 ∧ (∀ first, b.head? = some first → first.toNat < 128) ∧
    (b.head? = some 0 → ∃ next, b[1]? = some next ∧ 128 ≤ next.toNat)

/-- §4.2.3: ECDSA signatures are DER ECDSA-Sig-Value sequences. -/
def EcdsaSignatureDer (sig : Bytes) : Prop :=
  ∃ r s, DerPositiveInteger r ∧ DerPositiveInteger s ∧
    sig = derTlv 0x30 (derTlv 0x02 r ++ derTlv 0x02 s)

/-- §4.2.3: primitive signature verification, taking the key OID, curve,
digest, MGF1 digest and salt length explicitly. The EdDSA primitives are
the pure variants from RFC 8032. Their mathematical internals are external
to TLS, just as Hash and AEAD internals are. -/
structure SignaturePrimitives where
  pkcs1 : Bytes → SignatureHash → Bytes → Bytes → Prop
  pss : Bytes → Bool → SignatureHash → SignatureHash → Nat → Bytes → Bytes → Prop
  ecdsa : Bytes → Option UInt16 → SignatureHash → Bytes → Bytes → Prop
  pureEd25519 : Bytes → Bytes → Bytes → Prop
  pureEd448 : Bytes → Bytes → Bytes → Prop
  other : Bytes → UInt16 → Bytes → Bytes → Prop

/-- §4.2.3, §4.4.3: TLS fixes the primitive parameters. In particular
MGF1 uses the signature digest and the salt has exactly that digest's size. -/
def TlsSignatureVerifies (p : SignaturePrimitives) (cert : Bytes) (scheme : UInt16)
    (content signature : Bytes) : Prop :=
  match signatureParameters scheme with
  | some (.pkcs1 h) => p.pkcs1 cert h content signature
  | some (.pss h oid) => p.pss cert oid h h h.length content signature
  | some (.ecdsa h curve) => EcdsaSignatureDer signature ∧ p.ecdsa cert curve h content signature
  | some .ed25519 => p.pureEd25519 cert content signature
  | some .ed448 => p.pureEd448 cert content signature
  | none => ¬ Sig.IsUnallocatedLegacyPair scheme ∧ p.other cert scheme content signature

/-- §4.2.5 and RFC 5280 §4.2.1.3: id-ce-keyUsage. -/
def oidKeyUsage : Bytes := [0x55, 0x1D, 0x0F]

/-- §4.2.5, RFC 5280 §4.2.1.3 and DER named BIT STRING encoding:
bit zero is the most significant bit; trailing zero bits are omitted. -/
def KeyUsageValues (values : Bytes) (bits : List Nat) : Prop :=
  bits.Nodup ∧ (∀ b ∈ bits, b < 9) ∧
  let width := bits.foldl (fun n b => max n (b + 1)) 0
  let count := (width + 7) / 8
  let octets := (List.range count).map fun i => UInt8.ofNat
    ((bits.filter fun b => b / 8 == i).foldl (fun n b => n + 2 ^ (7 - b % 8)) 0)
  values = derTlv 0x03 ([UInt8.ofNat (count * 8 - width)] ++ octets)

inductive CertificateRequestFault (ctx : ClientCrCtx) (cr : CertificateRequest) :
    Strength → UInt8 → Prop where
  /-- §4.3.2: "Servers which are authenticating with a PSK MUST NOT send
  the CertificateRequest message in the main handshake"; §4: a message in
  an unexpected order gets "unexpected_message". -/
  | pskMain :
      ctx.phase = .main → ctx.pskAuth = true →
      CertificateRequestFault ctx cr .must Alert.unexpectedMessage
  /-- §4.6.2: "A client that receives a CertificateRequest message without
  having sent the "post_handshake_auth" extension MUST send an
  "unexpected_message" fatal alert." -/
  | postWithoutAuth :
      ctx.phase = .post → ¬ HasExt ctx.sent.exts ExtType.postHandshakeAuth →
      CertificateRequestFault ctx cr .must Alert.unexpectedMessage
  /-- §4.3.2: "This field SHALL be zero length unless used for the
  post-handshake authentication exchanges". -/
  | mainContext :
      ctx.phase = .main → cr.context ≠ [] →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
  /-- §4.3.2: "The certificate_request_context MUST be unique within the
  scope of this connection". -/
  | repeatedContext :
      ctx.phase = .post → cr.context ∈ ctx.earlierContexts →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
  /-- §4.3.2: "The "signature_algorithms" extension MUST be specified";
  §6.2 "missing_extension". -/
  | noSigAlgs :
      ¬ HasExt cr.extensions ExtType.signatureAlgorithms →
      CertificateRequestFault ctx cr .must Alert.missingExtension
  | block {s a} :
      ExtBlockFault ctx.recog .cr none cr.extensions s a →
      CertificateRequestFault ctx cr s a
  /-- §4.2.5: "Any given OID MUST NOT appear more than once in the filters
  list." Semantically invalid (§6). -/
  | duplicateOid (fs : List OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs →
      ¬ (fs.map (·.oid)).Nodup →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
  /-- §4.2.5: "The special anyExtendedKeyUsage OID MUST NOT be used in the
  request." Semantically invalid (§6). -/
  | anyEku (fs : List OidFilter) (f : OidFilter) (oids : List Bytes) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      OidIs f.oid oidExtKeyUsage → EkuValues f.values oids →
      derAnyExtendedKeyUsage ∈ oids →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
  /-- §4.2.5, §6: OIDs and their standard values use DER syntax. -/
  | malformedOid (fs : List OidFilter) (f : OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      ¬ DerOid f.oid → CertificateRequestFault ctx cr .must Alert.decodeError
  | malformedKeyUsage (fs : List OidFilter) (f : OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      OidIs f.oid oidKeyUsage → f.values ≠ [] → ¬ (∃ bits, KeyUsageValues f.values bits) →
      CertificateRequestFault ctx cr .must Alert.decodeError
  | malformedExtendedKeyUsage (fs : List OidFilter) (f : OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      OidIs f.oid oidExtKeyUsage → f.values ≠ [] → ¬ (∃ oids, EkuValues f.values oids) →
      CertificateRequestFault ctx cr .must Alert.decodeError

def ClientReceivesCertificateRequest (ctx : ClientCrCtx) (b : Bytes) :
    Outcome CertificateRequest → Prop := fun outcome =>
  Receive certificateRequestG.Parses (CertificateRequestFault ctx) b outcome ∧
    -- §4.6.2 explicitly says MUST send this fatal alert, unlike the
    -- conditional alert wording interpreted by §6.2.
    (outcome = .close → ¬ (ctx.phase = .post ∧
      ¬ HasExt ctx.sent.exts ExtType.postHandshakeAuth))

/-! ## §4.4.2 Receiving a Certificate -/

/-- The result of validating a certificate chain, an input to this spec
(§4.4.2.4: "detailed certificate validation procedures are out of scope for
TLS"). -/
inductive ChainResult where
  | acceptable
  /-- The chain is unacceptable. -/
  | unacceptable
  /-- Validation needs a signature algorithm using MD5 (§4.4.2.4). -/
  | needsMd5
  /-- Validation needs a signature algorithm using SHA-1 (§4.4.2.4). -/
  | needsSha1

/-- §6.2: the alerts about a received certificate ("bad_certificate"
through "unknown_ca", and "bad_certificate_status_response").
§4.4.2.2: "it MUST abort the handshake with an appropriate
certificate-related alert (by default, "unsupported_certificate")". -/
def CertificateAlert (a : UInt8) : Prop :=
  a = Alert.badCertificate ∨ a = Alert.unsupportedCertificate ∨
  a = Alert.certificateRevoked ∨ a = Alert.certificateExpired ∨
  a = Alert.certificateUnknown ∨ a = Alert.unknownCa ∨
  a = Alert.badCertificateStatusResponse

/-- RFC 8446 section 4.2.3 and RFC 8017 Appendix B.1: the digest OID in
the certificate signature's PSS hash and MGF1 algorithm identifiers. -/
def SignatureHash.oid : SignatureHash → X509Spec.Oid
  | .sha1 => [1, 3, 14, 3, 2, 26]
  | .sha256 => [2, 16, 840, 1, 101, 3, 4, 2, 1]
  | .sha384 => [2, 16, 840, 1, 101, 3, 4, 2, 2]
  | .sha512 => [2, 16, 840, 1, 101, 3, 4, 2, 3]

/-- RFC 8446 section 4.2.3, RSASSA-PSS RSAE and PSS certificate signatures:
parameters are DER RSASSA-PSS-params, use the scheme's hash for both the
signature and MGF1, have digest-sized salt and trailer one, and are
identical to the PSS signing public key's parameters when those are present.
RSAE callers pass none: rsaEncryption key parameters are not PSS parameters.
RFC 8017 Appendix A.2.3 gives EXPLICIT tags. For the TLS PSS schemes the
hash, MGF1 hash and salt are not their SHA-1/twenty-octet defaults, so all
three fields occur; trailerField is its default one and is omitted in DER.
RFC 8017 Appendix B.1 permits absent or NULL hash parameters. The exact
parameter equality is stricter than RFC 4055's generic minimum-salt rule. -/
def PssCertificateParametersOk (hash : SignatureHash) (signature : Bytes)
    (key : Option Bytes) : Prop :=
  hash ≠ .sha1 ∧
  (∃ hashNull mgfHashNull : Bool,
    let hashId := fun includeNull =>
      (X509Spec.AlgorithmIdentifier.mk hash.oid
        (if includeNull then some (.prim (X509Spec.tU 5) []) else none)).der
    signature = (X509Spec.seqDer [
      .cons (X509Spec.tC 0) [hashId hashNull],
      .cons (X509Spec.tC 1) [
        (X509Spec.AlgorithmIdentifier.mk [1, 2, 840, 113549, 1, 1, 8]
          (some (hashId mgfHashNull))).der],
      .cons (X509Spec.tC 2) [X509Spec.intDer (Int.ofNat hash.length)]]).encode) ∧
  (∀ publicParameters, key = some publicParameters → signature = publicParameters)

/-- RFC 8446 section 4.2.3: the required parameters are read from the
actual transmitted certificate's signatureAlgorithm, not an independently
supplied byte string. The corresponding issuer key parameters are PKI facts. -/
def CertificatePssSignatureOk (hash : SignatureHash) (bytes : Bytes)
    (key : Option Bytes) : Prop :=
  ∃ certificate : X509Spec.Certificate,
    X509Spec.Denotes bytes certificate ∧
    certificate.signatureAlgorithm.algorithm = [1, 2, 840, 113549, 1, 1, 10] ∧
    ∃ parameters, certificate.signatureAlgorithm.parameters = some parameters ∧
      PssCertificateParametersOk hash parameters.encode key

/-- RFC 7250 section 3: exactly a DER SubjectPublicKeyInfo, including
well-formed algorithm parameters and no trailing bytes. -/
def DerSubjectPublicKeyInfo (bytes : Bytes) : Prop :=
  ∃ value : X509Spec.SubjectPublicKeyInfo,
    X509Spec.OidValid value.algorithm.algorithm ∧ value.der.WF ∧ value.der.encode = bytes

/-- RFC 8446 sections 4.4.2.2 and 4.4.2.3: an X.509v3 certificate uses
the certificate spec's actual DER syntax and version, not an opaque bit. -/
def DerX509v3 (bytes : Bytes) : Prop :=
  ∃ certificate : X509Spec.Certificate,
    X509Spec.Denotes bytes certificate ∧ certificate.tbsCertificate.version = 2

/-! ### §4.2.3 The public key of each signature scheme -/

/-- RFC 8017 Appendix C: rsaEncryption. -/
def oidRsaEncryption : X509Spec.Oid := [1, 2, 840, 113549, 1, 1, 1]
/-- RFC 8017 Appendix C: id-RSASSA-PSS. -/
def oidRsassaPss : X509Spec.Oid := [1, 2, 840, 113549, 1, 1, 10]
/-- RFC 5480 §2.1.1: id-ecPublicKey. -/
def oidEcPublicKey : X509Spec.Oid := [1, 2, 840, 10045, 2, 1]
/-- RFC 8410 §3: id-Ed25519. -/
def oidEd25519 : X509Spec.Oid := [1, 3, 101, 112]
/-- RFC 8410 §3: id-Ed448. -/
def oidEd448 : X509Spec.Oid := [1, 3, 101, 113]

/-- RFC 5480 §2.1.1.1: the namedCurve object identifier of each curve an
ECDSA scheme of §4.2.3 names (secp256r1, secp384r1, secp521r1). -/
def curveOid (group : UInt16) : Option X509Spec.Oid :=
  if group = Group.secp256r1 then some [1, 2, 840, 10045, 3, 1, 7]
  else if group = Group.secp384r1 then some [1, 3, 132, 0, 34]
  else if group = Group.secp521r1 then some [1, 3, 132, 0, 35]
  else none

/-- §4.2.3: the public key a signature scheme is defined for, as a
SubjectPublicKeyInfo carries it.

* RSASSA-PSS RSAE: "If the public key is carried in an X.509 certificate,
  it MUST use the rsaEncryption OID".
* RSASSA-PSS PSS: "If the public key is carried in an X.509 certificate, it
  MUST use the RSASSA-PSS OID".
* RSASSA-PKCS1-v1_5: an RSA key under rsaEncryption; a key under
  id-RSASSA-PSS is limited to RSASSA-PSS (RFC 4055 §1.2).
* ECDSA: "the corresponding curve as defined in ANSI X9.62 [ECDSA] and
  FIPS 186-4": an id-ecPublicKey key whose namedCurve is the scheme's curve
  (RFC 5480 §2.1.1). The legacy ecdsa_sha1 names no curve.
* EdDSA: an id-Ed25519 or id-Ed448 key (RFC 8410 §3).

A scheme with no parameters here is a private or future one, whose key
rules are its own. -/
def SchemeKey (scheme : UInt16) (key : X509Spec.SubjectPublicKeyInfo) : Prop :=
  match signatureParameters scheme with
  | some (.pkcs1 _) => key.algorithm.algorithm = oidRsaEncryption
  | some (.pss _ pssKeyOid) =>
      key.algorithm.algorithm = (if pssKeyOid then oidRsassaPss else oidRsaEncryption)
  | some (.ecdsa _ curve) => key.algorithm.algorithm = oidEcPublicKey ∧
      ∀ group, curve = some group → ∃ oid, curveOid group = some oid ∧
        key.algorithm.parameters = some (X509Spec.oidDer oid)
  | some .ed25519 => key.algorithm.algorithm = oidEd25519
  | some .ed448 => key.algorithm.algorithm = oidEd448
  | none => True

/-- §4.4.2: the public key a `cert_data` entry carries: the
subjectPublicKeyInfo of an X.509 certificate (RFC 5280 §4.1.2.7), or, for a
raw public key, the entry itself (RFC 7250 §3). -/
def EntryKey (certData : Bytes) (key : X509Spec.SubjectPublicKeyInfo) : Prop :=
  (∃ certificate : X509Spec.Certificate, X509Spec.Denotes certData certificate ∧
    certificate.tbsCertificate.subjectPublicKeyInfo = key) ∨
  (X509Spec.OidValid key.algorithm.algorithm ∧ key.der.WF ∧ key.der.encode = certData)

/-- Facts about the contents of a certificate (`cert_data`, an X.509
certificate, RFC 5280) that the TLS rules of §4.4.2.2, §4.4.2.3 and §4.2.5
refer to. Reading them out of the DER is RFC 5280's business (§4.4.2.4:
"detailed certificate validation procedures are out of scope for TLS"), so
they are inputs; the TLS rules over them are stated here. -/
structure CertFacts where
  /-- §4.4.2.2, §4.4.2.3: the bytes encode an X.509 version 3 certificate. -/
  x509v3 : Bytes → Prop
  /-- §4.4.2 and RFC 7250 §3: DER SubjectPublicKeyInfo syntax. -/
  subjectPublicKeyInfo : Bytes → Prop
  x509v3Syntax : ∀ bytes, x509v3 bytes ↔ DerX509v3 bytes
  subjectPublicKeyInfoSyntax : ∀ bytes, subjectPublicKeyInfo bytes ↔ DerSubjectPublicKeyInfo bytes
  /-- §4.4.2.2: locally available certificate chains, with path validity
  determined by the certificate library, independently of TLS offers. -/
  availableChains : List (List Bytes)
  validChain : List Bytes → Prop
  /-- The SignatureScheme (§4.2.3) the certificate is signed with, when its
  signature algorithm is one. -/
  sigScheme : Bytes → Option UInt16
  /-- The corresponding issuer public-key parameters, as read by the
  certificate service (section 4.2.3). -/
  signerKeyParameters : Bytes → Option Bytes
  /-- The certificate's signature uses the SHA-1 hash. -/
  usesSha1 : Bytes → Prop
  /-- The certificate is self-signed or is expected to be a trust anchor
  (§4.2.3: such certificates "begin a certification path"; §4.4.2.2
  "Certificates that are self-signed or certificates that are expected to
  be trust anchors are not validated as part of the chain"). -/
  beginsPath : Bytes → Prop
  /-- The certificate's public key (and associated restrictions) is
  compatible with the authentication algorithm of this scheme
  (§4.4.2.2). -/
  keyCompatible : Bytes → UInt16 → Prop
  /-- §4.2.3: a key is compatible with a scheme only when the entry carries
  a public key of the kind the scheme is defined for: the RSAE and PSS key
  OIDs, the ECDSA curve, the EdDSA key (`SchemeKey`). -/
  keyCompatibleKey : ∀ cert scheme, keyCompatible cert scheme →
    ∃ key, EntryKey cert key ∧ SchemeKey scheme key
  /-- The certificate allows its key to be used for signing with this
  scheme ("the digitalSignature bit MUST be set if the Key Usage extension
  is present", §4.4.2.2). -/
  signingAllowed : Bytes → UInt16 → Prop
  /-- The client recognizes this certificate extension OID (§4.2.5). -/
  oidRecognized : Bytes → Prop
  /-- The certificate contains the filter's extension OID with all of the
  filter's values (§4.2.5: "all of the specified values MUST be present in
  the client certificate (but the certificate MAY have other values as
  well)"). -/
  matchesFilter : Bytes → OidFilter → Prop
  /-- §4.2.5: decoded Key Usage and Extended Key Usage certificate
  extensions; none means the extension is absent. -/
  keyUsage : Bytes → Option (List Nat)
  extendedKeyUsage : Bytes → Option (List Bytes)
  /-- §4.2.5 fixes matching for these two OIDs, rather than leaving it to
  an arbitrary matching predicate. -/
  keyUsageMatching : ∀ cert f, OidIs f.oid oidKeyUsage →
    (matchesFilter cert f ↔ ∃ present, keyUsage cert = some present ∧
      (f.values = [] ∨ ∃ required, KeyUsageValues f.values required ∧
        ∀ b ∈ required, b ∈ present))
  extendedKeyUsageMatching : ∀ cert f, OidIs f.oid oidExtKeyUsage →
    (matchesFilter cert f ↔ ∃ present, extendedKeyUsage cert = some present ∧
      (f.values = [] ∨ ∃ required, EkuValues f.values required ∧
        ∀ oid ∈ required, oid ∈ present))

/-- RFC 8446 section 4.2.3: both PSS families require matching digest/MGF1
and digest-sized salt on every transmitted non-anchor certificate. Only
PSS keys additionally require exact equality with present key parameters. -/
def CertFacts.CertificateSignatureOk (facts : CertFacts) (certificate : Bytes) : Prop :=
  ∀ scheme hash pssKeyOid, facts.sigScheme certificate = some scheme →
    Tls.signatureParameters scheme = some (.pss hash pssKeyOid) →
    CertificatePssSignatureOk hash certificate
      (if pssKeyOid then facts.signerKeyParameters certificate else none)

structure CertificateCtx where
  recog : Recognition
  facts : CertFacts
  /-- §4.4.2: the corresponding EE selection, default X.509. -/
  certificateType : UInt8
  /-- For a client's Certificate: the "oid_filters" of the
  CertificateRequest with this certificate_request_context (empty when it
  sent none). -/
  requestFilters : Bytes → List OidFilter
  /-- `server`: a client receiving the server's Certificate. `client`: a
  server receiving the client's Certificate. -/
  fromServer : Bool
  /-- The requests this Certificate may answer, each as its
  certificate_request_context and the extension types it carried: for a
  server's Certificate, the ClientHello (context empty); for a client's,
  each CertificateRequest not yet answered (§4.6.2: clients "MAY respond to
  them in a different order than they were received (the
  certificate_request_context value allows the server to disambiguate the
  responses)"). -/
  requests : List (Bytes × List UInt16)
  chain : ChainResult
  /-- The result of checking an OCSP response stapled to an entry (RFC 6066
  §8 "MUST check the OCSP response"), an input: OCSP response contents are
  outside TLS, as certificate contents are. -/
  ocspSatisfactory : CertificateEntry → Bytes → Prop

inductive CertificateFault (ctx : CertificateCtx) (c : Certificate) :
    Strength → UInt8 → Prop where
  /-- §4.4.2: at most one SubjectPublicKeyInfo for RawPublicKey. -/
  | rawPublicKeyCount :
      ctx.certificateType = CertificateType.rawPublicKey → 1 < c.certificateList.length →
      CertificateFault ctx c .must Alert.illegalParameter
  /-- §4.4.2: OpenPGP MUST NOT be used with TLS 1.3. -/
  | openPgp : ctx.certificateType = CertificateType.openPgp →
      CertificateFault ctx c .must Alert.illegalParameter
  /-- §4.4.2: "Otherwise (in the case of server authentication), this
  field SHALL be zero length." -/
  | serverContext :
      ctx.fromServer = true → c.context ≠ [] →
      CertificateFault ctx c .must Alert.illegalParameter
  /-- §4.4.2: "If this message is in response to a CertificateRequest, the
  value of certificate_request_context in that message." -/
  | clientContext :
      ctx.fromServer = false → c.context ∉ ctx.requests.map (·.1) →
      CertificateFault ctx c .must Alert.illegalParameter
  /-- §4.4.2.4: "If the server supplies an empty Certificate message, the
  client MUST abort the handshake with a "decode_error" alert." -/
  | serverEmpty :
      ctx.fromServer = true → c.certificateList = [] →
      CertificateFault ctx c .must Alert.decodeError
  /-- §4.4.2.4: "If the client does not send any certificates ... the
  server MAY at its discretion either continue the handshake without client
  authentication or abort the handshake with a "certificate_required"
  alert." -/
  | clientEmpty :
      ctx.fromServer = false → c.certificateList = [] →
      CertificateFault ctx c .may Alert.certificateRequired
  /-- §4.4.2: "Extensions in the Certificate message from the server MUST
  correspond to ones from the ClientHello message. Extensions in the
  Certificate message from the client MUST correspond to extensions in the
  CertificateRequest message from the server." with §4.2 (unsolicited
  responses: "unsupported_extension"). -/
  | entry {s a} (e : CertificateEntry) (ts : List UInt16) :
      e ∈ c.certificateList → (c.context, ts) ∈ ctx.requests →
      ExtBlockFault ctx.recog .ct (some ts) e.extensions s a →
      CertificateFault ctx c s a
  /-- §4.4.2.4: "Any endpoint receiving any certificate which it would need
  to validate using any signature algorithm using an MD5 hash MUST abort
  the handshake with a "bad_certificate" alert." -/
  | md5 :
      ctx.chain = .needsMd5 →
      CertificateFault ctx c .must Alert.badCertificate
  /-- §4.4.2.4: SHA-1 "it is RECOMMENDED that any endpoint ... abort the
  handshake with a "bad_certificate" alert". -/
  | sha1 :
      ctx.chain = .needsSha1 →
      CertificateFault ctx c .may Alert.badCertificate
  /-- §4.4.2.2: "If the client cannot construct an acceptable chain using
  the provided certificates and decides to abort the handshake, then it
  MUST abort the handshake with an appropriate certificate-related alert"
  (aborting is the client's decision, the alert is not); §4.4.2.4 for the
  server: "the server MAY at its discretion either continue the handshake
  (considering the client unauthenticated) or abort the handshake." -/
  | unacceptable (a : UInt8) :
      ctx.chain = .unacceptable → CertificateAlert a →
      CertificateFault ctx c .may a
  /-- RFC 6066 §8: "Clients requesting an OCSP response and receiving an
  OCSP response in a "CertificateStatus" message MUST check the OCSP
  response and abort the handshake if the response is not satisfactory
  with bad_certificate_status_response(113) alert. This alert is always
  fatal." In TLS 1.3 the response is the body of the "status_request"
  extension of a CertificateEntry (RFC 8446 §4.4.2.1), and the client
  requested it with "status_request" in its ClientHello. -/
  | ocspUnsatisfactory (e : CertificateEntry) (ts : List UInt16) (resp : Bytes) :
      ctx.fromServer = true → (c.context, ts) ∈ ctx.requests →
      ExtType.statusRequest ∈ ts → e ∈ c.certificateList →
      ExtIs e.extensions ExtType.statusRequest certificateStatusG resp →
      ¬ ctx.ocspSatisfactory e resp →
      CertificateFault ctx c .must Alert.badCertificateStatusResponse
  /-- §4.2.5: "If the client ignored some of the required certificate
  extension OIDs and supplied a certificate that does not satisfy the
  request, the server MAY at its discretion either continue the connection
  without client authentication or abort the handshake with an
  "unsupported_certificate" alert." The client's certificate is the first
  entry (§4.4.2 "The sender's certificate MUST come in the first
  CertificateEntry in the list"). -/
  | oidFilterUnmet (e : CertificateEntry) (rest : List CertificateEntry) (f : OidFilter) :
      ctx.fromServer = false → c.certificateList = e :: rest →
      f ∈ ctx.requestFilters c.context → ¬ ctx.facts.matchesFilter e.certData f →
      CertificateFault ctx c .may Alert.unsupportedCertificate

def ReceivesCertificate (ctx : CertificateCtx) (b : Bytes) :
    Outcome Certificate → Prop :=
  Receive certificateG.Parses (CertificateFault ctx) b

/-! ## §4.4.3 Receiving a CertificateVerify -/

structure CertificateVerifyCtx where
  fromServer : Bool
  /-- The "signature_algorithms" list the sender had to choose from: the
  ClientHello's (server signs) or the CertificateRequest's (client
  signs). -/
  offered : List UInt16
  /-- The algorithm is compatible with the key in the sender's end-entity
  certificate (§4.4.3), an input. -/
  keyCompatible : UInt16 → Prop
  /-- Signature verification of scheme `s` with the public key of the
  sender's end-entity certificate: `sigVerify s content signature` (an
  input: the signature algorithms are outside RFC 8446). -/
  sigVerify : UInt16 → Bytes → Bytes → Prop
  /-- The Hash of the handshake (the negotiated cipher suite's). -/
  hash : Bytes → Bytes
  /-- The messages before the CertificateVerify: "Handshake Context,
  Certificate" (§4.4.3, `AuthContext`). -/
  context : AuthContext
  ordered : context.Ordered

/-- §4.4.3: the signature verifies over the content the RFC fixes: "The
content that is covered under the signature is the hash output as described
in Section 4.4.1, namely: Transcript-Hash(Handshake Context, Certificate)",
signed as `signedContent` with the context string of the side that sent
it: "The context string for a server signature is "TLS 1.3, server
CertificateVerify". The context string for a client signature is "TLS 1.3,
client CertificateVerify"." -/
def CertificateVerifyCtx.verifies (ctx : CertificateVerifyCtx) (cv : CertificateVerify) : Prop :=
  ctx.sigVerify cv.algorithm
    (signedContent (if ctx.fromServer then serverCvContext else clientCvContext)
      (transcriptHash ctx.hash ctx.context.msgs))
    cv.signature

inductive CertificateVerifyFault (ctx : CertificateVerifyCtx) (cv : CertificateVerify) :
    Strength → UInt8 → Prop where
  /-- §4.4.3: a server's algorithm "MUST be one offered in the client's
  "signature_algorithms" extension unless no valid certificate chain can be
  produced without unsupported algorithms". The client cannot tell which
  case it is in, so rejecting is its choice. -/
  | serverNotOffered :
      ctx.fromServer = true → cv.algorithm ∉ ctx.offered →
      CertificateVerifyFault ctx cv .may Alert.illegalParameter
  /-- §4.4.3: "If sent by a client, the signature algorithm used in the
  signature MUST be one of those present in the
  supported_signature_algorithms field of the "signature_algorithms"
  extension in the CertificateRequest message." Semantically invalid
  otherwise (§6). -/
  | clientNotOffered :
      ctx.fromServer = false → cv.algorithm ∉ ctx.offered →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /-- §4.4.3: "RSA signatures MUST use an RSASSA-PSS algorithm, regardless
  of whether RSASSA-PKCS1-v1_5 algorithms appear in
  "signature_algorithms". The SHA-1 algorithm MUST NOT be used in any
  signatures of CertificateVerify messages." -/
  | pkcs1OrSha1 :
      (Sig.IsPkcs1 cv.algorithm ∨ Sig.IsLegacySha1 cv.algorithm) →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /-- §4.2.3: the TLS 1.2 hash/signature pairs left unallocated "MUST NOT
  be offered or negotiated by any implementation. In particular, MD5
  [SLOTH], SHA-224, and DSA MUST NOT be used." A CertificateVerify using
  one negotiates it whether or not the receiver offered it; semantically
  invalid (§6). -/
  | unallocatedLegacy :
      Sig.IsUnallocatedLegacyPair cv.algorithm →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /-- §4.4.3: "the signature algorithm MUST be compatible with the key in
  the sender's end-entity certificate". -/
  | incompatibleKey :
      ¬ ctx.keyCompatible cv.algorithm →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /-- §4.4.3: "If the verification fails, the receiver MUST terminate the
  handshake with a "decrypt_error" alert." -/
  | badSignature :
      ¬ ctx.verifies cv →
      CertificateVerifyFault ctx cv .must Alert.decryptError
  /-- RFC 8701 §3.1: the client "MUST fail the connection if a GREASE value
  appears in ... The signature algorithm in a server CertificateVerify
  signature in TLS 1.3"; §4.1: the server "MUST fail the connection if a
  GREASE value appears in ... The signature algorithm in a client
  CertificateVerify signature". The receiver may have offered the value
  (§3.1, §4.1). No alert is named. -/
  | grease (a : UInt8) :
      IsGrease cv.algorithm →
      CertificateVerifyFault ctx cv .must a

def ReceivesCertificateVerify (ctx : CertificateVerifyCtx) (b : Bytes) :
    Outcome CertificateVerify → Prop :=
  Receive certificateVerifyG.Parses (CertificateVerifyFault ctx) b

/-! ## §4.4.4 Receiving Finished -/

/-- What a Finished is checked against. -/
structure FinishedCtx where
  /-- The Finished was sent by the server. -/
  fromServer : Bool
  /-- The hash algorithm of the handshake and its functions. -/
  alg : HashAlg
  fns : HashFns
  /-- §4.4.4: Finished uses the negotiated hash's actual output length. -/
  fnsValid : fns.Valid alg
  /-- The traffic secrets (inputs from §7.1). -/
  keys : BaseKeys
  /-- The client's current application traffic secret generation, for a
  post-handshake Finished (§4.4 table "client_application_traffic_secret_N"). -/
  generation : Nat
  /-- The messages before the Finished: "Handshake Context, Certificate*,
  CertificateVerify*" (§4.4.4, `AuthContext`). -/
  context : AuthContext
  ordered : context.Ordered

/-- §4.4.4 the correct verify_data: HMAC with the finished_key of the §4.4
Base Key over the transcript hash of the context. -/
def FinishedCtx.expected (ctx : FinishedCtx) : Bytes :=
  verifyData ctx.alg ctx.fns (baseKeyFor ctx.keys ctx.fromServer ctx.generation ctx.context)
    ctx.context.msgs

/-- §4.4.4: "Recipients of Finished messages MUST verify that the contents
are correct and if incorrect MUST terminate the connection with a
"decrypt_error" alert." -/
inductive FinishedFault (ctx : FinishedCtx) (v : Bytes) : Strength → UInt8 → Prop where
  | mismatch :
      v ≠ ctx.expected → FinishedFault ctx v .must Alert.decryptError

def ReceivesFinished (ctx : FinishedCtx) (b : Bytes) :
    Outcome Bytes → Prop :=
  Receive (finishedG ctx.alg).Parses (FinishedFault ctx) b

/-! ## §4.6.1 Receiving NewSessionTicket (client) -/

inductive NewSessionTicketFault (recog : Recognition) (t : NewSessionTicket) :
    Strength → UInt8 → Prop where
  /-- §4.6.1: "Servers MUST NOT use any value greater than 604800 seconds
  (7 days)." Semantically invalid (§6). -/
  | lifetime :
      604800 < t.ticketLifetime.toNat →
      NewSessionTicketFault recog t .must Alert.illegalParameter
  | block {s a} :
      ExtBlockFault recog .nst none t.extensions s a →
      NewSessionTicketFault recog t s a

def ClientReceivesNewSessionTicket (recog : Recognition) (b : Bytes) :
    Outcome NewSessionTicket → Prop :=
  Receive newSessionTicketG.Parses (NewSessionTicketFault recog) b

/-! ## §4.6.3 Receiving KeyUpdate -/

/-- §4.6.3: "If an implementation receives any other value, it MUST
terminate the connection with an "illegal_parameter" alert." -/
inductive KeyUpdateFault (r : UInt8) : Strength → UInt8 → Prop where
  | badRequest :
      r ≠ KeyUpdateRequest.updateNotRequested → r ≠ KeyUpdateRequest.updateRequested →
      KeyUpdateFault r .must Alert.illegalParameter

def ReceivesKeyUpdate (b : Bytes) : Outcome UInt8 → Prop :=
  Receive keyUpdateG.Parses KeyUpdateFault b

/-! ## §4.5 EndOfEarlyData -/

/-- §4.5: the body is empty; any byte in it is a decode error. -/
def ReceivesEndOfEarlyData (b : Bytes) : Outcome Unit → Prop :=
  Receive endOfEarlyDataG.Parses (fun _ _ _ => False) b

/-! ## Handshake message order (§2, §4, §4.4.1, §4.5, §4.6) -/

/-- The client's receive states. -/
inductive ClientState where
  /-- Waiting for ServerHello or HelloRetryRequest; `retried` after a
  HelloRetryRequest. -/
  | waitServerHello (retried : Bool)
  | waitEncryptedExtensions (psk : Bool)
  /-- Certificate-authenticated: CertificateRequest or Certificate next. -/
  | waitCertOrRequest
  | waitCertificate
  | waitCertificateVerify
  | waitFinished
  /-- Handshake done; `postAuth` is whether the client sent
  "post_handshake_auth". -/
  | connected (postAuth : Bool)

/-- The handshake types a client accepts in each state. Every other type
gets "unexpected_message" (§4: "A peer which receives a handshake message
in an unexpected order MUST abort the handshake with an
"unexpected_message" alert"). This includes end_of_early_data, which
"clients receiving it MUST terminate the connection with an
"unexpected_message" alert" (§4.5), key_update before the server Finished
(§4.6.3: "Implementations that receive a KeyUpdate message prior to
receiving a Finished message MUST terminate the connection with an
"unexpected_message" alert"), and new_session_ticket before it (§4.6.1). -/
def ClientExpects : ClientState → UInt8 → Prop
  | .waitServerHello _, t => t = HsType.serverHello
  | .waitEncryptedExtensions _, t => t = HsType.encryptedExtensions
  | .waitCertOrRequest, t => t = HsType.certificateRequest ∨ t = HsType.certificate
  | .waitCertificate, t => t = HsType.certificate
  | .waitCertificateVerify, t => t = HsType.certificateVerify
  | .waitFinished, t => t = HsType.finished
  | .connected postAuth, t =>
    t = HsType.newSessionTicket ∨ t = HsType.keyUpdate ∨
    (postAuth = true ∧ t = HsType.certificateRequest)

/-- The client's transitions on an accepted message (§2 Figures 1–4,
§4.4: "The Certificate and CertificateVerify messages are only sent under
certain circumstances"; §4.3.2: CertificateRequest "MUST follow
EncryptedExtensions"; §4.4.3: CertificateVerify "MUST appear immediately
after the Certificate message and immediately prior to the Finished
message"). -/
inductive ClientNext : ClientState → Body → ClientState → Prop where
  | retry (sh : ServerHello) :
      sh.IsRetry → ClientNext (.waitServerHello false) (.serverHello sh) (.waitServerHello true)
  | hello (r psk : Bool) (sh : ServerHello) :
      ¬ sh.IsRetry → (psk = true ↔ HasExt sh.exts ExtType.preSharedKey) →
      ClientNext (.waitServerHello r) (.serverHello sh) (.waitEncryptedExtensions psk)
  | eePsk (es : List Extension) :
      ClientNext (.waitEncryptedExtensions true) (.encryptedExtensions es) .waitFinished
  | eeCert (es : List Extension) :
      ClientNext (.waitEncryptedExtensions false) (.encryptedExtensions es) .waitCertOrRequest
  | request (cr : CertificateRequest) :
      ClientNext .waitCertOrRequest (.certificateRequest cr) .waitCertificate
  | certAfterEe (c : Certificate) :
      ClientNext .waitCertOrRequest (.certificate c) .waitCertificateVerify
  | cert (c : Certificate) :
      ClientNext .waitCertificate (.certificate c) .waitCertificateVerify
  | verify (cv : CertificateVerify) :
      ClientNext .waitCertificateVerify (.certificateVerify cv) .waitFinished
  | finished (postAuth : Bool) (v : Bytes) :
      ClientNext .waitFinished (.finished v) (.connected postAuth)
  | ticket (p : Bool) (t : NewSessionTicket) :
      ClientNext (.connected p) (.newSessionTicket t) (.connected p)
  | keyUpdate (p : Bool) (r : UInt8) :
      ClientNext (.connected p) (.keyUpdate r) (.connected p)
  | postRequest (cr : CertificateRequest) :
      ClientNext (.connected true) (.certificateRequest cr) (.connected true)

/-- Where the server is in the client's response to a post-handshake
CertificateRequest (§4.6.2: "All of the client's messages for a given
response MUST appear consecutively on the wire with no intervening messages
of other types"). -/
inductive PostAuth where
  /-- No response in progress; `outstanding` lists the contexts of
  CertificateRequests not yet answered. -/
  | idle (outstanding : List Bytes)
  /-- A Certificate arrived; `nonEmpty` says a CertificateVerify follows. -/
  | gotCertificate (outstanding : List Bytes) (nonEmpty : Bool)
  | gotVerify (outstanding : List Bytes)

/-- §4.6.2: the server sent a post-handshake CertificateRequest with this
certificate_request_context; the client now owes an answer to it. The
server may send one while an answer to an earlier one is arriving, so
every state records it ("clients which receive multiple
CertificateRequests in close succession MAY respond to them in a
different order than they are received"). -/
def PostAuth.request (context : Bytes) : PostAuth → PostAuth
  | .idle o => .idle (o ++ [context])
  | .gotCertificate o n => .gotCertificate (o ++ [context]) n
  | .gotVerify o => .gotVerify (o ++ [context])

/-- The server's receive states. -/
inductive ServerState where
  | waitClientHello (retried : Bool)
  /-- The server accepted 0-RTT: early application data, then
  EndOfEarlyData (§4.5). `certRequested` is whether it sent a
  CertificateRequest. -/
  | waitEndOfEarlyData (certRequested : Bool)
  | waitClientCertificate
  | waitClientCertificateVerify
  | waitClientFinished
  | connected (post : PostAuth)

/-- The handshake types a server accepts in each state; every other type
gets "unexpected_message" (§4). A ClientHello after the handshake is one of
them (§4.1.2: "if a server has negotiated TLS 1.3 and receives a
ClientHello at any other time, it MUST terminate the connection with an
"unexpected_message" alert"), as are server-only messages (§4.5: "Servers
MUST NOT send this message" is the client side; ServerHello,
EncryptedExtensions, CertificateRequest and NewSessionTicket are never sent
by a client). -/
def ServerExpects : ServerState → UInt8 → Prop
  | .waitClientHello _, t => t = HsType.clientHello
  | .waitEndOfEarlyData _, t => t = HsType.endOfEarlyData
  | .waitClientCertificate, t => t = HsType.certificate
  | .waitClientCertificateVerify, t => t = HsType.certificateVerify
  | .waitClientFinished, t => t = HsType.finished
  | .connected (.idle outstanding), t =>
    t = HsType.keyUpdate ∨ (outstanding ≠ [] ∧ t = HsType.certificate)
  | .connected (.gotCertificate _ nonEmpty), t =>
    (nonEmpty = true ∧ t = HsType.certificateVerify) ∨
    (nonEmpty = false ∧ t = HsType.finished)
  | .connected (.gotVerify _), t => t = HsType.finished

/-- The server's own decisions that fix its next receive state (§2): what
it answered a ClientHello with. -/
inductive ServerAnswer where
  | retry
  | hello (earlyDataAccepted : Bool) (certRequested : Bool)

/-- The server's transitions. After a ClientHello the next state follows
from its answer: a HelloRetryRequest waits for the second ClientHello; an
accepted 0-RTT waits for EndOfEarlyData (§4.5); a CertificateRequest waits
for the client's Certificate (§4.4.2: "The client MUST send a Certificate
message if and only if the server has requested client authentication");
an empty client Certificate is followed directly by Finished (§4.4.3:
CertificateVerify is sent "whenever authenticating via a certificate
(i.e., when the Certificate message is non-empty)"). The contexts the
client owes answers to are added when the server sends a post-handshake
CertificateRequest (`ServerSendNext`, stated with the sender rules). -/
inductive ServerNext : ServerState → Body → ServerAnswer → ServerState → Prop where
  | retry (ch : ClientHello) :
      ServerNext (.waitClientHello false) (.clientHello ch) .retry (.waitClientHello true)
  | helloEarly (r cr : Bool) (ch : ClientHello) :
      ServerNext (.waitClientHello r) (.clientHello ch) (.hello true cr) (.waitEndOfEarlyData cr)
  | helloCert (r : Bool) (ch : ClientHello) :
      ServerNext (.waitClientHello r) (.clientHello ch) (.hello false true) .waitClientCertificate
  | helloPlain (r : Bool) (ch : ClientHello) :
      ServerNext (.waitClientHello r) (.clientHello ch) (.hello false false) .waitClientFinished
  | eoedCert (a : ServerAnswer) :
      ServerNext (.waitEndOfEarlyData true) .endOfEarlyData a .waitClientCertificate
  | eoedPlain (a : ServerAnswer) :
      ServerNext (.waitEndOfEarlyData false) .endOfEarlyData a .waitClientFinished
  | certNonEmpty (a : ServerAnswer) (c : Certificate) :
      c.certificateList ≠ [] →
      ServerNext .waitClientCertificate (.certificate c) a .waitClientCertificateVerify
  | certEmpty (a : ServerAnswer) (c : Certificate) :
      c.certificateList = [] →
      ServerNext .waitClientCertificate (.certificate c) a .waitClientFinished
  | verify (a : ServerAnswer) (cv : CertificateVerify) :
      ServerNext .waitClientCertificateVerify (.certificateVerify cv) a .waitClientFinished
  | finished (a : ServerAnswer) (v : Bytes) :
      ServerNext .waitClientFinished (.finished v) a (.connected (.idle []))
  | keyUpdate (a : ServerAnswer) (o : List Bytes) (r : UInt8) :
      ServerNext (.connected (.idle o)) (.keyUpdate r) a (.connected (.idle o))
  | postCert (a : ServerAnswer) (o : List Bytes) (c : Certificate) :
      c.context ∈ o →
      ServerNext (.connected (.idle o)) (.certificate c) a
        (.connected (.gotCertificate (o.erase c.context) (decide (c.certificateList ≠ []))))
  | postVerify (a : ServerAnswer) (o : List Bytes) (cv : CertificateVerify) :
      ServerNext (.connected (.gotCertificate o true)) (.certificateVerify cv) a
        (.connected (.gotVerify o))
  | postFinishedEmpty (a : ServerAnswer) (o : List Bytes) (v : Bytes) :
      ServerNext (.connected (.gotCertificate o false)) (.finished v) a (.connected (.idle o))
  | postFinished (a : ServerAnswer) (o : List Bytes) (v : Bytes) :
      ServerNext (.connected (.gotVerify o)) (.finished v) a (.connected (.idle o))

/-- §4, §6: rules on the handshake header of a received message, before
its body: the type must be one §4 defines and one the state expects. An
unknown type is both unexpected (§4) and "an invalid enum" (§6, whose
example for "illegal_parameter"); either alert is allowed. -/
inductive HeaderFault (expects : UInt8 → Prop) (t : UInt8) : Strength → UInt8 → Prop where
  | unknownType (a : UInt8) :
      ¬ KnownHsType t → (a = Alert.unexpectedMessage ∨ a = Alert.illegalParameter) →
      HeaderFault expects t .must a
  | unexpected :
      KnownHsType t → ¬ expects t →
      HeaderFault expects t .must Alert.unexpectedMessage

/-- A complete received handshake message: the header rules first, then
the body by its type (`bodyOutcome` is the per-message `Receive…` relation
for the body bytes, chosen by the type). The receiver may reject for any
fault of the header or the body; it may accept only if the header is
expected and the body is accepted. -/
def ReceiveHandshake (expects : UInt8 → Prop)
    (bodyOutcome : UInt8 → Bytes → Outcome Body → Prop) (m : Handshake) :
    Outcome Body → Prop
  | .accept b => handshakeG.syn m ∧ (∃ h, BodyParses h m.msgType m.body b) ∧
      expects m.msgType ∧ KnownHsType m.msgType ∧ bodyOutcome m.msgType m.body (.accept b)
  | .reject a => Alert.IsError a ∧
      ((∃ s, HeaderFault expects m.msgType s a) ∨ bodyOutcome m.msgType m.body (.reject a))
  | .close => (∃ s a, HeaderFault expects m.msgType s a) ∨ bodyOutcome m.msgType m.body .close

/-! ## §5.1 Records -/

/-- §5.1 `TLSPlaintext`. -/
structure TLSPlaintext where
  ctype : UInt8
  legacyRecordVersion : UInt16
  fragment : Bytes

/-- §5.1 `ContentType type; ProtocolVersion legacy_record_version;
uint16 length; opaque fragment[TLSPlaintext.length]`. The 16-bit length
bounds the fragment at 2^16-1; the 2^14 limit is a receiver rule with its
own alert ("record_overflow"). -/
def tlsPlaintextG : Grammar TLSPlaintext where
  enc r := u8 r.ctype ++ u16 r.legacyRecordVersion ++ be 2 r.fragment.length ++ r.fragment
  syn r := r.fragment.length < 2 ^ 16

/-- §5.2 `TLSCiphertext`. -/
structure TLSCiphertext where
  opaqueType : UInt8
  legacyRecordVersion : UInt16
  encryptedRecord : Bytes

def tlsCiphertextG : Grammar TLSCiphertext where
  enc r := u8 r.opaqueType ++ u16 r.legacyRecordVersion ++ be 2 r.encryptedRecord.length ++
    r.encryptedRecord
  syn r := r.encryptedRecord.length < 2 ^ 16

/-- §5.2: `additional_data = TLSCiphertext.opaque_type ||
TLSCiphertext.legacy_record_version || TLSCiphertext.length`. -/
def additionalData (r : TLSCiphertext) : Bytes :=
  u8 r.opaqueType ++ u16 r.legacyRecordVersion ++ be 2 r.encryptedRecord.length

/-- §5.2 `TLSInnerPlaintext`: `opaque content[TLSPlaintext.length];
ContentType type; uint8 zeros[length_of_padding]`. -/
def innerPlaintext (content : Bytes) (ctype : UInt8) (padding : Nat) : Bytes :=
  content ++ [ctype] ++ List.replicate padding 0

/-- §5.4: "upon successful decryption ... the receiving implementation
scans the field from the end toward the beginning until it finds a non-zero
octet. This non-zero octet is the content type of the message." `none`
when the plaintext is all zeros. -/
def splitInner (pt : Bytes) : Option (Bytes × UInt8) :=
  match (pt.reverse.dropWhile (· == 0)) with
  | [] => none
  | t :: restRev => some (restRev.reverse, t)

/-- §5.3: the per-record nonce: "The 64-bit record sequence number is
encoded in network byte order and padded to the left with zeros to
iv_length", then "XORed with either the static client_write_iv or
server_write_iv". `iv.length` is iv_length. -/
def recordNonce (iv : Bytes) (seq : Nat) : Bytes :=
  List.zipWith (· ^^^ ·) iv (List.replicate (iv.length - 8) 0 ++ be 8 seq)

/-- §5.3: "The length of the TLS per-record nonce (iv_length) is set to the
larger of 8 bytes and N_MIN for the AEAD algorithm". -/
def ivLength (nMin : Nat) : Nat := max 8 nMin

/-- §5.3: an AEAD nonce range must accommodate the TLS nonce; N_MAX
below eight is expressly forbidden. -/
def AeadNonceParametersOk (nMin nMax : Nat) : Prop :=
  nMin ≤ nMax ∧ 8 ≤ nMax ∧ ivLength nMin ≤ nMax

/-- The traffic keys of one direction: none (unprotected TLSPlaintext
records), the client's early key, the sender's handshake key, and
generation `n` of the sender's application key (§2 Figures 1 and 4: "()
Indicates messages protected using keys derived from a
client_early_traffic_secret", "{} ... [sender]_handshake_traffic_secret",
"[] ... [sender]_application_traffic_secret_N"; §7.3). -/
inductive TrafficKey where
  | plaintext
  | early
  | handshake
  | application (generation : Nat)
  deriving DecidableEq

/-- The receive-side state of the record layer. -/
structure RecordCtx where
  /-- The peer's write key this endpoint reads with now; `plaintext`
  before record protection starts (§5.1: "Once record protection has
  started, TLSPlaintext records are protected"). Which key it is at each
  point is fixed by `ClientReadKey` / `ServerReadKey`. -/
  readKey : TrafficKey
  /-- The read sequence number under `readKey` (§5.3, `ReadRunOk`). -/
  readSeq : Nat
  /-- §5: the window in which an unprotected change_cipher_spec is
  dropped: "at any time after the first ClientHello message has been sent
  or received and before the peer's Finished message has been received". -/
  ccsWindow : Bool
  /-- §4.2.2: "Servers operating statelessly MUST ignore these records"
  (a change_cipher_spec before the second ClientHello of a stateless
  retry, which looks like the first message). -/
  statelessServerStart : Bool
  /-- A handshake message is partly received (§5.1 interleaving rule). -/
  handshakePending : Bool
  /-- §4.2.10: the server rejected 0-RTT and is skipping early data:
  records whose deprotection fails are discarded (first bullet: "discarding records
  which fail deprotection (up to the configured max_early_data_size)").
  The configured bound is the server's choice; past it this flag is off. -/
  skippingEarlyFailures : Bool
  /-- §4.2.10 second bullet: after a HelloRetryRequest that rejected 0-RTT
  the server skips "all records with an external content type of
  "application_data" (indicating that they are encrypted), up to the
  configured max_early_data_size". -/
  skippingEarlyCiphertext : Bool

/-- Record protection is engaged for this direction. -/
def RecordCtx.readProtected (ctx : RecordCtx) : Bool := ctx.readKey != .plaintext

/-- The AEAD of each of the peer's traffic keys, inputs from §5.2 and §7.3:
`decrypt k nonce additional_data AEADEncrypted` is
"AEAD-Decrypt(peer_write_key, nonce, additional_data, AEADEncrypted)",
`none` when "decryption failed", and `iv k` is that key's write_iv. -/
structure ReadCrypto where
  decrypt : TrafficKey → Bytes → Bytes → Bytes → Option Bytes
  iv : TrafficKey → Bytes
  /-- §5.3: AEAD nonce bounds and the actual IV length. -/
  nonceMin : TrafficKey → Nat
  nonceMax : TrafficKey → Nat
  nonceParameters : ∀ k, k ≠ .plaintext → AeadNonceParametersOk (nonceMin k) (nonceMax k)
  ivSize : ∀ k, k ≠ .plaintext → (iv k).length = ivLength (nonceMin k)

/-- §5.2, §5.3: the deprotection of a received record: "plaintext of
encrypted_record = AEAD-Decrypt(peer_write_key, nonce, additional_data,
AEADEncrypted)" with the receiver's current read key, the per-record nonce
of its read sequence number ("XORed with either the static client_write_iv
or server_write_iv (depending on the role)"), and the record header as
additional_data. -/
def deprotectWith (rc : ReadCrypto) (ctx : RecordCtx) (r : TLSCiphertext) : Option Bytes :=
  rc.decrypt ctx.readKey (recordNonce (rc.iv ctx.readKey) ctx.readSeq) (additionalData r)
    r.encryptedRecord

/-- What a receiver does with one record. -/
inductive RecordOutcome where
  /-- Content of the given type, passed up. -/
  | deliver (ctype : UInt8) (content : Bytes)
  /-- Dropped without processing (allowed change_cipher_spec, skipped
  early data). -/
  | drop
  /-- Send this fatal alert and close the connection. -/
  | reject (alert : UInt8)
  /-- Close the connection without an alert (§6.2, see `Receive`). -/
  | close

/-- §5, §5.1: rules on a record received while the read side is
unprotected. -/
inductive PlainRecordFault (ctx : RecordCtx) (r : TLSPlaintext) : Strength → UInt8 → Prop where
  /-- §5: "If a TLS implementation receives an unexpected record type, it
  MUST terminate the connection with an "unexpected_message" alert." -/
  | undefinedType :
      ¬ ContentType.Defined r.ctype →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
  /-- §5.1: "Application Data messages are always protected"; §6.2
  "unexpected_message: An inappropriate message (e.g., the wrong handshake
  message, premature Application Data, etc.) was received." -/
  | plainApplicationData :
      r.ctype = ContentType.applicationData → ctx.skippingEarlyCiphertext = false →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
  /-- §5.1: "The length MUST NOT exceed 2^14 bytes. An endpoint that
  receives a record that exceeds this length MUST terminate the connection
  with a "record_overflow" alert." -/
  | overflow :
      2 ^ 14 < r.fragment.length →
      ¬ (r.ctype = ContentType.applicationData ∧ ctx.skippingEarlyCiphertext = true) →
      PlainRecordFault ctx r .must Alert.recordOverflow
  /-- A skipped early data record is a TLSCiphertext (§4.2.10: an external
  content type of application_data indicates "that they are encrypted"),
  whose limit is 2^14 + 256 (§5.2). -/
  | overflowSkipped :
      r.ctype = ContentType.applicationData → ctx.skippingEarlyCiphertext = true →
      2 ^ 14 + 256 < r.fragment.length →
      PlainRecordFault ctx r .must Alert.recordOverflow
  /-- §5.1: "Implementations MUST NOT send zero-length fragments of
  Handshake types". The RFC names no alert for an unprotected one; it is
  an inappropriate message (§6.2 "unexpected_message", the alert §5.4 uses
  for the protected case) and an out-of-range length (§6
  "decode_error"). -/
  | emptyHandshake (a : UInt8) :
      r.ctype = ContentType.handshake → r.fragment = [] →
      (a = Alert.unexpectedMessage ∨ a = Alert.decodeError) →
      PlainRecordFault ctx r .must a
  /-- §5.1: "a record with an Alert type MUST contain exactly one message",
  and an Alert is two bytes (§6). Any other length "cannot be parsed
  according to the syntax" (§6). -/
  | alertLength :
      r.ctype = ContentType.alert → r.fragment.length ≠ 2 →
      PlainRecordFault ctx r .must Alert.decodeError
  /-- §5: "An implementation which receives any other change_cipher_spec
  value ... MUST abort the handshake with an "unexpected_message"
  alert." -/
  | ccsValue :
      r.ctype = ContentType.changeCipherSpec → r.fragment ≠ [0x01] →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
  /-- §5: "If an implementation detects a change_cipher_spec record
  received before the first ClientHello message or after the peer's
  Finished message, it MUST be treated as an unexpected record type". -/
  | ccsOutsideWindow :
      r.ctype = ContentType.changeCipherSpec → ctx.ccsWindow = false →
      ctx.statelessServerStart = false →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
  /-- §5.1: "if a handshake message is split over two or more records,
  there MUST NOT be any other records between them." A record of another
  type there is an inappropriate message (§6.2 "unexpected_message"). The
  exception is §5's change_cipher_spec of the single byte 0x01 inside
  its window or at stateless-server startup under §4.2.2. The receiver
  drops it without further processing, also during handshake reassembly. -/
  | interleaved :
      ctx.handshakePending = true → r.ctype ≠ ContentType.handshake →
      ¬ (r.ctype = ContentType.changeCipherSpec ∧ r.fragment = [0x01] ∧
          (ctx.ccsWindow = true ∨ ctx.statelessServerStart = true)) →
      PlainRecordFault ctx r .must Alert.unexpectedMessage

/-- §5.2, §5.4: rules on a record received while the read side is
protected. The record is deprotected with `deprotectWith rc ctx r`: the
AEAD of the current read key with the nonce of the read sequence number
(§5.2 "The output is either the plaintext or an error indicating that the
decryption failed"). Only an application_data record is deprotected:
§5 says the unencrypted change_cipher_spec "may appear at a point at the
handshake where the implementation is expecting protected records, and so
it is necessary to detect this condition prior to attempting to deprotect
the record", so the rules on the plaintext apply only to records whose
outer type is application_data. -/
inductive ProtectedRecordFault (ctx : RecordCtx) (rc : ReadCrypto)
    (r : TLSCiphertext) : Strength → UInt8 → Prop where
  /-- §5.2: `opaque_type = application_data`; a protected record with any
  other outer type (other than the change_cipher_spec of §5) is an
  unexpected record type (§5). -/
  | outerType :
      r.opaqueType ≠ ContentType.applicationData →
      r.opaqueType ≠ ContentType.changeCipherSpec →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /-- §5: an unprotected change_cipher_spec is dropped only if it is the
  single byte 0x01 inside the window; otherwise "unexpected_message". -/
  | ccs :
      r.opaqueType = ContentType.changeCipherSpec →
      (r.encryptedRecord ≠ [0x01] ∨ ctx.ccsWindow = false) →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /-- Appendix D: TLSCiphertext.legacy_record_version "MAY otherwise be
  ignored or MAY be validated to match the fixed constant value". No alert
  is named. -/
  | version (a : UInt8) :
      r.opaqueType = ContentType.applicationData →
      r.legacyRecordVersion ≠ Version.tls12 →
      ProtectedRecordFault ctx rc r .may a
  /-- §5.3: "Because the size of sequence numbers is 64-bit, they should
  not wrap. If a TLS implementation would need to wrap a sequence number,
  it MUST either rekey (Section 4.6.3) or terminate the connection." The
  read key is the peer's to change, so a receiver whose read sequence
  number under the current key has reached 2^64 cannot rekey it and must
  terminate. No alert is named. -/
  | seqWrap (a : UInt8) :
      r.opaqueType = ContentType.applicationData → 2 ^ 64 ≤ ctx.readSeq →
      ProtectedRecordFault ctx rc r .must a
  /-- §5.2: "The length MUST NOT exceed 2^14 + 256 bytes. An endpoint that
  receives a record that exceeds this length MUST terminate the connection
  with a "record_overflow" alert." -/
  | overflow :
      r.opaqueType = ContentType.applicationData →
      2 ^ 14 + 256 < r.encryptedRecord.length →
      ProtectedRecordFault ctx rc r .must Alert.recordOverflow
  /-- §5.2: "If the decryption fails, the receiver MUST terminate the
  connection with a "bad_record_mac" alert", except while skipping
  rejected early data (§4.2.10). -/
  | badMac :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = none →
      ctx.skippingEarlyFailures = false → ctx.skippingEarlyCiphertext = false →
      ProtectedRecordFault ctx rc r .must Alert.badRecordMac
  /-- §5.4: "If a receiving implementation does not find a non-zero octet
  in the cleartext, it MUST terminate the connection with an
  "unexpected_message" alert." -/
  | allZero (pt : Bytes) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = none →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /-- §5.4: "the full encoded TLSInnerPlaintext MUST NOT exceed 2^14 + 1
  octets"; §6.2 "record_overflow: ... a record decrypted to a TLSPlaintext
  record with more than 2^14 bytes". -/
  | innerOverflow (pt : Bytes) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        2 ^ 14 + 1 < pt.length →
      ProtectedRecordFault ctx rc r .must Alert.recordOverflow
  /-- §5: "An implementation which receives ... a protected
  change_cipher_spec record MUST abort the handshake with an
  "unexpected_message" alert", and an inner type that is not defined is an
  unexpected record type. -/
  | innerType (pt content : Bytes) (t : UInt8) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some (content, t) →
      (t = ContentType.changeCipherSpec ∨ ¬ ContentType.Defined t) →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /-- §5.4: "Implementations MUST NOT send Handshake and Alert records that
  have a zero-length TLSInnerPlaintext.content; if such a message is
  received, the receiving implementation MUST terminate the connection with
  an "unexpected_message" alert." -/
  | emptyContent (pt : Bytes) (t : UInt8) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some ([], t) →
      (t = ContentType.handshake ∨ t = ContentType.alert) →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /-- §5.1: one alert per record (two bytes, §6). -/
  | alertLength (pt content : Bytes) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some (content, ContentType.alert) →
      content ≠ [] → content.length ≠ 2 →
      ProtectedRecordFault ctx rc r .must Alert.decodeError
  /-- §5.1 interleaving rule. -/
  | interleaved (pt content : Bytes) (t : UInt8) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some (content, t) →
      ctx.handshakePending = true → t ≠ ContentType.handshake →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage

/-- The allowed outcomes for one record's bytes. -/
def ReceiveRecord (ctx : RecordCtx) (rc : ReadCrypto) (b : Bytes) :
    RecordOutcome → Prop
  | .deliver t content =>
    if ctx.readProtected then
      ∃ r pt, tlsCiphertextG.Parses b r ∧ r.opaqueType = ContentType.applicationData ∧
        deprotectWith rc ctx r = some pt ∧ splitInner pt = some (content, t) ∧
        ∀ a, ¬ ProtectedRecordFault ctx rc r .must a
    else
      ∃ r, tlsPlaintextG.Parses b r ∧ r.ctype = t ∧ r.fragment = content ∧
        ¬ (t = ContentType.applicationData ∧ ctx.skippingEarlyCiphertext = true) ∧
        t ≠ ContentType.changeCipherSpec ∧ ∀ a, ¬ PlainRecordFault ctx r .must a
  | .drop =>
    if ctx.readProtected then
      ∃ r, tlsCiphertextG.Parses b r ∧ (∀ a, ¬ ProtectedRecordFault ctx rc r .must a) ∧
        ((r.opaqueType = ContentType.changeCipherSpec ∧ r.encryptedRecord = [0x01] ∧
            ctx.ccsWindow = true) ∨
         (r.opaqueType = ContentType.applicationData ∧ deprotectWith rc ctx r = none ∧
            (ctx.skippingEarlyFailures = true ∨ ctx.skippingEarlyCiphertext = true)))
    else
      ∃ r, tlsPlaintextG.Parses b r ∧ (∀ a, ¬ PlainRecordFault ctx r .must a) ∧
        ((r.ctype = ContentType.changeCipherSpec ∧ r.fragment = [0x01]) ∨
         (r.ctype = ContentType.applicationData ∧ ctx.skippingEarlyCiphertext = true))
  | .reject a =>
    Alert.IsError a ∧ if ctx.readProtected then
      ((¬ ∃ r, tlsCiphertextG.Parses b r) ∧ a = Alert.decodeError) ∨
      (∃ r, tlsCiphertextG.Parses b r ∧ ∃ s, ProtectedRecordFault ctx rc r s a)
    else
      ((¬ ∃ r, tlsPlaintextG.Parses b r) ∧ a = Alert.decodeError) ∨
      (∃ r, tlsPlaintextG.Parses b r ∧ ∃ s, PlainRecordFault ctx r s a)
  | .close =>
    if ctx.readProtected then
      (¬ ∃ r, tlsCiphertextG.Parses b r) ∨
      (∃ r, tlsCiphertextG.Parses b r ∧ ∃ s a, ProtectedRecordFault ctx rc r s a)
    else
      (¬ ∃ r, tlsPlaintextG.Parses b r) ∨
      (∃ r, tlsPlaintextG.Parses b r ∧ ∃ s a, PlainRecordFault ctx r s a)

/-- §4.2.10: skipping undecryptable early data ends at the first record
that deprotects: "Once a record is deprotected successfully, it is treated
as the start of the client's second flight". -/
def RecordCtx.afterRecord (ctx : RecordCtx) (deprotected : Bool) : RecordCtx :=
  if deprotected then { ctx with skippingEarlyFailures := false } else ctx

/-- The server's key a client reads with, by the client's receive state.
Before the ServerHello the server writes unprotected (§2 Figure 1). After
it, "{} Indicates messages protected using keys derived from a
[sender]_handshake_traffic_secret": EncryptedExtensions through the server
Finished. After the server Finished, §4.4.4 "Any records following a
Finished message MUST be encrypted under the appropriate application
traffic key", of generation `n`, the number of KeyUpdates the client has
received: §4.6.3 "Upon receiving a KeyUpdate, the receiver MUST update its
receiving keys", and "both sides MUST enforce that a KeyUpdate with the old
key is received before accepting any messages encrypted with the new key".
The record carrying a KeyUpdate is read under the old generation, and
every later record under the new one, so a record under the new key that
arrives before the KeyUpdate fails deprotection. -/
def ClientReadKey (s : ClientState) (n : Nat) : TrafficKey :=
  match s with
  | .waitServerHello _ => .plaintext
  | .connected _ => .application n
  | _ => .handshake

/-- The client's key a server reads with, by the server's receive state:
unprotected ClientHellos; the client's early key for accepted 0-RTT data
up to EndOfEarlyData (§4.5 "the following records are protected under
handshake traffic keys"; §2 Figure 4); the client's handshake key for its
Certificate, CertificateVerify and Finished (§2 Figure 1, also after
rejected 0-RTT, §4.2.10); and after the client Finished its application key
of generation `n`, the number of KeyUpdates the server has received
(§4.4.4, §4.6.3 as for `ClientReadKey`). -/
def ServerReadKey (s : ServerState) (n : Nat) : TrafficKey :=
  match s with
  | .waitClientHello _ => .plaintext
  | .waitEndOfEarlyData _ => .early
  | .connected _ => .application n
  | _ => .handshake

/-- One record as a receiver's record layer took it: the context it was
received with, and whether it was protected and deprotected successfully
(`deprotectWith rc ctx r = some _` for its parsed TLSCiphertext `r` with
outer type application_data). -/
structure ReadRec where
  ctx : RecordCtx
  wire : Bytes
  deprotected : Bool

/-- §5.3 on the read side, over the records a receiver reads, in order.
Record `i` is read with the key `key i` (`ClientReadKey` or
`ServerReadKey` of the receive state and KeyUpdate count when it arrives)
and with the read sequence number the RFC fixes: "A 64-bit sequence number
is maintained separately for reading and writing records. The appropriate
sequence number is incremented by one after reading or writing each record.
Each sequence number is set to zero at the beginning of a connection and
whenever the key is changed". Read keys only move forward (plaintext,
early, handshake, application 0, 1, ...), so the records read since the
last key change are exactly the earlier records deprotected under the same
key. A record that is not deprotected (unprotected, a dropped
change_cipher_spec, skipped early data that failed deprotection) was not
read under the key and does not advance it. -/
def ReadRunOk (rc : ReadCrypto) (key : Nat → TrafficKey) (run : List ReadRec) : Prop :=
  ∀ i x, run[i]? = some x →
    x.ctx.readKey = key i ∧
    x.ctx.readSeq =
      ((run.take i).filter fun y => y.deprotected && y.ctx.readKey == x.ctx.readKey).length ∧
    (x.deprotected = true ↔
      x.ctx.readProtected = true ∧
      ∃ r pt, tlsCiphertextG.Parses x.wire r ∧ r.opaqueType = ContentType.applicationData ∧
        deprotectWith rc x.ctx r = some pt)

/-- `ReadRunOk` for a client: `state i` and `keyUpdates i` are its receive
state and the number of KeyUpdates it has accepted when record `i`
arrives. -/
def ClientReadRunOk (rc : ReadCrypto) (state : Nat → ClientState) (keyUpdates : Nat → Nat)
    (run : List ReadRec) : Prop :=
  ReadRunOk rc (fun i => ClientReadKey (state i) (keyUpdates i)) run

/-- `ReadRunOk` for a server. -/
def ServerReadRunOk (rc : ReadCrypto) (state : Nat → ServerState) (keyUpdates : Nat → Nat)
    (run : List ReadRec) : Prop :=
  ReadRunOk rc (fun i => ServerReadKey (state i) (keyUpdates i)) run

/-- §5.1: "Handshake messages MUST NOT span key changes. Implementations
MUST verify that all messages immediately preceding a key change align
with a record boundary; if not, then they MUST terminate the connection
with an "unexpected_message" alert." `keyChangeAfter` says the receiver's
read key changes after this message (client: ServerHello, server Finished,
KeyUpdate; server: a ClientHello answered with a ServerHello,
EndOfEarlyData, client Finished, KeyUpdate). `restOfRecord` is what the
record holds after the message. -/
inductive KeyChangeFault (keyChangeAfter : Bool) (restOfRecord : Bytes) :
    Strength → UInt8 → Prop where
  | spansKeyChange :
      keyChangeAfter = true → restOfRecord ≠ [] →
      KeyChangeFault keyChangeAfter restOfRecord .must Alert.unexpectedMessage

/-! ## §5 Sending records -/

/-- §5.1, §5.2, §5.4: what a sender may put on the wire as one unprotected
record. `initialClientHello` says the record carries (part of) the first
ClientHello. -/
def PlainRecordOk (initialClientHello : Bool) (r : TLSPlaintext) : Prop :=
  -- §5: "Implementations MUST NOT send record types not defined in this
  -- document unless negotiated by some extension."
  ContentType.Defined r.ctype ∧
  -- §5.1 legacy_record_version: "MUST be set to 0x0303 for all records
  -- generated by a TLS 1.3 implementation other than an initial
  -- ClientHello ..., where it MAY also be 0x0301"; "a record containing a
  -- second ClientHello or a ServerHello MUST have version 0x0303".
  (r.legacyRecordVersion = Version.tls12 ∨
    (initialClientHello = true ∧ r.legacyRecordVersion = Version.tls10)) ∧
  -- §5.1 "The length MUST NOT exceed 2^14 bytes."
  r.fragment.length ≤ 2 ^ 14 ∧
  -- §5.1 "Application Data records MUST NOT be written to the wire
  -- unprotected".
  r.ctype ≠ ContentType.applicationData ∧
  -- §5.1 "Implementations MUST NOT send zero-length fragments of Handshake
  -- types".
  (r.ctype = ContentType.handshake → r.fragment ≠ []) ∧
  -- §5.1 "a record with an Alert type MUST contain exactly one message".
  (r.ctype = ContentType.alert → r.fragment.length = 2) ∧
  -- §5 and Appendix D.4: the change_cipher_spec record consists "of the
  -- single byte value 0x01".
  (r.ctype = ContentType.changeCipherSpec → r.fragment = [0x01])

/-- §5.2 – §5.4: what a sender may put on the wire as one protected record.
`aeadSeal` is the AEAD encryption (an input), `iv` the write IV and `seq` the
record's sequence number under the current key. -/
def ProtectedRecordOk (aeadSeal : Bytes → Bytes → Bytes → Bytes) (iv : Bytes) (seq : Nat)
    (content : Bytes) (ctype : UInt8) (padding : Nat) (r : TLSCiphertext)
    (nMin : Nat := 12) (nMax : Nat := 12) : Prop :=
  let inner := innerPlaintext content ctype padding
  -- §5.2 "opaque_type ... is always set to the value 23" and
  -- "legacy_record_version field is always 0x0303".
  r.opaqueType = ContentType.applicationData ∧
  r.legacyRecordVersion = Version.tls12 ∧
  -- the inner type is one this document defines, and not
  -- change_cipher_spec (§5: a protected change_cipher_spec is an error).
  (ctype = ContentType.handshake ∨ ctype = ContentType.alert ∨
    ctype = ContentType.applicationData) ∧
  -- §5.4 "the full encoded TLSInnerPlaintext MUST NOT exceed 2^14 + 1
  -- octets"; padding octets are zeros by construction ("Implementations
  -- MUST set the padding octets to all zeros before encrypting").
  inner.length ≤ 2 ^ 14 + 1 ∧
  -- §5.4 "MUST NOT send Handshake and Alert records that have a
  -- zero-length TLSInnerPlaintext.content".
  (ctype ≠ ContentType.applicationData → content ≠ []) ∧
  (ctype = ContentType.alert → content.length = 2) ∧
  -- §5.3: sequence numbers "should not wrap. If a TLS implementation would
  -- need to wrap a sequence number, it MUST either rekey (Section 4.6.3) or
  -- terminate the connection."
  seq < 2 ^ 64 ∧
  -- §5.3: every permitted TLS nonce has at least eight bytes.
  AeadNonceParametersOk nMin nMax ∧ iv.length = ivLength nMin ∧
  -- §5.2 AEADEncrypted = AEAD-Encrypt(write_key, nonce, additional_data,
  -- plaintext), and "An AEAD algorithm used in TLS 1.3 MUST NOT produce an
  -- expansion greater than 255 octets" (so the length stays within
  -- 2^14 + 256).
  r.encryptedRecord = aeadSeal (recordNonce iv seq) (additionalData r) inner ∧
  r.encryptedRecord.length ≤ inner.length + 255 ∧
  r.encryptedRecord.length ≤ 2 ^ 14 + 256

/-- §5.3: "Each sequence number is set to zero at the beginning of a
connection and whenever the key is changed; the first record transmitted
under a particular traffic key MUST use sequence number 0", and "The
appropriate sequence number is incremented by one after reading or writing
each record." The records written under one key carry 0, 1, 2, ... -/
def SequenceOk (seqs : List Nat) : Prop := seqs = List.range seqs.length

/-- §5.1: handshake messages that "can immediately precede a key change"
must end a record: "implementations MUST send these messages in alignment
with a record boundary". -/
def MustEndRecord (t : UInt8) : Prop :=
  t = HsType.clientHello ∨ t = HsType.endOfEarlyData ∨ t = HsType.serverHello ∨
  t = HsType.finished ∨ t = HsType.keyUpdate

/-- How a sender cut its handshake byte stream into records: each record
holds a slice of the stream, in order, and records of other types in
between. -/
inductive SentRecord where
  | handshake (slice : Bytes)
  | other (ctype : UInt8)

/-- §5.1 sender rules on fragmentation: "Handshake messages MUST NOT be
interleaved with other record types", and the alignment rule for
`MustEndRecord` messages. `msgs` are the handshake messages in order. -/
def FragmentationOk (msgs : List Handshake) (recs : List SentRecord) : Prop :=
  -- the handshake slices concatenate to the messages
  (recs.filterMap fun r => match r with
    | .handshake s => some s
    | .other _ => none).flatten = msgs.flatMap handshakeG.enc ∧
  -- no record of another type sits inside a message, and every
  -- MustEndRecord message ends a record: stated over cut points. A cut
  -- point is the stream offset at a record boundary.
  (∀ i, i < recs.length →
    let before := ((recs.take i).filterMap fun r => match r with
      | .handshake s => some s
      | .other _ => none).flatten.length
    let msgEnds := (List.range (msgs.length + 1)).map fun k =>
      ((msgs.take k).flatMap handshakeG.enc).length
    (∀ t, recs[i]? = some (.other t) → before ∈ msgEnds)) ∧
  (∀ k, k < msgs.length →
    ∀ m, msgs[k]? = some m → MustEndRecord m.msgType →
      let endOff := ((msgs.take (k + 1)).flatMap handshakeG.enc).length
      ∃ j, j ≤ recs.length ∧
        ((recs.take j).filterMap fun r => match r with
          | .handshake s => some s
          | .other _ => none).flatten.length = endOff)

/-! ## §6 Alerts -/

/-- §6 `Alert`: `AlertLevel level; AlertDescription description`. -/
structure AlertMsg where
  level : UInt8
  description : UInt8

def alertG : Grammar AlertMsg where
  enc a := [a.level, a.description]
  syn _ := True

/-- §6: what a received alert means. "In TLS 1.3, the severity is implicit
in the type of alert being sent, and the "level" field can safely be
ignored." -/
inductive AlertMeaning where
  /-- §6.1 close_notify: "the sender will not send any more messages on
  this connection". -/
  | closeNotify
  /-- §6.1 user_canceled: a closure alert canceling the handshake. -/
  | userCanceled
  /-- §6: "All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message. Unknown Alert types MUST be
  treated as error alerts." -/
  | error (description : UInt8)

/-- The meaning of a received alert, a function of the description only. -/
def alertMeaning (a : AlertMsg) : AlertMeaning :=
  if a.description = Alert.closeNotify then .closeNotify
  else if a.description = Alert.userCanceled then .userCanceled
  else .error a.description

/-- §6, §6.2: what a sender may put in an alert. -/
def AlertSendOk (a : AlertMsg) : Prop :=
  -- §6 "All the alerts listed in Section 6.2 MUST be sent with
  -- AlertLevel=fatal"
  (a.description ∈ Alert.ListedInErrorSection → a.level = AlertLevel.fatal) ∧
  -- AlertLevel has two values (§6 `enum { warning(1), fatal(2), (255) }`).
  (a.level = AlertLevel.warning ∨ a.level = AlertLevel.fatal)

/-- One endpoint's events, in order, for the connection-level rules. -/
inductive Ev where
  /-- Sent a handshake message of this type (KeyUpdate carries its
  request). -/
  | sendHandshake (t : UInt8) (keyUpdateRequest : Option UInt8)
  /-- Sent one Application Data record whose payload (the content, without
  padding or the inner content type byte) is `len` bytes. -/
  | sendApplicationData (len : Nat)
  | sendAlert (a : AlertMsg)
  /-- Closed the write side of the transport. -/
  | closeWrite
  /-- Received a handshake message; a HelloRetryRequest is `recvRetry`. -/
  | recvHandshake (t : UInt8) (keyUpdateRequest : Option UInt8)
  /-- Received a HelloRetryRequest (§4.1.4). -/
  | recvRetry
  | recvApplicationData
  | recvAlert (a : AlertMsg)
  /-- §6.1: give data received at this event index to the application.
  The index distinguishes buffered earlier data from data after closure. -/
  | deliver (receivedAt : Nat)
  /-- Met a fatal error condition (§6.2), with or without an alert to
  follow. -/
  | fatalError

def Ev.IsSend : Ev → Prop
  | .sendHandshake _ _ | .sendApplicationData _ | .sendAlert _ => True
  | _ => False

/-- The Application Data payload bytes an endpoint sends before its own
Finished: for a client, its 0-RTT data (§2.3; the other rules of `TraceOk`
allow no other application data before the Finished). -/
def earlyAppDataBytes : List Ev → Nat
  | [] => 0
  | .sendHandshake t _ :: rest => if t = HsType.finished then 0 else earlyAppDataBytes rest
  | .sendApplicationData n :: rest => n + earlyAppDataBytes rest
  | _ :: rest => earlyAppDataBytes rest

/-- The connection-level rules of §2, §4.4.4, §4.5, §4.6.3, §6, §6.1 and
§6.2 over an endpoint's event sequence. `earlyDataOffered` is whether this
endpoint is a client whose first ClientHello carried "early_data" (§2.3,
§4.2.10). A server needs no such flag: it sends its Finished in its first
flight and "MAY send data after sending their first flight" (§4.4.4), which
is after its Finished. `maxEarlyData` is, for a client sending 0-RTT data
with a PSK from a NewSessionTicket, that ticket's max_early_data_size
(§4.2.10: "The PSK used to encrypt the early data MUST be the first PSK
listed in the client's "pre_shared_key" extension"); `none` otherwise
(RFC 8446 sets this limit only through a ticket). -/
def TraceOk (earlyDataOffered : Bool) (maxEarlyData : Option UInt32) (tr : List Ev) : Prop :=
  -- §6.2 "Upon transmission or receipt of a fatal alert message, both
  -- parties MUST immediately close the connection"; "MUST close the
  -- connection without sending or receiving any additional data".
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.sendAlert a) → Alert.IsError a.description →
    ∀ e : Ev, tr[j]? = some e → e = .closeWrite) ∧
  -- §6 "Upon receiving an error alert, the TLS implementation ... MUST NOT
  -- allow any further data to be sent or received on the connection."
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.recvAlert a) → Alert.IsError a.description →
    ∀ e : Ev, tr[j]? = some e → e = .closeWrite) ∧
  -- §6.1 close_notify: "the sender will not send any more messages on this
  -- connection".
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.sendAlert a) → a.description = Alert.closeNotify →
    ∀ e : Ev, tr[j]? = some e → ¬ e.IsSend) ∧
  -- §6.1 "Each party MUST send a "close_notify" alert before closing its
  -- write side of the connection, unless it has already sent some error
  -- alert." A party that received an error alert closes at once without
  -- sending anything (§6.2 "Upon transmission or receipt of a fatal alert
  -- message, both parties MUST immediately close the connection", §6
  -- "MUST NOT allow any further data to be sent").
  -- §6.2 "Whenever an implementation encounters a fatal error condition,
  -- it SHOULD send an appropriate fatal alert and MUST close the
  -- connection", so after a fatal error closing without an alert is
  -- allowed too.
  (∀ j : Nat, tr[j]? = some .closeWrite →
    (∃ i, i < j ∧ tr[i]? = some .fatalError) ∨
    ∃ i a, i < j ∧
      ((tr[i]? = some (.sendAlert a) ∧
        (a.description = Alert.closeNotify ∨ Alert.IsError a.description)) ∨
       (tr[i]? = some (.recvAlert a) ∧ Alert.IsError a.description))) ∧
  -- §6.2 after a fatal error the implementation "MUST close the
  -- connection without sending or receiving any additional data": at most
  -- the error alert, then the close.
  (∀ (i j : Nat), i < j → tr[i]? = some .fatalError → ∀ e : Ev, tr[j]? = some e →
    e = .closeWrite ∨ ∃ a, e = .sendAlert a ∧ Alert.IsError a.description) ∧
  -- §6.1 "Any data received after a closure alert has been received MUST
  -- be ignored."
  (∀ (i j receivedAt : Nat) (a : AlertMsg), i < j →
    tr[i]? = some (.recvAlert a) → Alert.IsClosure a.description →
    tr[j]? = some (.deliver receivedAt) → receivedAt < i) ∧
  (∀ (j receivedAt : Nat), tr[j]? = some (.deliver receivedAt) →
    receivedAt < j ∧ tr[receivedAt]? = some .recvApplicationData) ∧
  -- §6 alert contents.
  (∀ (i : Nat) (a : AlertMsg), tr[i]? = some (.sendAlert a) → AlertSendOk a) ∧
  -- §2: "Application Data MUST NOT be sent prior to sending the Finished
  -- message, except as specified in Section 2.3." The 0-RTT exception
  -- covers data "in its first flight" (§2.3) after the first ClientHello,
  -- and ends: at EndOfEarlyData, which "indicates that all 0-RTT
  -- application_data messages, if any, have been transmitted" (§4.5), and
  -- at a HelloRetryRequest, after which "A client MUST NOT include the
  -- "early_data" extension in its followup ClientHello" (§4.2.10), so no
  -- 0-RTT is offered any more.
  (∀ (j len : Nat), tr[j]? = some (.sendApplicationData len) →
    (∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.finished none)) ∨
    (earlyDataOffered = true ∧
      (∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.clientHello none)) ∧
      (∀ i, i < j → tr[i]? ≠ some (.sendHandshake HsType.endOfEarlyData none)) ∧
      (∀ i, i < j → tr[i]? ≠ some .recvRetry))) ∧
  -- §4.6.1 max_early_data_size: "The maximum amount of 0-RTT data that the
  -- client is allowed to send when using this ticket, in bytes. Only
  -- Application Data payload (i.e., plaintext but not padding or the inner
  -- content type byte) is counted."
  (∀ m : UInt32, maxEarlyData = some m → earlyAppDataBytes tr ≤ m.toNat) ∧
  -- §4.6.3 "This message can be sent by either peer after it has sent a
  -- Finished message."
  (∀ (j : Nat) (r : Option UInt8), tr[j]? = some (.sendHandshake HsType.keyUpdate r) →
    ∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.finished none)) ∧
  -- §4.6.3 "If the request_update field is set to "update_requested", then
  -- the receiver MUST send a KeyUpdate of its own with request_update set
  -- to "update_not_requested" prior to sending its next Application Data
  -- record."
  (∀ i j : Nat, i < j →
    tr[i]? = some (.recvHandshake HsType.keyUpdate (some KeyUpdateRequest.updateRequested)) →
    ∀ len, tr[j]? = some (.sendApplicationData len) →
    ∃ k, i < k ∧ k < j ∧
      tr[k]? = some (.sendHandshake HsType.keyUpdate (some KeyUpdateRequest.updateNotRequested))) ∧
  -- §4.6.3 a KeyUpdate sent carries one of the two defined values.
  (∀ (i : Nat) (t r : UInt8), tr[i]? = some (.sendHandshake t (some r)) → t = HsType.keyUpdate ∧
    (r = KeyUpdateRequest.updateNotRequested ∨ r = KeyUpdateRequest.updateRequested)) ∧
  (∀ i : Nat, tr[i]? = some (.sendHandshake HsType.keyUpdate none) → False)

/-! ## Sender rules for handshake messages -/

/-- §9.1: what an implementation supports, with the mandatory-to-implement
floor. "In the absence of an application profile standard specifying
otherwise" (a Fictionet stack follows no such profile): "A TLS-compliant
application MUST implement the TLS_AES_128_GCM_SHA256 [GCM] cipher suite";
"MUST support digital signatures with rsa_pkcs1_sha256 (for certificates),
rsa_pss_rsae_sha256 (for CertificateVerify and certificates), and
ecdsa_secp256r1_sha256"; "MUST support key exchange with secp256r1 (NIST
P-256)". These bind what the implementation can do, not what one
connection offers; each connection's policy draws from them (§9.3: an
endpoint "MUST support all parameters advertised"). -/
structure Implementation where
  suites : List UInt16
  groups : List UInt16
  /-- Schemes it can sign and verify CertificateVerify messages with. -/
  cvSchemes : List UInt16
  /-- Schemes it can verify certificate signatures with. -/
  certSchemes : List UInt16
  mtiSuite : Suite.aes128GcmSha256 ∈ suites
  mtiGroup : Group.secp256r1 ∈ groups
  mtiCv : Sig.rsaPssRsaeSha256 ∈ cvSchemes ∧ Sig.ecdsaSecp256r1Sha256 ∈ cvSchemes
  mtiCert : Sig.rsaPkcs1Sha256 ∈ certSchemes ∧ Sig.rsaPssRsaeSha256 ∈ certSchemes ∧
    Sig.ecdsaSecp256r1Sha256 ∈ certSchemes

/-- §4.2.10, §4.2.11 and §4.6.1: a PSK's origin. Ticket ages are measured
from receipt; the original connection supplies its suite, ALPN and server
certificate. An external PSK has a configured hash, defaulting to SHA-256. -/
inductive PskOrigin where
  | external (identity : Bytes) (hash : Option HashAlg) (suite : UInt16)
      (alpn : Option Bytes) (earlyAllowed : Bool)
  | ticket (message : NewSessionTicket) (ageMs : Nat) (suite : UInt16)
      (alpn : Option Bytes) (serverCertificate : Bytes)

/-- §4.2.11: the identity labels the corresponding key. -/
def PskOrigin.identity : PskOrigin → Bytes
  | .external identity _ _ _ _ => identity
  | .ticket t _ _ _ _ => t.ticket

/-- §4.2.11, §4.2.11.1: hash and ticket metadata used by binder and age
computations. A ticket suite outside this specification has no TLS 1.3 hash. -/
def PskOrigin.info : PskOrigin → Option (HashAlg × Option (Nat × UInt32 × UInt32))
  | .external _ h _ _ _ => some (h.getD .sha256, none)
  | .ticket t age suite _ _ =>
    (suiteHash suite).map fun h => (h, some (age, t.ticketAgeAdd, t.ticketLifetime))

/-- §4.2.10: the exact version, suite and ALPN for the early-data PSK;
ticket PSKs permit early data only when their ticket carries early_data. -/
def PskOrigin.EarlyParameters (p : PskOrigin) (suite : UInt16) (alpn : Option Bytes)
    (limit : Option UInt32) : Prop :=
  match p with
  | .external _ _ s a allowed => allowed = true ∧ suite = s ∧ alpn = a ∧ limit = none
  | .ticket t _ s a _ => suite = s ∧ alpn = a ∧
      ∃ n, ExtIs t.extensions ExtType.earlyData earlyDataNST n ∧ limit = some n

/-- What a client knows when it builds a ClientHello. -/
structure ClientPolicy where
  impl : Implementation
  /-- Everything the client is prepared to negotiate (§9.3: "A client
  sending a ClientHello MUST support all parameters advertised in it"). -/
  suites : List UInt16
  groups : List UInt16
  sigSchemes : List UInt16
  suitesSupported : ∀ s ∈ suites, s ∈ impl.suites
  groupsSupported : ∀ g ∈ groups, g ∈ impl.groups
  /-- "signature_algorithms" covers CertificateVerify and, without
  "signature_algorithms_cert", certificates too (§4.2.3). -/
  sigSchemesSupported : ∀ s ∈ sigSchemes, s ∈ impl.cvSchemes ∨ s ∈ impl.certSchemes
  /-- A session ID cached from a pre-TLS 1.3 server, if any (§4.1.2). -/
  cachedSessionId : Option Bytes
  /-- The client wants the server to authenticate with a certificate. -/
  wantsCertAuth : Bool
  /-- For each offered PSK, in identity order: its hash and, for a ticket,
  the ticket's age in milliseconds, ticket_age_add and ticket_lifetime. -/
  psks : List (HashAlg × Option (Nat × UInt32 × UInt32))
  /-- §4.2.11: provenance, in the same order as the offered identities. -/
  pskOrigins : List PskOrigin
  pskOriginsMatch : pskOrigins.length = psks.length ∧
    ∀ (i : Nat) (p : PskOrigin), pskOrigins[i]? = some p → p.info = psks[i]?
  /-- §4.6.1: certificate-library name validation, not equality with the
  old SNI. This allows resumption under another name covered by the cert. -/
  certificateValidForName : Bytes → Option Bytes → Prop
  /-- The binder_key of each offered PSK, in identity order (§7.1, an
  input). -/
  binderKey : Nat → Bytes
  /-- The functions of each hash algorithm. -/
  fns : HashAlg → HashFns
  /-- §4.2.11.2: binders use the PSK's hash and its output length. -/
  fnsValid : ∀ h, (fns h).Valid h
  /-- RFC 9001 §8.2: what carries the handshake. -/
  transport : Transport

/-- §4.2.11.2: every binder of the offered PSKs `psks` (in identity order,
with binder keys `binderKey`) in ClientHello `ch` is the value
`expectedBinder` fixes. `prior` is ClientHello1 and the HelloRetryRequest
when `ch` is ClientHello2. -/
def BindersOk (fns : HashAlg → HashFns) (binderKey : Nat → Bytes)
    (psks : List (HashAlg × Option (Nat × UInt32 × UInt32)))
    (prior : Option (Handshake × Handshake)) (ch : ClientHello) (o : OfferedPsks) : Prop :=
  ∀ k p, psks[k]? = some p →
    o.binders[k]? = some (expectedBinder p.1 (fns p.1) (binderKey k) prior ch o.binders)

/-- The PSKs of the second ClientHello: those of the first whose `keep`
entry is true, in order, each ticket's age taken anew at the time the
second hello is sent (`ages k` for PSK `k`): §4.1.2 "recomputing the
"obfuscated_ticket_age" and binder values". -/
def keptPsks (psks : List (HashAlg × Option (Nat × UInt32 × UInt32))) (ages : Nat → Nat)
    (keep : List Bool) : List (HashAlg × Option (Nat × UInt32 × UInt32)) :=
  ((List.range psks.length).zip keep).filterMap fun kb =>
    if kb.2 then
      (psks[kb.1]?).map fun p => (p.1, p.2.map fun t => (ages kb.1, t.2.1, t.2.2))
    else none

/-- The indices into the first ClientHello's PSKs of those kept in the
second, in order. -/
def keptIndices (n : Nat) (keep : List Bool) : List Nat :=
  ((List.range n).zip keep).filterMap fun kb => if kb.2 then some kb.1 else none

/-- What a client knows of each PSK it offers: its hash and, for a ticket,
the ticket's age in milliseconds when the ClientHello is sent, its
ticket_age_add and its ticket_lifetime. -/
abbrev PskInfo := HashAlg × Option (Nat × UInt32 × UInt32)

/-- §4.2.11: the "pre_shared_key" extension a client sends for the PSKs
`psks`, in identity order. Binders are "one for each value in the
identities list"; each binder is an HMAC output of the PSK's hash
(§4.2.11.2: computed "in the same way as the Finished message"); ticket
ages per §4.2.11.1 ("obfuscated_ticket_age" is the age "added to the
ticket_age_add value ... modulo 2^32"), and "Clients MUST NOT attempt to
use tickets which have ages greater than the "ticket_lifetime" value";
§4.6.1 "Clients MUST NOT cache tickets for longer than 7 days". -/
def PskOfferOk (psks : List PskInfo) (o : OfferedPsks) : Prop :=
  o.identities.length = psks.length ∧ o.binders.length = psks.length ∧
  ∀ k : Nat, k < psks.length → ∀ p, psks[k]? = some p →
    (∀ b, o.binders[k]? = some b → b.length = p.1.length) ∧
    ∀ (ageMs : Nat) (add life : UInt32), p.2 = some (ageMs, add, life) →
      (∀ i, o.identities[k]? = some i → i.obfuscatedTicketAge = obfuscatedAge ageMs add) ∧
      ageMs ≤ life.toNat * 1000 ∧ ageMs ≤ 604800 * 1000

/-- §4.2.11 and §4.6.1: the host name in the current ClientHello. RFC 6066
§3 lets a ServerNameList carry entries of other name types, delimited by
their 16-bit length (`serverNameG`); a list with no host_name entry names no
host, the same as an absent extension. -/
def ClientHello.ServerName (ch : ClientHello) (name : Option Bytes) : Prop :=
  (name = none ∧ (¬ HasExt ch.exts ExtType.serverName ∨
    ∃ ns, ExtIs ch.exts ExtType.serverName serverNameListG ns ∧
      ∀ n ∈ ns, n.nameType ≠ hostNameType)) ∨
  ∃ ns n, ExtIs ch.exts ExtType.serverName serverNameListG ns ∧
    n ∈ ns ∧ n.nameType = hostNameType ∧ name = some n.name

/-- §4.6.1: a resumption identity is bound to its ticket and the new SNI
must be valid for the original server certificate. -/
def ClientPskOriginsOk (pol : ClientPolicy) (ch : ClientHello) (o : OfferedPsks) : Prop :=
  ∀ (i : Nat) (p : PskOrigin), pol.pskOrigins[i]? = some p →
    (∃ identity : PskIdentity, o.identities[i]? = some identity ∧ identity.identity = p.identity) ∧
    (∀ t age suite alpn cert, p = .ticket t age suite alpn cert →
      ∃ name, ch.ServerName name ∧ pol.certificateValidForName cert name)

/-- §4.2.10: a client's early records use exactly the first offered PSK
and its stored parameters. The key schedule supplies the key for this
identity; choosing a different identity does not satisfy this predicate. -/
def ClientEarlyDataOk (pol : ClientPolicy) (ch : ClientHello) (identity : Bytes)
    (suite : UInt16) (alpn : Option Bytes) (limit : Option UInt32) : Prop :=
  HasExt ch.exts ExtType.earlyData ∧
  ∃ p o first, pol.pskOrigins.head? = some p ∧ OfferedPsksOf ch o ∧
    o.identities.head? = some first ∧ first.identity = p.identity ∧
    identity = p.identity ∧ p.EarlyParameters suite alpn limit ∧
    ∃ info, p.info = some info ∧ suiteHash suite = some info.1

/-- §4.1.2, §4.2 and the extension sections: the first ClientHello a client
sends. -/
def ClientHelloOk (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  -- §4.1.2 "the legacy_version field MUST be set to 0x0303"
  ch.legacyVersion = Version.tls12 ∧
  clientHelloG.syn ch ∧
  -- §4.1.2 legacy_session_id: the cached pre-TLS 1.3 session ID, or "a new
  -- 32-byte value" (compatibility mode), or "a zero-length vector".
  (ch.legacySessionId = [] ∨ ch.legacySessionId.length = 32 ∨
    pol.cachedSessionId = some ch.legacySessionId) ∧
  -- §4.1.2 "For every TLS 1.3 ClientHello, this vector MUST contain exactly
  -- one byte, set to zero"
  ch.legacyCompressionMethods = [0] ∧
  -- §9.3 every advertised parameter is supported; RFC 8701 §3.1 "A client
  -- MAY select one or more GREASE cipher suite values and advertise them
  -- in the "cipher_suites" field."
  (∀ s ∈ ch.cipherSuites, s ∈ pol.suites ∨ IsGrease s) ∧
  ch.extensions.isSome ∧
  -- §4.2 no duplicates; §4.2.11 "pre_shared_key" last
  NoDupExts ch.exts ∧
  (HasExt ch.exts ExtType.preSharedKey →
    ch.exts.getLast?.map (·.etype) = some ExtType.preSharedKey) ∧
  -- every extension sent is one the ClientHello may carry, with a valid
  -- body (§4.2 table and grammars), or quic_transport_parameters over QUIC,
  -- or RFC 8701 §3.1: "A client MAY select one or more GREASE extension
  -- values and advertise them as extensions with varying length and
  -- contents."
  (∀ e ∈ ch.exts, ExtSendOk pol.transport .ch e ∨ IsGrease e.etype) ∧
  -- RFC 9001 §8.2: quic_transport_parameters exactly when QUIC carries it
  (pol.transport = .quic ↔ HasExt ch.exts ExtType.quicTransportParameters) ∧
  -- §4.2.1 "Implementations of this specification MUST send this
  -- extension in the ClientHello containing all versions of TLS which they
  -- are prepared to negotiate (for this specification, that means
  -- minimally 0x0304"; a TLS 1.3-only client lists no older version
  -- (§9.3). §4.1.2 "TLS 1.3 ClientHellos are identified as having ... a
  -- supported_versions extension present with 0x0304 as the highest
  -- version indicated therein." RFC 8701 §3.1 "A client MAY select one or
  -- more GREASE version values and advertise them in the
  -- "supported_versions" extension"; they are not versions, so "highest"
  -- is among the others.
  (∃ vs, ExtIs ch.exts ExtType.supportedVersions supportedVersionsCH vs ∧
    Version.tls13 ∈ vs ∧
    ∀ v ∈ vs, v = Version.tls13 ∨ IsGrease v) ∧
  -- §9.2: without "pre_shared_key", both "signature_algorithms" and
  -- "supported_groups"; "supported_groups" iff "key_share".
  (¬ HasExt ch.exts ExtType.preSharedKey →
    HasExt ch.exts ExtType.signatureAlgorithms ∧ HasExt ch.exts ExtType.supportedGroups) ∧
  (HasExt ch.exts ExtType.supportedGroups ↔ HasExt ch.exts ExtType.keyShare) ∧
  -- §4.2.3 "Clients which desire the server to authenticate itself via a
  -- certificate MUST send the "signature_algorithms" extension."
  (pol.wantsCertAuth = true → HasExt ch.exts ExtType.signatureAlgorithms) ∧
  -- §4.2.9 "A client MUST provide a "psk_key_exchange_modes" extension if
  -- it offers a "pre_shared_key" extension."
  (HasExt ch.exts ExtType.preSharedKey → HasExt ch.exts ExtType.pskKeyExchangeModes) ∧
  -- §4.2.10 a client sending early data "MUST supply both the
  -- "pre_shared_key" and "early_data" extensions".
  (HasExt ch.exts ExtType.earlyData → HasExt ch.exts ExtType.preSharedKey) ∧
  -- §4.2.2 "Clients MUST NOT use cookies in their initial ClientHello".
  ¬ HasExt ch.exts ExtType.cookie ∧
  -- §4.2.7 / §9.3 groups offered are supported; RFC 8701 §3.1 "A client
  -- MAY select one or more GREASE named group values and advertise them in
  -- the "supported_groups" extension".
  (∀ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs →
    ∀ g ∈ gs, g ∈ pol.groups ∨ IsGrease g) ∧
  -- §4.2.8 shares: distinct groups, listed in "supported_groups", in the
  -- same order; values valid for their groups (§4.2.8.1, §4.2.8.2). RFC
  -- 8701 §3.1 lets a client send shares for GREASE groups it listed, whose
  -- "key_exchange" field "MAY be any value": `SentShareValid` holds of any
  -- value for them (`sentShareValid_grease`).
  (∀ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks →
    (ks.map (·.group)).Nodup ∧
    (∃ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs ∧ SharesFollowGroups ks gs) ∧
    ∀ e ∈ ks, SentShareValid e.group e.keyExchange) ∧
  -- §4.2.3 signature schemes: supported (§9.3); "Clients offering these
  -- values [SHA-1] MUST list them as the lowest priority"; unallocated
  -- TLS 1.2 pairs "MUST NOT be offered". RFC 8701 §3.1 "A client MAY
  -- select one or more GREASE signature algorithm values and advertise
  -- them in the "signature_algorithms" or "signature_algorithms_cert"
  -- extensions, if sent."
  (∀ ss, ExtIs ch.exts ExtType.signatureAlgorithms signatureSchemeListG ss →
    (∀ s ∈ ss, (s ∈ pol.sigSchemes ∨ IsGrease s) ∧ ¬ Sig.IsUnallocatedLegacyPair s) ∧
    ∀ i j : Nat, i < j → ∀ s t : UInt16, ss[i]? = some s → ss[j]? = some t →
      Sig.IsLegacySha1 s → Sig.IsLegacySha1 t) ∧
  (∀ ss, ExtIs ch.exts ExtType.signatureAlgorithmsCert signatureSchemeListG ss →
    (∀ s ∈ ss, (s ∈ pol.impl.certSchemes ∨ IsGrease s) ∧ ¬ Sig.IsUnallocatedLegacyPair s) ∧
    ∀ i j : Nat, i < j → ∀ s t : UInt16, ss[i]? = some s → ss[j]? = some t →
      Sig.IsLegacySha1 s → Sig.IsLegacySha1 t) ∧
  -- §4.2.11: binders "one for each value in the identities list"; each
  -- binder is an HMAC output of the PSK's hash (§4.2.11.2: computed "in the
  -- same way as the Finished message"); ticket ages per §4.2.11.1:
  -- "Clients MUST NOT attempt to use tickets which have ages greater than
  -- the "ticket_lifetime" value", and §4.6.1 "Clients MUST NOT cache
  -- tickets for longer than 7 days".
  (∀ o, OfferedPsksOf ch o → PskOfferOk pol.psks o ∧ ClientPskOriginsOk pol ch o) ∧
  (HasExt ch.exts ExtType.earlyData →
    ∃ identity suite alpn limit, ClientEarlyDataOk pol ch identity suite alpn limit) ∧
  -- §4.2.11.2 each binder's value: over Transcript-Hash(Truncate(ClientHello1)).
  (∀ o, OfferedPsksOf ch o → BindersOk pol.fns pol.binderKey pol.psks none ch o) ∧
  -- RFC 6066 §3: one name per type; host names without a trailing dot and
  -- not IP literals.
  (∀ ns, ExtIs ch.exts ExtType.serverName serverNameListG ns →
    (ns.map (·.nameType)).Nodup ∧
    ∀ n ∈ ns, n.nameType = hostNameType →
      DnsHostName n.name) ∧
  -- RFC 7685 §3 padding is zeros.
  (∀ e ∈ ch.exts, e.etype = ExtType.padding → PaddingBody e.data)

/-- §4.1.2: the second ClientHello after a HelloRetryRequest, from a client
with policy `pol` (the one its first ClientHello `ch1` was built from).
`ages k` is the age in milliseconds of ticket `k` when the second hello is
sent. The client may remove exactly the PSKs whose hash is not the hash of
the HelloRetryRequest's cipher suite ("(optionally) removing any PSKs which
are incompatible with the server's indicated cipher suite"); each kept PSK
follows the same rules as in the first ClientHello, with its age and binder
recomputed. -/
def SecondClientHelloOk (pol : ClientPolicy) (ages : Nat → Nat)
    (ch1 : ClientHello) (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  let droppable : Nat → PskIdentity → Prop := fun k _ =>
    ∃ p, pol.psks[k]? = some p ∧ suiteHash hrr.cipherSuite ≠ some p.1
  ClientHelloOk pol ch1 ∧ hrr.IsRetry ∧
  clientHelloG.syn ch2 ∧ RetryHelloOk droppable ch1 hrr ch2 ∧
  -- §4.1.4: the retry must actually change the ClientHello, including
  -- the mandatory early-data removal or recomputed PSK values. §4.1.2
  -- counts "recomputing the "obfuscated_ticket_age" and binder values" as
  -- the change to "pre_shared_key", and the clause below fixes the new
  -- binders over Transcript-Hash(ClientHello1, HelloRetryRequest, ...); an
  -- external PSK keeps age 0, and the binder contract does not make the new
  -- value differ from the old, so the encoding may repeat in that case.
  (clientHelloG.enc ch2 ≠ clientHelloG.enc ch1 ∨ HasExt ch2.exts ExtType.preSharedKey) ∧
  -- §4.1.2, §4.2.11: the kept PSKs, with recomputed ages and binders of
  -- their hash's length; the age and lifetime limits as for any ticket.
  (∀ o1 o2, OfferedPsksOf ch1 o1 → OfferedPsksOf ch2 o2 →
    ∃ keep, PsksKept droppable o1 keep o2.identities ∧
      PskOfferOk (keptPsks pol.psks ages keep) o2 ∧
      -- §4.2.11.2 the recomputed binders, over Transcript-Hash(ClientHello1,
      -- HelloRetryRequest, Truncate(ClientHello2)).
      BindersOk pol.fns
        (fun j => pol.binderKey ((keptIndices pol.psks.length keep).getD j 0))
        (keptPsks pol.psks ages keep) (some (clientHelloMsg ch1, serverHelloMsg hrr)) ch2 o2) ∧
  -- time runs forward between the two hellos
  (∀ k p (ageMs : Nat) (add life : UInt32), pol.psks[k]? = some p →
    p.2 = some (ageMs, add, life) → ageMs ≤ ages k) ∧
  -- §9.2 holds of this ClientHello too: "If not containing a
  -- "pre_shared_key" extension, it MUST contain both a
  -- "signature_algorithms" extension and a "supported_groups" extension."
  (¬ HasExt ch2.exts ExtType.preSharedKey →
    HasExt ch2.exts ExtType.signatureAlgorithms ∧ HasExt ch2.exts ExtType.supportedGroups) ∧
  NoDupExts ch2.exts ∧
  (HasExt ch2.exts ExtType.preSharedKey →
    ch2.exts.getLast?.map (·.etype) = some ExtType.preSharedKey) ∧
  (∀ e ∈ ch2.exts, ExtSendOk pol.transport .ch e ∨ IsGrease e.etype) ∧
  (pol.transport = .quic ↔ HasExt ch2.exts ExtType.quicTransportParameters) ∧
  -- the new share is valid for its group (§4.2.8.1, §4.2.8.2)
  (∀ ks, ExtIs ch2.exts ExtType.keyShare keyShareCH ks → ∀ e ∈ ks, SentShareValid e.group e.keyExchange)

/-- §8.2: two ClientHellos agree on their validated sections. When a
server decides on 0-RTT it has verified one binder, that of the first
identity (§4.2.10: to accept early data it "MUST have ... selected the
first key offered in the client's "pre_shared_key" extension"; §8.2: "the
server first verifies the PSK binder as described in Section 4.2.11"). That
binder covers the ClientHello up to the binders list (§4.2.11.2,
`truncateClientHello`), so the validated sections are the truncated
ClientHello and the first binder. The other binders are not validated: "if
the client sends PSKs A and B but the server prefers A, then the attacker
can change the binder for B without affecting the binder for A." -/
def ZeroRttValidatedEq (ch ch' : ClientHello) : Prop :=
  ∃ o o', OfferedPsksOf ch o ∧ OfferedPsksOf ch' o' ∧
    truncateClientHello (handshakeG.enc (clientHelloMsg ch)) o.binders =
      truncateClientHello (handshakeG.enc (clientHelloMsg ch')) o'.binders ∧
    o.binders.head? = o'.binders.head?

/-- What a server knows when it answers a ClientHello. -/
structure ServerPolicy where
  impl : Implementation
  suites : List UInt16
  groups : List UInt16
  /-- Schemes it can sign a CertificateVerify with. -/
  sigSchemes : List UInt16
  suitesSupported : ∀ s ∈ suites, s ∈ impl.suites
  groupsSupported : ∀ g ∈ groups, g ∈ impl.groups
  sigSchemesSupported : ∀ s ∈ sigSchemes, s ∈ impl.cvSchemes
  /-- Application protocols it supports; empty when it does not use ALPN. -/
  alpn : List Bytes
  /-- For each offered PSK index: the PSK's hash if the server knows the
  identity. -/
  pskHash : Nat → Option HashAlg
  /-- The binder_key of the PSK at each offered index the server knows
  (§7.1, an input). -/
  binderKey : Nat → Bytes
  /-- The functions of each hash algorithm. -/
  fns : HashAlg → HashFns
  /-- §4.2.11.2: binder verification uses the hash's stated length. -/
  fnsValid : ∀ h, (fns h).Valid h
  /-- When this ClientHello is ClientHello2: ClientHello1 and the
  HelloRetryRequest, as the binder transcript uses them (§4.2.11.2). A
  stateless server (§4.2.2) recovers Hash(ClientHello1) from its cookie,
  which is all of ClientHello1 the transcript uses (`expectedBinder`). -/
  prior : Option (Handshake × Handshake)
  /-- The offered PSK the server selected to accept, before validating its
  binder, if any (§4.2.11: servers "SHOULD select a single PSK and validate
  solely the binder that corresponds to that PSK"; "If no acceptable PSKs
  are found, the server SHOULD perform a non-PSK handshake if possible"). -/
  selectedPsk : Option Nat
  /-- The server selects only an identity it knows. -/
  selectedKnown : ∀ i, selectedPsk = some i → pskHash i ≠ none
  /-- The server used the ClientHello's "server_name" to select its
  certificate or other aspects of its security policy (RFC 6066 §3: a
  server "MAY use the information contained in the extension to guide its
  selection of an appropriate certificate to return to the client, and/or
  other aspects of security policy"). -/
  usesSni : ClientHello → Bool
  /-- Only a name the client sent can be used. -/
  usesSniSent : ∀ ch, usesSni ch = true → HasExt ch.exts ExtType.serverName
  /-- Early data parameters match those of the PSK at index 0: "The TLS
  version number", "The selected cipher suite", "The selected ALPN
  protocol, if any" (§4.2.10). -/
  earlyDataParamsMatch : UInt16 → Option Bytes → Prop
  /-- §4.2.10: provenance of the first offered PSK. -/
  earlyDataOrigin : Option PskOrigin
  earlyDataParameters : ∀ suite alpn,
    earlyDataParamsMatch suite alpn ↔
      ∃ (p : PskOrigin) (limit : Option UInt32),
        earlyDataOrigin = some p ∧ p.EarlyParameters suite alpn limit
  /-- §4.2.11.1, §8.3: the server's clock, in milliseconds, when it
  received this ClientHello. A server that sent a HelloRetryRequest reads
  it again for ClientHello2, whose ticket ages the client recomputed
  (§4.1.2). -/
  answeredAt : Nat
  /-- §4.2.10: ticket and elapsed time since issuance for an offered
  resumption PSK, at `answeredAt`; none denotes an external PSK. -/
  pskTicket : Nat → Option (NewSessionTicket × Nat)
  /-- §4.2.10: the small tolerance chosen by the server, in milliseconds.
  It is a configured parameter, not chosen separately for each ticket. -/
  ticketAgeToleranceMs : Nat
  /-- §4.2.10: observations of age validation: index, deobfuscated age,
  and whether it is within the configured tolerance. -/
  ticketAgeChecks : List (Nat × Nat × Bool)
  /-- §4.2.10: a ticket used for early data cannot masquerade as an
  external PSK to omit the mandatory age validation. -/
  earlyTicketSource : ∀ t age suite alpn cert,
    earlyDataOrigin = some (.ticket t age suite alpn cert) →
      ∃ elapsed, pskTicket 0 = some (t, elapsed)
  /-- RFC 6066 §3: the configured names the server recognizes. -/
  recognizesName : Bytes → Prop
  /-- RFC 9001 §8.2: what carries the handshake. -/
  transport : Transport
  /-- §8: the ClientHellos for which this server instance ("a machine, a
  thread, or any other entity within the relevant serving infrastructure")
  accepted 0-RTT before it answers this one. -/
  zeroRttAccepted : List ClientHello
  /-- §8.2: the instance's record of accepted 0-RTT handshakes reports a
  match for this ClientHello: an apparent replay. A data store "with false
  positives, such as Bloom filters" reports more ClientHellos than it
  recorded. -/
  apparentReplay : ClientHello → Prop
  /-- §8: "The server MUST ensure that any instance of it ... would accept
  0-RTT for the same 0-RTT handshake at most once": the record reports
  every ClientHello the instance accepted 0-RTT for. -/
  replayRecorded : ∀ ch ∈ zeroRttAccepted, apparentReplay ch
  /-- §8.2: "The server MUST derive the storage key only from validated
  sections of the ClientHello." So the record's answer is the same for two
  ClientHellos that differ only outside them. -/
  replayKeyValidated : ∀ ch ch', ZeroRttValidatedEq ch ch' →
    (apparentReplay ch ↔ apparentReplay ch')

/-- §4.2.10: ticket-age validation is mandatory when early data is
offered for a selected resumption PSK. Rejection of stale 0-RTT is a
SHOULD, so the check's result is recorded without turning it into a MUST.
External PSKs have no age check (§4.2.11). -/
def ServerTicketAgeOk (pol : ServerPolicy) (ch : ClientHello) : Prop :=
  HasExt ch.exts ExtType.earlyData → ∀ i t elapsed,
    pol.selectedPsk = some i → pol.pskTicket i = some (t, elapsed) →
    ∃ (o : OfferedPsks) (identity : PskIdentity), OfferedPsksOf ch o ∧ o.identities[i]? = some identity ∧
      identity.identity = t.ticket ∧
      let age := (identity.obfuscatedTicketAge.toNat + 2 ^ 32 - t.ticketAgeAdd.toNat) % 2 ^ 32
      (i, age, decide (age ≤ elapsed + pol.ticketAgeToleranceMs ∧
        elapsed ≤ age + pol.ticketAgeToleranceMs)) ∈ pol.ticketAgeChecks

/-- §4.2.11: the binder at index `i` of ClientHello `ch` is present and
validates: "If this value is not present or does not validate, the server
MUST abort the handshake." It validates when it equals the value
§4.2.11.2 fixes for the PSK's hash and binder_key (`expectedBinder`). -/
def ServerPolicy.binderValid (pol : ServerPolicy) (ch : ClientHello) (i : Nat) : Prop :=
  ∃ o h, OfferedPsksOf ch o ∧ pol.pskHash i = some h ∧
    o.binders[i]? = some (expectedBinder h (pol.fns h) (pol.binderKey i) pol.prior ch o.binders)

/-- The key exchange a server picked. -/
inductive KeyChoice where
  /-- (EC)DHE with certificate authentication. -/
  | dhe (group : UInt16)
  /-- PSK-only (psk_ke). -/
  | psk (index : Nat)
  /-- PSK with (EC)DHE (psk_dhe_ke). -/
  | pskDhe (index : Nat) (group : UInt16)

/-- §4.1.1, §4.2.8, §4.2.9, §4.2.11: the key exchange choices a server may
make for a ClientHello, as a relation. -/
def KeyChoiceOk (pol : ServerPolicy) (ch : ClientHello) (suite : UInt16) : KeyChoice → Prop
  | .dhe g =>
    -- §4.1.1 the group is mutually supported; RFC 8701 §3.2 "Servers MUST
    -- NOT negotiate any GREASE value when offered in a ClientHello."
    InClientGroups ch g ∧ g ∈ pol.groups ∧ ¬ IsGrease g
  | .psk i =>
    -- §4.2.11 "The server MUST ensure that it selects a compatible PSK (if
    -- any) and cipher suite"; "Prior to accepting PSK key establishment,
    -- the server MUST validate the corresponding binder value"; §4.2.9
    -- "Servers MUST NOT select a key exchange mode that is not listed by
    -- the client."
    (∃ o, OfferedPsksOf ch o ∧ i < o.identities.length) ∧
    pol.pskHash i = suiteHash suite ∧ pol.pskHash i ≠ none ∧ pol.binderValid ch i ∧
    OffersPskMode ch PskMode.pskKe
  | .pskDhe i g =>
    (∃ o, OfferedPsksOf ch o ∧ i < o.identities.length) ∧
    pol.pskHash i = suiteHash suite ∧ pol.pskHash i ≠ none ∧ pol.binderValid ch i ∧
    OffersPskMode ch PskMode.pskDheKe ∧ InClientGroups ch g ∧ g ∈ pol.groups ∧ ¬ IsGrease g

/-- The group of a choice, if (EC)DHE is used. -/
def KeyChoice.group? : KeyChoice → Option UInt16
  | .dhe g => some g
  | .psk _ => none
  | .pskDhe _ g => some g

/-- The PSK index of a choice, if a PSK is used. -/
def KeyChoice.psk? : KeyChoice → Option Nat
  | .dhe _ => none
  | .psk i => some i
  | .pskDhe i _ => some i

/-- §4.2.8.1, §4.2.8.2: every share the client sent for group `g` is a
valid public value of `g` ("Peers MUST validate each other's public
key"). -/
def ClientShareValid (ch : ClientHello) (g : UInt16) : Prop :=
  ∀ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks →
    ∀ e ∈ ks, e.group = g → ShareValid g e.keyExchange

/-- §4.1.3, §4.2.1, §4.2.8, §4.2.11: the ServerHello a server sends for a
choice. `retry` is the HelloRetryRequest it sent earlier, if any. -/
def ServerHelloOk (ch : ClientHello) (retry : Option ServerHello) (suite : UInt16)
    (k : KeyChoice) (sh : ServerHello) : Prop :=
  serverHelloG.syn sh ∧
  -- §4.1.3 "the legacy_version field MUST be set to 0x0303"
  sh.legacyVersion = Version.tls12 ∧
  ¬ sh.IsRetry ∧
  -- §4.1.3 legacy_session_id_echo: "The contents of the client's
  -- legacy_session_id field."
  sh.legacySessionIdEcho = ch.legacySessionId ∧
  -- §4.1.3 "The single cipher suite selected by the server from the list in
  -- ClientHello.cipher_suites", a TLS 1.3 suite (Appendix B.4).
  sh.cipherSuite = suite ∧ suite ∈ ch.cipherSuites ∧ suiteHash suite ≠ none ∧
  -- §4.1.3 "legacy_compression_method: A single byte which MUST have the
  -- value 0."
  sh.legacyCompressionMethod = 0 ∧
  sh.extensions.isSome ∧ NoDupExts sh.exts ∧
  -- §4.1.3 "The ServerHello MUST only include extensions which are required
  -- to establish the cryptographic context and negotiate the protocol
  -- version": "supported_versions", "key_share", "pre_shared_key" (the SH
  -- column of the §4.2 table); §4.2 only extensions the client sent.
  (∀ e ∈ sh.exts,
    (e.etype = ExtType.supportedVersions ∨ e.etype = ExtType.keyShare ∨
      e.etype = ExtType.preSharedKey) ∧
    e.etype ∈ extTypes ch.exts ∧ ExtBodyValid .sh e.etype e.data) ∧
  -- §4.2.1 "A server which negotiates TLS 1.3 MUST respond by sending a
  -- "supported_versions" extension containing the selected version value
  -- (0x0304)."
  SelectedVersion sh Version.tls13 ∧
  -- §4.2.8 "servers offer exactly one KeyShareEntry in the ServerHello.
  -- This value MUST be in the same group as the KeyShareEntry value offered
  -- by the client that the server has selected"; "MUST NOT send a
  -- KeyShareEntry for any group not indicated in the client's
  -- "supported_groups" extension and MUST NOT send a KeyShareEntry when
  -- using the "psk_ke" PskKeyExchangeMode".
  -- §4.2.8.1, §4.2.8.2 "Peers MUST validate each other's public key": the
  -- client's share the server uses is valid, as is the server's own.
  (match k.group? with
   | some g => ∃ e, ExtIs sh.exts ExtType.keyShare keyShareSH e ∧ e.group = g ∧
       InClientShares ch g ∧ InClientGroups ch g ∧ ClientShareValid ch g ∧
       SentShareValid g e.keyExchange
   | none => ¬ HasExt sh.exts ExtType.keyShare) ∧
  -- §4.2.11 "In order to accept PSK key establishment, the server sends a
  -- "pre_shared_key" extension indicating the selected identity."
  (match k.psk? with
   | some i => ExtIs sh.exts ExtType.preSharedKey preSharedKeySH (UInt16.ofNat i) ∧ i < 2 ^ 16
   | none => ¬ HasExt sh.exts ExtType.preSharedKey) ∧
  -- §4.1.4 "Servers MUST ensure that they negotiate the same cipher suite
  -- when receiving a conformant updated ClientHello"; selected_version
  -- "MUST be retained"; §4.2.8 the group is the one the HelloRetryRequest
  -- selected.
  (∀ hrr, retry = some hrr →
    sh.cipherSuite = hrr.cipherSuite ∧
    (∀ g selected, ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
      k.group? = some selected → selected = g))

/-- §4.1.4: a HelloRetryRequest. -/
def HelloRetryRequestOk (pol : ServerPolicy) (ch : ClientHello) (hrr : ServerHello) : Prop :=
  serverHelloG.syn hrr ∧
  hrr.legacyVersion = Version.tls12 ∧
  -- §4.1.3 "with Random set to the special value"
  hrr.random = helloRetryRequestRandom ∧
  hrr.legacySessionIdEcho = ch.legacySessionId ∧
  hrr.cipherSuite ∈ ch.cipherSuites ∧ suiteHash hrr.cipherSuite ≠ none ∧
  hrr.cipherSuite ∈ pol.suites ∧
  hrr.legacyCompressionMethod = 0 ∧
  hrr.extensions.isSome ∧ NoDupExts hrr.exts ∧
  -- §4.1.4 "The server's extensions MUST contain "supported_versions"";
  -- the HelloRetryRequest extensions defined: "supported_versions",
  -- "cookie", "key_share" (the HRR column of §4.2); "MUST NOT contain any
  -- extensions that were not first offered by the client in its
  -- ClientHello, with the exception of optionally the "cookie"".
  SelectedVersion hrr Version.tls13 ∧
  (∀ e ∈ hrr.exts,
    (e.etype = ExtType.supportedVersions ∨ e.etype = ExtType.cookie ∨
      e.etype = ExtType.keyShare) ∧
    (e.etype ∈ extTypes ch.exts ∨ e.etype = ExtType.cookie) ∧
    ExtBodyValid .hrr e.etype e.data) ∧
  -- the HelloRetryRequest changes the ClientHello (§4.1.4 "would not
  -- result in any change"); a cookie the ClientHello already carried is
  -- no change, and a server can receive one in a first ClientHello (§4.2.2)
  (HasExt hrr.exts ExtType.keyShare ∨
    (∃ e ∈ hrr.exts, e.etype = ExtType.cookie ∧ e ∉ ch.exts) ∨
    HasExt ch.exts ExtType.earlyData ∨ HasExt ch.exts ExtType.preSharedKey) ∧
  -- §4.2.8 selected_group: "The mutually supported group the server
  -- intends to negotiate", not one the client already sent a share for;
  -- §4.1.1 "If the server selects an (EC)DHE group and the client did not
  -- offer a compatible "key_share" extension in the initial ClientHello,
  -- the server MUST respond with a HelloRetryRequest"; RFC 8701 §3.2
  -- "Servers MUST NOT negotiate any GREASE value when offered in a
  -- ClientHello."
  (∀ g, ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
    InClientGroups ch g ∧ g ∈ pol.groups ∧ ¬ InClientShares ch g ∧ ¬ IsGrease g)

/-- §4.1.1, §4.1.4, §4.2.8: whether a server must, may or must not answer
with a HelloRetryRequest naming group `g`: it must when it selected an
(EC)DHE group the client sent no share for. -/
def MustRetryFor (ch : ClientHello) (k : KeyChoice) : Prop :=
  ∃ g, k.group? = some g ∧ ¬ InClientShares ch g

/-- §4.3.1, RFC 6066 §3, RFC 7301 §3: the EncryptedExtensions a server
sends. `k` is its key choice, `alpn` the protocol it selected (if any),
`earlyData` whether it accepts 0-RTT. -/
def EncryptedExtensionsOk (pol : ServerPolicy) (ch : ClientHello) (suite : UInt16)
    (k : KeyChoice) (alpn : Option Bytes) (earlyData : Bool) (es : List Extension) : Prop :=
  encryptedExtensionsG.syn es ∧ NoDupExts es ∧
  -- §4.4.2 and RFC 7250 §4.2: certificate type selections must be offered.
  (∀ ext t, (ext = ExtType.clientCertificateType ∨ ext = ExtType.serverCertificateType) →
    ExtIs es ext certificateTypeG t →
    (t = CertificateType.x509 ∨ t = CertificateType.rawPublicKey) ∧
      ∃ ts, ExtIs ch.exts ext certificateTypesG ts ∧ t ∈ ts) ∧
  -- RFC 6066 §3: a server using the client's "server_name" to select its
  -- certificate or security policy "SHALL include an extension of type
  -- "server_name" in the (extended) server hello. The "extension_data"
  -- field of this extension SHALL be empty." In TLS 1.3 that reply is in
  -- EncryptedExtensions (RFC 8446 §4.2 table: server_name is CH, EE); the
  -- empty body is `serverNameEE` through the rule below.
  (pol.usesSni ch = true → HasExt es ExtType.serverName) ∧
  -- §4.2: only responses to extensions the client sent, and only those
  -- the EE column allows; §4.4.2.1 never "status_request_v2"; RFC 9001
  -- §8.2 quic_transport_parameters over QUIC.
  (∀ e ∈ es, e.etype ∈ extTypes ch.exts ∧ ExtSendOk pol.transport .ee e) ∧
  (pol.transport = .quic ↔ HasExt es ExtType.quicTransportParameters) ∧
  -- RFC 7301 §3.1: exactly one protocol, one the client advertised and
  -- the server supports (§3.2); RFC 8701 §3.2 "Servers MUST NOT negotiate
  -- any GREASE value when offered in a ClientHello."
  (match alpn with
   | some n => AlpnSelected es n ∧ OffersAlpn ch n ∧ n ∈ pol.alpn ∧ ¬ IsGreaseAlpn n
   | none => ¬ HasExt es ExtType.alpn) ∧
  -- §4.2.10 "In order to accept early data, the server MUST have accepted
  -- a PSK cipher suite and selected the first key offered in the client's
  -- "pre_shared_key" extension. In addition, it MUST verify that the
  -- following values are the same as those associated with the selected
  -- PSK"; "If any of these checks fail, the server MUST NOT respond with
  -- the extension".
  (earlyData = true ↔ HasExt es ExtType.earlyData) ∧
  (earlyData = true →
    -- §8 "The server MUST ensure that any instance of it ... would accept
    -- 0-RTT for the same 0-RTT handshake at most once"; §8.2 servers "MUST
    -- respond to apparent replay by rejecting 0-RTT".
    ¬ pol.apparentReplay ch ∧
    HasExt ch.exts ExtType.earlyData ∧ k.psk? = some 0 ∧ pol.earlyDataParamsMatch suite alpn ∧
    ∃ p o identity info, pol.earlyDataOrigin = some p ∧ OfferedPsksOf ch o ∧
      o.identities.head? = some identity ∧ identity.identity = p.identity ∧
      p.info = some info ∧ pol.pskHash 0 = some info.1)

/-! ## §8 0-RTT and anti-replay -/

/-- §8: one handshake of a server instance: the ClientHello it answered and
whether it accepted 0-RTT for it. -/
structure ZeroRttHandshake where
  hello : ClientHello
  accepted : Bool

/-- §8: the ClientHellos a server instance accepted 0-RTT for, over its
handshakes in the order it answered them. -/
def zeroRttRecord (hs : List ZeroRttHandshake) : List ClientHello :=
  (hs.filter (·.accepted)).map (·.hello)

/-- §8: "The server MUST ensure that any instance of it (be it a machine, a
thread, or any other entity within the relevant serving infrastructure)
would accept 0-RTT for the same 0-RTT handshake at most once". A replayed
0-RTT handshake is the same ClientHello: any other ClientHello derives
another client_early_traffic_secret (§7.1 hashes the ClientHello), under
which the replayed early data does not open. -/
def InstanceZeroRttOk (hs : List ZeroRttHandshake) : Prop := (zeroRttRecord hs).Nodup

theorem zeroRttRecord_append (a b : List ZeroRttHandshake) :
    zeroRttRecord (a ++ b) = zeroRttRecord a ++ zeroRttRecord b := by
  simp [zeroRttRecord]

/-- §8: an instance that never accepts 0-RTT for a ClientHello it already
accepted 0-RTT for meets the at-most-once rule. -/
theorem instanceZeroRttOk_of_fresh (pre hs : List ZeroRttHandshake)
    (start : (zeroRttRecord pre).Nodup)
    (fresh : ∀ before h after, hs = before ++ h :: after → h.accepted = true →
      h.hello ∉ zeroRttRecord (pre ++ before)) :
    (zeroRttRecord (pre ++ hs)).Nodup := by
  induction hs generalizing pre with
  | nil => simpa using start
  | cons h t ih =>
    have step : (zeroRttRecord (pre ++ [h])).Nodup := by
      rw [zeroRttRecord_append]
      cases accepted : h.accepted with
      | false => simpa [zeroRttRecord, accepted] using start
      | true =>
        have new := fresh [] h t rfl accepted
        rw [List.append_nil] at new
        simp only [zeroRttRecord, List.filter_cons, accepted, List.filter_nil, List.map_cons,
          List.map_nil, ite_true]
        exact List.nodup_append.mpr ⟨start, by simp, fun a inPre b inNew => by
          rw [List.mem_singleton] at inNew
          subst inNew
          exact fun same => new (same ▸ inPre)⟩
    have rest := ih (pre ++ [h]) step fun before x after split accepted => by
      have := fresh (h :: before) x after (by rw [split]; rfl) accepted
      simpa [List.append_assoc] using this
    simpa [List.append_assoc] using rest

/-- §8: the handshakes of one server instance, each answered under a policy
whose record holds the ClientHellos the earlier handshakes accepted 0-RTT
for (`ServerPolicy.zeroRttAccepted`) and that refuses 0-RTT on an apparent
replay (`EncryptedExtensionsOk`), accept 0-RTT for the same ClientHello at
most once. -/
theorem instanceZeroRttOk_of_policies (hs : List (ServerPolicy × ZeroRttHandshake))
    (records : ∀ before p after, hs = before ++ p :: after →
      p.1.zeroRttAccepted = zeroRttRecord (before.map (·.2)))
    (refuses : ∀ p ∈ hs, p.2.accepted = true → ¬ p.1.apparentReplay p.2.hello) :
    InstanceZeroRttOk (hs.map (·.2)) := by
  have result := instanceZeroRttOk_of_fresh [] (hs.map (·.2)) (by simp [zeroRttRecord])
    fun before h after split accepted seen => by
      obtain ⟨before', p, after', rfl, rfl, rfl, rfl⟩ :
          ∃ before' p after', hs = before' ++ p :: after' ∧ before = before'.map (·.2) ∧
            h = p.2 ∧ after = after'.map (·.2) := by
        obtain ⟨l₁, l₂, whole, left, right⟩ := List.map_eq_append_iff.mp split
        obtain ⟨p, l₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp right
        exact ⟨l₁, p, l₃, whole, left.symm, rfl, rfl⟩
      rw [List.nil_append] at seen
      have recorded := records before' p after' rfl
      exact refuses p (by simp) accepted (p.1.replayRecorded _ (recorded ▸ seen))
  simpa [InstanceZeroRttOk] using result

/-- §4.1.1, RFC 7301 §3.2: the aborts a server may or must make for a
ClientHello it parsed and accepted, given its policy. -/
inductive ServerAbort (pol : ServerPolicy) (ch : ClientHello) : Strength → UInt8 → Prop where
  /-- §4.1.1 "If the server is unable to negotiate a supported set of
  parameters (i.e., there is no overlap between the client and server
  parameters), it MUST abort the handshake with either a
  "handshake_failure" or "insufficient_security" fatal alert". No common
  TLS 1.3 cipher suite: -/
  | noSuite (a : UInt8) :
      (∀ s ∈ ch.cipherSuites, s ∉ pol.suites ∨ suiteHash s = none) →
      (a = Alert.handshakeFailure ∨ a = Alert.insufficientSecurity) →
      ServerAbort pol ch .must a
  /-- §4.1.1 no key exchange: no usable PSK and "If there is no overlap
  between the received "supported_groups" and the groups supported by the
  server, then the server MUST abort the handshake with a
  "handshake_failure" or an "insufficient_security" alert." -/
  | noKeyExchange (a : UInt8) :
      (∀ s k, s ∈ ch.cipherSuites → s ∈ pol.suites → ¬ KeyChoiceOk pol ch s k) →
      (a = Alert.handshakeFailure ∨ a = Alert.insufficientSecurity) →
      ServerAbort pol ch .must a
  /-- RFC 7301 §3.2 "In the event that the server supports no protocols
  that the client advertises, then the server SHALL respond with a fatal
  "no_application_protocol" alert." -/
  | noProtocol :
      pol.alpn ≠ [] → HasExt ch.exts ExtType.alpn →
      (∀ n, OffersAlpn ch n → n ∉ pol.alpn) →
      ServerAbort pol ch .must Alert.noApplicationProtocol
  /-- §4.2.11 "Prior to accepting PSK key establishment, the server MUST
  validate the corresponding binder value (see Section 4.2.11.2 below). If
  this value is not present or does not validate, the server MUST abort the
  handshake. Servers SHOULD NOT attempt to validate multiple binders;
  rather, they SHOULD select a single PSK and validate solely the binder
  that corresponds to that PSK." `pol.selectedPsk` is the PSK the server
  selected to accept; once its binder fails the server must abort, and may
  not fall back to another PSK or to a full handshake (`ServerReplyOk`
  allows a ServerHello only with `k.psk? = pol.selectedPsk` and a valid
  binder). No alert is named; §6.2 describes "decrypt_error" ("unable to
  correctly verify ... a PSK binder"). -/
  | badBinder (i : Nat) (a : UInt8) :
      pol.selectedPsk = some i → ¬ pol.binderValid ch i →
      ServerAbort pol ch .must a
  /-- §4.2.8.1, §4.2.8.2, §6 ("a DHE share of p - 1" is the example of
  "illegal_parameter"): the client sent an invalid share. The server must
  not use it (`ServerHelloOk`), so when every answer open to it would, this
  is the abort left to it. -/
  | invalidShare (ks : List KeyShareEntry) (e : KeyShareEntry) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks → e ∈ ks →
      ¬ ShareValid e.group e.keyExchange →
      ServerAbort pol ch .may Alert.illegalParameter
  /-- §6.2 "unknown_psk_identity: Sent by servers when PSK key
  establishment is desired but no acceptable PSK identity is provided by
  the client. Sending this alert is OPTIONAL; servers MAY instead choose to
  send a "decrypt_error" alert". -/
  | unknownPsk (a : UInt8) :
      HasExt ch.exts ExtType.preSharedKey → (∀ i, pol.pskHash i = none) →
      (a = Alert.unknownPskIdentity ∨ a = Alert.decryptError) →
      ServerAbort pol ch .may a
  /-- §9.2 "Servers MAY require clients to send a valid "server_name"
  extension. Servers requiring this extension SHOULD respond to a
  ClientHello lacking a "server_name" extension by terminating the
  connection with a "missing_extension" alert." -/
  | requireSni (a : UInt8) :
      ¬ HasExt ch.exts ExtType.serverName →
      ServerAbort pol ch .may a
  /-- RFC 6066 §3: a server that "does not recognize the server name"
  SHOULD "either abort the handshake by sending a fatal-level
  unrecognized_name(112) alert or continue the handshake". -/
  | unknownName :
      (∃ ns n, ExtIs ch.exts ExtType.serverName serverNameListG ns ∧ n ∈ ns ∧
        n.nameType = hostNameType ∧ ¬ pol.recognizesName n.name) →
      ServerAbort pol ch .may Alert.unrecognizedName
  /-- §4.2.3: "If a server is authenticating via a certificate and the
  client has not sent a "signature_algorithms" extension, then the server
  MUST abort the handshake with a "missing_extension" alert". Whether to
  authenticate with a certificate (rather than a PSK) is the server's
  choice; without any usable PSK it has no other. -/
  | noSigAlgsForCertificate :
      ¬ HasExt ch.exts ExtType.signatureAlgorithms →
      ServerAbort pol ch .may Alert.missingExtension
  | noSigAlgsNoPsk :
      ¬ HasExt ch.exts ExtType.signatureAlgorithms →
      (∀ s k, s ∈ ch.cipherSuites → s ∈ pol.suites → KeyChoiceOk pol ch s k → k.psk? = none) →
      ServerAbort pol ch .must Alert.missingExtension

/-- A server's answer to a ClientHello it accepted. -/
inductive ServerReply where
  | retry (hrr : ServerHello)
  | hello (sh : ServerHello) (ee : List Extension)
  | abort (alert : UInt8)

/-- The answers a server may give to an accepted ClientHello `ch`
(`retried` holds the HelloRetryRequest it already sent). This is the
relation of §4.1.1, §4.1.3, §4.1.4, §4.2.x and §4.3.1. -/
def ServerReplyOk (pol : ServerPolicy) (retried : Option ServerHello) (ch : ClientHello) :
    ServerReply → Prop
  | .retry hrr =>
    -- §4.1.4 only once
    retried = none ∧ HelloRetryRequestOk pol ch hrr ∧
      ∀ a, ¬ ServerAbort pol ch .must a
  | .hello sh ee =>
    ServerTicketAgeOk pol ch ∧ ∃ suite k alpn early,
      suite ∈ pol.suites ∧ KeyChoiceOk pol ch suite k ∧ ¬ MustRetryFor ch k ∧
      -- §4.2.11: the PSK accepted, if any, is the one selected, whose
      -- binder `KeyChoiceOk` requires to validate; a selected PSK whose
      -- binder fails leaves no ServerHello (`ServerAbort.badBinder`).
      k.psk? = pol.selectedPsk ∧
      -- §4.2.3 certificate authentication needs "signature_algorithms"
      -- (in TLS 1.3 "either a PSK or a certificate is always used, but not
      -- both", §4.1.1, so certificate authentication is the non-PSK case)
      (k.psk? = none → HasExt ch.exts ExtType.signatureAlgorithms) ∧
      ServerHelloOk ch retried suite k sh ∧
      EncryptedExtensionsOk pol ch suite k alpn early ee ∧
      -- RFC 7301 §3.2: a server supporting none of the client's protocols
      -- "SHALL respond with a fatal "no_application_protocol" alert", so it
      -- may not continue; with an overlap it "MAY return a suitable
      -- protocol selection", so selecting none is allowed.
      ¬ ServerAbort pol ch .must Alert.noApplicationProtocol
  | .abort a => Alert.IsError a ∧ ∃ s, ServerAbort pol ch s a

/-- §4.3.2, §4.6.2: a CertificateRequest a server sends. -/
def CertificateRequestOk (ch : ClientHello) (phase : Phase) (pskAuth : Bool)
    (earlierContexts : List Bytes) (cr : CertificateRequest) : Prop :=
  certificateRequestG.syn cr ∧ NoDupExts cr.extensions ∧
  -- §4.3.2 context "SHALL be zero length unless used for the
  -- post-handshake authentication exchanges"; "MUST be unique within the
  -- scope of this connection".
  (phase = .main → cr.context = []) ∧
  cr.context ∉ earlierContexts ∧
  -- §4.3.2 "Servers which are authenticating with a PSK MUST NOT send the
  -- CertificateRequest message in the main handshake"; §4.2.6 "Servers
  -- MUST NOT send a post-handshake CertificateRequest to clients which do
  -- not offer this extension."
  (phase = .main → pskAuth = false) ∧
  (phase = .post → HasExt ch.exts ExtType.postHandshakeAuth) ∧
  -- §4.3.2 "The "signature_algorithms" extension MUST be specified"
  HasExt cr.extensions ExtType.signatureAlgorithms ∧
  -- §4.2 table; RFC 8701 §4.1 "When sending a CertificateRequest in TLS
  -- 1.3, a server MAY ... select one or more GREASE extension values and
  -- advertise them as extensions with varying length and contents."
  (∀ e ∈ cr.extensions, (AllowedIn .cr e.etype ∧
    (InScope e.etype → ExtBodyValid .cr e.etype e.data)) ∨ IsGrease e.etype) ∧
  -- §4.2.3 the unallocated TLS 1.2 pairs "MUST NOT be offered or
  -- negotiated by any implementation". The other values are free, GREASE
  -- ones included: RFC 8701 §4.1 "A server MAY select one or more GREASE
  -- signature algorithm values and advertise them in the
  -- "signature_algorithms" or "signature_algorithms_cert" extensions".
  (∀ ss, (ExtIs cr.extensions ExtType.signatureAlgorithms signatureSchemeListG ss ∨
      ExtIs cr.extensions ExtType.signatureAlgorithmsCert signatureSchemeListG ss) →
    ∀ s ∈ ss, ¬ Sig.IsUnallocatedLegacyPair s) ∧
  -- §4.2.5 "Any given OID MUST NOT appear more than once in the filters
  -- list"; "The special anyExtendedKeyUsage OID MUST NOT be used in the
  -- request."
  (∀ fs, ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs →
    (fs.map (·.oid)).Nodup ∧
    (∀ f ∈ fs, DerOid f.oid ∧
      (OidIs f.oid oidKeyUsage → f.values = [] ∨ ∃ bits, KeyUsageValues f.values bits) ∧
      (OidIs f.oid oidExtKeyUsage → f.values = [] ∨ ∃ oids, EkuValues f.values oids)) ∧
    ∀ f ∈ fs, OidIs f.oid oidExtKeyUsage → ∀ oids, EkuValues f.values oids →
      derAnyExtendedKeyUsage ∉ oids)

/-- §4.6.2: the server's receive state after it sends a post-handshake
CertificateRequest `cr`: "When the client has sent the
"post_handshake_auth" extension (see Section 4.2.6), a server MAY request client
authentication at any time after the handshake has completed by sending a
CertificateRequest message. The client MUST respond with the appropriate
Authentication messages". The server is past the client's Finished
(`connected`), the request follows `CertificateRequestOk` for the
post-handshake phase (`earlierContexts` are the contexts of the server's
earlier CertificateRequests on this connection), and the client's answer
to `cr.context` is then expected (`ServerExpects`, `ServerNext.postCert`). -/
inductive ServerSendNext (ch : ClientHello) (earlierContexts : List Bytes) :
    ServerState → CertificateRequest → ServerState → Prop where
  | postRequest (p : PostAuth) (cr : CertificateRequest) :
      CertificateRequestOk ch .post false earlierContexts cr →
      ServerSendNext ch earlierContexts (.connected p) cr (.connected (p.request cr.context))

/-- §4.4.2, §4.4.2.2: a Certificate a server sends. `own` is the server's
own (end-entity) certificate, `facts` what its certificates contain, and
`advertisedChain` whether the server "is able to provide" a chain signed
only by algorithms the client advertised (§4.4.2.2). -/
def ServerCertificateOk (ch : ClientHello) (facts : CertFacts) (own : Bytes)
    (advertisedChain : Bool) (c : Certificate)
    (certificateType : UInt8 := CertificateType.x509) : Prop :=
  certificateG.syn c ∧
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    facts.CertificateSignatureOk e.certData) ∧
  -- §4.4.2: RawPublicKey has at most one DER SubjectPublicKeyInfo.
  (certificateType = CertificateType.x509 ∨ certificateType = CertificateType.rawPublicKey) ∧
  (certificateType = CertificateType.rawPublicKey → c.certificateList.length ≤ 1 ∧
    ∀ e ∈ c.certificateList, facts.subjectPublicKeyInfo e.certData) ∧
  -- §4.4.2.2: the selected chain is among the server's actual available
  -- chains, so an empty inventory cannot justify fallback while sending one.
  (certificateType = CertificateType.x509 →
    c.certificateList.map (·.certData) ∈ facts.availableChains) ∧
  -- §4.4.2.2: certificate availability is established by the local
  -- certificate store, rather than a freely chosen fallback flag.
  (certificateType = CertificateType.x509 →
   (advertisedChain = true ↔ ∃ chain ∈ facts.availableChains,
    facts.validChain chain ∧ chain ≠ [] ∧
    ∀ cert ∈ chain, ¬ facts.beginsPath cert →
      ∃ s, facts.sigScheme cert = some s ∧ CertSigAdvertised ch.exts s)) ∧
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, facts.x509v3 e.certData) ∧
  -- §4.2.3: a SHA-1 certificate is forbidden if a valid chain can be
  -- produced without it. Trust anchors retain their explicit exemption.
  (certificateType = CertificateType.x509 →
   (∃ chain ∈ facts.availableChains, facts.validChain chain ∧ chain ≠ [] ∧
      ∀ cert ∈ chain, ¬ facts.beginsPath cert → ¬ facts.usesSha1 cert) →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData → ¬ facts.usesSha1 e.certData) ∧
  -- "this field SHALL be zero length"; "The server's certificate_list MUST
  -- always be non-empty."
  c.context = [] ∧ c.certificateList ≠ [] ∧
  -- §4.4.2 "The sender's certificate MUST come in the first
  -- CertificateEntry in the list."
  c.certificateList.head?.map (·.certData) = some own ∧
  -- §4.4.2.2 "The server's end-entity certificate's public key (and
  -- associated restrictions) MUST be compatible with the selected
  -- authentication algorithm from the client's "signature_algorithms"
  -- extension (currently RSA, ECDSA, or EdDSA)."
  (∃ s, InSigAlgs ch.exts s ∧ facts.keyCompatible own s) ∧
  -- §4.4.2.2 "The certificate MUST allow the key to be used for signing
  -- (i.e., the digitalSignature bit MUST be set if the Key Usage extension
  -- is present) with a signature scheme indicated in the client's
  -- "signature_algorithms"/"signature_algorithms_cert" extensions".
  (∃ s, (InSigAlgs ch.exts s ∨ InSigAlgsCert ch.exts s) ∧ facts.signingAllowed own s) ∧
  -- §4.4.2.2 "All certificates provided by the server MUST be signed by a
  -- signature algorithm advertised by the client if it is able to provide
  -- such a chain (see Section 4.2.3). Certificates that are self-signed or
  -- certificates that are expected to be trust anchors are not validated
  -- as part of the chain and therefore MAY be signed with any algorithm."
  (certificateType = CertificateType.x509 → advertisedChain = true →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    ∃ s, facts.sigScheme e.certData = some s ∧ CertSigAdvertised ch.exts s) ∧
  -- §4.4.2.2 the fallback chain "SHOULD NOT use the deprecated SHA-1 hash
  -- algorithm in general, but MAY do so if the client's advertisement
  -- permits it, and MUST NOT do so otherwise": a SHA-1 signature in it is
  -- one whose scheme the client advertised for certificates (§4.2.3). The
  -- certificates that begin a path are exempt as above (§4.2.3 "A
  -- certificate that begins a certification path MAY use a signature
  -- algorithm that is not advertised as being supported").
  (certificateType = CertificateType.x509 → advertisedChain = false →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    facts.usesSha1 e.certData →
    ∃ s, facts.sigScheme e.certData = some s ∧ CertSigAdvertised ch.exts s) ∧
  -- "Extensions in the Certificate message from the server MUST correspond
  -- to ones from the ClientHello message", allowed in CT, with valid
  -- bodies; §4.4.2.1 never "status_request_v2".
  (∀ e ∈ c.certificateList, NoDupExts e.extensions ∧
    ∀ x ∈ e.extensions, x.etype ∈ extTypes ch.exts ∧ AllowedIn .ct x.etype ∧
      (InScope x.etype → ExtBodyValid .ct x.etype x.data))

/-- §4.4.2, §4.4.2.3: a Certificate a client sends in answer to `cr`; its
list may be empty ("If the server requests client authentication but no
suitable certificate is available, the client MUST send a Certificate
message containing no certificates"). `own` is the client's own
(end-entity) certificate when it sends one, and `facts` what its
certificates contain. -/
def ClientCertificateOk (cr : CertificateRequest) (facts : CertFacts) (own : Bytes)
    (c : Certificate) (certificateType : UInt8 := CertificateType.x509) : Prop :=
  certificateG.syn c ∧
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    facts.CertificateSignatureOk e.certData) ∧
  (certificateType = CertificateType.x509 ∨ certificateType = CertificateType.rawPublicKey) ∧
  (certificateType = CertificateType.rawPublicKey → c.certificateList.length ≤ 1 ∧
    ∀ e ∈ c.certificateList, facts.subjectPublicKeyInfo e.certData) ∧
  -- §4.4.2.3: without another negotiated type, certificates are X.509v3.
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, facts.x509v3 e.certData) ∧
  c.context = cr.context ∧
  -- §4.4.2 "The sender's certificate MUST come in the first
  -- CertificateEntry in the list."
  (c.certificateList ≠ [] → c.certificateList.head?.map (·.certData) = some own) ∧
  -- §4.4.2.3 "The certificates MUST be signed using an acceptable
  -- signature algorithm, as described in Section 4.3.2": one in the
  -- CertificateRequest's "signature_algorithms_cert", or without it its
  -- "signature_algorithms" (§4.2.3); certificates that begin a path are
  -- not validated and "MAY use a signature algorithm that is not
  -- advertised" (§4.2.3).
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    ∃ s, facts.sigScheme e.certData = some s ∧ CertSigAdvertised cr.extensions s) ∧
  -- §4.4.2.3 "If the CertificateRequest message contained a non-empty
  -- "oid_filters" extension, the end-entity certificate MUST match the
  -- extension OIDs that are recognized by the client, as described in
  -- Section 4.2.5": §4.2.5 "the client certificate included in the
  -- response MUST contain all of the specified extension OIDs that the
  -- client recognizes. For each extension OID recognized by the client, all
  -- of the specified values MUST be present"; "the client MUST ignore and
  -- skip any unrecognized certificate extension OIDs".
  (certificateType = CertificateType.x509 →
    ∀ fs, ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → fs ≠ [] →
    c.certificateList ≠ [] → ∀ f ∈ fs, facts.oidRecognized f.oid → facts.matchesFilter own f) ∧
  (∀ e ∈ c.certificateList, NoDupExts e.extensions ∧
    ∀ x ∈ e.extensions, x.etype ∈ extTypes cr.extensions ∧ AllowedIn .ct x.etype ∧
      (InScope x.etype → ExtBodyValid .ct x.etype x.data))

/-- §4.4.3: a CertificateVerify. `offered` is the peer's
"signature_algorithms" list, `unsupportedChainOnly` that no valid chain
exists without unsupported algorithms (server only), `signs` the signature
algorithm with the sender's key (an input), `hash` the Hash of the
handshake and `context` the messages before it ("Handshake Context,
Certificate", `AuthContext`). -/
def CertificateVerifyOk (fromServer : Bool) (offered : List UInt16)
    (unsupportedChainOnly : Bool) (keyCompatible : UInt16 → Prop)
    (signs : UInt16 → Bytes → Bytes → Prop) (hash : Bytes → Bytes) (context : AuthContext)
    (cv : CertificateVerify) (facts : CertFacts) (certificateOffers : List Extension) : Prop :=
  -- §4.4.3: the server's exception depends on the chains it can actually
  -- produce, not an unconstrained permission to use an unoffered scheme.
  (fromServer = true →
    (unsupportedChainOnly = true ↔ ¬ ∃ chain ∈ facts.availableChains,
      facts.validChain chain ∧ chain ≠ [] ∧
      ∀ cert ∈ chain, ¬ facts.beginsPath cert →
        ∃ s, facts.sigScheme cert = some s ∧ CertSigAdvertised certificateOffers s)) ∧
  context.Ordered ∧
  certificateVerifyG.syn cv ∧
  (cv.algorithm ∈ offered ∨ (fromServer = true ∧ unsupportedChainOnly = true)) ∧
  ¬ Sig.IsPkcs1 cv.algorithm ∧ ¬ Sig.IsLegacySha1 cv.algorithm ∧
  -- §4.2.3 the unallocated TLS 1.2 pairs "MUST NOT be offered or
  -- negotiated by any implementation. In particular, MD5 [SLOTH], SHA-224,
  -- and DSA MUST NOT be used." This holds also under the
  -- `unsupportedChainOnly` exception.
  ¬ Sig.IsUnallocatedLegacyPair cv.algorithm ∧
  -- RFC 8701 §3.2 "Servers MUST NOT negotiate any GREASE value when
  -- offered in a ClientHello"; §4.2 "Clients MUST NOT negotiate any GREASE
  -- value when offered by the server." Also under the
  -- `unsupportedChainOnly` exception.
  ¬ IsGrease cv.algorithm ∧
  keyCompatible cv.algorithm ∧
  signs cv.algorithm
    (signedContent (if fromServer then serverCvContext else clientCvContext)
      (transcriptHash hash context.msgs))
    cv.signature

/-- §4.4.4: a Finished carries exactly the verify_data §4.4.4 fixes for
its side, Base Key and transcript (`FinishedCtx.expected`). -/
def FinishedOk (ctx : FinishedCtx) (v : Bytes) : Prop :=
  (finishedG ctx.alg).syn v ∧ v = ctx.expected

/-- §4.6.1: a NewSessionTicket. `earlierNonces` are the ticket_nonce
values of earlier tickets on this connection. -/
def NewSessionTicketOk (earlierNonces : List Bytes) (t : NewSessionTicket) : Prop :=
  newSessionTicketG.syn t ∧ NoDupExts t.extensions ∧
  -- "Servers MUST NOT use any value greater than 604800 seconds"
  t.ticketLifetime.toNat ≤ 604800 ∧
  -- "A per-ticket value that is unique across all tickets issued on this
  -- connection."
  t.ticketNonce ∉ earlierNonces ∧
  -- §4.2 table; RFC 8701 §4.1 "When sending a NewSessionTicket message in
  -- TLS 1.3, a server MAY select one or more GREASE extension values and
  -- advertise them as extensions with varying length and contents."
  (∀ e ∈ t.extensions, (AllowedIn .nst e.etype ∧
    (InScope e.etype → ExtBodyValid .nst e.etype e.data)) ∨ IsGrease e.etype)

/-- The handshake messages a client sends in the main handshake, in order
(§2, §4.4.1, §4.4.2, §4.4.3, §4.5): ClientHello; a second ClientHello after
a HelloRetryRequest; EndOfEarlyData "If the server sent an "early_data"
extension in EncryptedExtensions" (and "MUST NOT" otherwise); Certificate
"if and only if the server has requested client authentication";
CertificateVerify when the Certificate is non-empty; Finished
"regardless of whether the Certificate message is empty". -/
def ClientFlight (retried earlyAccepted certRequested certNonEmpty : Bool) : List UInt8 :=
  [HsType.clientHello] ++
  (if retried then [HsType.clientHello] else []) ++
  (if earlyAccepted then [HsType.endOfEarlyData] else []) ++
  (if certRequested then
    [HsType.certificate] ++ (if certNonEmpty then [HsType.certificateVerify] else [])
   else []) ++
  [HsType.finished]

/-- The handshake messages a server sends in the main handshake, in order
(§2, §4.3.1 EncryptedExtensions "immediately after the ServerHello",
§4.3.2 CertificateRequest "MUST follow EncryptedExtensions", §4.4.2 "The
server MUST send a Certificate message whenever the agreed-upon key
exchange method uses certificates", §4.4.3 "Servers MUST send this message
when authenticating via a certificate"). -/
def ServerFlight (retried certAuth certRequested : Bool) : List UInt8 :=
  (if retried then [HsType.serverHello] else []) ++
  [HsType.serverHello, HsType.encryptedExtensions] ++
  (if certRequested then [HsType.certificateRequest] else []) ++
  (if certAuth then [HsType.certificate, HsType.certificateVerify] else []) ++
  [HsType.finished]

/-- §4.6.2: a client's answer to a post-handshake CertificateRequest:
"If the client chooses to authenticate, it MUST send Certificate,
CertificateVerify, and Finished. If it declines, it MUST send a Certificate
message containing no certificates followed by Finished." -/
def PostAuthResponse (authenticates : Bool) : List UInt8 :=
  if authenticates then [HsType.certificate, HsType.certificateVerify, HsType.finished]
  else [HsType.certificate, HsType.finished]

/-- The handshake message types each side may send after the main
handshake (§4.6): a server sends NewSessionTicket (§4.6.1 "At any time
after the server has received the client Finished message, it MAY send a
NewSessionTicket message"), KeyUpdate (§4.6.3) and CertificateRequest
(§4.6.2); a client sends KeyUpdate and its answer to a CertificateRequest
(`PostAuthResponse`). EndOfEarlyData is never sent by a server (§4.5
"Servers MUST NOT send this message"). -/
def PostHandshakeSendable (fromServer : Bool) (t : UInt8) : Prop :=
  if fromServer then
    t = HsType.newSessionTicket ∨ t = HsType.keyUpdate ∨ t = HsType.certificateRequest
  else
    t = HsType.keyUpdate ∨ t = HsType.certificate ∨ t = HsType.certificateVerify ∨
    t = HsType.finished

/-! ## Application data and key changes by state -/

/-- Where a client accepts application data: after the server's Finished
(§4.4.4 "Once a side has sent its Finished message and has received and
validated the Finished message from its peer, it may begin to send and
receive Application Data"; a server's early data, sent after its first
flight, is protected under its application traffic keys and so arrives
after its Finished). -/
def ClientAcceptsAppData : ClientState → Prop
  | .connected _ => True
  | _ => False

/-- Where a server accepts application data: accepted 0-RTT data before
EndOfEarlyData (§2.3, §4.2.10), and after the client's Finished. -/
def ServerAcceptsAppData : ServerState → Prop
  | .waitEndOfEarlyData _ => True
  | .connected (.idle _) => True
  | _ => False

/-- Rules on a received Application Data record. `accepts` is whether the
receiver's state accepts application data. `early` is, for 0-RTT data a
server accepted with a PSK from a NewSessionTicket, the 0-RTT Application
Data payload received so far including this record (plaintext without
padding or the inner content type byte) and that ticket's
max_early_data_size; `none` otherwise. -/
inductive AppDataFault (accepts : Prop) (early : Option (Nat × UInt32)) :
    Strength → UInt8 → Prop where
  /-- §6.2 "unexpected_message: An inappropriate message (e.g., the wrong
  handshake message, premature Application Data, etc.) was received." -/
  | premature : ¬ accepts → AppDataFault accepts early .must Alert.unexpectedMessage
  /-- §4.6.1: "A server receiving more than max_early_data_size bytes of
  0-RTT data SHOULD terminate the connection with an "unexpected_message"
  alert." A SHOULD: terminating is allowed, not required. -/
  | tooMuchEarlyData (total : Nat) (max : UInt32) :
      early = some (total, max) → max.toNat < total →
      AppDataFault accepts early .may Alert.unexpectedMessage

/-! ## Which traffic key protects each record (§2, §4.4.4, §4.5, §4.6, §5, §6)

The key derivation is §7; which key a sender uses for each record is a rule
of §2 (Figures 1 and 4: "() Indicates messages protected using keys derived
from a client_early_traffic_secret", "{} ... [sender]_handshake_traffic_secret",
"[] ... [sender]_application_traffic_secret_N"), §4.4.4, §4.5, §4.6, §4.6.3,
§5 and §6, and is stated here. -/

/-- A handshake message as a sender's record layer sees it; a
HelloRetryRequest is told apart from a ServerHello. -/
inductive HsKind where
  | retry
  | msg (t : UInt8)
  deriving DecidableEq

/-- What one sent record carries: for a handshake record, the messages
whose bytes are in it, in order. -/
inductive RecContent where
  | ccs
  | alert
  | appData
  | handshake (msgs : List HsKind)

/-- The content type of each kind of record (§5.1). -/
def RecContent.ctype : RecContent → UInt8
  | .ccs => ContentType.changeCipherSpec
  | .alert => ContentType.alert
  | .appData => ContentType.applicationData
  | .handshake _ => ContentType.handshake

/-- A sender's events: the records it writes (with the key and the bytes on
the wire), and, for a client, what it has received that decides its keys. -/
inductive SendEv where
  | record (key : TrafficKey) (c : RecContent) (wire : Bytes)
  /-- Client: received a ServerHello that is not a HelloRetryRequest. -/
  | recvServerHello
  /-- Client: received a HelloRetryRequest. -/
  | recvRetry
  /-- Client: received EncryptedExtensions, with or without "early_data". -/
  | recvEncryptedExtensions (earlyAccepted : Bool)

/-- The record carries (part of) a message of this kind. -/
def SendEv.Carries (e : SendEv) (m : HsKind) : Prop :=
  ∃ key ms wire, e = .record key (.handshake ms) wire ∧ m ∈ ms

/-- A message of this kind was sent in a record before position `j`. -/
def SentBefore (tr : List SendEv) (j : Nat) (m : HsKind) : Prop :=
  ∃ i e, i < j ∧ tr[i]? = some e ∧ e.Carries m

/-- The event `e` happened before position `j`. -/
def HappenedBefore (tr : List SendEv) (j : Nat) (e : SendEv) : Prop :=
  ∃ i, i < j ∧ tr[i]? = some e

def SendEv.carriesKeyUpdate : SendEv → Bool
  | .record _ (.handshake ms) _ => ms.contains (.msg HsType.keyUpdate)
  | _ => false

def SendEv.keyIs (k : TrafficKey) : SendEv → Bool
  | .record key _ _ => key == k
  | _ => false

/-- §4.6.3 "After sending a KeyUpdate message, the sender SHALL send all
its traffic using the next generation of keys" and "Both sender and
receiver MUST encrypt their KeyUpdate messages with the old keys": the
generation in use at position `j` is the number of KeyUpdates sent before
it. (A KeyUpdate ends its record, §5.1, so records and KeyUpdates count
alike.) -/
def keyUpdatesBefore (tr : List SendEv) (j : Nat) : Nat :=
  ((tr.take j).filter SendEv.carriesKeyUpdate).length

/-- §5.3: "Each sequence number is set to zero at the beginning of a
connection and whenever the key is changed; the first record transmitted
under a particular traffic key MUST use sequence number 0", incremented
"by one after reading or writing each record": the records written before
position `j` under the same key. -/
def seqBefore (tr : List SendEv) (j : Nat) (k : TrafficKey) : Nat :=
  ((tr.take j).filter (SendEv.keyIs k)).length

/-- The client's handshake messages of the main handshake and their keys:
the ClientHello is unprotected (§5.1: records are protected only "Once
record protection has started"; Figures 1–4 show it bare), EndOfEarlyData
"is encrypted under keys derived from the client_early_traffic_secret"
(§4.5), and Certificate, CertificateVerify and Finished under the client
handshake key (§2 Figures 1, 4: "{Certificate*} {CertificateVerify*}
{Finished}"; §4.5 "the following records are protected under handshake
traffic keys"). -/
def ClientMainKey (m : HsKind) (key : TrafficKey) : Prop :=
  (m = .msg HsType.clientHello ∧ key = .plaintext) ∨
  (m = .msg HsType.endOfEarlyData ∧ key = .early) ∨
  ((m = .msg HsType.certificate ∨ m = .msg HsType.certificateVerify ∨
      m = .msg HsType.finished) ∧ key = .handshake)

/-- The server's handshake messages of the main handshake and their keys:
ServerHello and HelloRetryRequest unprotected, EncryptedExtensions,
CertificateRequest, Certificate, CertificateVerify and Finished under the
server handshake key (§2 Figure 1). -/
def ServerMainKey (m : HsKind) (key : TrafficKey) : Prop :=
  ((m = .retry ∨ m = .msg HsType.serverHello) ∧ key = .plaintext) ∨
  ((m = .msg HsType.encryptedExtensions ∨ m = .msg HsType.certificateRequest ∨
      m = .msg HsType.certificate ∨ m = .msg HsType.certificateVerify ∨
      m = .msg HsType.finished) ∧ key = .handshake)

/-- §6 "alert messages are encrypted as specified by the current connection
state": the key of a client alert sent before the client's Finished.
Before a ServerHello the client writes unprotected, or under its early key
while 0-RTT is still offered (`earlyOffered` and no HelloRetryRequest,
§4.2.10). After the ServerHello it writes under its handshake key, except
that while 0-RTT may be accepted and EndOfEarlyData is not yet sent it
writes under its early key (§4.5: EndOfEarlyData marks that "the following
records are protected under handshake traffic keys"). Until the client
knows whether the server accepted 0-RTT (EncryptedExtensions) both are
allowed. -/
def ClientAlertKey (earlyOffered : Bool) (tr : List SendEv) (j : Nat) (key : TrafficKey) : Prop :=
  let hello := HappenedBefore tr j .recvServerHello
  let retry := HappenedBefore tr j .recvRetry
  let eoed := SentBefore tr j (.msg HsType.endOfEarlyData)
  let accepted := HappenedBefore tr j (.recvEncryptedExtensions true)
  let rejected := HappenedBefore tr j (.recvEncryptedExtensions false)
  (¬ hello ∧ (key = .plaintext ∨ (key = .early ∧ earlyOffered = true ∧ ¬ retry))) ∨
  (hello ∧ key = .handshake ∧ (earlyOffered = false ∨ retry ∨ eoed ∨ ¬ accepted)) ∨
  (hello ∧ key = .early ∧ earlyOffered = true ∧ ¬ retry ∧ ¬ eoed ∧ ¬ rejected)

/-- The key of the record at position `j`. Every record after the sender's
Finished is under its application key of the current generation (§4.4.4
"Any records following a Finished message MUST be encrypted under the
appropriate application traffic key ... this includes any alerts sent by
the server in response to client Certificate and CertificateVerify
messages"; §4.6 post-handshake messages "are encrypted under the
appropriate application traffic key"; §4.6.3 generations). A
change_cipher_spec is always unprotected (§5: "An implementation which
receives ... a protected change_cipher_spec record MUST abort"; Appendix
D.4). Before the Finished:
* client application data is 0-RTT data, under the early key (§2 Figure 4
  "(Application Data*)"; the §7.3 table "0-RTT Application |
  client_early_traffic_secret");
* server application data is never sent (§2);
* handshake records use `ClientMainKey` / `ServerMainKey`, the same key for
  every message in the record (§5.1 "Handshake messages MUST NOT span key
  changes");
* a server alert is unprotected before its ServerHello and under its
  handshake key after it; a client alert follows `ClientAlertKey`. -/
def RecordKeyOk (fromServer earlyOffered : Bool) (tr : List SendEv) (j : Nat)
    (key : TrafficKey) (c : RecContent) : Prop :=
  let fin := SentBefore tr j (.msg HsType.finished)
  match c with
  | .ccs => key = .plaintext ∧ ¬ fin ∧
      (if fromServer then SentBefore tr j (.msg HsType.serverHello) ∨ SentBefore tr j .retry
       else SentBefore tr j (.msg HsType.clientHello))
  | .appData =>
    (fin ∧ key = .application (keyUpdatesBefore tr j)) ∨
    (¬ fin ∧ fromServer = false ∧ key = .early ∧ earlyOffered = true ∧
      SentBefore tr j (.msg HsType.clientHello) ∧
      ¬ HappenedBefore tr j .recvRetry ∧ ¬ SentBefore tr j (.msg HsType.endOfEarlyData))
  | .handshake ms =>
    ms ≠ [] ∧
    ((fin ∧ key = .application (keyUpdatesBefore tr j)) ∨
     (¬ fin ∧ ∀ m ∈ ms, if fromServer then ServerMainKey m key else ClientMainKey m key))
  | .alert =>
    (fin ∧ key = .application (keyUpdatesBefore tr j)) ∨
    (¬ fin ∧ fromServer = true ∧
      ((¬ SentBefore tr j (.msg HsType.serverHello) ∧ key = .plaintext) ∨
       (SentBefore tr j (.msg HsType.serverHello) ∧ key = .handshake))) ∨
    (¬ fin ∧ fromServer = false ∧ ClientAlertKey earlyOffered tr j key)

/-- The handshake stream offset before message `i`. Offsets count the
handshake headers as required by §4 and §5.1. -/
def handshakeOffset (msgs : List Handshake) (i : Nat) : Nat :=
  ((msgs.take i).flatMap handshakeG.enc).length

/-- §4.4.1, §5.1: the handshake bytes sent before event `j`. Non-handshake records and
receive notifications do not contribute bytes. -/
def sentHandshakeBytes (tr : List SendEv) (content : Nat → Bytes) (j : Nat) : Bytes :=
  ((List.range j).filterMap fun i => match tr[i]? with
    | some (SendEv.record _ (.handshake _) _) => some (content i)
    | _ => none).flatten

/-- §4.1.3: the kind is decoded from the actual handshake header and Random. -/
def Handshake.kind (m : Handshake) : HsKind :=
  if m.isRetry then .retry else .msg m.msgType

/-- §5.1: messages whose bytes overlap a record's half-open stream interval. -/
def overlappingKinds (msgs : List Handshake) (start stop : Nat) : List HsKind :=
  ((List.range msgs.length).filter fun i =>
    decide (handshakeOffset msgs i < stop ∧ start < handshakeOffset msgs (i + 1))).filterMap
      fun i => (msgs[i]?).map Handshake.kind

/-- Messages completed by this record. A fragmented Finished or KeyUpdate
changes keys only when its last byte has been sent (§4.4.4, §4.6.3). -/
def completedKinds (msgs : List Handshake) (start stop : Nat) : List HsKind :=
  ((List.range msgs.length).filter fun i =>
    decide (start < handshakeOffset msgs (i + 1) ∧
      handshakeOffset msgs (i + 1) ≤ stop)).filterMap
      fun i => (msgs[i]?).map Handshake.kind

/-- §4.4.4, §4.6.3: replace overlapping message labels by completion labels when computing
the key for the next record. The records, keys and received events remain
the same; only the label used to count completed handshake messages changes. -/
def completedSendTrace (tr : List SendEv) (content : Nat → Bytes)
    (msgs : List Handshake) : List SendEv :=
  tr.zipIdx.map fun (ev, j) => match (ev : SendEv) with
    | .record key (.handshake _) wire =>
      SendEv.record key (.handshake (completedKinds msgs
        (sentHandshakeBytes tr content j).length
        (sentHandshakeBytes tr content (j + 1)).length)) wire
    | e => e

/-- §5.1: the labels attached to records describe their actual bytes.
The sent stream may end partway through its final handshake message, so
finite prefixes remain meaningful. Every included message has at least one
byte on the wire; later unsent messages cannot manufacture a Finished or a
KeyUpdate. The same byte offsets enforce fragmentation and key boundaries. -/
def SentHandshakeLayout (tr : List SendEv) (content : Nat → Bytes)
    (msgs : List Handshake) : Prop :=
  (∀ m ∈ msgs, handshakeG.syn m) ∧
  (sentHandshakeBytes tr content tr.length).IsPrefix (msgs.flatMap handshakeG.enc) ∧
  (∀ i, i < msgs.length → handshakeOffset msgs i <
    (sentHandshakeBytes tr content tr.length).length) ∧
  (∀ j key ms wire, tr[j]? = some (.record key (.handshake ms) wire) →
    ms = overlappingKinds msgs (sentHandshakeBytes tr content j).length
      (sentHandshakeBytes tr content (j + 1)).length) ∧
  (∀ j key c wire, tr[j]? = some (.record key c wire) →
    (∀ ms, c ≠ .handshake ms) →
    ∃ i, i ≤ msgs.length ∧ handshakeOffset msgs i =
      (sentHandshakeBytes tr content j).length) ∧
  (∀ i m, msgs[i]? = some m → MustEndRecord m.msgType →
    handshakeOffset msgs (i + 1) ≤ (sentHandshakeBytes tr content tr.length).length →
    ∃ j, j ≤ tr.length ∧ handshakeOffset msgs (i + 1) =
      (sentHandshakeBytes tr content j).length)

/-- §5: every record a sender writes, with its key and its wire bytes.
`aead k` and `iv k` are the AEAD encryption and write IV of key `k` (inputs
from §7). An unprotected record is a valid `PlainRecordOk` record; a
protected one is a `ProtectedRecordOk` record under the key's AEAD and IV
with the key's next sequence number. `earlyOffered` is whether this sender
is a client whose first ClientHello carried "early_data". -/
def SentRecordsWitnessOk (fromServer earlyOffered : Bool)
    (aead : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (tr : List SendEv) (content : Nat → Bytes) (msgs : List Handshake) : Prop :=
  SentHandshakeLayout tr content msgs ∧
  ∀ j key c wire, tr[j]? = some (.record key c wire) →
    RecordKeyOk fromServer earlyOffered (completedSendTrace tr content msgs) j key c ∧
    (c.ctype = ContentType.alert → ∃ alert,
      alertG.Parses (content j) alert ∧ AlertSendOk alert) ∧
    (key = .plaintext →
      ∃ (r : TLSPlaintext) (initialClientHello : Bool), tlsPlaintextG.Parses wire r ∧
        r.ctype = c.ctype ∧ r.fragment = content j ∧
        (initialClientHello = true ↔
          fromServer = false ∧ ∃ m, msgs.head? = some m ∧ m.msgType = HsType.clientHello ∧
            (sentHandshakeBytes tr content j).length < (handshakeG.enc m).length ∧
            ∃ ms, c = .handshake ms) ∧
        PlainRecordOk initialClientHello r) ∧
    (key ≠ .plaintext →
      ∃ r padding, tlsCiphertextG.Parses wire r ∧
        ProtectedRecordOk (aead key) (iv key) (seqBefore tr j key) (content j) c.ctype padding r)

/-- §5.1–§5.3: cleartext witnesses are shared with connection-level receive runs
when binding their outgoing messages to the actual records. -/
def SentRecordsOk (fromServer earlyOffered : Bool)
    (aead : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (tr : List SendEv) : Prop :=
  ∃ content msgs, SentRecordsWitnessOk fromServer earlyOffered aead iv tr content msgs

/-- Appendix D.4: "if the client sends a non-empty session ID, the server
MUST send the change_cipher_spec as described in this appendix": "The
server sends a dummy change_cipher_spec record immediately after its first
handshake message. This may either be after a ServerHello or a
HelloRetryRequest." `first` is the server's first handshake message and
`recs` its records in order. -/
def ServerCompatCcsOk (ch : ClientHello) (first : Handshake) (recs : List SentRecord) : Prop :=
  ch.legacySessionId ≠ [] →
  ∃ j, (((recs.take j).filterMap fun r => match r with
      | .handshake s => some s
      | .other _ => none).flatten.length = (handshakeG.enc first).length) ∧
    -- the record before is the one that ended the message, so the
    -- change_cipher_spec comes next
    (∃ s, recs[j - 1]? = some (.handshake s)) ∧ 0 < j ∧
    recs[j]? = some (.other ContentType.changeCipherSpec)

/-! ## Binding message checks to the connection transcript

The per-message relations above are useful independently, but their
contexts are not independent choices in a connection. The following
relations bind them to the actual completed messages. Cryptographic
primitives and certificate facts remain inputs; the selected certificate,
hash, key generation, hello and transcript do not. -/

/-- A completed handshake message in the connection's processing history.
The sender is explicit because certificate and Finished message types are
shared by both directions (§4.4). -/
structure HandshakeEvent where
  fromServer : Bool
  body : Body

/-- §4: the typed body's complete handshake encoding. -/
def HandshakeEvent.message (e : HandshakeEvent) : Handshake :=
  ⟨e.body.msgType, e.body.enc⟩

/-- §4.4.1: preserve the exact completed handshake messages in order. -/
def historyMessages (history : List HandshakeEvent) : List Handshake :=
  history.map HandshakeEvent.message

/-- §4.1.2: the first and optional retried client hello. -/
def historyClientHellos (history : List HandshakeEvent) : List ClientHello :=
  history.filterMap fun e => match e.fromServer, e.body with
    | false, .clientHello ch => some ch
    | _, _ => none

/-- §4.1.3, §4.1.4: server hellos, including the distinguished retry. -/
def historyServerHellos (history : List HandshakeEvent) : List ServerHello :=
  history.filterMap fun e => match e.fromServer, e.body with
    | true, .serverHello sh => some sh
    | _, _ => none

/-- §4.3.2, §4.6.2: requests that determine response contexts and offers. -/
def historyRequests (history : List HandshakeEvent) : List CertificateRequest :=
  history.filterMap fun e => match e.fromServer, e.body with
    | true, .certificateRequest cr => some cr
    | _, _ => none

/-- §4.4.2, §4.4.3: certificates actually sent by the signature's sender. -/
def historyCertificates (fromServer : Bool) (history : List HandshakeEvent) : List Certificate :=
  history.filterMap fun e => match e.body with
    | .certificate c => if e.fromServer == fromServer then some c else none
    | _ => none

/-- §4.6.2: remove a request when its Certificate response begins. -/
def outstandingRequests : List HandshakeEvent → List CertificateRequest
  | [] => []
  | e :: rest =>
    let before := outstandingRequests rest
    match e.fromServer, e.body with
    | true, .certificateRequest cr =>
      if (historyCertificates false rest).any (fun c => c.context == cr.context)
      then before else cr :: before
    | _, _ => before

/-- §4.4.1: the main transcript ends with the client's first Finished.
Post-handshake requests and responses never enter this prefix. -/
def mainHistory : List HandshakeEvent → List HandshakeEvent
  | [] => []
  | e :: rest =>
    if e.body.msgType == HsType.keyUpdate || e.body.msgType == HsType.newSessionTicket
    then mainHistory rest
    else e :: (if !e.fromServer && e.body.msgType == HsType.finished then [] else mainHistory rest)

/-- §4.4.1: the client's first Finished completes the main handshake. -/
def MainComplete (history : List HandshakeEvent) : Prop :=
  ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.finished

/-- §4.6.3: completed updates determine the direction's key generation. -/
def historyKeyUpdates (fromServer : Bool) (history : List HandshakeEvent) : Nat :=
  (history.filter fun e => e.fromServer == fromServer &&
    e.body.msgType == HsType.keyUpdate).length

/-- §4.4, §4.4.1: the context is the actual prefix of this connection.
For a post-handshake response it uses the main handshake, the request
identified by the Certificate context, and exactly this response's client
messages. Other responses and server messages are excluded. -/
def AuthContext.Bound (fromServer : Bool) (history : List HandshakeEvent)
    (context : AuthContext) : Prop :=
  (¬ MainComplete history ∧ context = .main (historyMessages (mainHistory history))) ∨
  (MainComplete history ∧ fromServer = false ∧
    ∃ j c cr, history[j]? = some ⟨false, .certificate c⟩ ∧
      MainComplete (history.take j) ∧
      cr ∈ outstandingRequests (history.take j) ∧ c.context = cr.context ∧
      (∀ e ∈ history.drop j, e.fromServer = false →
        e.body.msgType = HsType.certificate ∨ e.body.msgType = HsType.certificateVerify) ∧
      context = .post (historyMessages (mainHistory history))
        ⟨HsType.certificateRequest, certificateRequestG.enc cr⟩
        (historyMessages ((history.drop j).filter fun e => !e.fromServer)))

/-- Inputs that do not come from the TLS message stream. The signature
primitive explicitly takes the certificate, so a context cannot silently
substitute the key of another certificate (§4.4.3). -/
structure HandshakeEnvironment where
  recognition : Bool → Recognition
  /-- §4.2.2: fixed server configuration for stateless retry processing. -/
  statelessServer : Bool
  hashFns : HashAlg → HashFns
  /-- §4.4.1, §4.4.4: transcript and HMAC outputs have Hash.length. -/
  hashFnsValid : ∀ h, (hashFns h).Valid h
  keys : BaseKeys
  facts : CertFacts
  signaturePrimitives : SignaturePrimitives
  knownPskHash : Bytes → Option HashAlg
  /-- §4.2.10, §8.3: the stored ticket and the server time it was issued
  at, in milliseconds, indexed by identity. The age since issuance depends
  on when each ClientHello is answered (`ServerPolicy.answeredAt`), so it is
  not a connection constant. -/
  knownPskTicket : Bytes → Option (NewSessionTicket × Nat)
  clientPskHash : Bytes → HashAlg
  /-- §4.2.11.2: binder keys of the identified PSKs, supplied by §7.1. -/
  binderKey : Bytes → Bytes
  /-- §4.4.2: certificates whose private keys the sender owns. -/
  ownCertificates : Bool → List Bytes
  /-- §4.2.10: stored parameters and §7 traffic material of each PSK.
  Explicit identity and suite arguments bind early records to the first
  offered PSK and its original cipher suite. -/
  earlyParameters : Bytes → Option (UInt16 × Option Bytes)
  earlyEncrypt : Bytes → UInt16 → Bytes → Bytes → Bytes → Bytes
  earlyDecrypt : Bytes → UInt16 → Bytes → Bytes → Bytes → Option Bytes
  earlyIv : Bytes → UInt16 → Bytes
  chainResult : UInt8 → Certificate → ChainResult
  ocspSatisfactory : CertificateEntry → Bytes → Prop
  /-- RFC 9001 §8.2: what carries this connection's handshake, and whether
  the endpoints implement quic_transport_parameters. -/
  transport : Transport
  quicCapable : Bool

/-- §4.4.4: the final ServerHello's cipher suite determines the hash. -/
def HistoryHash (history : List HandshakeEvent) (h : HashAlg) : Prop :=
  ∃ sh ∈ historyServerHellos history, ¬ sh.IsRetry ∧ suiteHash sh.cipherSuite = some h

/-- §4.4.3: signature offers come from the actual hello or matching request. -/
def HistorySignatureSource (fromServer : Bool) (history : List HandshakeEvent)
    (extensions : List Extension) : Prop :=
  if fromServer then
    ∃ ch, (historyClientHellos history).getLast? = some ch ∧
      extensions = ch.exts
  else
    ∃ c cr, (historyCertificates false history).getLast? = some c ∧
      cr ∈ historyRequests history ∧ cr.context = c.context ∧
      extensions = cr.extensions

/-- §4.2.3, §4.4.3: decode the list in the matching signature offer. -/
def HistorySignatureOffers (fromServer : Bool) (history : List HandshakeEvent)
    (offered : List UInt16) : Prop :=
  ∃ extensions, HistorySignatureSource fromServer history extensions ∧
    ExtIs extensions ExtType.signatureAlgorithms signatureSchemeListG offered

/-- A fixed choice of one of the receiver relations. Unlike an arbitrary
body predicate, this dispatcher cannot declare an invalid Finished or
signature acceptable by choosing a relation that is always true. -/
inductive HandshakeReceiver where
  | clientHello (ctx : ServerHelloCtx)
  | serverHello (ctx : ClientHelloCtx)
  | encryptedExtensions (ctx : ClientEeCtx)
  | certificateRequest (ctx : ClientCrCtx)
  | certificate (ctx : CertificateCtx)
  | certificateVerify (ctx : CertificateVerifyCtx)
  | finished (ctx : FinishedCtx)
  | newSessionTicket (recog : Recognition)
  | endOfEarlyData
  | keyUpdate

/-- §4: each fixed body receiver handles its matching handshake type. -/
def HandshakeReceiver.msgType : HandshakeReceiver → UInt8
  | .clientHello _ => HsType.clientHello
  | .serverHello _ => HsType.serverHello
  | .encryptedExtensions _ => HsType.encryptedExtensions
  | .certificateRequest _ => HsType.certificateRequest
  | .certificate _ => HsType.certificate
  | .certificateVerify _ => HsType.certificateVerify
  | .finished _ => HsType.finished
  | .newSessionTicket _ => HsType.newSessionTicket
  | .endOfEarlyData => HsType.endOfEarlyData
  | .keyUpdate => HsType.keyUpdate

/-- §4, §6: embed a typed message result without changing acceptance or alerts. -/
def LiftOutcome {α : Type} (wrap : α → Body) (relation : Outcome α → Prop) : Outcome Body → Prop
  | .accept b => ∃ v, b = wrap v ∧ relation (.accept v)
  | .reject a => relation (.reject a)
  | .close => relation .close

/-- §4.1–§4.6: invoke the specified receiver, rather than a caller-supplied predicate. -/
def HandshakeReceiver.receives (receiver : HandshakeReceiver) (bytes : Bytes) : Outcome Body → Prop :=
  match receiver with
  | .clientHello ctx => LiftOutcome .clientHello (ServerReceivesClientHello ctx bytes)
  | .serverHello ctx => LiftOutcome .serverHello (ClientReceivesServerHello ctx bytes)
  | .encryptedExtensions ctx => LiftOutcome .encryptedExtensions (ClientReceivesEncryptedExtensions ctx bytes)
  | .certificateRequest ctx => LiftOutcome .certificateRequest (ClientReceivesCertificateRequest ctx bytes)
  | .certificate ctx => LiftOutcome .certificate (ReceivesCertificate ctx bytes)
  | .certificateVerify ctx => LiftOutcome .certificateVerify (ReceivesCertificateVerify ctx bytes)
  | .finished ctx => LiftOutcome .finished (ReceivesFinished ctx bytes)
  | .newSessionTicket recog => LiftOutcome .newSessionTicket (ClientReceivesNewSessionTicket recog bytes)
  | .endOfEarlyData => LiftOutcome (fun _ => .endOfEarlyData) (ReceivesEndOfEarlyData bytes)
  | .keyUpdate => LiftOutcome .keyUpdate (ReceivesKeyUpdate bytes)

/-- §4.1–§4.6: contextual facts for a concrete message check. The environment is fixed
for the connection; all transcript-dependent inputs are obtained from the
completed message history. -/
def HandshakeReceiver.Bound (env : HandshakeEnvironment) (history : List HandshakeEvent)
    (fromServer : Bool) : HandshakeReceiver → Prop
  | .clientHello ctx =>
    fromServer = false ∧ ctx.recog = env.recognition true ∧
    ctx.knownPskHash = env.knownPskHash ∧ ctx.stateless = env.statelessServer ∧
    ctx.transport = env.transport ∧ ctx.quicCapable = env.quicCapable ∧
    (ctx.stateless = false →
      (ctx.retry = none ↔ ¬ ∃ sh ∈ historyServerHellos history, sh.IsRetry)) ∧
    (∀ ch hrr, ctx.retry = some (ch, hrr) →
      (historyClientHellos history).head? = some ch ∧
      hrr ∈ historyServerHellos history ∧ hrr.IsRetry)
  | .serverHello ctx =>
    fromServer = true ∧ ctx.recog = env.recognition false ∧
    (historyClientHellos history).getLast? = some ctx.sent ∧
    (ctx.retry = none ↔ ¬ ∃ sh ∈ historyServerHellos history, sh.IsRetry) ∧
    (∀ hrr, ctx.retry = some hrr → hrr ∈ historyServerHellos history ∧ hrr.IsRetry) ∧
    (∀ o, OfferedPsksOf ctx.sent o → ctx.pskHashes.length = o.identities.length ∧
      ∀ (i : Nat) (identity : PskIdentity) h, o.identities[i]? = some identity → ctx.pskHashes[i]? = some h →
        env.clientPskHash identity.identity = h)
  | .encryptedExtensions ctx =>
    fromServer = true ∧ ctx.recog = env.recognition false ∧
    (historyClientHellos history).getLast? = some ctx.sent ∧
    (historyServerHellos history).getLast? = some ctx.serverHello ∧ ¬ ctx.serverHello.IsRetry ∧
    ctx.transport = env.transport ∧ ctx.quicCapable = env.quicCapable
  | .certificateRequest ctx =>
    fromServer = true ∧ ctx.recog = env.recognition false ∧
    (historyClientHellos history).getLast? = some ctx.sent ∧
    (ctx.phase = .post ↔ MainComplete history) ∧
    (ctx.pskAuth = true ↔ ∃ sh ∈ historyServerHellos history,
      ¬ sh.IsRetry ∧ HasExt sh.exts ExtType.preSharedKey) ∧
    ctx.earlierContexts = (historyRequests history).map (·.context)
  | .certificate ctx =>
    ctx.fromServer = fromServer ∧ ctx.recog = env.recognition (!fromServer) ∧
    ctx.facts = env.facts ∧ ctx.ocspSatisfactory = env.ocspSatisfactory ∧
    (∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
      NegotiatedCertificateType ee fromServer ctx.certificateType) ∧
    (if fromServer then
      ∃ ch, (historyClientHellos history).getLast? = some ch ∧
        ctx.requests = [([], extTypes ch.exts)]
     else ctx.requests = (outstandingRequests history).map (fun cr => (cr.context, extTypes cr.extensions))) ∧
    (∀ cr ∈ outstandingRequests history,
      (¬ HasExt cr.extensions ExtType.oidFilters → ctx.requestFilters cr.context = []) ∧
      ∀ fs, ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → ctx.requestFilters cr.context = fs)
  | .certificateVerify ctx =>
    ctx.fromServer = fromServer ∧ AuthContext.Bound fromServer history ctx.context ∧
    HistorySignatureOffers fromServer history ctx.offered ∧
    (∃ h, HistoryHash history h ∧ ctx.hash = (env.hashFns h).hash) ∧
    ∃ c own, (historyCertificates fromServer history).getLast? = some c ∧
      c.certificateList.head?.map (·.certData) = some own ∧
      ctx.keyCompatible = env.facts.keyCompatible own ∧
      ctx.sigVerify = TlsSignatureVerifies env.signaturePrimitives own
  | .finished ctx =>
    ctx.fromServer = fromServer ∧ HistoryHash history ctx.alg ∧
    ctx.fns = env.hashFns ctx.alg ∧ ctx.keys = env.keys ∧
    ctx.generation = historyKeyUpdates false history ∧
    AuthContext.Bound fromServer history ctx.context
  | .newSessionTicket recog => fromServer = true ∧ recog = env.recognition false
  | .endOfEarlyData => fromServer = false
  | .keyUpdate => True

/-- The main handshake's next message, with sender direction distinguished
as in §2 and §4.4.1. -/
inductive HandshakeStage where
  | clientHello | serverHello | encryptedExtensions | certificateOrRequest
  | serverCertificate | serverVerify | serverFinished | endOfEarlyData
  | clientCertificate | clientVerify | clientFinished | connected
  deriving DecidableEq

/-- §4, §4.4.1, §4.6.2: negotiation and outstanding responses learned from messages. -/
structure HandshakeProgress where
  stage : HandshakeStage := .clientHello
  retried : Bool := false
  psk : Bool := false
  earlyAccepted : Bool := false
  certRequested : Bool := false
  postAuth : Bool := false
  post : PostAuth := .idle []

/-- §4.4.2, §4.5: early-data acceptance and authentication decide the client flight. -/
def HandshakeProgress.afterServerFinished (s : HandshakeProgress) : HandshakeStage :=
  if s.earlyAccepted then .endOfEarlyData
  else if s.certRequested then .clientCertificate else .clientFinished

/-- §4.4.4, §4.6.1, §4.6.3: states after the server's main Finished. -/
def HandshakeProgress.serverFinished (s : HandshakeProgress) : Prop :=
  s.stage = .endOfEarlyData ∨ s.stage = .clientCertificate ∨
  s.stage = .clientVerify ∨ s.stage = .clientFinished ∨ s.stage = .connected

/-- §4: messages occur in the mandated order. Decisions are read from the
actual hello and extension bytes; they are not independent flight flags.
Server tickets and key updates may precede client Finished as permitted
by §4.6.1 and §4.6.3. -/
inductive HandshakeProgress.Next : HandshakeProgress → HandshakeEvent → HandshakeProgress → Prop where
  | clientHello (s : HandshakeProgress) (ch : ClientHello) (post : Bool) :
      s.stage = .clientHello → (post = true ↔ HasExt ch.exts ExtType.postHandshakeAuth) →
      HandshakeProgress.Next s ⟨false, .clientHello ch⟩
        { s with stage := .serverHello, postAuth := post }
  | retry (s : HandshakeProgress) (sh : ServerHello) :
      s.stage = .serverHello → s.retried = false → sh.IsRetry →
      HandshakeProgress.Next s ⟨true, .serverHello sh⟩
        { s with stage := .clientHello, retried := true }
  | serverHello (s : HandshakeProgress) (sh : ServerHello) (psk : Bool) :
      s.stage = .serverHello → ¬ sh.IsRetry →
      (psk = true ↔ HasExt sh.exts ExtType.preSharedKey) →
      HandshakeProgress.Next s ⟨true, .serverHello sh⟩
        { s with stage := .encryptedExtensions, psk := psk }
  | encryptedExtensions (s : HandshakeProgress) (ee : List Extension) (early : Bool) :
      s.stage = .encryptedExtensions → (early = true ↔ HasExt ee ExtType.earlyData) →
      HandshakeProgress.Next s ⟨true, .encryptedExtensions ee⟩
        { s with stage := (if s.psk then .serverFinished else .certificateOrRequest), earlyAccepted := early }
  | request (s : HandshakeProgress) (cr : CertificateRequest) :
      s.stage = .certificateOrRequest →
      HandshakeProgress.Next s ⟨true, .certificateRequest cr⟩
        { s with stage := .serverCertificate, certRequested := true }
  | serverCertificate (s : HandshakeProgress) (c : Certificate) :
      (s.stage = .certificateOrRequest ∨ s.stage = .serverCertificate) →
      HandshakeProgress.Next s ⟨true, .certificate c⟩ { s with stage := .serverVerify }
  | serverVerify (s : HandshakeProgress) (cv : CertificateVerify) :
      s.stage = .serverVerify →
      HandshakeProgress.Next s ⟨true, .certificateVerify cv⟩ { s with stage := .serverFinished }
  | serverFinished (s : HandshakeProgress) (v : Bytes) :
      s.stage = .serverFinished →
      HandshakeProgress.Next s ⟨true, .finished v⟩ { s with stage := s.afterServerFinished }
  | endOfEarlyData (s : HandshakeProgress) :
      s.stage = .endOfEarlyData →
      HandshakeProgress.Next s ⟨false, .endOfEarlyData⟩
        { s with stage := if s.certRequested then .clientCertificate else .clientFinished }
  | clientCertificate (s : HandshakeProgress) (c : Certificate) :
      s.stage = .clientCertificate →
      HandshakeProgress.Next s ⟨false, .certificate c⟩
        { s with stage := if c.certificateList.isEmpty then .clientFinished else .clientVerify }
  | clientVerify (s : HandshakeProgress) (cv : CertificateVerify) :
      s.stage = .clientVerify →
      HandshakeProgress.Next s ⟨false, .certificateVerify cv⟩ { s with stage := .clientFinished }
  | clientFinished (s : HandshakeProgress) (v : Bytes) :
      s.stage = .clientFinished →
      HandshakeProgress.Next s ⟨false, .finished v⟩ { s with stage := .connected }
  | ticket (s : HandshakeProgress) (t : NewSessionTicket) :
      (s.stage = .connected ∨ (s.serverFinished ∧ s.certRequested = false)) →
      HandshakeProgress.Next s ⟨true, .newSessionTicket t⟩ s
  | serverKeyUpdate (s : HandshakeProgress) (r : UInt8) :
      s.serverFinished → HandshakeProgress.Next s ⟨true, .keyUpdate r⟩ s
  | clientKeyUpdate (s : HandshakeProgress) (r : UInt8) (outstanding : List Bytes) :
      s.stage = .connected → s.post = .idle outstanding →
      HandshakeProgress.Next s ⟨false, .keyUpdate r⟩ s
  | postRequest (s : HandshakeProgress) (cr : CertificateRequest) :
      s.stage = .connected → s.postAuth = true →
      HandshakeProgress.Next s ⟨true, .certificateRequest cr⟩
        { s with post := s.post.request cr.context }
  | postCertificate (s : HandshakeProgress) (c : Certificate) (outstanding : List Bytes) :
      s.stage = .connected → s.post = .idle outstanding → c.context ∈ outstanding →
      HandshakeProgress.Next s ⟨false, .certificate c⟩
        { s with post := .gotCertificate (outstanding.erase c.context) (!c.certificateList.isEmpty) }
  | postVerify (s : HandshakeProgress) (cv : CertificateVerify) (outstanding : List Bytes) :
      s.stage = .connected → s.post = .gotCertificate outstanding true →
      HandshakeProgress.Next s ⟨false, .certificateVerify cv⟩
        { s with post := .gotVerify outstanding }
  | postFinished (s : HandshakeProgress) (v : Bytes) (outstanding : List Bytes) :
      s.stage = .connected →
      (s.post = .gotCertificate outstanding false ∨ s.post = .gotVerify outstanding) →
      HandshakeProgress.Next s ⟨false, .finished v⟩ { s with post := .idle outstanding }

/-- §4, §4.4.1: state is obtained by replaying the actual messages from the start
of the connection. Arbitrary state and KeyUpdate counters are not inputs. -/
inductive HandshakeHistory : List HandshakeEvent → HandshakeProgress → Prop where
  | start : HandshakeHistory [] {}
  | step (history : List HandshakeEvent) (s next : HandshakeProgress) (e : HandshakeEvent) :
      HandshakeHistory history s → s.Next e next → HandshakeHistory (history ++ [e]) next

/-- §4: permissible next types are derived from the completed message history. -/
def HistoryExpects (history : List HandshakeEvent) (fromServer : Bool) (t : UInt8) : Prop :=
  ∃ s next b, HandshakeHistory history s ∧ b.msgType = t ∧ s.Next ⟨fromServer, b⟩ next

/-- §4.6.2 explicitly requires sending an alert for an unoffered
post-handshake authentication request; it is stronger than the usual
instruction to terminate with an alert if one is sent (§6.2). -/
def RequiredPostAuthAlert (history : List HandshakeEvent) (fromServer : Bool)
    (m : Handshake) : Prop :=
  fromServer = true ∧ MainComplete history ∧ m.msgType = HsType.certificateRequest ∧
    ¬ ∃ ch, (historyClientHellos history).head? = some ch ∧ HasExt ch.exts ExtType.postHandshakeAuth

/-- The connection-level entry point for a handshake check: dispatch is
fixed and its context must describe the actual connection history. Header
errors remain rejectable even when no body can be parsed (§4, §6). -/
def ReceiveBoundHandshake (env : HandshakeEnvironment) (history : List HandshakeEvent)
    (fromServer : Bool) (m : Handshake) : Outcome Body → Prop
  | .accept b => ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧
      receiver.Bound env history fromServer ∧
      (∃ s next, HandshakeHistory history s ∧ s.Next ⟨fromServer, b⟩ next) ∧
      (∀ ctx c, receiver = .certificate ctx → b = .certificate c →
        ctx.chain = env.chainResult ctx.certificateType c) ∧
      ReceiveHandshake (HistoryExpects history fromServer)
        (fun _ bytes => receiver.receives bytes) m (.accept b)
  | .reject a => Alert.IsError a ∧
      (RequiredPostAuthAlert history fromServer m → a = Alert.unexpectedMessage) ∧
      ((∃ s, HeaderFault (HistoryExpects history fromServer) m.msgType s a) ∨
        ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧ receiver.Bound env history fromServer ∧
          (∀ ctx c, receiver = .certificate ctx → certificateG.Parses m.body c →
            ctx.chain = env.chainResult ctx.certificateType c) ∧
          receiver.receives m.body (.reject a))
  | .close => ¬ RequiredPostAuthAlert history fromServer m ∧
      ((∃ s a, HeaderFault (HistoryExpects history fromServer) m.msgType s a) ∨
      ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧ receiver.Bound env history fromServer ∧
        (∀ ctx c, receiver = .certificate ctx → certificateG.Parses m.body c →
          ctx.chain = env.chainResult ctx.certificateType c) ∧
        receiver.receives m.body .close)

/-- §4, §5.1: a record read by one endpoint, together with the records it sent since
the previous read. Message lists contain only messages completed by these
records; their correspondence to wire bytes is checked below. -/
structure ReceiveFrame where
  sentRecords : List SendEv
  sentMessages : List HandshakeEvent
  record : ReadRec
  outcome : RecordOutcome
  received : List HandshakeEvent
  pending : Bytes

/-- §5: the actual outgoing record prefix preceding a receive frame. -/
def sentRecordsThrough (run : List ReceiveFrame) (n : Nat) : List SendEv :=
  (run.take n).flatMap (·.sentRecords)

/-- §4, §5.1: messages completed by the outgoing record prefix. -/
def sentMessagesThrough (run : List ReceiveFrame) (n : Nat) : List HandshakeEvent :=
  (run.take n).flatMap (·.sentMessages)

/-- §4.4.1: all completed messages before this incoming record is processed. -/
def frameHistory (run : List ReceiveFrame) (i : Nat) : List HandshakeEvent :=
  ((run.take i).flatMap fun f => f.sentMessages ++ f.received) ++
    ((run[i]?).map (·.sentMessages)).getD []

/-- §5.1: preserve an incomplete handshake across successive records. -/
def framePending (run : List ReceiveFrame) (i : Nat) : Bytes :=
  if i = 0 then [] else ((run[i - 1]?).map (·.pending)).getD []

/-- §4, §4.4.1: the completed message log in both directions. -/
def receiveRunHistory (run : List ReceiveFrame) : List HandshakeEvent :=
  run.flatMap fun f => f.sentMessages ++ f.received

/-- §4.4.4: a completed Finished fixes the direction's transition to application keys. -/
def HistoryFinished (history : List HandshakeEvent) (fromServer : Bool) : Prop :=
  ∃ e ∈ history, e.fromServer = fromServer ∧ e.body.msgType = HsType.finished

/-- §4.2.10: acceptance is the server's actual early_data extension. -/
def HistoryEarlyAccepted (history : List HandshakeEvent) : Prop :=
  ∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
    HasExt ee ExtType.earlyData

/-- §4.2.10: the first ClientHello determines whether early data was offered. -/
def HistoryEarlyOffered (history : List HandshakeEvent) : Prop :=
  ∃ ch, (historyClientHellos history).head? = some ch ∧ HasExt ch.exts ExtType.earlyData

/-- §4.4.4, §4.5 and §4.6.3: the read key is fixed by completed messages,
including the actual number of peer KeyUpdates. -/
noncomputable def historyReadKey (history : List HandshakeEvent) (fromServer : Bool) : TrafficKey := by
  classical
  exact if HistoryFinished history fromServer then .application (historyKeyUpdates fromServer history)
    else if ¬ ∃ sh ∈ historyServerHellos history, ¬ sh.IsRetry then .plaintext
    else if fromServer then .handshake
    else if HistoryEarlyAccepted history ∧
      ¬ ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.endOfEarlyData
    then .early else .handshake

/-- §4.2.10, §4.2.11.3: a server can select its first flight and process early records before
writing that flight. For such schedules the selected reply is witnessed
by the actual outgoing messages in the run. This introduces no independent
early-acceptance flag and does not require transmit and receive processing
to occur in lockstep. A retry still waits for a plaintext second hello. -/
noncomputable def runReadKey (run : List ReceiveFrame) (i : Nat) (fromServer : Bool) : TrafficKey := by
  classical
  let history := frameHistory run i
  let chosen := receiveRunHistory run
  exact if fromServer then historyReadKey history true
    else if HistoryFinished history false then .application (historyKeyUpdates false history)
    else if historyClientHellos history = [] then .plaintext
    else if (∃ sh ∈ historyServerHellos chosen, sh.IsRetry) ∧
      (historyClientHellos history).length = 1 then .plaintext
    else if HistoryEarlyAccepted chosen ∧
      ¬ ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.endOfEarlyData
    then .early
    else if ∃ sh ∈ historyServerHellos chosen, ¬ sh.IsRetry then .handshake
    else .plaintext

/-- The configured bound on discarding rejected early ciphertext, and the
server's stateless retry mode (§4.2.2, §4.2.10). These are configuration,
not independent flags chosen afresh for each received record. -/
structure ReceivePolicy where
  maxSkippedEarlyBytes : Nat
  statelessServer : Bool

/-- §4.2.10: count discarded ciphertext against the configured skipping bound. -/
def skippedEarlyBytes (run : List ReceiveFrame) : Nat :=
  run.foldl (fun total f => match f.outcome with
    | .drop => if f.record.wire.head? == some ContentType.applicationData
      then total + (f.record.wire.length - 5) else total
    | _ => total) 0

/-- A successful handshake-key deprotection ends trial decryption even if
the first message is fragmented and not yet complete (§4.2.10). -/
def HandshakeDeprotected (run : List ReceiveFrame) : Prop :=
  ∃ f ∈ run, f.record.ctx.readKey = .handshake ∧ f.record.deprotected = true

/-- §4.2.10, §5: skipping, protection and CCS windows follow the actual run. -/
def ReceiveContextBound (policy : ReceivePolicy) (fromServer : Bool)
    (run : List ReceiveFrame) (i : Nat) (f : ReceiveFrame) : Prop :=
  let history := frameHistory run i
  let ciphertextBytes := f.record.wire.length - 5
  f.record.ctx.readKey = runReadKey run i fromServer ∧
  (f.record.ctx.ccsWindow = true ↔
    historyClientHellos history ≠ [] ∧ ¬ HistoryFinished history fromServer) ∧
  (f.record.ctx.statelessServerStart = true ↔
    fromServer = false ∧ policy.statelessServer = true ∧ historyClientHellos history = []) ∧
  (f.record.ctx.handshakePending = true ↔ framePending run i ≠ []) ∧
  (f.record.ctx.skippingEarlyFailures = true ↔
    fromServer = false ∧ HistoryEarlyOffered history ∧
    (∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ receiveRunHistory run ∧
      ¬ HasExt ee ExtType.earlyData) ∧
    runReadKey run i fromServer = .handshake ∧
    ¬ HandshakeDeprotected (run.take i) ∧
    skippedEarlyBytes (run.take i) + ciphertextBytes ≤ policy.maxSkippedEarlyBytes) ∧
  (f.record.ctx.skippingEarlyCiphertext = true ↔
    fromServer = false ∧ HistoryEarlyOffered history ∧
    (∃ hrr ∈ historyServerHellos (receiveRunHistory run), hrr.IsRetry) ∧
    (historyClientHellos history).length = 1 ∧
    skippedEarlyBytes (run.take i) + ciphertextBytes ≤ policy.maxSkippedEarlyBytes)

/-- §4.4.4, §4.5 and §4.6.2: application data follows the actual
handshake state. A post-handshake authentication response cannot contain
intervening client application records. -/
def HistoryAllowsApplication (history : List HandshakeEvent) (fromServer : Bool) : Prop :=
  ∃ s, HandshakeHistory history s ∧
    (if fromServer then s.serverFinished else
      (s.stage = .connected ∧ ∃ outstanding, s.post = .idle outstanding) ∨
      (HistoryEarlyAccepted history ∧ ¬ MainComplete history ∧
        ¬ ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.endOfEarlyData))

/-- §5.1, Appendix D.4: actual record slices used to check placement of
the server's compatibility CCS after its first complete handshake message. -/
def sentRecordSlices (tr : List SendEv) (content : Nat → Bytes) : List SentRecord :=
  tr.zipIdx.filterMap fun (ev, i) => match (ev : SendEv) with
    | .record _ (.handshake _) _ => some (SentRecord.handshake (content i))
    | .record _ c _ => some (SentRecord.other c.ctype)
    | _ => none

/-- §4.6.3: each peer update request has a later local update-not-requested
before the next outgoing application record. Several requests may share
one response, as the RFC permits. -/
def HistoryKeyUpdateResponses (localServer : Bool) (history : List HandshakeEvent) : Prop :=
  ∀ (i : Nat), history[i]? = some ⟨!localServer, .keyUpdate KeyUpdateRequest.updateRequested⟩ →
    ∃ j, i < j ∧ history[j]? = some ⟨localServer, .keyUpdate KeyUpdateRequest.updateNotRequested⟩

/-- §6.1: a closure alert was delivered by a frame before frame `i`. -/
def PeerClosing (run : List ReceiveFrame) (i : Nat) : Prop :=
  ∃ j f a, j < i ∧ run[j]? = some f ∧
    f.outcome = .deliver ContentType.alert (alertG.enc a) ∧ Alert.IsClosure a.description

/-- §4–§6: the successful read path of a connection, binding both directions'
wire bytes, reassembly, message contexts, key generations and sequence
numbers. Rejections use `ReceiveRecord` and `ReceiveBoundHandshake`; this
relation deliberately contains only records that were delivered or
discarded successfully. Fatal termination is described by the alert and
runtime trace relations. -/
def AcceptedReceiveRunOk (env : HandshakeEnvironment) (policy : ReceivePolicy)
    (fromServer : Bool) (rc : ReadCrypto)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (run : List ReceiveFrame) (maxEarlyData : Option UInt32 := none) : Prop :=
  policy.statelessServer = env.statelessServer ∧
  ∃ content outgoing earlyOffered,
  (earlyOffered = true ↔ fromServer = true ∧
    HistoryEarlyOffered (run.flatMap fun f => f.sentMessages ++ f.received)) ∧
  SentRecordsWitnessOk (!fromServer) earlyOffered encrypt iv
    (sentRecordsThrough run run.length) content outgoing ∧
  (∀ limit, maxEarlyData = some limit →
    ((List.range (sentRecordsThrough run run.length).length).foldl (fun total j =>
      match (sentRecordsThrough run run.length)[j]? with
      | some (.record .early .appData _) => total + (content j).length
      | _ => total) 0) ≤ limit.toNat) ∧
  (fromServer = false → ∀ ch first,
    (historyClientHellos (receiveRunHistory run)).head? = some ch →
    outgoing.head? = some first →
    let records := sentRecordSlices (sentRecordsThrough run run.length) content
    (∃ j, j < records.length ∧
      (((records.take j).filterMap fun r => match r with
        | .handshake bytes => some bytes | .other _ => none).flatten.length =
          (handshakeG.enc first).length)) →
    ServerCompatCcsOk ch first records) ∧
  ReadRunOk rc (fun i => runReadKey run i fromServer) (run.map (·.record)) ∧
  ∀ i f, run[i]? = some f →
    ReceiveContextBound policy fromServer run i f ∧
    (∃ s, HandshakeHistory (frameHistory run i) s) ∧
    (∀ e ∈ f.sentMessages, e.fromServer = !fromServer) ∧
    (∀ (j : Nat) key wire, f.sentRecords[j]? = some (.record key .appData wire) →
      ∃ k pending, k ≤ f.sentMessages.length ∧
        StreamSplits
          (sentHandshakeBytes (sentRecordsThrough run run.length) content
            ((sentRecordsThrough run i).length + j))
          (historyMessages (sentMessagesThrough run i ++ f.sentMessages.take k)) pending ∧
        let before := ((run.take i).flatMap fun prior => prior.sentMessages ++ prior.received) ++
          f.sentMessages.take k
        (HistoryAllowsApplication before (!fromServer) ∨
          (fromServer = true ∧ key = .early ∧ earlyOffered = true)) ∧
        HistoryKeyUpdateResponses (!fromServer) before) ∧
    (∀ notification ∈ f.sentRecords, match notification with
      | .record _ _ _ => True
      | .recvServerHello => fromServer = true ∧
        ∃ sh ∈ historyServerHellos (frameHistory run i), ¬ sh.IsRetry
      | .recvRetry => fromServer = true ∧
        ∃ sh ∈ historyServerHellos (frameHistory run i), sh.IsRetry
      | .recvEncryptedExtensions accepted => fromServer = true ∧
        ∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ frameHistory run i ∧
          (accepted = true ↔ HasExt ee ExtType.earlyData)) ∧
    -- §4.2.10, §4.5 and §6: key selection observes every received server
    -- decision before the next outgoing record, including alerts.
    (fromServer = true → ∀ (j : Nat) key kind wire,
      f.sentRecords[j]? = some (.record key kind wire) →
      let sent := sentRecordsThrough run run.length
      let before := (sentRecordsThrough run i).length + j
      ((∃ sh ∈ historyServerHellos (frameHistory run i), ¬ sh.IsRetry) →
        HappenedBefore sent before .recvServerHello) ∧
      ((∃ sh ∈ historyServerHellos (frameHistory run i), sh.IsRetry) →
        HappenedBefore sent before .recvRetry) ∧
      (∀ accepted : Bool,
        (∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ frameHistory run i ∧
          (accepted = true ↔ HasExt ee ExtType.earlyData)) →
        HappenedBefore sent before (.recvEncryptedExtensions accepted))) ∧
    (∃ pending, StreamSplits
      (sentHandshakeBytes (sentRecordsThrough run run.length) content
        (sentRecordsThrough run (i + 1)).length)
      (historyMessages (sentMessagesThrough run (i + 1))) pending) ∧
    ReceiveRecord f.record.ctx rc f.record.wire f.outcome ∧
    (∀ j e, f.received[j]? = some e → e.fromServer = fromServer ∧
      ReceiveBoundHandshake env (frameHistory run i ++ f.received.take j) fromServer
        e.message (.accept e.body)) ∧
    (match f.outcome with
     | .drop => f.received = [] ∧ f.pending = framePending run i
     | .deliver t bytes =>
       -- §6.1 "Any data received after a closure alert has been received
       -- MUST be ignored." The record-layer rules above still apply.
       (PeerClosing run i ∧ t ≠ ContentType.alert →
         f.received = [] ∧ f.pending = framePending run i) ∧
       (¬ (PeerClosing run i ∧ t ≠ ContentType.alert) →
         if t = ContentType.handshake then
           StreamSplits (framePending run i ++ bytes) (historyMessages f.received) f.pending ∧
           (∀ j e, f.received[j]? = some e → MustEndRecord e.body.msgType →
             j + 1 = f.received.length ∧ f.pending = [])
         else f.received = [] ∧ f.pending = [] ∧
           (t = ContentType.applicationData →
             HistoryAllowsApplication (frameHistory run i) fromServer ∨
             (fromServer = false ∧ f.record.ctx.readKey = .early ∧
               HistoryEarlyOffered (frameHistory run i) ∧
                 HistoryEarlyAccepted (receiveRunHistory run))))
     | .reject _ | .close => False)

/-- §4.1.4: the actual retry, if any, in the preceding history. -/
def historyRetry (history : List HandshakeEvent) : Option ServerHello :=
  (historyServerHellos history).find? fun sh => sh.random == helloRetryRequestRandom

/-- §4.2.11.2: a server's PSK indices and binder transcript name actual
identities and actual preceding messages, with fixed connection primitives.
§4.2.10, §4.2.11.1, §8.3: a resumption PSK's elapsed time is measured from
its stored issue time to when the server answers this ClientHello. After a
HelloRetryRequest the server answers ClientHello2 later than ClientHello1,
and the client recomputed its ticket ages for it (§4.1.2), so the elapsed
time is per ClientHello, not fixed for the connection. -/
def ServerPolicy.Bound (env : HandshakeEnvironment) (history : List HandshakeEvent)
    (ch : ClientHello) (pol : ServerPolicy) : Prop :=
  pol.fns = env.hashFns ∧
  (∀ o, OfferedPsksOf ch o → ∀ (i : Nat) (identity : PskIdentity),
    o.identities[i]? = some identity →
      pol.pskHash i = env.knownPskHash identity.identity ∧
      pol.pskTicket i = (env.knownPskTicket identity.identity).map
        (fun stored => (stored.1, pol.answeredAt - stored.2)) ∧
      pol.binderKey i = env.binderKey identity.identity) ∧
  (match historyRetry history with
   | none => pol.prior = none
   | some hrr => ∃ first, (historyClientHellos history).head? = some first ∧
       pol.prior = some (clientHelloMsg first, serverHelloMsg hrr))

/-- §4.2.11.2: the client's index-based binder interface uses the key of
the PSK identity in that index, not an unrelated freely chosen key. -/
def ClientPolicy.Bound (env : HandshakeEnvironment) (client : ClientPolicy) : Prop :=
  client.fns = env.hashFns ∧
  ∀ (i : Nat) (origin : PskOrigin), client.pskOrigins[i]? = some origin →
    client.binderKey i = env.binderKey origin.identity ∧
    ∀ info, origin.info = some info → env.clientPskHash origin.identity = info.1

/-- §4.1–§4.6: sender checks dispatched on the actual outgoing body.
`serverFor` describes the server's fixed policy and PSK knowledge for its
answer to the first ClientHello (`false`) and, after a HelloRetryRequest,
to the second (`true`), keyed by whether the history holds a retry (§4.1.4:
the two hellos may share their bytes, so the hello cannot be the key); its
transcript and identity-indexed keys are checked against
the connection. The actual EncryptedExtensions, when sent, must agree with
the actual ServerHello through `ServerReplyOk`. -/
def SentHandshakeEventOk (env : HandshakeEnvironment) (client : ClientPolicy)
    (serverFor : Bool → ServerPolicy) (ages : Nat → Nat)
    (history : List HandshakeEvent) (e : HandshakeEvent) : Prop :=
  (∃ s next, HandshakeHistory history s ∧ s.Next e next) ∧
  match e.body with
  | .clientHello ch =>
    client.Bound env ∧
    (match historyRetry history with
     | none => ClientHelloOk client ch
     | some hrr => ∃ first, (historyClientHellos history).head? = some first ∧
         SecondClientHelloOk client ages first hrr ch)
  | .serverHello sh =>
    ∃ ch, (historyClientHellos history).getLast? = some ch ∧
      (serverFor (historyRetry history).isSome).Bound env history ch ∧
      ((sh.IsRetry ∧
          ServerReplyOk (serverFor (historyRetry history).isSome) (historyRetry history) ch
            (.retry sh)) ∨
       (¬ sh.IsRetry ∧ ∃ ee,
         ServerReplyOk (serverFor (historyRetry history).isSome) (historyRetry history) ch (.hello sh ee)))
  | .encryptedExtensions ee =>
    ∃ ch sh, (historyClientHellos history).getLast? = some ch ∧
      (historyServerHellos history).getLast? = some sh ∧ ¬ sh.IsRetry ∧
      (serverFor (historyRetry history).isSome).Bound env history ch ∧
      ServerReplyOk (serverFor (historyRetry history).isSome) (historyRetry history) ch (.hello sh ee)
  | .certificateRequest cr =>
    ∃ ctx, (HandshakeReceiver.certificateRequest ctx).Bound env history true ∧
      CertificateRequestOk ctx.sent ctx.phase ctx.pskAuth ctx.earlierContexts cr
  | .certificate c =>
    ∃ own certificateType ee,
      (c.certificateList = [] ∨ own ∈ env.ownCertificates e.fromServer) ∧
      (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
      NegotiatedCertificateType ee e.fromServer certificateType ∧
      (if e.fromServer then
        ∃ ch advertised, (historyClientHellos history).getLast? = some ch ∧
          ServerCertificateOk ch env.facts own advertised c certificateType
       else ∃ cr ∈ outstandingRequests history, cr.context = c.context ∧
          ClientCertificateOk cr env.facts own c certificateType)
  | .certificateVerify cv =>
    ∃ ctx fallback extensions,
      (HandshakeReceiver.certificateVerify ctx).Bound env history e.fromServer ∧
      HistorySignatureSource e.fromServer history extensions ∧
      CertificateVerifyOk e.fromServer ctx.offered fallback ctx.keyCompatible ctx.sigVerify
        ctx.hash ctx.context cv env.facts extensions
  | .finished v =>
    ∃ ctx, (HandshakeReceiver.finished ctx).Bound env history e.fromServer ∧ FinishedOk ctx v
  | .newSessionTicket ticket =>
    NewSessionTicketOk (history.filterMap fun prior => match prior.fromServer, prior.body with
      | true, .newSessionTicket t => some t.ticketNonce
      | _, _ => none) ticket
  | .keyUpdate r => r = KeyUpdateRequest.updateNotRequested ∨ r = KeyUpdateRequest.updateRequested
  | .endOfEarlyData => True

/-- §4.2.10: every early record uses the first identity's traffic material
and stored cipher suite. The §7 derivation is external, but selecting its
input identity and suite is a TLS handshake requirement. -/
def EarlyTrafficBound (env : HandshakeEnvironment) (client : ClientPolicy)
    (serverFor : Bool → ServerPolicy) (fromServer : Bool) (rc : ReadCrypto)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (run : List ReceiveFrame) : Prop :=
  ((∃ content wire, SendEv.record .early content wire ∈ sentRecordsThrough run run.length) →
    fromServer = true ∧ ∃ ch identity suite alpn limit,
      (historyClientHellos (receiveRunHistory run)).head? = some ch ∧
      ClientEarlyDataOk client ch identity suite alpn limit ∧
      env.earlyParameters identity = some (suite, alpn) ∧
      encrypt .early = env.earlyEncrypt identity suite ∧ iv .early = env.earlyIv identity suite) ∧
  ((∃ f ∈ run, f.record.ctx.readKey = .early) →
    fromServer = false ∧ ∃ ch o first suite alpn limit p,
      (historyClientHellos (receiveRunHistory run)).head? = some ch ∧
      OfferedPsksOf ch o ∧ o.identities.head? = some first ∧
      (serverFor false).earlyDataOrigin = some p ∧ p.identity = first.identity ∧
      p.EarlyParameters suite alpn limit ∧ env.earlyParameters first.identity = some (suite, alpn) ∧
      rc.decrypt .early = env.earlyDecrypt first.identity suite ∧
      rc.iv .early = env.earlyIv first.identity suite)

/-- §4–§6: the successful wire execution combines the bound receiver run
with every local outgoing message's sender requirements. API effects,
closure and failed executions additionally follow the runtime and alert
relations; this predicate does not replace those obligations. -/
def ConnectionRunOk (env : HandshakeEnvironment) (client : ClientPolicy)
    (serverFor : Bool → ServerPolicy) (ages : Nat → Nat)
    (policy : ReceivePolicy) (fromServer : Bool) (rc : ReadCrypto)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (run : List ReceiveFrame) : Prop :=
  ∃ limit,
  (fromServer = true → HistoryEarlyOffered (receiveRunHistory run) →
    ∃ ch identity suite alpn, (historyClientHellos (receiveRunHistory run)).head? = some ch ∧
      ClientEarlyDataOk client ch identity suite alpn limit) ∧
  ((fromServer = false ∨ ¬ HistoryEarlyOffered (receiveRunHistory run)) → limit = none) ∧
  AcceptedReceiveRunOk env policy fromServer rc encrypt iv run limit ∧
  EarlyTrafficBound env client serverFor fromServer rc encrypt iv run ∧
  ∀ (i : Nat) (f : ReceiveFrame) (j : Nat) (e : HandshakeEvent),
    run[i]? = some f → f.sentMessages[j]? = some e →
    SentHandshakeEventOk env client serverFor ages
      (((run.take i).flatMap fun prior => prior.sentMessages ++ prior.received) ++ f.sentMessages.take j) e

/-! ## RFC examples

### Stateless retry and fragmented ClientHello

RFC 8446 sections 4.2.2 and 5 require dropping valid unprotected CCS even
while a stateless server is reassembling a ClientHello without saved history.
-/

namespace StatelessCcsExample

def context : RecordCtx :=
  ⟨.plaintext, 0, false, true, true, false, false⟩

def record : TLSPlaintext := ⟨ContentType.changeCipherSpec, 0x0303, [0x01]⟩

def fragment : ReceiveFrame :=
  ⟨[], [], ⟨{ context with handshakePending := false },
    tlsPlaintextG.enc ⟨ContentType.handshake, 0x0303, [0x01]⟩, false⟩,
    .deliver ContentType.handshake [0x01], [], [0x01]⟩

def dropped : ReceiveFrame :=
  ⟨[], [], ⟨context, tlsPlaintextG.enc record, false⟩, .drop, [], [0x01]⟩

example : ReceiveContextBound ⟨0, true⟩ false [fragment, dropped] 1 dropped := by
  simp [ReceiveContextBound, frameHistory, framePending, runReadKey,
    receiveRunHistory, HistoryFinished, HistoryEarlyOffered,
    historyClientHellos, historyServerHellos, fragment, dropped, context]

theorem noFault (r : TLSPlaintext) (type : r.ctype = ContentType.changeCipherSpec)
    (value : r.fragment = [0x01]) (s : Strength) (a : UInt8) :
    ¬ PlainRecordFault context r s a := by
  intro fault
  cases fault <;>
    simp_all [context, ContentType.Defined, ContentType.changeCipherSpec,
      ContentType.applicationData, ContentType.handshake, ContentType.alert]

example (rc : ReadCrypto) :
    ReceiveRecord context rc (tlsPlaintextG.enc record) .drop := by
  exact ⟨record, ⟨by change 1 < 2 ^ 16; decide, rfl⟩,
    fun a => noFault record rfl rfl .must a, Or.inl ⟨rfl, rfl⟩⟩

theorem parsed (r : TLSPlaintext)
    (h : tlsPlaintextG.Parses (tlsPlaintextG.enc record) r) :
    r.ctype = ContentType.changeCipherSpec ∧ r.fragment = [0x01] := by
  have enc := h.2
  simp [tlsPlaintextG, record, u8, u16, be, List.range_succ] at enc
  exact ⟨enc.1, enc.2.2.2.2.2⟩

example (rc : ReadCrypto) (a : UInt8) :
    ¬ ReceiveRecord context rc (tlsPlaintextG.enc record) (.reject a) := by
  intro rejected
  rcases rejected.2 with malformed | ⟨r, parse, s, fault⟩
  · exact malformed.1 ⟨record, by change 1 < 2 ^ 16; decide, rfl⟩
  · exact noFault r (parsed r parse).1 (parsed r parse).2 s a fault

example (rc : ReadCrypto) :
    ¬ ReceiveRecord context rc (tlsPlaintextG.enc record) .close := by
  intro closed
  rcases closed with malformed | ⟨r, parse, s, a, fault⟩
  · exact malformed ⟨record, by change 1 < 2 ^ 16; decide, rfl⟩
  · exact noFault r (parsed r parse).1 (parsed r parse).2 s a fault

/-- Wrong CCS values and ordinary out-of-window CCS still require rejection. -/
example : PlainRecordFault context { record with fragment := [0x02] }
    .must Alert.unexpectedMessage :=
  .ccsValue rfl (by decide)

example : PlainRecordFault { context with statelessServerStart := false } record
    .must Alert.unexpectedMessage :=
  .ccsOutsideWindow rfl rfl rfl

example (rc : ReadCrypto) :
    ReceiveRecord context rc
      (tlsPlaintextG.enc { record with fragment := [0x02] })
      (.reject Alert.unexpectedMessage) := by
  refine ⟨by change ¬ ((10 : UInt8) = 0 ∨ 10 = 90); decide,
    Or.inr ⟨_, ⟨?_, rfl⟩, .must, .ccsValue rfl (by decide)⟩⟩
  change 1 < 2 ^ 16
  decide

example (rc : ReadCrypto) :
    ReceiveRecord { context with statelessServerStart := false } rc
      (tlsPlaintextG.enc record) (.reject Alert.unexpectedMessage) := by
  refine ⟨by change ¬ ((10 : UInt8) = 0 ∨ 10 = 90); decide,
    Or.inr ⟨record, ⟨?_, rfl⟩, .must,
    .ccsOutsideWindow rfl rfl rfl⟩⟩
  change 1 < 2 ^ 16
  decide

example (rc : ReadCrypto) :
    ¬ ReceiveRecord { context with statelessServerStart := false } rc
      (tlsPlaintextG.enc record) .drop := by
  rintro ⟨r, parse, valid, _⟩
  exact valid Alert.unexpectedMessage (.ccsOutsideWindow (parsed r parse).1 rfl rfl)

/-- Other record types still cannot interrupt a fragmented handshake. -/
example : PlainRecordFault context ⟨ContentType.alert, 0x0303, [1, 0]⟩
    .must Alert.unexpectedMessage :=
  .interleaved rfl (by decide) (by decide)

end StatelessCcsExample

/-!

These examples check published presentation-language values and the
CertificateVerify byte string directly, without native evaluation or a
translated implementation. The raw RSA SPKI is RFC 7250 Appendix A.
-/

/-- RFC 8446 section 3.4: mandatory<300..400> uses two length octets,
cannot be empty, and accepts both endpoints; longer<0..800> counts octets. -/
example : lenWidth 400 = 2 ∧ lenWidth 800 = 2 ∧
    ¬ (opaqueVec ⟨300, 400⟩).syn [] ∧
    (opaqueVec ⟨300, 400⟩).syn (List.replicate 300 0) ∧
    (opaqueVec ⟨300, 400⟩).syn (List.replicate 400 0) ∧
    (u16Vec ⟨0, 800⟩).enc [1, 2, 4] = [0, 6, 0, 1, 0, 2, 0, 4] := by
  simp only [opaqueVec, Bound.Holds]
  decide +kernel

/-- RFC 8446 section 4.4.3: every byte in the published server
CertificateVerify content with a transcript hash of thirty-two 01 octets. -/
example : signedContent serverCvContext (List.replicate 32 1) =
    List.replicate 64 0x20 ++
    [0x54, 0x4C, 0x53, 0x20, 0x31, 0x2E, 0x33, 0x2C,
     0x20, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72, 0x20,
     0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63,
     0x61, 0x74, 0x65, 0x56, 0x65, 0x72, 0x69, 0x66, 0x79,
     0x00] ++ List.replicate 32 0x01 := by
  decide +kernel

/-- RFC 8446 section 4.1.3: both literal downgrade sentinels. -/
example : downgradeTls12 = "DOWNGRD".toUTF8.toList ++ [1] ∧
    downgradeTls11 = "DOWNGRD".toUTF8.toList ++ [0] ∧
    helloRetryRequestRandom =
      [0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11,
       0xBE, 0x1D, 0x8C, 0x02, 0x1E, 0x65, 0xB8, 0x91,
       0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E,
       0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C] := by
  decide +kernel

/-- RFC 8446 section 4.4.1: synthetic message_hash is a handshake message,
including the one-octet type and three-octet digest length. -/
example : messageHash (List.replicate 32 1) = [0xFE, 0, 0, 32] ++ List.replicate 32 1 := by
  decide +kernel

/-- RFC 8446 Figure 1, Figure 2 and Figure 3: full certificate, retry
and PSK-only message sequences, including the empty-certificate case. -/
example :
    ServerFlight false true true = [2, 8, 13, 11, 15, 20] ∧
    ClientFlight false false true false = [1, 11, 20] ∧
    ServerFlight true true false = [2, 2, 8, 11, 15, 20] ∧
    ServerFlight false false false = [2, 8, 20] ∧
    ClientFlight false true false false = [1, 5, 20] := by
  decide +kernel

private def exampleRsaModulus : Bytes :=
  [0xCD, 0xFD, 0x89, 0x48, 0xBE, 0x36, 0xB9, 0x95, 0x76, 0xD4, 0x13,
   0x30, 0x0E, 0xBF, 0xB2, 0xED, 0x67, 0x0A, 0xC0, 0x16, 0x3F,
   0x51, 0x09, 0x9D, 0x29, 0x2F, 0xB2, 0x6D, 0x3F, 0x3E, 0x6C,
   0x2F, 0x90, 0x80, 0xA1, 0x71, 0xDF, 0xBE, 0x38, 0xC5, 0xCB,
   0xA9, 0x9A, 0x40, 0x14, 0x90, 0x0A, 0xF9, 0xB7, 0x07, 0x0B,
   0xE1, 0xDA, 0xE7, 0x09, 0xBF, 0x0D, 0x57, 0x41, 0x86, 0x60,
   0xA1, 0xC1, 0x27, 0x91, 0x5B, 0x0A, 0x98, 0x46, 0x1B, 0xF6,
   0xA2, 0x84, 0xF8, 0x65, 0xC7, 0xCE, 0x2D, 0x96, 0x17, 0xAA,
   0x91, 0xF8, 0x61, 0x04, 0x50, 0x70, 0xEB, 0xB4, 0x43, 0xB7,
   0xDC, 0x9A, 0xCC, 0x31, 0x01, 0x14, 0xD4, 0xCD, 0xCC, 0xC2,
   0x37, 0x6D, 0x69, 0x82, 0xD6, 0xC6, 0xC4, 0xBE, 0xF2, 0x34,
   0xA5, 0xC9, 0xA6, 0x19, 0x53, 0x32, 0x7A, 0x86, 0x0E, 0x91,
   0x82, 0x0F, 0xA1, 0x42, 0x54, 0xAA, 0x01]

private def examplePssSha256Parameters : Bytes :=
  [0x30, 0x34,
   0xA0, 0x0F, 0x30, 0x0D, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01,
   0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00,
   0xA1, 0x1C, 0x30, 0x1A, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86,
   0xF7, 0x0D, 0x01, 0x01, 0x08, 0x30, 0x0D, 0x06, 0x09, 0x60,
   0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00,
   0xA2, 0x03, 0x02, 0x01, 0x20]

/-- RFC 8446 section 4.2.3 and RFC 8017 Appendix A.2.3: SHA-256 PSS
certificate parameters with digest-sized salt and the default trailer omitted. -/
example : PssCertificateParametersOk .sha256 examplePssSha256Parameters none := by
  refine ⟨by decide, ⟨true, true, ?_⟩, ?_⟩
  · decide +kernel
  · intro parameters impossible
    cases impossible

/-- RFC 8446 section 4.2.3: present signing-key parameters must be identical. -/
example : ¬ PssCertificateParametersOk .sha256 examplePssSha256Parameters (some []) := by
  intro valid
  have mismatch := valid.2.2 [] rfl
  have different : examplePssSha256Parameters ≠ [] := by decide +kernel
  exact different mismatch

/-- RFC 8446 section 4.2.3: a SHA-256 certificate signature cannot use
SHA-384 for its digest or MGF1, or a thirty-one-octet salt. -/
example :
    ¬ PssCertificateParametersOk .sha256 (examplePssSha256Parameters.set 16 2) none ∧
    ¬ PssCertificateParametersOk .sha256 (examplePssSha256Parameters.set 46 2) none ∧
    ¬ PssCertificateParametersOk .sha256 (examplePssSha256Parameters.set 53 31) none := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rintro ⟨_, ⟨a, b, encoding⟩, _⟩ <;>
    cases a <;> cases b <;> revert encoding <;> decide +kernel

/-- RFC 8446 section 4.2.3: RSAE SHA-256 certificates carry the same
digest/MGF1/salt obligation even when the RSA key has NULL parameters. -/
example (facts : CertFacts) (certificate : Bytes)
    (valid : facts.CertificateSignatureOk certificate)
    (scheme : facts.sigScheme certificate = some Sig.rsaPssRsaeSha256) :
    CertificatePssSignatureOk .sha256 certificate none := by
  exact valid Sig.rsaPssRsaeSha256 .sha256 false scheme rfl

/-- RFC 8446 section 4.2.3: the RSAE obligation also covers SHA-384
and SHA-512, with their respective digest and salt lengths. -/
example (facts : CertFacts) (certificate : Bytes)
    (valid : facts.CertificateSignatureOk certificate) :
    (facts.sigScheme certificate = some Sig.rsaPssRsaeSha384 →
      CertificatePssSignatureOk .sha384 certificate none) ∧
    (facts.sigScheme certificate = some Sig.rsaPssRsaeSha512 →
      CertificatePssSignatureOk .sha512 certificate none) := by
  exact ⟨fun scheme => valid Sig.rsaPssRsaeSha384 .sha384 false scheme rfl,
    fun scheme => valid Sig.rsaPssRsaeSha512 .sha512 false scheme rfl⟩

set_option maxRecDepth 4096 in
/-- RFC 7250 Appendix A, Figures 9 and 10: all 162 octets of the
raw RSA SubjectPublicKeyInfo, with the 1024-bit modulus and exponent 65537. -/
example :
    (X509Spec.seqDer [
      (X509Spec.AlgorithmIdentifier.mk [1, 2, 840, 113549, 1, 1, 1]
        (some (.prim (X509Spec.tU 5) []))).der,
      X509Spec.bitsDer (([0x30, 0x81, 0x89, 0x02, 0x81, 0x81, 0x00] ++
        exampleRsaModulus ++ [0x02, 0x03, 0x01, 0x00, 0x01]).flatMap
          (fun byte : UInt8 => (X509Spec.octetBits byte.toNat)))]).encode =
      [0x30, 0x81, 0x9F, 0x30, 0x0D, 0x06, 0x09, 0x2A, 0x86, 0x48,
       0x86, 0xF7, 0x0D, 0x01, 0x01, 0x01, 0x05, 0x00, 0x03, 0x81,
       0x8D, 0x00, 0x30, 0x81, 0x89, 0x02, 0x81, 0x81, 0x00] ++
       exampleRsaModulus ++ [0x02, 0x03, 0x01, 0x00, 0x01] := by
  decide +kernel

end Tls

namespace Tls

/-- §4.2.10: ALPN is either the single negotiated protocol or absent. -/
def NegotiatedAlpn (es : List Extension) (alpn : Option Bytes) : Prop :=
  (alpn = none ∧ ¬ HasExt es ExtType.alpn) ∨
    ∃ name, alpn = some name ∧ AlpnSelected es name

/-- §4.2.7, §4.2.10, §4.6.1 and §6: observable API and storage events,
in addition to completed wire messages. A receive handshake event means
the message was verified, not merely buffered from the transport. -/
inductive RuntimeEvent where
  | handshake (message : HandshakeEvent)
  | sendApplicationData (content : Bytes)
  | receiveApplicationData
  | deliverApplicationData (receivedAt : Nat)
  | sendAlert (message : AlertMsg)
  | receiveAlert (message : AlertMsg)
  | fatalError
  | closeWrite
  | usePeerSupportedGroups
  | automaticallyResendEarlyData
  | reportServerName (name : Option Bytes)
  | indicateEndOfData
  | cacheTicket (ticket : NewSessionTicket) (ageMs : Nat)

/-- §6: the retained connection secrets after each operation are an
observation of implementation state. Ticket PSKs are separate: their
disposal on failure is only a SHOULD. -/
structure RuntimeStep where
  event : RuntimeEvent
  retainedConnectionSecrets : List Bytes

/-- §4.4.1: completed messages preceding an API operation. -/
def runtimeHistory (tr : List RuntimeStep) : List HandshakeEvent :=
  tr.filterMap fun step => match step.event with
    | .handshake message => some message
    | _ => none

/-- §6.2: failure is detected locally or communicated by an error alert. -/
def RuntimeEvent.Fails : RuntimeEvent → Prop
  | .fatalError => True
  | .sendAlert a | .receiveAlert a => Alert.IsError a.description
  | _ => False

/-- §6 and §4.6.3: the wire-visible projection used by TraceOk. -/
def RuntimeEvent.wireEvent (fromServer : Bool) : RuntimeEvent → Option Ev
  | .handshake e =>
    let request := match e.body with | .keyUpdate r => some r | _ => none
    if e.fromServer == fromServer then some (.sendHandshake e.body.msgType request)
    else match e.body with
      | .serverHello sh =>
        if sh.random == helloRetryRequestRandom then some .recvRetry
        else some (.recvHandshake HsType.serverHello none)
      | _ => some (.recvHandshake e.body.msgType request)
  | .sendApplicationData b => some (.sendApplicationData b.length)
  | .receiveApplicationData => some .recvApplicationData
  | .deliverApplicationData receivedAt => some (.deliver receivedAt)
  | .sendAlert a => some (.sendAlert a)
  | .receiveAlert a => some (.recvAlert a)
  | .fatalError => some .fatalError
  | .closeWrite => some .closeWrite
  | _ => none

/-- §6.1: translate delivery references when API-only events are removed
from the wire-event projection. -/
def runtimeWireEvents (fromServer : Bool) (tr : List RuntimeStep) : List Ev :=
  tr.filterMap fun step => match step.event with
    | .deliverApplicationData receivedAt =>
      some (.deliver ((tr.take receivedAt).filterMap
        fun prior => prior.event.wireEvent fromServer).length)
    | e => e.wireEvent fromServer

/-- §4.2.7, §4.2.10, §4.2.11.3, §4.5, §4.6.1 and §6: requirements
that cannot be expressed by a message grammar. The ClientHello and EE
inputs below are obtained from the actual preceding message history.
`client` supplies the stored PSK provenance for a client endpoint. -/
def RuntimeTraceOk (fromServer transportContinues : Bool) (client : ClientPolicy)
    (tr : List RuntimeStep) : Prop :=
  (∀ i step, tr[i]? = some step →
    let history := runtimeHistory (tr.take i)
    -- §6: forget secrets at failure, and never retain them afterwards.
    ((∃ prior ∈ tr.take (i + 1), prior.event.Fails) →
      step.retainedConnectionSecrets = []) ∧
    -- §4.2.7: no action on server group preferences before completion.
    (step.event = .usePeerSupportedGroups → MainComplete history) ∧
    -- §4.4.4: buffered server data is delivered only after the client's
    -- Finished; accepted early data is the explicit server-side exception.
    (∀ receivedAt, step.event = .deliverApplicationData receivedAt →
      receivedAt < i ∧
      (∃ prior, tr[receivedAt]? = some prior ∧ prior.event = .receiveApplicationData) ∧
      (MainComplete history ∨ (fromServer = true ∧ HistoryEarlyAccepted history))) ∧
    -- §6.1: subsequent incoming handshake messages are ignored after
    -- closure, rather than entering the verified handshake history.
    (∀ prior ∈ tr.take i, ∀ a, prior.event = .receiveAlert a → Alert.IsClosure a.description →
      ∀ e, step.event = .handshake e → e.fromServer = fromServer) ∧
    -- §4.2.10: retransmission requires the same negotiated ALPN and a
    -- completed handshake. The old ALPN comes from the first PSK.
    (step.event = .automaticallyResendEarlyData →
      fromServer = false ∧ MainComplete history ∧
      ∃ ch p suite alpn limit es,
        (historyClientHellos history).head? = some ch ∧
        client.pskOrigins.head? = some p ∧
        ClientEarlyDataOk client ch p.identity suite alpn limit ∧
        ⟨true, .encryptedExtensions es⟩ ∈ history ∧ NegotiatedAlpn es alpn) ∧
    -- §4.6.1: report the resumption ClientHello's SNI, never the old one.
    (∀ name, step.event = .reportServerName name →
      (∃ sh ∈ historyServerHellos history, ¬ sh.IsRetry ∧ HasExt sh.exts ExtType.preSharedKey) →
      ∃ ch, (historyClientHellos history).getLast? = some ch ∧ ch.ServerName name) ∧
    -- §6.1: transport reuse needs close_notify before an end-of-data indication.
    (step.event = .indicateEndOfData → transportContinues = true →
      ∃ prior ∈ tr.take i, ∃ a, prior.event = .receiveAlert a ∧ a.description = Alert.closeNotify) ∧
    -- §4.6.1: cache no ticket longer than seven days. The zero-lifetime
    -- discard text is advisory; PskOfferOk separately enforces use lifetime.
    (∀ ticket age, step.event = .cacheTicket ticket age →
      age ≤ 604800 * 1000) ∧
    -- §4.5: the client sends EndOfEarlyData only after verifying server Finished.
    (step.event = .handshake ⟨false, .endOfEarlyData⟩ →
      ∃ v, ⟨true, .finished v⟩ ∈ history) ∧
    -- §4.2.11.3: the server does not wait for EndOfEarlyData to send its flight.
    (fromServer = true → step.event = .handshake ⟨false, .endOfEarlyData⟩ →
      ∃ v, ⟨true, .finished v⟩ ∈ history) ∧
    -- §4.6.1 permits precomputed tickets after the server Finished when
    -- the main handshake did not request client authentication.
    (∀ ticket, step.event = .handshake ⟨true, .newSessionTicket ticket⟩ →
      (∃ v, ⟨true, .finished v⟩ ∈ history) ∧
      (MainComplete history ∨ historyRequests history = []))) ∧
  -- §2 and §4.6.3: use the actual offered early-data flag and ticket limit
  -- for application-data and KeyUpdate obligations.
  (∃ early limit,
    (early = true ↔ fromServer = false ∧
      ∃ ch, (historyClientHellos (runtimeHistory tr)).head? = some ch ∧
        HasExt ch.exts ExtType.earlyData) ∧
    (early = false → limit = none) ∧
    (early = true → ∃ ch identity suite alpn,
      (historyClientHellos (runtimeHistory tr)).head? = some ch ∧
      ClientEarlyDataOk client ch identity suite alpn limit) ∧
    TraceOk early limit (runtimeWireEvents fromServer tr))

/-- §6.2: a completed execution must actually close after a fatal error.
RuntimeTraceOk admits prefixes, so cannot alone express this liveness rule. -/
def RuntimeTerminatedOk (fromServer transportContinues : Bool) (client : ClientPolicy)
    (tr : List RuntimeStep) : Prop :=
  RuntimeTraceOk fromServer transportContinues client tr ∧
  (∃ last : RuntimeStep, tr.getLast? = some last ∧ last.event = .closeWrite) ∧
  ∀ (i : Nat) (step : RuntimeStep), tr[i]? = some step → step.event.Fails →
    ∃ (j : Nat) (later : RuntimeStep), i < j ∧ tr[j]? = some later ∧ later.event = .closeWrite


/-! ## RFC 8879 certificate compression is left out (see "Left out, with reasons") -/

/-- compress_certificate (27) is neither in scope nor in the §4.2 table. -/
theorem compressCertificate_unknown : ¬ InScope 27 ∧ ¬ InTable 27 := by
  constructor
  · unfold InScope
    decide
  · unfold InTable
    decide

/-- No conforming sender puts compress_certificate (27) in any message. -/
theorem compressCertificate_notSent (mode : Transport) (k : MsgKind) (e : Extension)
    (h : e.etype = 27) : ¬ ExtSendOk mode k e := by
  rintro (⟨_, q, _⟩ | ⟨s, _, _⟩)
  · rw [h] at q
    exact absurd q (by decide)
  · rw [h] at s
    exact compressCertificate_unknown.1 s

/-- A first ClientHello under this spec never advertises certificate
compression, so a peer may never answer it with a CompressedCertificate
(RFC 8879 §4: "The algorithm MUST be one of the algorithms listed in the
peer's compress_certificate extension"). -/
theorem clientHelloOk_noCompressCertificate {pol : ClientPolicy} {ch : ClientHello}
    (ok : ClientHelloOk pol ch) : ¬ HasExt ch.exts 27 := by
  rintro ⟨e, mem, h⟩
  rcases ok.2.2.2.2.2.2.2.2.1 e mem with sendOk | grease
  · exact compressCertificate_notSent _ _ e h sendOk
  · rw [h] at grease
    revert grease
    decide

/-- A received CompressedCertificate (type 25) is an unknown handshake type:
the receiver MUST reject it with unexpected_message (§4), and never accepts
it. -/
theorem compressedCertificate_rejected (expects : UInt8 → Prop)
    (bodyOutcome : UInt8 → Bytes → Outcome Body → Prop) (m : Handshake) (b : Body)
    (ty : m.msgType = 25) :
    ¬ KnownHsType 25 ∧ HeaderFault expects 25 .must Alert.unexpectedMessage ∧
      ¬ ReceiveHandshake expects bodyOutcome m (.accept b) := by
  have unknown : ¬ KnownHsType 25 := by
    unfold KnownHsType
    decide
  refine ⟨unknown, .unknownType _ unknown (Or.inl rfl), ?_⟩
  rintro ⟨_, _, _, known, _⟩
  rw [ty] at known
  exact unknown known

/-! ## RFC 8701 GREASE -/

/-- RFC 8701 §3.2, §4.2 ("MUST NOT treat GREASE values differently from any
unknown value"): no GREASE extension type is one whose format this spec
states, nor in the §4.2 table. So no `Recognition` recognizes one, and the
§4.2 rules that name a recognized or tabled type never fire on it in a
ClientHello, CertificateRequest or NewSessionTicket. -/
theorem grease_not_inScope {t : UInt16} (g : IsGrease t) : ¬ InScope t ∧ ¬ InTable t := by
  unfold IsGrease Grease.values at g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g
  unfold InScope InTable extTable
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem Recognition.not_grease (r : Recognition) {t : UInt16} (g : IsGrease t) :
    ¬ r.recognized t :=
  fun h => (grease_not_inScope g).1 (r.withinScope t h)

theorem grease_not_allowedIn {t : UInt16} (g : IsGrease t) (k : MsgKind) : ¬ AllowedIn k t :=
  fun ⟨row, mem, eq, _⟩ => (grease_not_inScope g).2 ⟨row, mem, eq⟩

/-- RFC 8701 §3.1: a share for a GREASE group "MAY be any value", and
`SentShareValid` asks nothing of a group §4.2.7 does not define. -/
theorem sentShareValid_grease {g : UInt16} (grease : IsGrease g) (k : Bytes) :
    SentShareValid g k := by
  have ne : ∀ n, ¬ IsGrease n → g ≠ n := fun n hn h => hn (h ▸ grease)
  have p256 := ne Group.secp256r1 (by decide)
  have p384 := ne Group.secp384r1 (by decide)
  have p521 := ne Group.secp521r1 (by decide)
  have x25519 := ne Group.x25519 (by decide)
  have x448 := ne Group.x448 (by decide)
  have f2048 := ne Group.ffdhe2048 (by decide)
  have f3072 := ne Group.ffdhe3072 (by decide)
  have f4096 := ne Group.ffdhe4096 (by decide)
  have f6144 := ne Group.ffdhe6144 (by decide)
  have f8192 := ne Group.ffdhe8192 (by decide)
  exact ⟨⟨fun h => absurd h p256, fun h => absurd h p384, fun h => absurd h p521,
    fun h => absurd h x25519, fun h => absurd h x448, fun h => absurd h f2048,
    fun h => absurd h f3072, fun h => absurd h f4096, fun h => absurd h f6144,
    fun h => absurd h f8192⟩, fun h => absurd h x25519, fun h => absurd h x448,
    fun h => absurd h f2048, fun h => absurd h f3072, fun h => absurd h f4096,
    fun h => absurd h f6144, fun h => absurd h f8192⟩

/-- No GREASE cipher suite has a TLS 1.3 hash (Appendix B.4). -/
theorem suiteHash_grease {s : UInt16} (g : IsGrease s) : suiteHash s = none := by
  unfold IsGrease Grease.values at g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

/-- RFC 8701 §3.1: the client "MUST fail the connection if a GREASE value
appears in ... The "cipher_suite" value in a ServerHello". A TLS 1.3 hello
(one with "supported_versions") naming a GREASE suite meets
`suiteNotTls13`; one without it meets `HelloVersionFault.absent`. -/
theorem suiteNotTls13_of_grease (ctx : ClientHelloCtx) {sh : ServerHello}
    (g : IsGrease sh.cipherSuite) (tls13 : HasExt sh.exts ExtType.supportedVersions) :
    HelloCommonFault ctx sh .must Alert.illegalParameter :=
  .suiteNotTls13 tls13 (suiteHash_grease g)

/-- RFC 8701 §3.2: the suite of a ServerHello a server sends is never a
GREASE value. -/
theorem ServerHelloOk_suite_not_grease {ch : ClientHello} {retry : Option ServerHello}
    {suite : UInt16} {k : KeyChoice} {sh : ServerHello} (ok : ServerHelloOk ch retry suite k sh) :
    ¬ IsGrease sh.cipherSuite := fun g => by
  have h := ok.2.2.2.2.2.2.1
  have eq := ok.2.2.2.2.1
  rw [eq] at g
  exact h (suiteHash_grease g)

end Tls

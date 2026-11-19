import TlsTrace.Traces.Public.Akamai
import TlsTrace.Traces.Public.Cloudflare
import TlsTrace.Traces.Public.Debian
import TlsTrace.Traces.Public.Duckduckgo
import TlsTrace.Traces.Public.Fastly
import TlsTrace.Traces.Public.Github
import TlsTrace.Traces.Public.Google
import TlsTrace.Traces.Public.NginxOrg
import TlsTrace.Traces.Public.Python
import TlsTrace.Traces.Public.Wikipedia
import TlsTrace.Observed

/-! The `Aborts` verdict on the captures whose handshake ends with a fatal
alert. `Conforms` rejects them (their `_verdict` and `_failures`
theorems).
* A server refuses the ClientHello (handshake_failure to a CCM_8-only
  hello, protocol_version at nginx.org): `Aborts` accepts each but Fastly's,
  which sends close_notify after its fatal alert.
* The OpenSSL 3.0.13 client aborts on a certificate name mismatch with an
  unprotected bad_certificate after the server's encrypted flight
  (OBSERVED.md, plaintextHandshakeAlert). `Aborts` rejects each at that
  alert. With the relaxation it accepts the two captures where the alert is
  the last record. In the other three the server wrote a record the client
  never had the key to open, before or after the alert, so the trace cannot
  be checked there and the alert is not last. -/

namespace TlsTrace.AbortTraces
open TlsObserved
open TlsTrace.Traces.Public.Akamai
open TlsTrace.Traces.Public.Cloudflare
open TlsTrace.Traces.Public.Debian
open TlsTrace.Traces.Public.Duckduckgo
open TlsTrace.Traces.Public.Fastly
open TlsTrace.Traces.Public.Github
open TlsTrace.Traces.Public.Google
open TlsTrace.Traces.Public.NginxOrg
open TlsTrace.Traces.Public.Python
open TlsTrace.Traces.Public.Wikipedia

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem akamaiBadsuite_aborts : Aborts akamaiBadsuite := by decide +kernel
theorem cloudflareBadsuite_aborts : Aborts cloudflareBadsuite := by decide +kernel
theorem debianBadsuite_aborts : Aborts debianBadsuite := by decide +kernel
theorem duckduckgoBadsuite_aborts : Aborts duckduckgoBadsuite := by decide +kernel
theorem wikipediaBadsuite_aborts : Aborts wikipediaBadsuite := by decide +kernel
theorem nginxOrgBadsuite_aborts : Aborts nginxOrgBadsuite := by decide +kernel
theorem nginxOrgKeep_aborts : Aborts nginxOrgKeep := by decide +kernel

/-- Fastly follows its handshake_failure with a close_notify (RFC 8446 6.2:
after a fatal alert an implementation "MUST close the connection without
sending or receiving any additional data"), so the fatal alert is not last. -/
theorem fastlyBadsuite_aborts : ¬ Aborts fastlyBadsuite := by decide +kernel
theorem fastlyBadsuite_abort_failures :
    abortFailures fastlyBadsuite = [TlsTrace.Failure.notEndedByFatalAlert] := by decide +kernel

theorem debianBadname_aborts : ¬ Aborts debianBadname := by decide +kernel
theorem debianBadname_abort_failures :
    abortFailures debianBadname = [TlsTrace.Failure.plaintextAlertAfterServerHello 7] := by decide +kernel
theorem debianBadname_observed :
    ObservedAborts [.plaintextHandshakeAlert] debianBadname := by decide +kernel

theorem githubBadname_aborts : ¬ Aborts githubBadname := by decide +kernel
theorem githubBadname_abort_failures :
    abortFailures githubBadname = [TlsTrace.Failure.plaintextAlertAfterServerHello 7] := by decide +kernel
theorem githubBadname_observed :
    ObservedAborts [.plaintextHandshakeAlert] githubBadname := by decide +kernel

theorem cloudflareBadname_aborts : ¬ Aborts cloudflareBadname := by decide +kernel
theorem cloudflareBadname_abort_failures :
    abortFailures cloudflareBadname = [TlsTrace.Failure.plaintextAlertAfterServerHello 4, TlsTrace.Failure.unopened 5, TlsTrace.Failure.notEndedByFatalAlert] := by decide +kernel
theorem cloudflareBadname_observed :
    ¬ ObservedAborts [.plaintextHandshakeAlert] cloudflareBadname := by decide +kernel

theorem googleBadname_aborts : ¬ Aborts googleBadname := by decide +kernel
theorem googleBadname_abort_failures :
    abortFailures googleBadname = [TlsTrace.Failure.plaintextAlertAfterServerHello 4, TlsTrace.Failure.unopened 5, TlsTrace.Failure.notEndedByFatalAlert] := by decide +kernel
theorem googleBadname_observed :
    ¬ ObservedAborts [.plaintextHandshakeAlert] googleBadname := by decide +kernel

theorem pythonBadname_aborts : ¬ Aborts pythonBadname := by decide +kernel
theorem pythonBadname_abort_failures :
    abortFailures pythonBadname = [TlsTrace.Failure.unopened 7, TlsTrace.Failure.plaintextAlertAfterServerHello 8, TlsTrace.Failure.unopened 9, TlsTrace.Failure.notEndedByFatalAlert] := by decide +kernel
theorem pythonBadname_observed :
    ¬ ObservedAborts [.plaintextHandshakeAlert] pythonBadname := by decide +kernel

end TlsTrace.AbortTraces

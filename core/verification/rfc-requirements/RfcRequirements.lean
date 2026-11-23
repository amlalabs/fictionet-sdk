import RfcRequirements.Rfc9293
import RfcRequirements.Rfc1122
import RfcRequirements.Rfc791
import RfcRequirements.Rfc8200
import RfcRequirements.Rfc768
import RfcRequirements.Rfc826
import RfcRequirements.Rfc4861
import RfcRequirements.Rfc4862
import RfcRequirements.Rfc7323
import RfcRequirements.Rfc6298
import RfcRequirements.Rfc5681
import RfcRequirements.Rfc2131
import RfcRequirements.Rfc1034
import RfcRequirements.Rfc1035

/-! # The requirement map

One file per RFC of the claimed stack. Each lists every requirement of its
RFC, as `RfcRequirements/Text.lean` finds them in the vendored text
(`rfc/texts/`), with the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason; `#rfc_requirements` at the end of
each file fails when a requirement has no row and prints the counts
(`RfcRequirements/Command.lean`). The build of this package is the check:
a renamed or deleted rule, a changed quote or a requirement without a row
fails it.

* RFC 9293 (TCP): every ID of Appendix B.
* RFC 1122: the rows of the summary tables 2.5, 3.5, 4.1.5 and 4.2.5 marked
  MUST, SHOULD, SHOULD NOT or MUST NOT.
* RFC 791, 8200, 768, 826: every sentence with must, shall or should.
* RFC 4861, 4862, 7323, 6298, 5681, 2131: every sentence with an upper-case
  BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.
* RFC 1034 and 1035: as RFC 791, in the sections rfc/ cites.
-/

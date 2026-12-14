import X509.Spec.ProtoSpec.Tail8

section

namespace X509Spec

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Restrictions of the form directoryName MUST be applied to the subject
   field in the certificate (when the certificate includes a non-empty
   subject field) and to any names of type directoryName in the
   subjectAltName extension.  Restrictions of the form x400Address MUST
   be applied to any names of type x400Address in the subjectAltName
   extension.

RFC 5280 4.2.1.10:
   Additional rules for encoding and processing name constraints are
   specified in Section 7.

RFC 5280 4.2.1.10:
   The syntax and semantics for name constraints for otherName,
   ediPartyName, and registeredID are not defined by this specification,
   however, syntax and semantics for name constraints for other name
   forms may be specified in other documents.
-/
/-- Name `g` lies in the subtree whose base is `c` (minimum zero, maximum
absent). A name and a base of different forms never match: "Restrictions
apply only when the specified name form is present" (4.2.1.10). A URI
matches through its host; a URI without a fully qualified host matches no
URI constraint (and is rejected by `NameConstraintsMustReject`). -/
def Within (M : NameMatching) : GeneralName → GeneralName → Prop
  | .dNSName n, .dNSName c => DnsWithin n.codes c.codes
  | .rfc822Name n, .rfc822Name c => Rfc822Within n.codes c.codes
  | .uniformResourceIdentifier n, .uniformResourceIdentifier c =>
    ∃ h, UriFqdnHost n.codes h ∧ HostWithin h c.codes
  | .iPAddress n, .iPAddress c => IpWithin n c
  | .directoryName n, .directoryName c => DnWithin M n c
  | g, c =>
    g.form = c.form ∧
    (g.form = .otherName ∨ g.form = .x400Address ∨ g.form = .ediPartyName ∨ g.form = .registeredID) ∧
    M.otherWithin g c

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.

RFC 5280 4.2.1.10:
      GeneralSubtree ::= SEQUENCE {
           base                    GeneralName,
           minimum         [0]     BaseDistance DEFAULT 0,
           maximum         [1]     BaseDistance OPTIONAL }

      BaseDistance ::= INTEGER (0..MAX)
-/
def GeneralSubtree.Unbounded (t : GeneralSubtree) : Prop := t.minimum = 0 ∧ t.maximum = none

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.
-/
/-- Name `g` lies in subtree `t`. -/
def SubtreeWithin (M : NameMatching) (g : GeneralName) (t : GeneralSubtree) : Prop :=
  (t.Unbounded ∧ Within M g t.base) ∨ (¬ t.Unbounded ∧ M.boundedWithin g t)

/-! #### Internationalized mail addresses (RFC 9549 2.2, RFC 9598 3, 5, 6)

RFC 9598 places an address whose local part is not ASCII in an
SmtpUTF8Mailbox otherName, and its section 6 updates the RFC 5280 name
constraints "to extend rfc822Name name constraints to SmtpUTF8Mailbox
subjectAltNames" (RFC 9598 6); RFC 9549 2.2 "allows name constraints to
apply to email addresses in rfc822Name and SmtpUTF8Mailbox". An application
follows that profile when it processes the SmtpUTF8Mailbox otherName at
`.constraint` (`Recognition.SmtpUtf8Aware`, RFC 9598 6's
"SmtpUTF8Mailbox-aware path validators"); otherwise RFC 5280 4.2.1.10 and
7.5 alone apply, with their particular-mailbox branch (`Rfc822Within`). -/

/- RFC text (verbatim):
RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The application follows RFC 9598 for mail name constraints. -/
def Recognition.SmtpUtf8Aware (R : Recognition) : Prop :=
  R.processesOtherName .constraint oidSmtpUTF8Mailbox = true

/- No RFC rule: decidability of the test above -/
instance (R : Recognition) : Decidable R.SmtpUtf8Aware :=
  inferInstanceAs (Decidable (_ = true))

/- RFC text (verbatim):
RFC 9549 2.2:
   This update removes the ability to include constraints for a
   particular mailbox.  This capability was not used, and removing it
   allows name constraints to apply to email addresses in rfc822Name and
   SmtpUTF8Mailbox [RFC8398] within otherName.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.

RFC 9598 6:
   Both rfc822Name and SmtpUTF8Mailbox subject alternative names
   represent the same underlying email address namespace.  Since legacy
   Certification Authorities (CAs) constrained to issue certificates for
   a specific set of domains would lack corresponding UTF-8 constraints,
   [RFC9549] updates, modifies, and extends rfc822Name name constraints
   defined in [RFC5280] to cover SmtpUTF8Mailbox subject alternative
   names.  This ensures that the introduction of SmtpUTF8Mailbox does
   not violate existing name constraints.  Since it is not valid to
   include non-ASCII UTF-8 characters in the Local-part of rfc822Name
   name constraints, and since name constraints that include a Local-
   part are rarely, if at all, used in practice, name constraints
   updated in [RFC9549] allow the forms that represent all addresses at
   a host, or all mailboxes in a domain and deprecates rfc822Name name
   constraints that represent a particular mailbox.  That is, rfc822Name
   constraints with a Local-part SHOULD NOT be used.
-/
/-- The Internet mail address name `g` gives mail name constraints: every
rfc822Name, and an SmtpUTF8Mailbox when the application follows RFC 9598. -/
def Recognition.MailAddress (R : Recognition) (g : GeneralName) : Option (List Nat) :=
  match g with
  | .rfc822Name s => some s.codes
  | _ =>
    match g.smtpUtf8Mailbox? with
    | some c => if R.SmtpUtf8Aware then some c.codes else none
    | none => none

/- RFC text (verbatim):
RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The name form whose constraints apply to `g`: rfc822Name for a mail
address (RFC 9598 6), otherwise its own form (4.2.1.10). -/
def Recognition.ConstraintForm (R : Recognition) (g : GeneralName) : NameForm :=
  if (R.MailAddress g).isSome then .rfc822Name else g.form

/- RFC text (verbatim):
RFC 9598 6:
   Constraint comparison with SmtpUTF8Mailbox subjectAltName starts with
   the setup steps defined in Section 5.  Setup converts the inputs of
   the comparison (which is one of a subject distinguished name, an
   rfc822Name, or an SmtpUTF8Mailbox subjectAltName, and one of an
   rfc822Name name constraint) to constraint comparison form.  For both
   the name constraint and the subject, this will convert all A-labels
   and NR-LDH labels to lowercase.  Strip the Local-part and "@"
   separator from each rfc822Name and SmtpUTF8Mailbox, which leaves just
   the domain part.  After setup, follow the comparison steps defined in
   Section 4.2.1.10 of [RFC5280] as follows.  If the resulting name
   constraint domain starts with a "." character, then for the name
   constraint to match, a suffix of the resulting subject alternative
   name domain MUST match the name constraint (including the leading
   ".") octet for octet.  If the resulting name constraint domain does
   not start with a "." character, then for the name constraint to
   match, the entire resulting subject alternative name domain MUST
   match the name constraint octet for octet.
-/
/-- RFC 9598 6, step 2: "Strip the Local-part and "@" separator from each
rfc822Name and SmtpUTF8Mailbox, which leaves just the domain part." `d` is
what follows the last "@", or all of `s` when it has none. -/
def MailDomainPart (s d : List Nat) : Prop :=
  (∃ lp, s = lp ++ [64] ++ d ∧ 64 ∉ d) ∨ (64 ∉ s ∧ d = s)

/- RFC text (verbatim):
RFC 9598 6:
   Both rfc822Name and SmtpUTF8Mailbox subject alternative names
   represent the same underlying email address namespace.  Since legacy
   Certification Authorities (CAs) constrained to issue certificates for
   a specific set of domains would lack corresponding UTF-8 constraints,
   [RFC9549] updates, modifies, and extends rfc822Name name constraints
   defined in [RFC5280] to cover SmtpUTF8Mailbox subject alternative
   names.  This ensures that the introduction of SmtpUTF8Mailbox does
   not violate existing name constraints.  Since it is not valid to
   include non-ASCII UTF-8 characters in the Local-part of rfc822Name
   name constraints, and since name constraints that include a Local-
   part are rarely, if at all, used in practice, name constraints
   updated in [RFC9549] allow the forms that represent all addresses at
   a host, or all mailboxes in a domain and deprecates rfc822Name name
   constraints that represent a particular mailbox.  That is, rfc822Name
   constraints with a Local-part SHOULD NOT be used.

RFC 9598 6:
   Constraint comparison with SmtpUTF8Mailbox subjectAltName starts with
   the setup steps defined in Section 5.  Setup converts the inputs of
   the comparison (which is one of a subject distinguished name, an
   rfc822Name, or an SmtpUTF8Mailbox subjectAltName, and one of an
   rfc822Name name constraint) to constraint comparison form.  For both
   the name constraint and the subject, this will convert all A-labels
   and NR-LDH labels to lowercase.  Strip the Local-part and "@"
   separator from each rfc822Name and SmtpUTF8Mailbox, which leaves just
   the domain part.  After setup, follow the comparison steps defined in
   Section 4.2.1.10 of [RFC5280] as follows.  If the resulting name
   constraint domain starts with a "." character, then for the name
   constraint to match, a suffix of the resulting subject alternative
   name domain MUST match the name constraint (including the leading
   ".") octet for octet.  If the resulting name constraint domain does
   not start with a "." character, then for the name constraint to
   match, the entire resulting subject alternative name domain MUST
   match the name constraint octet for octet.

RFC 9598 3:
   This document further refines internationalized Mailbox ABNF rules as
   described in [RFC6531] and calls this SmtpUTF8Mailbox.  In
   SmtpUTF8Mailbox, labels that include non-ASCII characters MUST be
   stored in A-label (rather than U-label) form [RFC5890].  This
   restriction reduces complexity for implementations of the
   certification path validation algorithm defined in Section 6 of
   [RFC5280].  In SmtpUTF8Mailbox, domain labels that solely use ASCII
   characters (meaning neither A- nor U-labels) SHALL use NR-LDH
   restrictions as specified by Section 2.3.1 of [RFC5890].  NR-LDH
   stands for "Non-Reserved Letters Digits Hyphen" and is the set of LDH
   labels that do not have "--" characters in the third and forth
   character positions, which excludes "tagged domain names" such as
   A-labels.  To facilitate octet-for-octet comparisons of
   SmtpUTF8Mailbox values, all NR-LDH and A-label labels that constitute
   the domain part SHALL only be encoded with lowercase letters.
   Consistent with the treatment of rfc822Name in [RFC5280],
   SmtpUTF8Mailbox is an envelope Mailbox and has no phrase (such as a
   common name) before it, has no comment (text surrounded in
   parentheses) after it, and is not surrounded by "<" and ">"
   characters.
-/
/-- An RFC 9598 application: mail constraint `c` is satisfied by mail
address `n`, local parts stripped from both (RFC 9598 6, step 2). With a
leading "." "a suffix of the resulting subject alternative name domain MUST
match the name constraint (including the leading ".")", otherwise "the
entire resulting subject alternative name domain MUST match the name
constraint octet for octet", after step 1 lowercases the A-labels and
NR-LDH labels of both (`HostWithin` compares case-insensitively). The
address's domain is in A-labels and NR-LDH labels (RFC 9598 3, 4; RFC 9549
2.5), the `MailDomain` syntax; a domain in U-labels matches nothing. The
local part is not compared: a constraint for "a particular mailbox" is
removed by RFC 9549 2.2 and "SHOULD NOT be used" (RFC 9598 6). -/
def MailWithin9598 (n c : List Nat) : Prop :=
  ∃ lp d cd, n = lp ++ [64] ++ d ∧ lp ≠ [] ∧ 64 ∉ d ∧ MailDomain d ∧
    MailDomainPart c cd ∧ HostWithin d cd

/- RFC text (verbatim):
RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.

RFC 9598 6:
   Constraint comparison with SmtpUTF8Mailbox subjectAltName starts with
   the setup steps defined in Section 5.  Setup converts the inputs of
   the comparison (which is one of a subject distinguished name, an
   rfc822Name, or an SmtpUTF8Mailbox subjectAltName, and one of an
   rfc822Name name constraint) to constraint comparison form.  For both
   the name constraint and the subject, this will convert all A-labels
   and NR-LDH labels to lowercase.  Strip the Local-part and "@"
   separator from each rfc822Name and SmtpUTF8Mailbox, which leaves just
   the domain part.  After setup, follow the comparison steps defined in
   Section 4.2.1.10 of [RFC5280] as follows.  If the resulting name
   constraint domain starts with a "." character, then for the name
   constraint to match, a suffix of the resulting subject alternative
   name domain MUST match the name constraint (including the leading
   ".") octet for octet.  If the resulting name constraint domain does
   not start with a "." character, then for the name constraint to
   match, the entire resulting subject alternative name domain MUST
   match the name constraint octet for octet.
-/
/-- Name `g` lies in subtree `t`, for application `R`: in an RFC 9598
application a mail address and an rfc822Name subtree compare by
`MailWithin9598`; every other pair, and every pair in an application that
does not follow RFC 9598, by `SubtreeWithin`. -/
def Recognition.InSubtree (R : Recognition) (M : NameMatching) (g : GeneralName)
    (t : GeneralSubtree) : Prop :=
  match R.MailAddress g, t.base with
  | some n, .rfc822Name c =>
    if R.SmtpUtf8Aware then
      (t.Unbounded ∧ MailWithin9598 n c.codes) ∨ (¬ t.Unbounded ∧ M.boundedWithin g t)
    else SubtreeWithin M g t
  | _, _ => SubtreeWithin M g t

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Applications conforming to this profile MUST be able to process name
   constraints that are imposed on the directoryName name form and
   SHOULD be able to process name constraints that are imposed on the
   rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
   forms.  If a name constraints extension that is marked as critical
   imposes constraints on a particular name form, and an instance of
   that name form appears in the subject field or subjectAltName
   extension of a subsequent certificate, then the application MUST
   either process the constraint or reject the certificate.

RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.
-/
/-- The application processes subtree `t`: its name form (4.2.1.10, at
`.constraint` in `Recognition`) and, when it has a minimum other than zero
or a maximum, those fields. -/
def Recognition.ProcessesSubtree (R : Recognition) (t : GeneralSubtree) : Prop :=
  R.ProcessesName .constraint t.base ∧ (t.Unbounded ∨ R.processesSubtreeBounds = true)

/- RFC text (verbatim):
RFC 5280 4.1.2.6:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name as an emailAddress
   attribute [RFC2985].  The attribute value for emailAddress is of type
   IA5String to permit inclusion of the character '@', which is not part
   of the PrintableString character set.  emailAddress attribute values
   are not case-sensitive (e.g., "subscriber@example.com" is the same as
   "SUBSCRIBER@EXAMPLE.COM").

RFC 5280 4.2.1.10:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name in an attribute of type
   emailAddress (Section 4.1.2.6).  When constraints are imposed on the
   rfc822Name name form, but the certificate does not include a subject
   alternative name, the rfc822Name constraint MUST be applied to the
   attribute of type emailAddress in the subject distinguished name.
   The ASN.1 syntax for emailAddress and the corresponding OID are
   supplied in Appendix A.
-/
/-- The emailAddress attribute values in the subject (4.1.2.6). -/
def Parsed.SubjectEmail (q : Parsed) (c : Bytes) : Prop :=
  ∃ r ∈ q.tbs.subject, ∃ a ∈ r, a.type = oidEmailAddress ∧ a.value = Str.der ⟨.ia5, c⟩

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name in an attribute of type
   emailAddress (Section 4.1.2.6).  When constraints are imposed on the
   rfc822Name name form, but the certificate does not include a subject
   alternative name, the rfc822Name constraint MUST be applied to the
   attribute of type emailAddress in the subject distinguished name.
   The ASN.1 syntax for emailAddress and the corresponding OID are
   supplied in Appendix A.

RFC 5280 4.2.1.10:
   Restrictions of the form directoryName MUST be applied to the subject
   field in the certificate (when the certificate includes a non-empty
   subject field) and to any names of type directoryName in the
   subjectAltName extension.  Restrictions of the form x400Address MUST
   be applied to any names of type x400Address in the subjectAltName
   extension.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The names of certificate `q` that name constraints apply to (4.2.1.10):
"Restrictions apply to the subject distinguished name and apply to subject
alternative names". The subject is a directoryName when non-empty
("Restrictions of the form directoryName MUST be applied to the subject
field in the certificate (when the certificate includes a non-empty
subject field) and to any names of type directoryName in the
subjectAltName extension"); every subjectAltName entry is one, of its own
form (so "Restrictions of the form x400Address MUST be applied to any names
of type x400Address in the subjectAltName extension"); and without a
subjectAltName each emailAddress of the subject is an rfc822Name ("When
constraints are imposed on the rfc822Name name form, but the certificate
does not include a subject alternative name, the rfc822Name constraint MUST
be applied to the attribute of type emailAddress in the subject
distinguished name"). -/
def Parsed.ConstrainedName (q : Parsed) (g : GeneralName) : Prop :=
  (q.tbs.subject ≠ [] ∧ g = .directoryName q.tbs.subject) ∨
  q.SubjectAltName g ∨
  (¬ q.HasOid oidSubjectAltName ∧ ∃ c, q.SubjectEmail c ∧ g = .rfc822Name c)

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   Applications conforming to this profile MUST be able to process name
   constraints that are imposed on the directoryName name form and
   SHOULD be able to process name constraints that are imposed on the
   rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
   forms.  If a name constraints extension that is marked as critical
   imposes constraints on a particular name form, and an instance of
   that name form appears in the subject field or subjectAltName
   extension of a subsequent certificate, then the application MUST
   either process the constraint or reject the certificate.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- `q` holds a name of form `f` that name constraints apply to, for
application `R`: a name of that form, or a mail address whose rfc822Name
constraints apply (RFC 9598 6, `Recognition.ConstraintForm`). -/
def Parsed.HasConstrainedForm (R : Recognition) (q : Parsed) (f : NameForm) : Prop :=
  ∃ g, q.ConstrainedName g ∧ (g.form = f ∨ R.ConstraintForm g = f)

/- RFC text (verbatim):
RFC 5280 6.1:
   A certificate is self-issued if the same DN appears in the subject
   and issuer fields (the two DNs are the same if they match according
   to the rules specified in Section 7.1).  In general, the issuer and
   subject of the certificates that make up a path are different for
   each certificate.  However, a CA may issue a certificate to itself to
   support key rollover or changes in certificate policies.  These
   self-issued certificates are not counted when evaluating path length
   or name constraints.

RFC 5280 4.1.2.4:
   Certificate users MUST be prepared to process the issuer
   distinguished name and subject distinguished name (Section 4.1.2.6)
   fields to perform name chaining for certification path validation
   (Section 6).  Name chaining is performed by matching the issuer
   distinguished name in one certificate with the subject name in a CA
   certificate.  Rules for comparing distinguished names are specified
   in Section 7.1.  If the names in the issuer and subject field in a
   certificate match according to the rules specified in Section 7.1,
   then the certificate is self-issued.
-/
/-- 6.1: "A certificate is self-issued if the same DN appears in the subject
and issuer fields (the two DNs are the same if they match according to the
rules specified in Section 7.1)." -/
def Parsed.SelfIssued (M : NameMatching) (q : Parsed) : Prop := DnMatch M q.tbs.issuer q.tbs.subject

/- RFC text (verbatim):
RFC 5280 4.2.1.9:
   The pathLenConstraint field is meaningful only if the cA boolean is
   asserted and the key usage extension, if present, asserts the
   keyCertSign bit (Section 4.2.1.3).  In this case, it gives the
   maximum number of non-self-issued intermediate certificates that may
   follow this certificate in a valid certification path.  (Note: The
   last certificate in the certification path is not an intermediate
   certificate, and is not included in this limit.  Usually, the last
   certificate is an end entity certificate, but it can be a CA
   certificate.)  A pathLenConstraint of zero indicates that no non-
   self-issued intermediate CA certificates may follow in a valid
   certification path.  Where it appears, the pathLenConstraint field
   MUST be greater than or equal to zero.  Where pathLenConstraint does
   not appear, no limit is imposed.
-/
/-- 4.2.1.9: the path length limit counts non-self-issued intermediate
certificates after this CA, excluding the final certificate even when it
is itself a CA. `following` is the actual suffix of the path in order;
an empty suffix has no intermediate certificates. Absence of a limit
imposes no bound. -/
def PathLenAllows (M : NameMatching) (ca : Parsed) (following : List Parsed) : Prop :=
  ∀ n, ca.HasV (.basicConstraints true (some n)) →
    (¬ ca.keyUsagePresent ∨ ca.keyUsageBit bitKeyCertSign) →
      ((following.take (following.length - 1)).filter (fun q => ¬ q.SelfIssued M)).length ≤ n

/- RFC text (verbatim):
RFC 5280 4.2.1.14:
   The inhibit anyPolicy extension can be used in certificates issued to
   CAs.  The inhibit anyPolicy extension indicates that the special
   anyPolicy OID, with the value { 2 5 29 32 0 }, is not considered an
   explicit match for other certificate policies except when it appears
   in an intermediate self-issued CA certificate.  The value indicates
   the number of additional non-self-issued certificates that may appear
   in the path before anyPolicy is no longer permitted.  For example, a
   value of one indicates that anyPolicy may be processed in
   certificates issued by the subject of this certificate, but not in
   additional certificates in the path.
-/
/-- 4.2.1.14: a value n permits anyPolicy in the first n additional
non-self-issued certificates. Intermediate self-issued CA certificates
do not consume this allowance and are exempt from inhibition. `before`
is the path segment after the constraining CA and before `q`. -/
def InhibitAnyPolicyAllows (M : NameMatching) (ca : Parsed) (before : List Parsed)
    (q : Parsed) (final : Bool) : Prop :=
  (q.isCA ∧ q.SelfIssued M ∧ final = false) ∨
    ∀ n, ca.HasV (.inhibitAnyPolicy n) →
      (before.filter (fun p => ¬ p.SelfIssued M)).length < n

/- RFC text (verbatim):
RFC 5280 4.2.1.11:
   If the inhibitPolicyMapping field is present, the value indicates the
   number of additional certificates that may appear in the path before
   policy mapping is no longer permitted.  For example, a value of one
   indicates that policy mapping may be processed in certificates issued
   by the subject of this certificate, but not in additional
   certificates in the path.
-/
/-- 4.2.1.11: inhibitPolicyMapping counts additional certificates before
policy mappings cease to be permitted. This states the field's meaning
for a position in the path; the full policy-tree algorithm is section 6. -/
def PolicyMappingAllowed (ca : Parsed) (additionalBefore : Nat) : Prop :=
  ∀ req n, ca.HasV (.policyConstraints req (some n)) → additionalBefore < n

/- RFC text (verbatim):
RFC 5280 4.2.1.11:
   If the requireExplicitPolicy field is present, the value of
   requireExplicitPolicy indicates the number of additional certificates
   that may appear in the path before an explicit policy is required for
   the entire path.  When an explicit policy is required, it is
   necessary for all certificates in the path to contain an acceptable
   policy identifier in the certificate policies extension.  An
   acceptable policy identifier is the identifier of a policy required
   by the user of the certification path or the identifier of a policy
   that has been declared equivalent through policy mapping.
-/
/-- 4.2.1.11: requireExplicitPolicy requires an acceptable policy for the
entire path once its allowance of additional certificates is exhausted.
Acceptability is a user requirement or equivalence through policy
mapping, not a discretionary permission to ignore the field. -/
def ExplicitPolicyRequired (ca : Parsed) (additionalCertificates : Nat) : Prop :=
  ∃ n inh, ca.HasV (.policyConstraints (some n) inh) ∧ n ≤ additionalCertificates

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Restrictions are defined in terms of permitted or excluded name
   subtrees.  Any name matching a restriction in the excludedSubtrees
   field is invalid regardless of information appearing in the
   permittedSubtrees.  Conforming CAs MUST mark this extension as
   critical and SHOULD NOT impose name constraints on the x400Address,
   ediPartyName, or registeredID name forms.  Conforming CAs MUST NOT
   issue certificates where name constraints is an empty sequence.  That
   is, either the permittedSubtrees field or the excludedSubtrees MUST
   be present.

RFC 5280 4.2.1.10:
   Applications conforming to this profile MUST be able to process name
   constraints that are imposed on the directoryName name form and
   SHOULD be able to process name constraints that are imposed on the
   rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
   forms.  If a name constraints extension that is marked as critical
   imposes constraints on a particular name form, and an instance of
   that name form appears in the subject field or subjectAltName
   extension of a subsequent certificate, then the application MUST
   either process the constraint or reject the certificate.

RFC 5280 4.2.1.10:
   Within this profile, the minimum and maximum fields are not used with
   any name forms, thus, the minimum MUST be zero, and maximum MUST be
   absent.  However, if an application encounters a critical name
   constraints extension that specifies other values for minimum or
   maximum for a name form that appears in a subsequent certificate, the
   application MUST either process these fields or reject the
   certificate.

RFC 5280 4.2.1.10:
   For URIs, the constraint applies to the host part of the name.  The
   constraint MUST be specified as a fully qualified domain name and MAY
   specify a host or a domain.  Examples would be "host.example.com" and
   ".example.com".  When the constraint begins with a period, it MAY be
   expanded with one or more labels.  That is, the constraint
   ".example.com" is satisfied by both host.example.com and
   my.host.example.com.  However, the constraint ".example.com" is not
   satisfied by "example.com".  When the constraint does not begin with
   a period, it specifies a host.  If a constraint is applied to the
   uniformResourceIdentifier name form and a subsequent certificate
   includes a subjectAltName extension with a uniformResourceIdentifier
   that does not include an authority component with a host name
   specified as a fully qualified domain name (e.g., if the URI either
   does not include an authority component or includes an authority
   component in which the host name is specified as an IP address), then
   the application MUST reject the certificate.

RFC 9598 6:
   This section updates Section 4.2.1.10 of [RFC5280] to extend
   rfc822Name name constraints to SmtpUTF8Mailbox subjectAltNames.
   SmtpUTF8Mailbox-aware path validators will apply name constraint
   comparison to the subject distinguished name and both forms of
   subject alternative names, rfc822Name and SmtpUTF8Mailbox.
-/
/-- The subtrees of name constraints with permitted `pe` and excluded `ex`,
in an extension of criticality `crit`, require rejecting certificate `q`
(4.2.1.10), for an application with recognition `R` and comparisons `M`:

* a critical extension constrains a name form the application does not
  process, and `q` holds a name of that form ("If a name constraints
  extension that is marked as critical imposes constraints on a particular
  name form, and an instance of that name form appears in the subject field
  or subjectAltName extension of a subsequent certificate, then the
  application MUST either process the constraint or reject the
  certificate");
* a critical extension has a subtree with a minimum other than zero or a
  maximum, the application does not process them, and `q` holds a name of
  that subtree's form ("the application MUST either process these fields
  or reject the certificate");
* a name of `q` lies in a processed excluded subtree ("Any name matching a
  restriction in the excludedSubtrees field is invalid regardless of
  information appearing in the permittedSubtrees");
* a name of `q` has a form for which processed permitted subtrees exist and
  lies in none of them (all subject names "MUST be located" in the name
  space the constraints indicate; "Restrictions apply only when the
  specified name form is present" (RFC 5280 4.2.1.10));
* for an application that follows RFC 9598, an SmtpUTF8Mailbox is a mail
  address under the rfc822Name subtrees in the two items above
  (`Recognition.ConstraintForm`, `Recognition.InSubtree`);
* a processed URI constraint exists and a subjectAltName URI of `q` has no
  authority with a fully qualified host ("then the application MUST reject
  the certificate"). -/
def SubtreesMustReject (R : Recognition) (M : NameMatching) (crit : Bool)
    (pe ex : Option (List GeneralSubtree)) (q : Parsed) : Prop :=
  let InAny := fun (t : GeneralSubtree) =>
    (∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts)
  (crit = true ∧ ∃ t, InAny t ∧ ¬ R.ProcessesName .constraint t.base ∧
    q.HasConstrainedForm R t.base.form) ∨
  (crit = true ∧ R.processesSubtreeBounds = false ∧
    ∃ t, InAny t ∧ ¬ t.Unbounded ∧ q.HasConstrainedForm R t.base.form) ∨
  (∃ ts t g, ex = some ts ∧ t ∈ ts ∧ R.ProcessesSubtree t ∧ q.ConstrainedName g ∧
    R.InSubtree M g t) ∨
  (∃ ts g, pe = some ts ∧ q.ConstrainedName g ∧
    (∃ t ∈ ts, R.ProcessesSubtree t ∧ t.base.form = R.ConstraintForm g) ∧
    ¬ ∃ t ∈ ts, R.ProcessesSubtree t ∧ t.base.form = R.ConstraintForm g ∧ R.InSubtree M g t) ∨
  ((∃ t, InAny t ∧ R.ProcessesSubtree t ∧ t.base.form = .uniformResourceIdentifier) ∧
    ∃ gs s, q.HasV (.subjectAltName gs) ∧ GeneralName.uniformResourceIdentifier s ∈ gs ∧
      ¬ ∃ h, UriFqdnHost s.codes h)

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.

RFC 5280 4.2.1.10:
   Name constraints are not applied to self-issued certificates (unless
   the certificate is the final certificate in the path).  (This could
   prevent CAs that use name constraints from employing self-issued
   certificates to implement key rollover.)
-/
/-- Certificate `q`, which follows CA certificate `ca` in a path, must be
rejected under `ca`'s name constraints. `final` says whether `q` is the
last certificate of the path: "Name constraints are not applied to
self-issued certificates (unless the certificate is the final certificate
in the path)" (4.2.1.10). -/
def NameConstraintsMustReject (R : Recognition) (M : NameMatching) (ca q : Parsed) (final : Bool) : Prop :=
  ¬ (q.SelfIssued M ∧ final = false) ∧
  ∃ crit pe ex, ca.Has crit (.nameConstraints pe ex) ∧ SubtreesMustReject R M crit pe ex q

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The name constraints extension, which MUST be used only in a CA
   certificate, indicates a name space within which all subject names in
   subsequent certificates in a certification path MUST be located.
   Restrictions apply to the subject distinguished name and apply to
   subject alternative names.  Restrictions apply only when the
   specified name form is present.  If no name of the type is in the
   certificate, the certificate is acceptable.
-/
/-- Otherwise `q` is acceptable under `ca`'s name constraints: "If no name of
the type is in the certificate, the certificate is acceptable" (4.2.1.10),
and every name it holds lies in the permitted subtrees of its form and in
no excluded subtree. -/
def NameConstraintsAllow (R : Recognition) (M : NameMatching) (ca q : Parsed) (final : Bool) : Prop :=
  ¬ NameConstraintsMustReject R M ca q final

/-! ### What a distribution point denotes (4.2.1.13, 4.2.1.15) -/

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   When the distributionPoint field is present, it contains either a
   SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
   If the DistributionPointName contains multiple values, each name
   describes a different mechanism to obtain the same CRL.  For example,
   the same CRL could be available for retrieval through both LDAP and
   HTTP.

RFC 5280 4.2.1.13:
   If the distributionPoint field contains a directoryName, the entry
   for that directoryName contains the current CRL for the associated
   reasons and the CRL is issued by the associated cRLIssuer.  The CRL
   may be stored in either the certificateRevocationList or
   authorityRevocationList attribute.  The CRL is to be obtained by the
   application from whatever directory server is locally configured.
   The protocol the application uses to access the directory (e.g., DAP
   or LDAP) is a local matter.

RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.

RFC 5280 4.2.1.15:
   The same syntax is used for this extension and the
   cRLDistributionPoints extension, and is described in Section
   4.2.1.13.  The same conventions apply to both extensions.
-/
/-- The meaning of one DistributionPoint of cRLDistributionPoints (the
complete CRL) or freshestCRL (the delta CRL; "The same conventions apply to
both extensions", 4.2.1.15). Each name in `names` is a way to obtain the
same CRL ("each name describes a different mechanism to obtain the same
CRL"): for a directoryName "the entry for that directoryName contains the
current CRL for the associated reasons and the CRL is issued by the
associated cRLIssuer", and for a URI "the following semantics MUST be
assumed: the URI is a pointer to the current CRL for the associated reasons
and will be issued by the associated cRLIssuer" (4.2.1.13). -/
structure CrlSource where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     When the distributionPoint field is present, it contains either a
     SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
     If the DistributionPointName contains multiple values, each name
     describes a different mechanism to obtain the same CRL.  For example,
     the same CRL could be available for retrieval through both LDAP and
     HTTP.

  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- The distribution point name; empty when distributionPoint is absent
  (then the cRLIssuer names the directory entry where the CRL is located,
  an issuer fact, `IssuanceContext.crlIssuerIsDirectoryEntry`). -/
  names : List GeneralName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPoint omits the reasons field, the CRL MUST
     include revocation information for all reasons.  This profile
     RECOMMENDS against segmenting CRLs by reason code.  When a conforming
     CA includes a cRLDistributionPoints extension in a certificate, it
     MUST include at least one DistributionPoint that points to a CRL that
     covers the certificate for all reasons.

  RFC 5280 4.2.1.13:
     ReasonFlags ::= BIT STRING {
          unused                  (0),
          keyCompromise           (1),
          cACompromise            (2),
          affiliationChanged      (3),
          superseded              (4),
          cessationOfOperation    (5),
          certificateHold         (6),
          privilegeWithdrawn      (7),
          aACompromise            (8) }
  -/
  /-- The reason codes (ReasonFlags bits 1 to 8) the CRL covers. -/
  reasons : Nat → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- The names of "the entity that signs and issues the CRL". -/
  crlIssuer : List GeneralName


end

end X509Spec

end

import X509PathProofs

/-!
# Using the path validation algorithm (RFC 5280 sections 6, 6.1 and 6.2)

`Validates` (`X509PathSpec`) is the algorithm of section 6.1. Section 6
and 6.1 bind an implementation to its external behavior, and section 6.2
lets an implementation limit the valid paths further. This file states that
contract.

| RFC section | Rule | Definition |
| --- | --- | --- |
| 6, 6.1 | A path validator is functionally equivalent to the algorithm | `PathValidatorSpec` |
| 6.1, 6.2 | It MAY further limit the set of valid paths, for example per trust anchor | `Augmentation`, `PathValidatorSpec` |
| 6.1 | It MAY validate with respect to a point in the past; different trust anchors MAY validate different paths | `PathValidatorSpec` (any `time`, any `anchor`) |
| 6.1 | `validate` meets the contract with no further limit | `Augmentation.none`, `validate_meets_spec` |
-/

namespace X509Spec.Path

open Classical

/- RFC text (verbatim):
RFC 5280 6.1:
   A particular certification path may not, however, be appropriate for
   all applications.  Therefore, an application MAY augment this
   algorithm to further limit the set of valid paths.  The path
   validation process also determines the set of certificate policies
   that are valid for this path, based on the certificate policies
   extension, policy mappings extension, policy constraints extension,
   and inhibit anyPolicy extension.  To achieve this, the path
   validation algorithm constructs a valid policy tree.  If the set of
   certificate policies that are valid for this path is not empty, then
   the result will be a valid policy tree of depth n, otherwise the
   result will be a null valid policy tree.

RFC 5280 6.2:
   An implementation MAY augment the algorithm presented in Section 6.1
   to further limit the set of valid certification paths that begin with
   a particular trust anchor.  For example, an implementation MAY modify
   the algorithm to apply a path length constraint to a specific trust
   anchor during the initialization phase, or the application MAY
   require the presence of a particular alternative name form in the
   target certificate, or the application MAY impose requirements on
   application-specific extensions.  Thus, the path validation algorithm
   presented in Section 6.1 defines the minimum conditions for a path to
   be considered valid.
-/
/-- The further limits an implementation places on the paths section 6.1
validates: `allows anchor time path result` holds when it keeps that
validated path. -/
structure Augmentation where
  /- RFC text (verbatim):
RFC 5280 6.2:
   An implementation MAY augment the algorithm presented in Section 6.1
   to further limit the set of valid certification paths that begin with
   a particular trust anchor.  For example, an implementation MAY modify
   the algorithm to apply a path length constraint to a specific trust
   anchor during the initialization phase, or the application MAY
   require the presence of a particular alternative name form in the
   target certificate, or the application MAY impose requirements on
   application-specific extensions.  Thus, the path validation algorithm
   presented in Section 6.1 defines the minimum conditions for a path to
   be considered valid.
-/
  /-- The implementation keeps this validated path with this result. -/
  allows : TrustAnchor → DateTime → Candidate → Result → Prop

/- RFC text (verbatim):
RFC 5280 6:
   This section describes an algorithm for validating certification
   paths.  Conforming implementations of this specification are not
   required to implement this algorithm, but MUST provide functionality
   equivalent to the external behavior resulting from this procedure.
   Any algorithm may be used by a particular implementation so long as
   it derives the correct result.

RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

RFC 5280 6.1:
   The algorithm presented in this section validates the certificate
   with respect to the current date and time.  A conforming
   implementation MAY also support validation with respect to some point
   in the past.  Note that mechanisms are not available for validating a
   certificate with respect to a time outside the certificate validity
   period.

RFC 5280 6.1:
   The trust anchor is an input to the algorithm.  There is no
   requirement that the same trust anchor be used to validate all
   certification paths.  Different trust anchors MAY be used to validate
   different paths, as discussed further in Section 6.2.

RFC 5280 6.2:
   An implementation MAY augment the algorithm presented in Section 6.1
   to further limit the set of valid certification paths that begin with
   a particular trust anchor.  For example, an implementation MAY modify
   the algorithm to apply a path length constraint to a specific trust
   anchor during the initialization phase, or the application MAY
   require the presence of a particular alternative name form in the
   target certificate, or the application MAY impose requirements on
   application-specific extensions.  Thus, the path validation algorithm
   presented in Section 6.1 defines the minimum conditions for a path to
   be considered valid.
-/
/-- A path validator `check` with configuration `cfg` and further limits
`aug`: for every trust anchor and every time (the current time, or "some
point in the past"), it succeeds with a result exactly when the path
validates with that result under section 6.1 and the limits keep it. A
failure is any path for which that does not hold. -/
def PathValidatorSpec (cfg : Config) (aug : Augmentation)
    (check : TrustAnchor → DateTime → Candidate → Except Failure Result) : Prop :=
  ∀ anchor time path result,
    check anchor time path = .ok result ↔ Validates cfg anchor time path result ∧ aug.allows anchor time path result

/- RFC text (verbatim):
RFC 5280 6.2:
   An implementation MAY augment the algorithm presented in Section 6.1
   to further limit the set of valid certification paths that begin with
   a particular trust anchor.  For example, an implementation MAY modify
   the algorithm to apply a path length constraint to a specific trust
   anchor during the initialization phase, or the application MAY
   require the presence of a particular alternative name form in the
   target certificate, or the application MAY impose requirements on
   application-specific extensions.  Thus, the path validation algorithm
   presented in Section 6.1 defines the minimum conditions for a path to
   be considered valid.
-/
/-- No further limit: the algorithm of section 6.1 as it stands. -/
def Augmentation.none : Augmentation := ⟨fun _ _ _ _ => True⟩

/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.
-/
/-- The algorithm `validate` is a path validator with no further limit. -/
theorem validate_meets_spec (cfg : Config) : PathValidatorSpec cfg Augmentation.none (validate cfg) := by
  intro anchor time path result
  simp [Augmentation.none, validate_ok_iff]

end X509Spec.Path

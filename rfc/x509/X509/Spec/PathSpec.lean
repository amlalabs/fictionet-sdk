import X509.Spec.PathSpec.Part1

section

namespace X509Spec.Path

open Classical
noncomputable section

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (o)  Recognize and process any other critical extension present in
           the certificate.  Process any other recognized non-critical
           extension present in the certificate that is relevant to path
           processing.

   If check (a), (k), (l), (n), or (o) fails, the procedure terminates,
   returning a failure indication and an appropriate reason.

RFC 5280 6.1.5:
      (f)  Recognize and process any other critical extension present in
           the certificate n.  Process any other recognized non-critical
           extension present in certificate n that is relevant to path
           processing.

RFC 5280 6.1:
   extension.  Clients that do not support this extension MAY omit the
   path validation steps where policy mappings are processed.  Note that
   clients MUST reject the certificate if it contains an unsupported
   critical extension.
-/
def certificateOk (cfg : Config) (cert : Parsed) : Prop :=
  cert.Valid cfg.recognition ∧
    (cert.extensions.map Extension.extnID).Nodup ∧
    (∀ rule, ¬ cert.Must cfg.recognition rule)

/- RFC text (verbatim):
RFC 9618 5.3 (replacing RFC 5280 6.1.3 (d)):
   |  (d)  If the certificate policies extension is present in the
   |       certificate and the valid_policy_graph is not NULL, process
   |       the policy information by performing the following steps in
   |       order:
   |
   |       (1)  For each policy P not equal to anyPolicy in the
   |            certificate policies extension, let P-OID denote the OID
   |            for policy P and P-Q denote the qualifier set for policy
   |            P.  Perform the following steps in order:
   |
   |          (i)   Let parent_nodes be the nodes at depth i-1 in the
   |                valid_policy_graph where P-OID is in the
   |                expected_policy_set.  If parent_nodes is not
   |                empty, create a child node as follows: set the
   |                valid_policy to P-OID, set the qualifier_set to
   |                P-Q, set the expected_policy_set to {P-OID}, and
   |                set the parent nodes to parent_nodes.

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (d)):
   |       (2)  If the certificate policies extension includes the
   |            policy anyPolicy with the qualifier set AP-Q and either
   |            (a) inhibit_anyPolicy is greater than 0 or (b) i<n and
   |            the certificate is self-issued, then:
   |
   |            For each policy OID P-OID (including anyPolicy) that
   |            appears in the expected_policy_set of some node in the
   |            valid_policy_graph for depth i-1, if P-OID does not
   |            appear as the valid_policy of some node at depth i,
   |            create a single child node with the following values:
   |            set the valid_policy to P-OID, set the qualifier_set to
   |            AP-Q, set the expected_policy_set to {P-OID}, and set
   |            the parents to the nodes at depth i-1 where P-OID
   |            appears in expected_policy_set.
   |
   |            This is equivalent to running step (1) above as if the
   |            certificate policies extension contained a policy with
   |            OID P-OID and qualifier set AP-Q.

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (e), (f)):
   |  (e)  If the certificate policies extension is not present, set the
   |       valid_policy_graph to NULL.
   |
   |  (f)  Verify that either explicit_policy is greater than 0 or the
   |       valid_policy_graph is not equal to NULL.
-/
def certificatePolicies (cfg : Config) (state : State) (cert : Parsed) (final : Bool) :
    PolicyLevel :=
  let allowed := state.counters.any > 0 ∨ (final = false ∧ cert.SelfIssued cfg.nameMatching)
  processPolicies state.alphabet (PolicyGraph.frontier state.policies) (assertedPolicies cert)
    (if allowed then true else false)

/- RFC text (verbatim):
RFC 5280 6.1.3:
6.1.3.  Basic Certificate Processing

   The basic path processing actions to be performed for certificate i
   (for all i in [1..n]) are listed below.

      (a)  Verify the basic certificate information.  The certificate
           MUST satisfy each of the following:

         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.

         (2)  The certificate validity period includes the current time.

         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.

         (4)  The certificate issuer name is the working_issuer_name.

RFC 5280 6.1.3:
      (b)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is within one of the
           permitted_subtrees for X.500 distinguished names, and verify
           that each of the alternative names in the subjectAltName
           extension (critical or non-critical) is within one of the
           permitted_subtrees for that name type.

      (c)  If certificate i is self-issued and it is not the final
           certificate in the path, skip this step for certificate i.
           Otherwise, verify that the subject name is not within any of
           the excluded_subtrees for X.500 distinguished names, and
           verify that each of the alternative names in the
           subjectAltName extension (critical or non-critical) is not
           within any of the excluded_subtrees for that name type.

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (f)):
   |  (f)  Verify that either explicit_policy is greater than 0 or the
   |       valid_policy_graph is not equal to NULL.

RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.
-/
def BasicOk (cfg : Config) (time : DateTime) (state : State) (cert : Parsed)
    (final : Bool) (policies : PolicyLevel) : Prop :=
  certificateOk cfg cert ∧ issuedBy cfg state cert ∧ signatureValid cfg state cert ∧
    validAt time cert ∧ revocationOk cfg.revocation time state cert ∧
    namesAllowed cfg state cert final ∧ (state.counters.explicit > 0 ∨ policies ≠ [])

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (d)  Assign the certificate subjectPublicKey to
           working_public_key.

      (e)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (f)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.

RFC 5280 6.1.5:
      (c)  Assign the certificate subjectPublicKey to
           working_public_key.

      (d)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (e)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.
-/
def inheritParameters (working next : SubjectPublicKeyInfo) : SubjectPublicKeyInfo :=
  let params := next.algorithm.parameters
  let params :=
    if params.isNone ∨ ∃ p, params = some p ∧ p.encode = (Node.prim (Tag.univ 5) []).encode then
      if next.algorithm.algorithm = working.algorithm.algorithm then working.algorithm.parameters
      else none
    else params
  { next with algorithm := { next.algorithm with parameters := params } }

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (a)  If a policy mappings extension is present, verify that the
           special value anyPolicy does not appear as an
           issuerDomainPolicy or a subjectDomainPolicy.
-/
def mappingsOk (cert : Parsed) : Prop :=
  ∀ pair ∈ policyMappings cert, pair.1 ≠ oidAnyPolicy ∧ pair.2 ≠ oidAnyPolicy

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (k)  If certificate i is a version 3 certificate, verify that the
           basicConstraints extension is present and that cA is set to
           TRUE.  (If certificate i is a version 1 or version 2
           certificate, then the application MUST either verify that
           certificate i is a CA certificate through out-of-band means
           or reject the certificate.  Conforming implementations may
           choose to reject all version 1 and version 2 intermediate
           certificates.)
-/
def caAuthorized (cfg : Config) (cert : Parsed) : Prop :=
  (cert.tbs.version = 2 ∧ cert.isCA) ∨
    ((cert.tbs.version = 0 ∨ cert.tbs.version = 1) ∧ cfg.legacyCA cert.cert)

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (l)  If the certificate was not self-issued, verify that
           max_path_length is greater than zero and decrement
           max_path_length by 1.
-/
def pathLengthOk (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  cert.SelfIssued cfg.nameMatching ∨ state.remaining > 0

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (a)  If a policy mappings extension is present, verify that the
           special value anyPolicy does not appear as an
           issuerDomainPolicy or a subjectDomainPolicy.

RFC 5280 6.1.4:
      (k)  If certificate i is a version 3 certificate, verify that the
           basicConstraints extension is present and that cA is set to
           TRUE.  (If certificate i is a version 1 or version 2
           certificate, then the application MUST either verify that
           certificate i is a CA certificate through out-of-band means
           or reject the certificate.  Conforming implementations may
           choose to reject all version 1 and version 2 intermediate
           certificates.)

      (l)  If the certificate was not self-issued, verify that
           max_path_length is greater than zero and decrement
           max_path_length by 1.

      (m)  If pathLenConstraint is present in the certificate and is
           less than max_path_length, set max_path_length to the value
           of pathLenConstraint.

      (n)  If a key usage extension is present, verify that the
           keyCertSign bit is set.

RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.
-/
def IntermediateOk (cfg : Config) (state : State) (cert : Parsed) : Prop :=
  mappingsOk cert ∧ caAuthorized cfg cert ∧ pathLengthOk cfg state cert ∧
    KeyUsageAllows cert .certificateSignature

/- RFC text (verbatim):
RFC 5280 6.1.2:
      (k)  max_path_length:  this integer is initialized to n, is
           decremented for each non-self-issued certificate in the path,
           and may be reduced to the value in the path length constraint
           field within the basic constraints extension of a CA
           certificate.

   Upon completion of the initialization steps, perform the basic
   certificate processing steps specified in 6.1.3.

RFC 5280 6.1.4:
      (l)  If the certificate was not self-issued, verify that
           max_path_length is greater than zero and decrement
           max_path_length by 1.

      (m)  If pathLenConstraint is present in the certificate and is
           less than max_path_length, set max_path_length to the value
           of pathLenConstraint.
-/
def remainingPath (cfg : Config) (state : State) (cert : Parsed) : Nat :=
  let remaining := if cert.SelfIssued cfg.nameMatching then state.remaining else state.remaining - 1
  (extensionValues cert).foldl (fun limit value => match value with
    | .basicConstraints _ (some length) => min limit length
    | _ => limit) remaining

/- RFC text (verbatim):
RFC 5280 6.1.4:
      (h)  If certificate i is not self-issued:

         (1)  If explicit_policy is not 0, decrement explicit_policy by
              1.

         (2)  If policy_mapping is not 0, decrement policy_mapping by 1.

         (3)  If inhibit_anyPolicy is not 0, decrement inhibit_anyPolicy
              by 1.

      (i)  If a policy constraints extension is included in the
           certificate, modify the explicit_policy and policy_mapping
           state variables as follows:

         (1)  If requireExplicitPolicy is present and is less than
              explicit_policy, set explicit_policy to the value of
              requireExplicitPolicy.

         (2)  If inhibitPolicyMapping is present and is less than
              policy_mapping, set policy_mapping to the value of
              inhibitPolicyMapping.

      (j)  If the inhibitAnyPolicy extension is included in the
           certificate and is less than inhibit_anyPolicy, set
           inhibit_anyPolicy to the value of inhibitAnyPolicy.
-/
def PolicyCounters.afterIntermediate (cfg : Config) (counters : PolicyCounters)
    (cert : Parsed) : PolicyCounters :=
  let tick := fun value : Nat => if cert.SelfIssued cfg.nameMatching then value else value - 1
  (extensionValues cert).foldl (fun limits value => match value with
    | .policyConstraints explicit mapping =>
      { limits with
        explicit := min limits.explicit (explicit.getD limits.explicit)
        mapping := if cfg.recognition.supportsInhibitPolicyMapping then
            min limits.mapping (mapping.getD limits.mapping) else limits.mapping }
    | .inhibitAnyPolicy n => { limits with any := min limits.any n }
    | _ => limits) ⟨tick counters.explicit, tick counters.mapping, tick counters.any⟩

/- RFC text (verbatim):
RFC 5280 6.1.4:
6.1.4.  Preparation for Certificate i+1

      To prepare for processing of certificate i+1, perform the
      following steps for certificate i:

RFC 5280 6.1.4:
      (c)  Assign the certificate subject name to working_issuer_name.

      (d)  Assign the certificate subjectPublicKey to
           working_public_key.

      (e)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (f)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.

      (g)  If a name constraints extension is included in the
           certificate, modify the permitted_subtrees and
           excluded_subtrees state variables as follows:

         (1)  If permittedSubtrees is present in the certificate, set
              the permitted_subtrees state variable to the intersection
              of its previous value and the value indicated in the
              extension field.  If permittedSubtrees does not include a
              particular name type, the permitted_subtrees state
              variable is unchanged for that name type.  For example,
              the intersection of example.com and foo.example.com is
              foo.example.com.  And the intersection of example.com and
              example.net is the empty set.

         (2)  If excludedSubtrees is present in the certificate, set the
              excluded_subtrees state variable to the union of its
              previous value and the value indicated in the extension
              field.  If excludedSubtrees does not include a particular
              name type, the excluded_subtrees state variable is
              unchanged for that name type.  For example, the union of
              the name spaces example.com and foo.example.com is
              example.com.  And the union of example.com and example.net
              is both name spaces.

RFC 9618 5.4 (replacing RFC 5280 6.1.4 (b)):
   |  (b)  If a policy mappings extension is present, then for each
   |       issuerDomainPolicy ID-P in the policy mappings extension:
   |
   |       (1)  If the policy_mapping variable is greater than 0 and
   |            there is a node in the valid_policy_graph of depth i
   |            where ID-P is the valid_policy, set expected_policy_set
   |            to the set of subjectDomainPolicy values that are
   |            specified as equivalent to ID-P by the policy mappings
   |            extension.
   |
   |       (2)  If the policy_mapping variable is greater than 0 and no
   |            node of depth i in the valid_policy_graph has a
   |            valid_policy of ID-P but there is a node of depth i with
   |            a valid_policy of anyPolicy, then generate a child node
   |            of the node of depth i-1 that has a valid_policy of
   |            anyPolicy as follows:
   |
   |            (i)    set the valid_policy to ID-P;
   |
   |            (ii)   set the qualifier_set to the qualifier set of the
   |                   policy anyPolicy in the certificate policies
   |                   extension of certificate i; and
   |
   |            (iii)  set the expected_policy_set to the set of
   |                   subjectDomainPolicy values that are specified as
   |                   equivalent to ID-P by the policy mappings
   |                   extension.
   |
   |       (3)  If the policy_mapping variable is equal to 0:
   |
   |            (i)   delete the node, if any, of depth i in the
   |                  valid_policy_graph where ID-P is the valid_policy.
   |
   |            (ii)  If there is a node in the valid_policy_graph of
   |                  depth i-1 or less without any child nodes, delete
   |                  that node.  Repeat this step until there are no
   |                  nodes of depth i-1 or less without children.
-/
def nextState (cfg : Config) (state : State) (cert : Parsed) (policies : PolicyLevel) : State :=
  ⟨cert.tbs.subject, inheritParameters state.publicKey cert.tbs.subjectPublicKeyInfo,
    cert :: state.previous, remainingPath cfg state cert,
    state.counters.afterIntermediate cfg cert, state.alphabet,
    PolicyGraph.advance state.policies (applyMappings state.alphabet policies (policyMappings cert)
      (state.counters.mapping > 0)), state.anchor⟩

/- RFC text (verbatim):
RFC 9618 5.6 (replacing RFC 5280 6.1.6):
   |  If path processing succeeds, the procedure terminates, returning a
   |  success indication together with the final value of the
   |  user_constrained_policy_set, the working_public_key, the
   |  working_public_key_algorithm, and the
   |  working_public_key_parameters.
-/
structure Result where
  publicKey : SubjectPublicKeyInfo
  policies : List Oid
  deriving Repr

/- RFC text (verbatim):
RFC 5280 6.1.5:
6.1.5.  Wrap-Up Procedure

   To complete the processing of the target certificate, perform the
   following steps for certificate n:

      (a)  If explicit_policy is not 0, decrement explicit_policy by 1.

      (b)  If a policy constraints extension is included in the
           certificate and requireExplicitPolicy is present and has a
           value of 0, set the explicit_policy state variable to 0.
-/
def targetExplicit (state : State) (cert : Parsed) : Nat :=
  if ∃ mapping, cert.HasV (.policyConstraints (some 0) mapping) then 0
  else state.counters.explicit - 1

/- RFC text (verbatim):
RFC 5280 6.1.5:
      (c)  Assign the certificate subjectPublicKey to
           working_public_key.

      (d)  If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with non-null parameters, assign the
           parameters to the working_public_key_parameters variable.

           If the subjectPublicKeyInfo field of the certificate contains
           an algorithm field with null parameters or parameters are
           omitted, compare the certificate subjectPublicKey algorithm
           to the working_public_key_algorithm.  If the certificate
           subjectPublicKey algorithm and the
           working_public_key_algorithm are different, set the
           working_public_key_parameters to null.

      (e)  Assign the certificate subjectPublicKey algorithm to the
           working_public_key_algorithm variable.

RFC 9618 5.5 (replacing RFC 5280 6.1.5 (g)):
   |  (g)  Calculate the user_constrained_policy_set as follows.  The
   |       user_constrained_policy_set is a set of policy OIDs, along
   |       with associated policy qualifiers.
   |
   |       (1)  If the valid_policy_graph is NULL, set
   |            valid_policy_node_set to the empty set.
   |
   |       (2)  If the valid_policy_graph is not NULL, set
   |            valid_policy_node_set to the set of policy nodes whose
   |            valid_policy is not anyPolicy and whose parent list is a
   |            single node with valid_policy of anyPolicy.
   |
   |       (3)  If the valid_policy_graph is not NULL and contains a
   |            node of depth n with the valid_policy anyPolicy, add it
   |            to valid_policy_node_set.
   |
   |       (4)  Compute authority_constrained_policy_set, a set of
   |            policy OIDs and associated qualifiers as follows.  For
   |            each node in valid_policy_node_set:
   |
   |            (i)   Add the node's valid_policy to
   |                  authority_constrained_policy_set.
   |
   |            (ii)  Collect all qualifiers in the node, its ancestors,
   |                  and descendants and associate them with
   |                  valid_policy.  Applications that do not use policy
   |                  qualifiers MAY skip this step to simplify
   |                  processing.
   |
   |       (5)  Set user_constrained_policy_set to
   |            authority_constrained_policy_set.
   |
   |       (6)  If the user-initial-policy-set is not anyPolicy:
   |
   |            (i)   Remove any elements of user_constrained_policy_set
   |                  that do not appear in user-initial-policy-set.
   |
   |            (ii)  If anyPolicy appears in
   |                  authority_constrained_policy_set with qualifiers
   |                  AP-Q, for each OID P-OID in user-initial-policy-
   |                  set that does not appear in
   |                  user_constrained_policy_set, add P-OID with
   |                  qualifiers AP-Q to user_constrained_policy_set.

RFC 9618 5.6 (replacing RFC 5280 6.1.6):
   |  If path processing succeeds, the procedure terminates, returning a
   |  success indication together with the final value of the
   |  user_constrained_policy_set, the working_public_key, the
   |  working_public_key_algorithm, and the
   |  working_public_key_parameters.
-/
def targetResult (cfg : Config) (state : State) (cert : Parsed) (policies : PolicyLevel) :
    Result :=
  ⟨inheritParameters state.publicKey cert.tbs.subjectPublicKeyInfo,
    userPolicies (PolicyGraph.advance state.policies policies) cfg.initialPolicies⟩

/- RFC text (verbatim):
RFC 9618 5.5 (replacing the final paragraph of RFC 5280 6.1.5):
   |  If either (1) the value of explicit_policy is greater than zero,
   |  or (2) the user_constrained_policy_set is not empty, then path
   |  processing has succeeded.
-/
def TargetOk (state : State) (cert : Parsed) (result : Result) : Prop :=
  targetExplicit state cert > 0 ∨ result.policies ≠ []

/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.

   If i is not equal to n, continue by performing the preparatory steps

RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.

RFC 9618 5.5 (replacing the final paragraph of RFC 5280 6.1.5):
   |  If either (1) the value of explicit_policy is greater than zero,
   |  or (2) the user_constrained_policy_set is not empty, then path
   |  processing has succeeded.
-/
/-- The RFC relation. It has one constructor for the target and one for
an intermediate. The successful premises name the normative conditions. -/
inductive Processes (cfg : Config) (time : DateTime) : State → Candidate → Result → Prop
  | target {state cert} :
      BasicOk cfg time state cert true (certificatePolicies cfg state cert true) →
      TargetOk state cert (targetResult cfg state cert (certificatePolicies cfg state cert true)) →
      Processes cfg time state ⟨[], cert⟩
        (targetResult cfg state cert (certificatePolicies cfg state cert true))
  | intermediate {state cert rest target result} :
      BasicOk cfg time state cert false (certificatePolicies cfg state cert false) →
      IntermediateOk cfg state cert →
      Processes cfg time (nextState cfg state cert (certificatePolicies cfg state cert false))
        ⟨rest, target⟩ result →
      Processes cfg time state ⟨cert :: rest, target⟩ result

/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

RFC 5280 6.1:
   A certificate MUST NOT appear more than once in a prospective
   certification path.

RFC 9618 5.6 (replacing RFC 5280 6.1.6):
   |  If path processing succeeds, the procedure terminates, returning a
   |  success indication together with the final value of the
   |  user_constrained_policy_set, the working_public_key, the
   |  working_public_key_algorithm, and the
   |  working_public_key_parameters.
-/
def Validates (cfg : Config) (anchor : TrustAnchor) (time : DateTime)
    (path : Candidate) (result : Result) : Prop :=
  InputsOk anchor time path ∧
    Processes cfg time (initialState cfg anchor path) path result

/- RFC text (verbatim):
RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.
-/
/-- Why a path failed. Section 6.1.3(a)(3) has two outcomes for a status
that is not good: `revoked` when the status source reports the certificate
revoked, and `revocation` when its status is not established (unknown).
A TLS endpoint reports them with different alerts (RFC 8446 section 6.2:
certificate_revoked and certificate_unknown). -/
inductive Failure where
  | pathInput | certificate | issuer | signature | validity | revoked | revocation
  | nameConstraints | policy | mapping | ca | pathLength | keyUsage
  /-- Not a path failure: a path validates, but its target fails the TLS
  peer's reference identity or key usage (`TlsCertificate.Authenticated`). -/
  | identity
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 6.1.3:
         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.
-/
/-- Section 6.1.3(a)(3): the failure for a status that is not good. -/
def revocationFailure (profile : RevocationProfile) (time : DateTime)
    (state : State) (cert : Parsed) : Failure :=
  match profile with
  | .requireGood status =>
      if status state.anchor time state.issuer state.publicKey cert = .revoked then .revoked
      else .revocation

/- RFC text (verbatim):
RFC 5280 6.1.3:
6.1.3.  Basic Certificate Processing

   The basic path processing actions to be performed for certificate i
   (for all i in [1..n]) are listed below.

      (a)  Verify the basic certificate information.  The certificate
           MUST satisfy each of the following:

         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.

         (2)  The certificate validity period includes the current time.

         (3)  At the current time, the certificate is not revoked.  This
              may be determined by obtaining the appropriate CRL
              (Section 6.3), by status information, or by out-of-band
              mechanisms.

         (4)  The certificate issuer name is the working_issuer_name.

RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.
-/
noncomputable def checkCertificate (cfg : Config) (time : DateTime) (state : State)
    (cert : Parsed) (final : Bool) (policies : PolicyLevel) : Except Failure Unit :=
  if ¬ certificateOk cfg cert then .error .certificate
  else if ¬ issuedBy cfg state cert then .error .issuer
  else if ¬ signatureValid cfg state cert then .error .signature
  else if ¬ validAt time cert then .error .validity
  else if ¬ revocationOk cfg.revocation time state cert then
    .error (revocationFailure cfg.revocation time state cert)
  else if ¬ namesAllowed cfg state cert final then .error .nameConstraints
  else if ¬ (state.counters.explicit > 0 ∨ policies ≠ []) then .error .policy
  else .ok ()

/- RFC text (verbatim):
RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.
-/
noncomputable def checkIntermediate (cfg : Config) (state : State) (cert : Parsed) :
    Except Failure Unit :=
  if ¬ mappingsOk cert then .error .mapping
  else if ¬ caAuthorized cfg cert then .error .ca
  else if ¬ pathLengthOk cfg state cert then .error .pathLength
  else if ¬ KeyUsageAllows cert .certificateSignature then .error .keyUsage
  else .ok ()

/- RFC text (verbatim):
RFC 5280 6.1.3:
   If any of steps (a), (b), (c), or (f) fails, the procedure
   terminates, returning a failure indication and an appropriate reason.

   If i is not equal to n, continue by performing the preparatory steps

RFC 5280 6.1.4:
   If (a), (k), (l), (n), and (o) have completed successfully, increment
   i and perform the basic certificate processing specified in Section
   6.1.3.
-/
/-- Each invocation processes one certificate. Intermediate success takes
the structurally smaller suffix; all other outcomes return immediately. -/
noncomputable def walk (cfg : Config) (time : DateTime) (target : Parsed) :
    State → List Parsed → Except Failure Result
  | state, [] => do
    let policies := certificatePolicies cfg state target true
    checkCertificate cfg time state target true policies
    let result := targetResult cfg state target policies
    if TargetOk state target result then .ok result else .error .policy
  | state, cert :: rest => do
    let policies := certificatePolicies cfg state cert false
    checkCertificate cfg time state cert false policies
    checkIntermediate cfg state cert
    walk cfg time target (nextState cfg state cert policies) rest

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
noncomputable def validate (cfg : Config) (anchor : TrustAnchor) (time : DateTime)
    (path : Candidate) : Except Failure Result :=
  if InputsOk anchor time path then
    walk cfg time path.target (initialState cfg anchor path) path.intermediates
  else .error .pathInput

end
end X509Spec.Path

end

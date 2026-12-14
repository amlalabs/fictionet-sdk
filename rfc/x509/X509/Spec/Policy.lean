import X509.Spec.ProtoSpec
import X509.Spec.ProtoSpec.Tail10

section

/-!
Policy processing for RFC 5280 sections 6.1.2–6.1.6 as updated by RFC 9618
section 5. The graph is stored in reverse depth order. Parent OIDs address
nodes in the preceding layer. Only the frontier participates in forward
processing. At wrap-up a backwards pass takes the ancestors of the frontier,
which has the same effect as pruning after each certificate.

This is the RFC 9618 profile that omits policy qualifiers from the output.
Critical policy qualifiers still have to be understood at the input boundary.
-/

namespace X509Spec.Path

/- RFC text (verbatim):
RFC 9618 5.2 (replacing RFC 5280 6.1.2 (a)):
   |  (a)  valid_policy_graph: A directed acyclic graph of certificate
   |       policies with their optional qualifiers; each of the leaves
   |       of the graph represents a valid policy at this stage in the
   |       certification path validation.  If valid policies exist at
   |       this stage in the certification path validation, the depth of
   |       the graph is equal to the number of certificates in the chain
   |       that have been processed.  If valid policies do not exist at
   |       this stage in the certification path validation, the graph is
   |       set to NULL.  Once the graph is set to NULL, policy
   |       processing ceases.  Implementations MAY omit qualifiers if
   |       not returned in the output.
   |
   |       Each node in the valid_policy_graph includes three data
   |       objects: the valid policy, a set of associated policy
   |       qualifiers, and a set of one or more expected policy values.
   |
   |       Nodes in the graph can be divided into depths, numbered
   |       starting from zero.  A node at depth x can have zero or more
   |       children at depth x+1 and, with the exception of depth zero,
   |       one or more parents at depth x-1.  No other edges between
   |       nodes may exist.
   |
   |       If the node is at depth x, the components of the node have
   |       the following semantics:
   |
   |       (1)  The valid_policy is a single policy OID representing a
   |            valid policy for the path of length x.
   |
   |       (2)  The qualifier_set is a set of policy qualifiers
   |            associated with the valid policy in certificate x.  It
   |            is only necessary to maintain this field if policy
   |            qualifiers are returned to the application.  See
   |            Section 6.1.5, step (g).
   |
   |       (3)  The expected_policy_set contains one or more policy OIDs
   |            that would satisfy this policy in the certificate x+1.
   |
   |       The initial value of the valid_policy_graph is a single node
   |       with valid_policy anyPolicy, an empty qualifier_set, and an
   |       expected_policy_set with the single value anyPolicy.  This
   |       node is considered to be at depth zero.
   |
   |       The graph additionally satisfies the following invariants:
   |
   |       *  For any depth x and policy OID P-OID, there is at most one
   |          node at depth x whose valid_policy is P-OID.
   |
   |       *  The expected_policy_set of a node whose valid_policy is
   |          anyPolicy is always {anyPolicy}.
   |
   |       *  A node at depth x whose valid_policy is anyPolicy, except
   |          for the one at depth zero, always has exactly one parent:
   |          a node at depth x-1 whose valid_policy is also anyPolicy.
   |
   |       *  Each node at depth greater than 0 has either one or more
   |          parent nodes whose valid_policy is not anyPolicy or a
   |          single parent node whose valid_policy is anyPolicy.  That
   |          is, a node cannot simultaneously be a child of both
   |          anyPolicy and some non-anyPolicy OID.
-/
structure PolicyNode where
  oid : Oid
  expected : List Oid
  parents : List Oid
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 9618 5.2 (replacing RFC 5280 6.1.2 (a)):
   |       Nodes in the graph can be divided into depths, numbered
   |       starting from zero.  A node at depth x can have zero or more
   |       children at depth x+1 and, with the exception of depth zero,
   |       one or more parents at depth x-1.  No other edges between
   |       nodes may exist.
-/
abbrev PolicyLevel := List PolicyNode
/- RFC text (verbatim):
RFC 9618 5.2 (replacing RFC 5280 6.1.2 (a)):
   |  (a)  valid_policy_graph: A directed acyclic graph of certificate
   |       policies with their optional qualifiers; each of the leaves
   |       of the graph represents a valid policy at this stage in the
   |       certification path validation.  If valid policies exist at
   |       this stage in the certification path validation, the depth of
   |       the graph is equal to the number of certificates in the chain
   |       that have been processed.  If valid policies do not exist at
   |       this stage in the certification path validation, the graph is
   |       set to NULL.  Once the graph is set to NULL, policy
   |       processing ceases.  Implementations MAY omit qualifiers if
   |       not returned in the output.
-/
abbrev PolicyGraph := List PolicyLevel

/- RFC text (verbatim):
RFC 9618 5.2 (replacing RFC 5280 6.1.2 (a)):
   |       The initial value of the valid_policy_graph is a single node
   |       with valid_policy anyPolicy, an empty qualifier_set, and an
   |       expected_policy_set with the single value anyPolicy.  This
   |       node is considered to be at depth zero.
-/
def rootPolicy : PolicyLevel := [⟨oidAnyPolicy, [oidAnyPolicy], []⟩]

/- No RFC rule: a list view of one depth of the graph -/
def PolicyLevel.oids (level : PolicyLevel) : List Oid := level.map PolicyNode.oid

/- No RFC rule: a list view of one depth of the graph -/
def PolicyLevel.expectations (level : PolicyLevel) : List Oid :=
  level.flatMap PolicyNode.expected

/- No RFC rule: a list view of one depth of the graph -/
def PolicyLevel.parents (level : PolicyLevel) : List Oid :=
  level.flatMap PolicyNode.parents

/- RFC text (verbatim):
RFC 9618 5.3 (replacing RFC 5280 6.1.3 (d)):
   |          (i)   Let parent_nodes be the nodes at depth i-1 in the
   |                valid_policy_graph where P-OID is in the
   |                expected_policy_set.  If parent_nodes is not
   |                empty, create a child node as follows: set the
   |                valid_policy to P-OID, set the qualifier_set to
   |                P-Q, set the expected_policy_set to {P-OID}, and
   |                set the parent nodes to parent_nodes.
-/
def PolicyLevel.expecting (level : PolicyLevel) (oid : Oid) : List Oid :=
  PolicyLevel.oids (level.filter fun node => node.expected.contains oid)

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
   |          (ii)  If there was no match in step (i) and the
   |                valid_policy_graph includes a node of depth i-1
   |                with the valid_policy anyPolicy, generate a child
   |                node with the following values: set the
   |                valid_policy to P-OID, set the qualifier_set to
   |                P-Q, set the expected_policy_set to {P-OID}, and
   |                set the parent node to the anyPolicy node at depth
   |                i-1.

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

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (d)):
   |       (3)  If there is a node in the valid_policy_graph of depth
   |            i-1 or less without any child nodes, delete that node.
   |            Repeat this step until there are no nodes of depth i-1
   |            or less without children.
-/
/-- RFC 9618 section 5.3, step (d). A specific policy falls back to the
anyPolicy parent only if it had no expected-policy match anywhere. An
enabled anyPolicy adds the still-missing expected policies. -/
def processPolicies (alphabet : List Oid) (previous : PolicyLevel) (asserted : List Oid)
    (allowAny : Bool) : PolicyLevel :=
  let hasAnyParent := (PolicyLevel.oids previous).contains oidAnyPolicy
  let inheritAny := allowAny && asserted.contains oidAnyPolicy
  alphabet.filterMap fun oid =>
    let assertedHere := oid != oidAnyPolicy && asserted.contains oid
    let exactParents := PolicyLevel.expecting previous oid
    let parents :=
      if assertedHere && exactParents.isEmpty && hasAnyParent then
        [oidAnyPolicy]
      else exactParents
    if (assertedHere || inheritAny) && !parents.isEmpty then some ⟨oid, [oid], parents⟩
    else none

/- RFC text (verbatim):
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
/-- RFC 5280 section 6.1.4(a) is checked separately. RFC 9618 section 5.4
combines all subjects of one issuer policy and synthesizes a mapped node
only from a surviving anyPolicy. Inhibition removes mapped issuer nodes. -/
def applyMappings (alphabet : List Oid) (level : PolicyLevel) (mappings : List (Oid × Oid))
    (allowed : Bool) : PolicyLevel :=
  let hasAnyParent := (PolicyLevel.oids level).contains oidAnyPolicy
  alphabet.filterMap fun oid =>
    let existing := level.find? fun node => node.oid == oid
    let subjects := (mappings.filter fun pair => pair.1 == oid).map Prod.snd
    if subjects.isEmpty then existing
    else if allowed then
      match existing with
      | some node => some { node with expected := subjects }
      | none => if hasAnyParent then some ⟨oid, subjects, [oidAnyPolicy]⟩ else none
    else none

/- RFC text (verbatim):
RFC 9618 5.2 (replacing RFC 5280 6.1.2 (a)):
   |  (a)  valid_policy_graph: A directed acyclic graph of certificate
   |       policies with their optional qualifiers; each of the leaves
   |       of the graph represents a valid policy at this stage in the
   |       certification path validation.  If valid policies exist at
   |       this stage in the certification path validation, the depth of
   |       the graph is equal to the number of certificates in the chain
   |       that have been processed.  If valid policies do not exist at
   |       this stage in the certification path validation, the graph is
   |       set to NULL.  Once the graph is set to NULL, policy
   |       processing ceases.  Implementations MAY omit qualifiers if
   |       not returned in the output.
-/
def PolicyGraph.frontier (graph : PolicyGraph) : PolicyLevel := graph.headD []

/- RFC text (verbatim):
RFC 9618 5.2 (replacing RFC 5280 6.1.2 (a)):
   |  (a)  valid_policy_graph: A directed acyclic graph of certificate
   |       policies with their optional qualifiers; each of the leaves
   |       of the graph represents a valid policy at this stage in the
   |       certification path validation.  If valid policies exist at
   |       this stage in the certification path validation, the depth of
   |       the graph is equal to the number of certificates in the chain
   |       that have been processed.  If valid policies do not exist at
   |       this stage in the certification path validation, the graph is
   |       set to NULL.  Once the graph is set to NULL, policy
   |       processing ceases.  Implementations MAY omit qualifiers if
   |       not returned in the output.

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (e), (f)):
   |  (e)  If the certificate policies extension is not present, set the
   |       valid_policy_graph to NULL.
   |
   |  (f)  Verify that either explicit_policy is greater than 0 or the
   |       valid_policy_graph is not equal to NULL.
-/
def PolicyGraph.advance (graph : PolicyGraph) (level : PolicyLevel) : PolicyGraph :=
  if level.isEmpty then [] else level :: graph

/- RFC text (verbatim):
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

RFC 9618 5.3 (replacing RFC 5280 6.1.3 (d)):
   |       (3)  If there is a node in the valid_policy_graph of depth
   |            i-1 or less without any child nodes, delete that node.
   |            Repeat this step until there are no nodes of depth i-1
   |            or less without children.
-/
/-- Non-anyPolicy children of anyPolicy are the original issuer-domain
policies. Only nodes which lead to the final frontier are considered. -/
private def authorityAncestors (live : PolicyLevel) : PolicyGraph → List Oid
  | [] => []
  | level :: rest =>
    let parents := PolicyLevel.parents live
    let liveParents := level.filter fun node => parents.contains node.oid
    (liveParents.filter fun node =>
      node.oid != oidAnyPolicy && node.parents == [oidAnyPolicy]).map PolicyNode.oid ++
      authorityAncestors liveParents rest

/- RFC text (verbatim):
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

RFC 9618 5.5 (replacing the final paragraph of RFC 5280 6.1.5):
   |  If either (1) the value of explicit_policy is greater than zero,
   |  or (2) the user_constrained_policy_set is not empty, then path
   |  processing has succeeded.

RFC 9618 5.6 (replacing RFC 5280 6.1.6):
   |  If path processing succeeds, the procedure terminates, returning a
   |  success indication together with the final value of the
   |  user_constrained_policy_set, the working_public_key, the
   |  working_public_key_algorithm, and the
   |  working_public_key_parameters.
   |
   |  Note that the original procedure described in [RFC5280] included a
   |  valid_policy_tree structure as part of the output.  This structure
   |  grows exponentially in the size of the input, so computing it
   |  risks denial-of-service vulnerabilities in X.509-based
   |  applications, such as [CVE-2023-0464] and [CVE-2023-23524].
   |  Accordingly, this output is deprecated.  Computing this structure
   |  is NOT RECOMMENDED.
-/
/-- RFC 9618 sections 5.5 and 5.6. A final anyPolicy stands for any of
the user's policies. An earlier anyPolicy alone does not do so. -/
def userPolicies (graph : PolicyGraph) (initial : List Oid) : List Oid :=
  match graph with
  | [] => []
  | final :: preceding =>
    let authority := ((final.filter fun node =>
      node.oid == oidAnyPolicy || node.parents == [oidAnyPolicy]).map PolicyNode.oid ++
      authorityAncestors final preceding).eraseDups
    if initial.contains oidAnyPolicy then authority
    else if authority.contains oidAnyPolicy then initial.eraseDups
    else authority.filter initial.contains

end X509Spec.Path

end

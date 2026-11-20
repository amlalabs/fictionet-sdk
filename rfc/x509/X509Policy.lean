import X509ProtoSpec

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

structure PolicyNode where
  oid : Oid
  expected : List Oid
  parents : List Oid
  deriving DecidableEq, Repr

abbrev PolicyLevel := List PolicyNode
abbrev PolicyGraph := List PolicyLevel

def rootPolicy : PolicyLevel := [⟨oidAnyPolicy, [oidAnyPolicy], []⟩]

def PolicyLevel.oids (level : PolicyLevel) : List Oid := level.map PolicyNode.oid

def PolicyLevel.expectations (level : PolicyLevel) : List Oid :=
  level.flatMap PolicyNode.expected

def PolicyLevel.parents (level : PolicyLevel) : List Oid :=
  level.flatMap PolicyNode.parents

def PolicyLevel.expecting (level : PolicyLevel) (oid : Oid) : List Oid :=
  PolicyLevel.oids (level.filter fun node => node.expected.contains oid)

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

def PolicyGraph.frontier (graph : PolicyGraph) : PolicyLevel := graph.headD []

def PolicyGraph.advance (graph : PolicyGraph) (level : PolicyLevel) : PolicyGraph :=
  if level.isEmpty then [] else level :: graph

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

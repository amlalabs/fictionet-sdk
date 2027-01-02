import TcpProtoSpec.Endpoint.CongestionRecords

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.9.1.8, verbatim:

  There MUST be a mechanism for reporting soft TCP error conditions to
  the application (MUST-47).  Generically, we assume this takes the
  form of an application-supplied ERROR_REPORT routine that may be
  upcalled asynchronously from the transport layer:

     ERROR_REPORT(local connection name, reason, subreason)

  The precise encoding of the reason and subreason parameters is not
  specified here.  However, the conditions that are reported
  asynchronously to the application MUST include:

  *  ICMP error message arrived (see Section 3.9.2.2 for description of
     handling each ICMP message type since some message types need to
     be suppressed from generating reports to the application)

  *  Excessive retransmissions (see Section 3.8.3)

  *  Urgent pointer advance (see Section 3.8.5)

  However, an application program that does not want to receive such
  ERROR_REPORT calls SHOULD be able to effectively disable these calls
  (SHLD-20).
-/

/-- ICMP (RFC 9293 §§3.9.1.8, 3.9.2.2).

* "TCP implementations MUST silently discard any received ICMP Source
  Quench messages (MUST-55)": Source Quench is never reported to the
  application (anywhere in the log), never modifies congestion state
  (`CongestionStepOk`), and never aborts (`AbortCloseOk`).
* "the conditions that are reported asynchronously to the application MUST
  include: ICMP error message arrived (see Section 3.9.2.2 for description
  of handling each ICMP message type since some message types need to be
  suppressed from generating reports to the application)" (MUST-47), unless
  the application disabled the reports (SHLD-20): a soft error is reported
  in the response to it.
* Soft errors: "a TCP implementation MUST NOT abort the connection
  (MUST-56)": the response to it holds neither this side's own reset nor
  the deletion for an abort. -/
def IcmpOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ (i t c : Nat), tr[i]? = some (Entry.report t (.icmp false 4 c)) → False) ∧
  (∀ i t e, tr[i]? = some (.icmp t e) → i + 1 < tr.length →
    (e.soft = true → e.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true →
      ∃ t', tr[i + 1]? = some (.report t' (.icmp e.ipv6 e.type e.code))) ∧
    (e.soft = true → ∀ k, i < k → (∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r)) →
      (∀ x m, tr[k]? = some (Entry.sent x m) →
          x.seg.header.flags.rst = true → owedReplies a (proj (tr.take k)) ≠ []) ∧
      ∀ t' : Nat, tr[k]? ≠ some (.wire (.closed t' .abort))))

/-- A reducing explicit report supplies its limit in the same reaction.
An old-style report can use any strictly smaller estimate at or above
`flooredLimit`'s floor, 532 (`minPathMtu4` less the IPv4 header). A quote already larger than the current estimate can leave it
unchanged. Ignored feedback cannot create another reduction.

And no path gets smaller for nothing: right before each reduction stands its
cause, an ICMP error that the first part takes, or IP's refusal of a segment as
too large (`Entry.sizeRefusal`), which names the new size. A reduction lets the
segments above it go again at once. RFC 1191 §6.4 allows that "in immediate
response to a notification that the Path MTU has changed"; without one they wait
for the retransmission timer (RFC 6298 §5). A sender that finds a smaller size by
probes of its own (RFC 4821, RFC 8899) is not described: this stack is none
(DEVIATIONS.md). -/
def IcmpPathMtuOk (cfg : LocalConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (∀ i t e, tr[i]? = some (.icmp t e) →
    let p := proj (tr.take i)
    let noReduction := ∀ t' limit, tr[i + 1]? ≠ some (.wire (.pathMtuReduced t' limit))
    match e.pathMtuFeedback a p (pathLimit (cfg.pathVersion (if e.ipv6 then .v6 else .v4)) p) with
    | some (.explicit limit) => tr[i + 1]? = some (.wire (.pathMtuReduced t limit))
    | some (.legacy current alreadyBelowQuote) =>
      (∃ limit, minPathMtu4 - 20 ≤ limit ∧ limit < current ∧
        tr[i + 1]? = some (.wire (.pathMtuReduced t limit))) ∨
      (alreadyBelowQuote = true ∧ noReduction)
    | none => noReduction) ∧
  ∀ i t limit, tr[i]? = some (.wire (.pathMtuReduced t limit)) →
    ∃ j, i = j + 1 ∧ ((∃ e, tr[j]? = some (.icmp t e)) ∨ tr[j]? = some (.sizeRefusal t limit))

theorem IcmpPathMtuOk.append_neutral {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Message)} (h : IcmpPathMtuOk cfg a tr) (tail : List (Entry Message))
    (notIcmp : ∀ (i t : Nat) (e : IcmpError Message), tail[i]? ≠ some (Entry.icmp t e))
    (notReduction : ∀ (i t n : Nat), tail[i]? ≠ some (Entry.wire (.pathMtuReduced t n))) :
    IcmpPathMtuOk cfg a (tr ++ tail) := by
  refine ⟨fun i t e he => ?_, fun i t limit reduced => ?_⟩
  · by_cases hi : i < tr.length
    · rw [List.getElem?_append_left hi] at he
      have hold := h.1 i t e he
      dsimp only at hold ⊢
      rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      by_cases hn : i + 1 < tr.length
      · rw [List.getElem?_append_left hn]
        exact hold
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hn)]
        have absent : tr[i + 1]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hn)
        cases result : e.pathMtuFeedback a (proj (tr.take i))
            (pathLimit (cfg.pathVersion (if e.ipv6 then .v6 else .v4)) (proj (tr.take i))) with
        | none => exact notReduction _
        | some feedback =>
          rw [result, absent] at hold
          cases feedback with
          | explicit limit => cases hold
          | legacy current below =>
            rcases hold with ⟨limit, _, _, impossible⟩ | ⟨already, _⟩
            · cases impossible
            · exact Or.inr ⟨already, notReduction _⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at he
      exact False.elim (notIcmp _ t e he)
  · by_cases old : i < tr.length
    · rw [List.getElem?_append_left old] at reduced
      obtain ⟨j, rfl, cause⟩ := h.2 i t limit reduced
      exact ⟨j, rfl, by rwa [List.getElem?_append_left (by omega)]⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at reduced
      exact absurd reduced (notReduction _ t limit)

/- RFC 9293 §3.9.2, verbatim:

  Time to Live (TTL):  The TTL value used to send TCP segments MUST be
     configurable (MUST-49).
-/

/- RFC 9293 §3.9.2.1, verbatim:

  An application MUST be able to specify a source route when it
  actively opens a TCP connection (MUST-51), and this MUST take
  precedence over a source route received in a datagram (MUST-52).

  When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all
  segments sent on this connection (MUST-53).  If a different source
-/

/-- Whether the connection was opened passively (the last OPEN call was
`openPassive`, RFC 9293 §3.9.2.1 MUST-53). -/
def openedPassively (tr : List (Entry Message)) : Bool :=
  lastCall tr (fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none) == some true

/-- IP fields of every segment (RFC 9293 §3.9.2).

* "The TTL value used to send TCP segments MUST be configurable (MUST-49)":
  the TTL in force.
* "An application MUST be able to specify a source route when it actively
  opens a TCP connection (MUST-51), and this MUST take precedence over a
  source route received in a datagram (MUST-52)."
* "When a TCP connection is OPENed passively and a packet arrives with a
  completed IP Source Route Option (containing a return route), TCP
  implementations MUST save the return route and use it for all segments
  sent on this connection (MUST-53)." -/
def IpFieldsOk (cfg : EndpointConfig) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent _ m =>
      m.ttl = ttlNow cfg pe.1 ∧
      match userRoute pe.1 with
      | some r => m.sourceRoute = some r
      | none =>
        openedPassively pe.1 = true → returnRoutes pe.1 ≠ [] →
          ∃ r ∈ returnRoutes pe.1, m.sourceRoute = some r
    | _ => True

/- RFC 9293 §3.9.1.1, verbatim:

  At all other times, a previous segment has either been sent or
  received on this connection, and TCP implementations MUST use the
  same local address that was used in those previous segments (MUST-
  45).
-/

/-- MUST-45: every segment sent uses the local address of the first segment
sent or received on the connection. -/
def LocalAddressOk (tr : List (Entry Message)) : Prop :=
  ∀ (i j : Nat) (x : Tx) (m : SendMore), i < j → tr[j]? = some (Entry.sent x m) →
    (∀ (y : Tx) (n : SendMore), tr[i]? = some (Entry.sent y n) → m.localAddress = n.localAddress) ∧
    (∀ (y : Rx) (n : RecvMore), tr[i]? = some (Entry.received y n) → m.localAddress = n.localAddress)

/- RFC 9293 §3.9.2, verbatim:

  When received options are passed up to TCP from the IP layer, a TCP
  implementation MUST ignore options that it does not understand (MUST-
  50).

  A TCP implementation MAY support the Timestamp (MAY-10) and Record
  Route (MAY-11) Options.
-/

/-- The IP options this TCP understands: the IPv4 Loose and Strict Source
and Record Route options (types 131 and 137), whose return route it saves
(§3.9.2.1). -/
def ipOptionUnderstood (o : Nat × List UInt8) : Bool := o.1 == 131 || o.1 == 137

/-- MUST-50 over the runs an implementation can produce: changing, adding or
removing IP options it does not understand on a received segment leaves a
run it can produce. `runs` is the set of the implementation's endpoint
logs. -/
def IpOptionsIgnored (runs : List (Entry Message) → Prop) : Prop :=
  ∀ tr i x m opts, runs tr → tr[i]? = some (.received x m) →
    opts.filter ipOptionUnderstood = m.ipOptions.filter ipOptionUnderstood →
    runs (tr.set i (.received x { m with ipOptions := opts }))

/-- MUST-50 on one log: a return route is saved only from a source route
option IP passed up. -/
def ReturnRouteFromOptionOk (tr : List (Entry Message)) : Prop :=
  ∀ x m, Entry.received x m ∈ tr → x.arrival.returnRoute.isSome →
    m.ipOptions.any ipOptionUnderstood

end TcpProtoSpec

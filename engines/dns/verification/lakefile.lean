import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-dns`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoDns from "../../../protocols/dns/verification"
require protoDomainNames from "../../../protocols/domain-names/verification"
require dnsSpec from "../../../rfc/dns"

package engineDns where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineDns

-- Configuration, endpoints, port selection and retransmission timing against
-- DnsProtoSpec and DnsResolver (RFC 1035 4.2.1, 7.1, 7.2; RFC 5452 9.2; RFC 6891 6.2.3).
@[default_target] lean_lib DnsEngineConfig

-- Domain name validity, case-insensitive equality and zone hierarchy against
-- DnsProtoSpec (RFC 1034 3.1; RFC 1035 2.3.3, 2.3.4, 3.1; RFC 4343 3).
@[default_target] lean_lib DnsEngineNames

-- Reply matching, truncation and EDNS0 fallback against DnsProtoSpec
-- (RFC 1035 4.1.1, 7.3; RFC 2181 9; RFC 5452 9.1; RFC 6891 6.1.3, 6.2.2, 6.2.3; RFC 7766 7).
@[default_target] lean_lib DnsEngineReply

-- Which lookup a reply answers: QR, OPCODE, ID, route, size, deadline and
-- question (RFC 1035 4.1.1, 7.3; RFC 5452 9.1; RFC 7766 7).
@[default_target] lean_lib DnsEngineReplyLookup

-- The reply step, one spec per function: the lookup rewrites, the server
-- removal, the RTT sample and the decision (RFC 1035 7.2, 7.3; RFC 2181 9;
-- RFC 6891 6.2.2).
@[default_target] lean_lib DnsEngineTakeReplyRetry
@[default_target] lean_lib DnsEngineTakeReplyHeader
@[default_target] lean_lib DnsEngineTakeReplyFault
@[default_target] lean_lib DnsEngineTakeReplyRtt
@[default_target] lean_lib DnsEngineTakeReplyServer
@[default_target] lean_lib DnsEngineTakeReply

-- Server selection, pruning, RTT sampling, port/ID freshness and work bounds
-- against DnsProtoSpec and DnsResolver (RFC 1034 5.2.3; RFC 1035 7.1-7.3;
-- RFC 1123 6.1.3.3; RFC 5452 9.2; RFC 6891 6.2.5; RFC 7766 6.2.1).
@[default_target] lean_lib DnsEngineRetry

-- Idle connection closing against DnsProtoSpec (RFC 7766 6.2.3).
@[default_target] lean_lib DnsEngineIdle

-- A cancelled lookup: it leaves the lookup list and its queued outputs leave
-- the output queue, the others stay in order.
@[default_target] lean_lib DnsEngineCancel

-- The responder's name tests and QTYPE selection against DnsProtoSpec
-- (RFC 1035 3.2.3; RFC 6672 3.2).
@[default_target] lean_lib DnsResponderNames

-- The arenas the responder's theorems assume: `AsRef` and `AsMut` as arrays,
-- `Vec` and slices have them.
@[default_target] lean_lib DnsResponderArena

-- Where the responder sends a UDP reply, against DnsProtoSpec (RFC 2181 4.1, 4.2).
@[default_target] lean_lib DnsResponderUdp

-- How the responder reads a query: the codec's reader loop (RFC 1035 4.1).
@[default_target] lean_lib DnsResponderRead

-- The responder's header-only error replies: their encoding and RCODE (RFC 1035 4.1.1, RFC 6891 6.1.3).
@[default_target] lean_lib DnsResponderError

-- A standard query with more than one question gets FORMERR, against DnsProtoSpec (RFC 9619 4).
@[default_target] lean_lib DnsResponderOverflow
-- The client's query octets against DnsProtoSpec (RFC 1035 4.1, 4.1.1, 4.2.1; RFC 6891 6.1.2).
@[default_target] lean_lib DnsQueryWire
-- What a stub resolver's whole run must show, from rfc/dns rules (RFC 1034
-- 5.2.3; RFC 1035 2.3.4, 3.1, 4.1, 4.2.1; RFC 1122 3.2.1.3; RFC 5452 9.2;
-- RFC 6891 6.2.3), with witnesses.
@[default_target] lean_lib DnsResolverRun
-- The resolver's run invariant: queued outputs, lookup rows and the entropy
-- draw keep what DnsResolverRun asks.
@[default_target] lean_lib DnsResolverInv
-- The invariant through Transition.tick: expiry, service, sends, opens and
-- idle closes.
@[default_target] lean_lib DnsResolverTick
-- The invariant through every call of Dns::step and Dns::take_reply.
@[default_target] lean_lib DnsResolverStep
-- The resolver's whole-run theorem: every run from Dns::new through step and
-- take_reply is one DnsResolverRun.RunOk allows (resolver_meets_rfc).
@[default_target] lean_lib DnsResolverTop
-- RFC 5452 9.1 over every run: every UDP reply the resolver takes up matches
-- the standard query of a transmission its lookup recorded.
@[default_target] lean_lib DnsResolverReplies
-- RFC 1035 7.1 over every run: every lookup's record of transmissions stays
-- within work_limit in all and retry_limit per server and transport.
@[default_target] lean_lib DnsResolverLimits
-- RFC 2181 9 over every run: a truncated reply is never used; over TCP the
-- lookup ends, over UDP it ends or goes on over TCP at once.
@[default_target] lean_lib DnsResolverTruncation
-- The lookup table's slots: each slot named once, the live rows by list position.
@[default_target] lean_lib DnsResolverSlots
-- What a run shows of each lookup, and what every state keeps of the lookups' lives.
@[default_target] lean_lib DnsResolverLog
-- What one send and one reply do to a lookup's row, for the log invariant.
@[default_target] lean_lib DnsResolverLogRows
-- Inv2 through the engine's functions.
@[default_target] lean_lib DnsResolverLogInv
-- Inv2 through the reply step.
@[default_target] lean_lib DnsResolverLogReply
-- Inv2 through a tick.
@[default_target] lean_lib DnsResolverLogTick
-- Inv2 through the caller's inputs, and the events a call shows.
@[default_target] lean_lib DnsResolverLogStep
-- The events each call shows, and Inv2 across calls.
@[default_target] lean_lib DnsResolverLogCall
-- Every lookup of every run keeps the log rules: backoff per server, time
-- order, the question per handle (RFC 1035 4.2.1, 7.2; RFC 1123 6.1.3.3).
@[default_target] lean_lib DnsResolverLookups
-- The responder's runs as rfc/dns sees them, and the whole-run statement
-- (Dns.Run.ResponderRunOkOver) from per-call contracts.
@[default_target] lean_lib DnsResponderRun
-- The UDP and TCP call contracts from one answer contract (udp_reply, serve's
-- framing loop).
@[default_target] lean_lib DnsResponderLift
-- What the responder knows of a query that decodes: its OPT record and header
-- as the decoded message has them.
@[default_target] lean_lib DnsResponderQuery
-- What a reply must show to serve its query (Dns.Run.ServedOk), from the
-- reply's header, sections and the full response it truncates.
@[default_target] lean_lib DnsResponderServed
-- Server::answer against AnswerServes, branch by branch.
@[default_target] lean_lib DnsResponderAnswer
-- Server::encodable: the stage and scratch only, and RDATA it accepts is RDATA
-- the spec decodes, written in full (RFC 1035 3.3, 4.1.4; RFC 3597 4).
@[default_target] lean_lib DnsResponderEncodable
-- What two zones of the store share: one RRSet only for NS at a cut held on
-- both sides, nothing else at or below an inner zone's origin (RFC 2181 6;
-- RFC 4035 3.1.4.1).
@[default_target] lean_lib DnsResponderStoreShare
-- The responder's store invariant: Server::new establishes it, add_zone,
-- add_record and block keep it (RFC 1034 3.6.2; RFC 2181 5.2, 6, 10.1; RFC 6672 2.4).
@[default_target] lean_lib DnsResponderStore
-- The header-only answers to queries that decode (NOTIMP/BADVERS for other
-- OPCODEs, FORMERR for QDCOUNT above 1, FORMERR/BADVERS for no question).
@[default_target] lean_lib DnsResponderBare
-- The echoed question: names::copy, read::expand of a name in full, and the
-- first question of a query that decodes.
@[default_target] lean_lib DnsResponderEcho
-- The three replies finish sends (whole, without other addresses, header and
-- question with TC) against Dns.Truncation.
@[default_target] lean_lib DnsResponderTrunc
-- Server::finish on a staged reply: the flag word, emit through the codec's
-- encoder, the sizes against the channel.
@[default_target] lean_lib DnsResponderFinish
-- The error replies that echo the question (BADVERS, REFUSED for transfers
-- and for QCLASS 0/NONE/ANY) against AnswerServes.
@[default_target] lean_lib DnsResponderEchoed
-- Server::answer's branches put together: AnswerContracts.answer from the
-- proved branches and the two still open (lookup, undecoded) as premises.
@[default_target] lean_lib DnsResponderAnswerAll
-- Server::new refuses a stage arena that ends less than 65,600 octets before
-- the largest usize.
@[default_target] lean_lib DnsResponderNewBound
-- The replies to queries that do not decode (NOTIMP, FORMERR) against
-- AnswerServes, and Server::answer with only the lookup branch open.
@[default_target] lean_lib DnsResponderUndecoded
-- What the zone lookup (Server::follow) may change: the stage and sections
-- arenas in place, the question staged at the front kept.
@[default_target] lean_lib DnsResponderLookupFrame
-- The zone lookup's replies against AnswerServes, branch by branch.
@[default_target] lean_lib DnsResponderLookup
-- The rows the zone lookup stages stand for RRs of the zones.
@[default_target] lean_lib DnsResponderLookupBuilt
-- A complete answer of the zone lookup against AnswerServes, from what its RRs meet.
@[default_target] lean_lib DnsResponderLookupDone
-- Exact answers, CNAME chains and DNAME of a complete answer against the zone rules.
@[default_target] lean_lib DnsResponderLookupExact
-- Referrals, DS at a cut and names outside every zone: what their replies' RRs meet.
@[default_target] lean_lib DnsResponderLookupReferral
-- Wildcard and negative answers of the zone lookup against ZoneWildcardRules and NegativeSoaTtl.
@[default_target] lean_lib DnsResponderLookupNegative
-- The sender rules of a complete answer, from what its RRs carry.
@[default_target] lean_lib DnsResponderLookupSend
-- A name the zone does not hold: the closest encloser, its wildcard, or NXDOMAIN.
@[default_target] lean_lib DnsResponderLookupAbsent
-- The reply's RRSets: what the additional section's guards refuse.
@[default_target] lean_lib DnsResponderLookupRRSets
-- DoneContent from the groups of rules a complete answer meets, and the responder's runs.
@[default_target] lean_lib DnsResponderLookupContent
@[default_target] lean_lib DnsResponderLookupSets
-- The sections of a complete answer at its last name: answer only, the negative SOA, or a referral.
@[default_target] lean_lib DnsResponderLookupTail
@[default_target] lean_lib DnsResponderLookupMisc
@[default_target] lean_lib DnsResponderLookupChain
-- The absent-name rules (wildcards, NXDOMAIN) of a complete answer, on the full reply.
@[default_target] lean_lib DnsResponderLookupAbsentDone
@[default_target] lean_lib DnsResponderLookupNoDup
@[default_target] lean_lib DnsResponderLookupAa
@[default_target] lean_lib DnsResponderLookupAuth
-- The required authority of a complete answer: SOA or referral NS RRs of
-- the question's class, never beside a terminal answer (RFC 2308 3; RFC 1034
-- 4.3.2 step 3b; RFC 2181 9).
@[default_target] lean_lib DnsResponderLookupAuthWalk

@[default_target] lean_lib DnsResponderLookupMeets
@[default_target] lean_lib DnsResponderLookupAnswerNoDup

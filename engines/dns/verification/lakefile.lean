import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-dns`).
require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require protoDns from "../../../protocols/dns/verification"
require protoDomainNames from "../../../protocols/domain-names/verification"
require rfcDns from "../../../rfc/dns"

package engineDns where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib engineDnsModules where
  roots := #[
    `DnsEngineConfig,
    `DnsEngineNames,
    `DnsEngineReply,
    `DnsEngineReplyLookup,
    `DnsEngineTakeReplyRetry,
    `DnsEngineTakeReplyHeader,
    `DnsEngineTakeReplyFault,
    `DnsEngineTakeReplyRtt,
    `DnsEngineTakeReplyServer,
    `DnsEngineTakeReply,
    `DnsEngineRetry,
    `DnsEngineIdle,
    `DnsEngineCancel,
    `DnsResponderNames,
    `DnsResponderArena,
    `DnsResponderUdp,
    `DnsResponderRead,
    `DnsResponderError,
    `DnsResponderOverflow,
    `DnsQueryWire,
    `DnsResolverRun,
    `DnsResolverInv,
    `DnsResolverTick,
    `DnsResolverStep,
    `DnsResolverTop,
    `DnsResolverReplies,
    `DnsResolverLimits,
    `DnsResolverTruncation,
    `DnsResolverSlots,
    `DnsResolverLog,
    `DnsResolverLogRows,
    `DnsResolverLogInv,
    `DnsResolverLogReply,
    `DnsResolverLogTick,
    `DnsResolverLogStep,
    `DnsResolverLogCall,
    `DnsResolverLookups,
    `DnsResponderRun,
    `DnsResponderLift,
    `DnsResponderQuery,
    `DnsResponderServed,
    `DnsResponderAnswer,
    `DnsResponderEncodable,
    `DnsResponderStoreShare,
    `DnsResponderStore,
    `DnsResponderBare,
    `DnsResponderEcho,
    `DnsResponderTrunc,
    `DnsResponderFinish,
    `DnsResponderEchoed,
    `DnsResponderAnswerAll,
    `DnsResponderNewBound,
    `DnsResponderUndecoded,
    `DnsResponderLookupFrame,
    `DnsResponderLookup,
    `DnsResponderLookupBuilt,
    `DnsResponderLookupDone,
    `DnsResponderLookupExact,
    `DnsResponderLookupReferral,
    `DnsResponderLookupNegative,
    `DnsResponderLookupSend,
    `DnsResponderLookupAbsent,
    `DnsResponderLookupRRSets,
    `DnsResponderLookupContent,
    `DnsResponderLookupSets,
    `DnsResponderLookupTail,
    `DnsResponderLookupMisc,
    `DnsResponderLookupChain,
    `DnsResponderLookupAbsentDone,
    `DnsResponderLookupNoDup,
    `DnsResponderLookupAa,
    `DnsResponderLookupAuth,
    `DnsResponderLookupAuthWalk,
    `DnsResponderLookupMeets,
    `DnsResponderLookupAnswerNoDup]

-- Configuration, endpoints, port selection and retransmission timing against
-- DnsProtoSpec and DnsResolver (RFC 1035 4.2.1, 7.1, 7.2; RFC 5452 9.2; RFC 6891 6.2.3).

-- Domain name validity, case-insensitive equality and zone hierarchy against
-- DnsProtoSpec (RFC 1034 3.1; RFC 1035 2.3.3, 2.3.4, 3.1; RFC 4343 3).

-- Reply matching, truncation and EDNS0 fallback against DnsProtoSpec
-- (RFC 1035 4.1.1, 7.3; RFC 2181 9; RFC 5452 9.1; RFC 6891 6.1.3, 6.2.2, 6.2.3; RFC 7766 7).

-- Which lookup a reply answers: QR, OPCODE, ID, route, size, deadline and
-- question (RFC 1035 4.1.1, 7.3; RFC 5452 9.1; RFC 7766 7).

-- The reply step, one spec per function: the lookup rewrites, the server
-- removal, the RTT sample and the decision (RFC 1035 7.2, 7.3; RFC 2181 9;
-- RFC 6891 6.2.2).

-- Server selection, pruning, RTT sampling, port/ID freshness and work bounds
-- against DnsProtoSpec and DnsResolver (RFC 1034 5.2.3; RFC 1035 7.1-7.3;
-- RFC 1123 6.1.3.3; RFC 5452 9.2; RFC 6891 6.2.5; RFC 7766 6.2.1).

-- Idle connection closing against DnsProtoSpec (RFC 7766 6.2.3).

-- A cancelled lookup: it leaves the lookup list and its queued outputs leave
-- the output queue, the others stay in order.

-- The responder's name tests and QTYPE selection against DnsProtoSpec
-- (RFC 1035 3.2.3; RFC 6672 3.2).

-- The arenas the responder's theorems assume: `AsRef` and `AsMut` as arrays,
-- `Vec` and slices have them.

-- Where the responder sends a UDP reply, against DnsProtoSpec (RFC 2181 4.1, 4.2).

-- How the responder reads a query: the codec's reader loop (RFC 1035 4.1).

-- The responder's header-only error replies: their encoding and RCODE (RFC 1035 4.1.1, RFC 6891 6.1.3).

-- A standard query with more than one question gets FORMERR, against DnsProtoSpec (RFC 9619 4).
-- The client's query octets against DnsProtoSpec (RFC 1035 4.1, 4.1.1, 4.2.1; RFC 6891 6.1.2).
-- What a stub resolver's whole run must show, from rfc/dns rules (RFC 1034
-- 5.2.3; RFC 1035 2.3.4, 3.1, 4.1, 4.2.1; RFC 1122 3.2.1.3; RFC 5452 9.2;
-- RFC 6891 6.2.3), with witnesses.
-- The resolver's run invariant: queued outputs, lookup rows and the entropy
-- draw keep what DnsResolverRun asks.
-- The invariant through Transition.tick: expiry, service, sends, opens and
-- idle closes.
-- The invariant through every call of Dns::step and Dns::take_reply.
-- The resolver's whole-run theorem: every run from Dns::new through step and
-- take_reply is one DnsResolverRun.RunOk allows (resolver_meets_rfc).
-- RFC 5452 9.1 over every run: every UDP reply the resolver takes up matches
-- the standard query of a transmission its lookup recorded.
-- RFC 1035 7.1 over every run: every lookup's record of transmissions stays
-- within work_limit in all and retry_limit per server and transport.
-- RFC 2181 9 over every run: a truncated reply is never used; over TCP the
-- lookup ends, over UDP it ends or goes on over TCP at once.
-- The lookup table's slots: each slot named once, the live rows by list position.
-- What a run shows of each lookup, and what every state keeps of the lookups' lives.
-- What one send and one reply do to a lookup's row, for the log invariant.
-- Inv2 through the engine's functions.
-- Inv2 through the reply step.
-- Inv2 through a tick.
-- Inv2 through the caller's inputs, and the events a call shows.
-- The events each call shows, and Inv2 across calls.
-- Every lookup of every run keeps the log rules: backoff per server, time
-- order, the question per handle (RFC 1035 4.2.1, 7.2; RFC 1123 6.1.3.3).
-- The responder's runs as rfc/dns sees them, and the whole-run statement
-- (Dns.Run.ResponderRunOkOver) from per-call contracts.
-- The UDP and TCP call contracts from one answer contract (udp_reply, serve's
-- framing loop).
-- What the responder knows of a query that decodes: its OPT record and header
-- as the decoded message has them.
-- What a reply must show to serve its query (Dns.Run.ServedOk), from the
-- reply's header, sections and the full response it truncates.
-- Server::answer against AnswerServes, branch by branch.
-- Server::encodable: the stage and scratch only, and RDATA it accepts is RDATA
-- the spec decodes, written in full (RFC 1035 3.3, 4.1.4; RFC 3597 4).
-- What two zones of the store share: one RRSet only for NS at a cut held on
-- both sides, nothing else at or below an inner zone's origin (RFC 2181 6;
-- RFC 4035 3.1.4.1).
-- The responder's store invariant: Server::new establishes it, add_zone,
-- add_record and block keep it (RFC 1034 3.6.2; RFC 2181 5.2, 6, 10.1; RFC 6672 2.4).
-- The header-only answers to queries that decode (NOTIMP/BADVERS for other
-- OPCODEs, FORMERR for QDCOUNT above 1, FORMERR/BADVERS for no question).
-- The echoed question: names::copy, read::expand of a name in full, and the
-- first question of a query that decodes.
-- The three replies finish sends (whole, without other addresses, header and
-- question with TC) against Dns.Truncation.
-- Server::finish on a staged reply: the flag word, emit through the codec's
-- encoder, the sizes against the channel.
-- The error replies that echo the question (BADVERS, REFUSED for transfers
-- and for QCLASS 0/NONE/ANY) against AnswerServes.
-- Server::answer's branches put together: AnswerContracts.answer from the
-- proved branches and the two still open (lookup, undecoded) as premises.
-- Server::new refuses a stage arena that ends less than 65,600 octets before
-- the largest usize.
-- The replies to queries that do not decode (NOTIMP, FORMERR) against
-- AnswerServes, and Server::answer with only the lookup branch open.
-- What the zone lookup (Server::follow) may change: the stage and sections
-- arenas in place, the question staged at the front kept.
-- The zone lookup's replies against AnswerServes, branch by branch.
-- The rows the zone lookup stages stand for RRs of the zones.
-- A complete answer of the zone lookup against AnswerServes, from what its RRs meet.
-- Exact answers, CNAME chains and DNAME of a complete answer against the zone rules.
-- Referrals, DS at a cut and names outside every zone: what their replies' RRs meet.
-- Wildcard and negative answers of the zone lookup against ZoneWildcardRules and NegativeSoaTtl.
-- The sender rules of a complete answer, from what its RRs carry.
-- A name the zone does not hold: the closest encloser, its wildcard, or NXDOMAIN.
-- The reply's RRSets: what the additional section's guards refuse.
-- DoneContent from the groups of rules a complete answer meets, and the responder's runs.
-- The sections of a complete answer at its last name: answer only, the negative SOA, or a referral.
-- The absent-name rules (wildcards, NXDOMAIN) of a complete answer, on the full reply.
-- The required authority of a complete answer: SOA or referral NS RRs of
-- the question's class, never beside a terminal answer (RFC 2308 3; RFC 1034
-- 4.3.2 step 3b; RFC 2181 9).

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetEngineDns where
  srcDir := "generated"

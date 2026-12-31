import DnsEngine.Record.Responder.Arena

/-! # Which replies the rate limit holds back

A server that answers over UDP can be used against others: somebody asks it in the name of a victim, and the replies go to the victim. The rate
limit counts the replies to each network of clients and holds back what is too much. No RFC says how. The rules here are those that the docs of
`RateLimit` promise, as BIND's `rate-limit` has them (`LimitsReplies`):

* a network gets no more whole replies than the rate allows, as long as it keeps its account. It keeps it until as many other networks as there
  are accounts have asked since its last reply;
* a reply is held back only from a network that asked for more than the rate, whatever others ask for;
* a flood is not held against a network for ever: its debt is at most what it earns in the window that the program set;
* of the replies held back, one in every `slip` still goes out, truncated, so that a client whose name was used can ask again over TCP;
* a clock that goes back costs a network at most 5 seconds of what it earns.

A network is all the clients whose addresses begin with the same bits, as many as the program set. Time counts in whole seconds of the clock
that the program hands in.

There is no bound on the whole replies to a network that lost its account: it starts afresh. So a sender who forges the addresses of as many
networks as there are accounts, again and again, gets the full rate for one network each time.

Nor is there one after 2 ^ 64 calls, more than 500 years at one every nanosecond. The rate limit numbers its calls in a `u64`. Once the numbers
have run out, a network without an account may find no row to take, and its replies go whole.

Not said, and so open: that the server asks the rate limit at all. That is the program's part. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address Endpoint)
open responder.rate (Account Config Verdict)
open responder.rate.builder (BuildError)

set_option autoImplicit false

namespace DnsRate

deriving instance DecidableEq for responder.rate.Verdict

/-- The calls of a rate limit, on states of the type `S`. Its accounts are in a table of the type `T`, which the program gives. -/
structure Calls (T S : Type) where
  /-- The table has room for so many accounts. -/
  holds : T → Nat → Prop
  build : Config → T → Result (core.result.Result S BuildError)
  reply : S → Endpoint → U64 → Result (Verdict × S)

/-- The rate limit that runs, on a table of any kind. -/
def engine {T : Type} (ref : core.convert.AsRef T (Slice Account)) (put : core.convert.AsMut T (Slice Account)) :
    Calls T (responder.rate.RateLimit T) where
  holds table accounts := ∃ rows, ref.as_ref table = ok rows ∧ rows.length = accounts
  build settings table := responder.rate.builder.Builder.build ref put { config := settings, accounts := table }
  reply := responder.rate.RateLimit.reply ref put

/-- One call of `reply`: who was to get the reply, at which second, and what the rate limit said. -/
structure Asked where
  client : Endpoint
  second : Nat
  verdict : Verdict

/-- The program made a rate limit with these settings and so many accounts, and then made these calls, in this order. -/
inductive Run {T S : Type} (limit : Calls T S) (settings : Config) (accounts : Nat) : List Asked → S → Prop
  | new {table : T} {s : S} (room : limit.holds table accounts) (made : limit.build settings table = ok (.Ok s)) :
      Run limit settings accounts [] s
  | reply {asked : List Asked} {s s' : S} {client : Endpoint} {ms : U64} {verdict : Verdict} (before : Run limit settings accounts asked s)
      (call : limit.reply s client ms = ok (verdict, s')) : Run limit settings accounts (asked ++ [⟨client, ms.val / 1000, verdict⟩]) s'

/-- The clock never went back between these calls. -/
abbrev Forward (asked : List Asked) : Prop :=
  asked.Pairwise fun earlier later => earlier.second ≤ later.second

/-- The bits of these octets, the highest of each octet first. -/
def bitsOf (octets : List U8) : List Bool :=
  octets.flatMap fun octet => [7, 6, 5, 4, 3, 2, 1, 0].map octet.val.testBit

/-- The network of an address: whether it is one of IPv6, and its first bits, as many as the settings say for its family. -/
def networkOf (settings : Config) : Address → Bool × List Bool
  | .V4 octets => (false, (bitsOf octets.val).take settings.ipv4_prefix_bits.val)
  | .V6 octets => (true, (bitsOf octets.val).take settings.ipv6_prefix_bits.val)

/-- The first setting that is out of its range, as `build` names it. -/
def outOfRange (settings : Config) (accounts : Nat) : Option BuildError :=
  if settings.window_s.val < 1 ∨ 3600 < settings.window_s.val then some (.Window settings.window_s 1#u32 3600#u32)
  else if 10 < settings.slip.val then some (.Slip settings.slip 10#u32)
  else if 32 < settings.ipv4_prefix_bits.val then some (.Ipv4Prefix settings.ipv4_prefix_bits 32#u8)
  else if 128 < settings.ipv6_prefix_bits.val then some (.Ipv6Prefix settings.ipv6_prefix_bits 128#u8)
  else if settings.responses_per_second.val ≠ 0 ∧ accounts = 0 then some .NoAccounts
  else none

variable (settings : Config)

/-- The verdicts on the replies to one network. -/
def verdictsFor (network : Bool × List Bool) (asked : List Asked) : List Verdict :=
  (asked.filter fun one => networkOf settings one.client.address = network).map Asked.verdict

/-- How many replies one network asked for from the second `first` on. -/
def askedSince (network : Bool × List Bool) (first : Nat) (asked : List Asked) : Nat :=
  (verdictsFor settings network (asked.filter fun one => first ≤ one.second)).length

/-- How many networks asked. -/
def networksIn (asked : List Asked) : Nat :=
  (asked.map fun one => networkOf settings one.client.address).dedup.length

/-- As many replies as the rate allows a network from the second `first` to the second `last`, both included. -/
def allowed (first last : Nat) : Nat :=
  settings.responses_per_second.val * (last + 1 - first)

/-- The rules of the rate limit, for every run of calls. -/
structure LimitsReplies {T S : Type} (limit : Calls T S) : Prop where
  /-- `build` makes a rate limit if every setting is in its range, and else names the first that is not. -/
  builds {table : T} {accounts : Nat} (room : limit.holds table accounts) (settings : Config) :
    match outOfRange settings accounts with
    | none => ∃ s, limit.build settings table = ok (.Ok s)
    | some why => limit.build settings table = ok (.Err why)
  /-- Every call returns, whatever the clock says. -/
  returns {settings : Config} {accounts : Nat} {asked : List Asked} {s : S} (run : Run limit settings accounts asked s)
    (client : Endpoint) (ms : U64) : ∃ returned, limit.reply s client ms = ok returned
  /-- Take any calls that follow one another, with the clock going forward, from the second `first` to the second `last`. If a rate is set, a
  network gets no more whole replies in them than the rate allows, if it keeps its account: in any stretch of them in which it does not ask,
  fewer other networks ask than there are accounts. The run has fewer calls than the rate limit can number. -/
  bounded {settings : Config} {accounts : Nat} {asked part : List Asked} {s : S} (run : Run limit settings accounts asked s)
    (counted : asked.length < 2 ^ 64) (limited : settings.responses_per_second.val ≠ 0) (within : part <:+: asked) (forward : Forward part)
    {first last : Nat} (time : ∀ one ∈ part, first ≤ one.second ∧ one.second ≤ last) (network : Bool × List Bool)
    (kept : ∀ others, others <:+: part → (∀ one ∈ others, networkOf settings one.client.address ≠ network) →
      networksIn settings others < accounts) :
    (verdictsFor settings network part).count .Send ≤ allowed settings first last
  /-- A reply that does not go whole is held back for a reason. There is a rate, and since the second `full` the client's own network asked for
  more replies than the rate allows, this one counted. Its debt is no more than it earns in the window: from any later second on, it has asked
  for so much that the replies since, and a window's worth, are more than the rate allows. -/
  spares {settings : Config} {accounts : Nat} {asked : List Asked} {one : Asked} {s : S} (run : Run limit settings accounts (asked ++ [one]) s)
    (forward : Forward (asked ++ [one])) (held : one.verdict ≠ .Send) :
    let since first := askedSince settings (networkOf settings one.client.address) first (asked ++ [one])
    settings.responses_per_second.val ≠ 0 ∧ ∃ full ≤ one.second, allowed settings full one.second < since full ∧ ∀ first ≤ one.second, full ≤ first →
      allowed settings first one.second < since first + settings.responses_per_second.val * settings.window_s.val
  /-- After the clock went back, a network is held back no longer than the window and 5 seconds, unless it asks for more than the rate: `start`
  is any reply to it since when the clock went forward, and the calls after it are `after`. -/
  recovers {settings : Config} {accounts : Nat} {asked after : List Asked} {start one : Asked} {s : S}
    (run : Run limit settings accounts (asked ++ start :: after ++ [one]) s) (forward : Forward (start :: after ++ [one]))
    (own : networkOf settings start.client.address = networkOf settings one.client.address) (held : one.verdict ≠ .Send) :
    let since first := askedSince settings (networkOf settings one.client.address) first (start :: after ++ [one])
    settings.responses_per_second.val * (one.second - start.second) <
        since start.second + settings.responses_per_second.val * (settings.window_s.val + 5) ∨
      ∃ first ≤ one.second, start.second ≤ first ∧ allowed settings first one.second < since first
  /-- Of `slip` replies to a network that were held back in a row, exactly one went out truncated. -/
  slips {settings : Config} {accounts : Nat} {asked : List Asked} {s : S} (run : Run limit settings accounts asked s)
    {network : Bool × List Bool} {held : List Verdict} (inARow : held <:+: verdictsFor settings network asked) (none : .Send ∉ held)
    (many : held.length = settings.slip.val) (slipping : settings.slip.val ≠ 0) : held.count .Slip = 1
  /-- With a `slip` of 0 no reply goes out truncated. -/
  drops {settings : Config} {accounts : Nat} {asked : List Asked} {s : S} (run : Run limit settings accounts asked s)
    (never : settings.slip.val = 0) : ∀ one ∈ asked, one.verdict ≠ .Slip

end DnsRate

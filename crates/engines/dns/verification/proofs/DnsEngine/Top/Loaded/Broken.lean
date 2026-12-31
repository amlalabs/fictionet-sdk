import DnsEngine.Top.Loaded.Given

/-! # The reply to a message that does not decode

A client may send octets that are no DNS message, by a fault of its own or of the network. It hears what is wrong with them: "Format error -
The name server was unable to interpret the query" (RFC 1035, section 4.1.1), or that the server does not have the OPCODE (RFC 8906, section
3.1.4). `AnswersFromWhatWasLoaded` and `ErrsForAReason` are about messages that decode, so this is the statement for all others
(`SaysWhatIsWrong`). The buffer may have any length.

That such a message gets a reply if it is a query is said in `RepliesToEveryQuery`. The replies of `serve` to it are those of `answer`
(`ServesWhatItAnswers`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- `octets` are the reply that the server `p` owes to the octets `query`, which do not decode. -/
structure TellsError (p : Dns.Run.Responder) (query octets : Dns.Bytes) (reply : Dns.Message) : Prop where
  encodes : Dns.Encodes reply octets
  /-- FORMERR, or NOTIMP for an OPCODE that the server does not have. It has the ID of the query, its question if that could be read, and an OPT
  record if the query has one. -/
  error : Dns.Run.UndecodedReply p query reply
  sets : Dns.ResponseRRSetRules reply
  /-- The server vouches for nothing. -/
  unchecked : reply.header.ad = false
  /-- Every client takes 512 octets over UDP (RFC 1035, section 4.2.1). -/
  short : octets.length ≤ 512

/-- Whatever was loaded, the reply to a message that does not decode tells the error. -/
def SaysWhatIsWrong {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {s' : S} {why : Dns.DecodeError},
    RustSlice query → RustSlice out → server.answer s on query out ask = ok (.Reply length, s', out') →
    Dns.decodeLenient (wireOf query.val) = .error why →
    ∃ data reply, Serves loads data ∧ TellsError (authority data udp) (wireOf query.val) (wireOf (out'.val.take length.val)) reply

end DnsLoaded

import DnsEngine.Record.Resolver.Memory
import DnsEngine.Top.Resolver.LookupShows
import DnsEngine.Top.Resolver.Over
import DnsEngine.Top.Resolver.Sends
import DnsEngine.Top.Resolver.Settings

/-! # A program with its resolver

`Ran mem b did r`: a program built a resolver with `b` and made any public calls, in any
order. `did` lists the calls and what each gave, and `r` is the resolver after the last.
`Shows` reads such a list as the events that `SendsOk` and `LookupsOk` are about. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- The program asked with `asked` for `request`: the question, whose name `n` is one that
a `Name` can hold, and the servers that an address of this host can reach. -/
def Asks (addresses : Slice fictionet_core.addresses.Address)
    (asked : fictionet_engine_dns.Lookup) (request : Request) : Prop :=
  request.question.qname.Valid ∧
  DnsQueryWire.nameOf asked.question = Dns.Name.flat request.question.qname ∧
  request.question.qtype = DnsQueryWire.u16Fin asked.question.qtype ∧
  request.question.qclass = DnsQueryWire.u16Fin asked.question.qclass ∧
  (∀ server, server ∈ request.servers ↔ ∃ s ∈ asked.servers.val, server = epOf(s.remote) ∧
    ∃ own ∈ addresses.val, (∀ port, Dns.Endpoint.SameFamily
        epOf((⟨own, port⟩ : fictionet_core.addresses.Endpoint)) epOf(s.remote)) ∧
      ∀ wanted, s.local = some wanted → addrOf(own) = addrOf(wanted)) ∧
  request.deadline = asked.deadline.micros.val ⌈/⌉ 1000 ∧
  (request.needsEdns = true ↔ asked.edns = .Required) ∧
  request.tcpFirst = asked.tcp_first

/-- A call of the program and what it gave. `reply` has the octets of a reply that
`Message::read` took, and the message they are. A `now` that the resolver refused has
`none`. `now()` and `wake()` change nothing and are left out: `now_rfc` and `wake_rfc` say what
they answer. -/
inductive Did where
  | built (now : fictionet_core.Time)
  | step (now : fictionet_core.Time) (taken : Bool)
  | reply (now : fictionet_core.Time) (route : fictionet_engine_dns.Route) (octets : Slice U8)
      (m : Dns.Message) (taken : Option Taken)
  | above (input : Application) (answer : Answer)
  | give (output : Option Output)

/-- The call `did` takes the resolver `r` to `r'`. -/
inductive Call (mem : resolver.Memory M L S T C R D P) (r r' : resolver.Resolver M L S T C R D P) :
    Did → Prop
  | step (now : fictionet_core.Time) (taken : Bool)
      (call : resolver.Resolver.step mem r now = ok (taken, r')) : Call mem r r' (.step now taken)
  | reply (now : fictionet_core.Time) (route : fictionet_engine_dns.Route) (octets : Slice U8)
      (msg : message.Message) (m : Dns.Message) (read : ReadFrom octets msg m)
      (taken : core.result.Result Taken Refused)
      (call : resolver.Resolver.take_below mem r now route msg = ok (taken, r')) :
      Call mem r r' (.reply now route octets m
        (match taken with | .Ok taken => some taken | .Err _ => none))
  | above (input : Application) (answer : Answer)
      (call : resolver.Resolver.take_above mem r input = ok (answer, r')) :
      Call mem r r' (.above input answer)
  | give (output : Option Output) (call : resolver.Resolver.give mem r = ok (output, r')) :
      Call mem r r' (.give output)

/-- A resolver built with `b`, and any calls after that. -/
inductive Ran (mem : resolver.Memory M L S T C R D P) (b : builder.Builder A) :
    List Did → resolver.Resolver M L S T C R D P → Prop
  | built (now : fictionet_core.Time) (arenas : resolver.Arenas M L S T C R D P)
      (r : resolver.Resolver M L S T C R D P)
      (call : builder.Builder.build_in mem b now arenas = ok (.Ok r)) : Ran mem b [.built now] r
  | call (before : List Did) (did : Did) (r r' : resolver.Resolver M L S T C R D P)
      (ran : Ran mem b before r) (call : Call mem r r' did) : Ran mem b (before ++ [did]) r'

/-- What the call `take_above input` shows. An input that was not taken, and a connection
that could not be opened, show nothing. -/
def ShowsAbove (addresses : Slice fictionet_core.addresses.Address) :
    Application → Answer → List Event → Prop
  | .Lookup asked, .Consumed, seen => ∃ request, Asks addresses asked request ∧
      seen = [.asked asked.handle.val request]
  | .Cancel handle, .Consumed, seen => seen = [.cancelled handle.val]
  | .ReduceUdp handle _, .Consumed, seen => seen = [.reduced handle.val]
  | .Entropy draw, .Consumed, seen => seen = [.draw draw.id draw.port]
  | .Entropy _, .Busy, seen => seen = [.held]
  | .Connected key _ remote, .Consumed, seen => seen = [.connected key.val epOf(remote)]
  | .Closed key, .Consumed, seen => seen = [.closed key.val]
  | .Abort key, .Consumed, seen => seen = [.aborted key.val, .closed key.val]
  | _, _, seen => seen = []

/-- What `take_below` shows of a reply `m`. With `Taken::Answer` the program has the
records of the type and class it asked for, at the name it was given. -/
def ShowsBelow (run : List Event) (m : Dns.Message) : Taken → List Event → Prop
  | .Answer handle «name», seen => ∃ a request owner rs,
      run[a]? = some (.asked handle.val request) ∧ Live run handle.val a run.length ∧
      DnsResponderRun.IsName «name» owner ∧
      (∀ record, record ∈ rs ↔ record ∈ m.answer ∧ Dns.Name.Equiv record.name owner ∧
        (request.question.qclass.val = Dns.RRClass.any ∨
          record.rclass = request.question.qclass) ∧
        Dns.QuestionSelectsType request.question.qtype.val record.type.val) ∧
      seen = [.ended handle.val (some m) (.data rs)]
  | _, seen => seen = []

/-- What `give` shows. A result that says what a reply said comes from one of the replies
before it. The program is not told from which, so any may be read. -/
def ShowsGive (run : List Event) : Option Output → List Event → Prop
  | none, seen => seen = [.drained]
  | some (.Query handle route id question opt), seen =>
      seen = [.sent handle.val (wayOf route)
        ⟨id, DnsQueryWire.nameOf question, question.qtype, question.qclass, opt⟩]
  | some (.Connect handle _ remote), seen => seen = [.connect handle.val epOf(remote)]
  | some (.Close key), seen => seen = [.close key.val, .closed key.val]
  | some (.Failed handle why), seen =>
      match why with
      | .NameError | .NoData | .AliasLoop => ∃ route m octets, .received route m octets ∈ run ∧
          seen = [.ended handle.val (some m) (resultOf why)]
      | _ => seen = [.ended handle.val none (resultOf why)]

/-- `run` shows what the program did and saw. Its times are whole milliseconds: a reading of the clock
is rounded down, and the deadline of a lookup up. -/
inductive Shows (addresses : Slice fictionet_core.addresses.Address) : List Did → List Event → Prop
  | built (now : fictionet_core.Time) : Shows addresses [.built now] [.clock (now.micros.val / 1000)]
  | step (did : List Did) (run : List Event) (before : Shows addresses did run)
      (now : fictionet_core.Time) (taken : Bool) : Shows addresses (did ++ [.step now taken])
        (run ++ if taken then [.clock (now.micros.val / 1000)] else [])
  | late (did : List Did) (run : List Event) (before : Shows addresses did run)
      (now : fictionet_core.Time) (route : fictionet_engine_dns.Route) (octets : Slice U8)
      (m : Dns.Message) : Shows addresses (did ++ [.reply now route octets m none]) run
  | reply (did : List Did) (run : List Event) (before : Shows addresses did run)
      (now : fictionet_core.Time) (route : fictionet_engine_dns.Route) (octets : Slice U8)
      (m : Dns.Message) (taken : Taken) (seen : List Event) (shows : ShowsBelow run m taken seen) :
      Shows addresses (did ++ [.reply now route octets m (some taken)])
        (run ++ .clock (now.micros.val / 1000) :: .received (wayOf route) m octets.val.length :: seen)
  | above (did : List Did) (run : List Event) (before : Shows addresses did run)
      (input : Application) (answer : Answer) (seen : List Event)
      (shows : ShowsAbove addresses input answer seen) :
      Shows addresses (did ++ [.above input answer]) (run ++ seen)
  | give (did : List Did) (run : List Event) (before : Shows addresses did run)
      (output : Option Output) (seen : List Event) (shows : ShowsGive run output seen) :
      Shows addresses (did ++ [.give output]) (run ++ seen)

/-- What `b` sets, as the rules on lookups read it. -/
def settingsOf (b : builder.Builder A) (sound : SettingsOk b) : Settings where
  work := b.limits.work.val
  sends := b.sends_per_server.val
  udpWait := b.retry_least_ms.val
  udpMost := 300000
  tcpWait := b.tcp_wait_ms.val
  works := by obtain ⟨-, -, h, -⟩ := sound; exact h
  asks := by obtain ⟨-, -, -, -, -, -, -, h, -⟩ := sound; exact h
  waitsUdp := by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := sound
    exact lt_of_lt_of_le (by decide) h.1
  waitsTcp := by obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := sound; exact h

/-- The host that `b` describes: the ports it excludes, its addresses, and the largest
reply it takes over UDP. -/
def hostOf (b : builder.Builder A) : Host where
  excluded := b.excluded_ports.val.map DnsQueryWire.u16Fin
  addresses := b.addresses.val.map fun own => addrOf(own)
  receivable := b.udp_reply_bytes.val

end DnsResolver

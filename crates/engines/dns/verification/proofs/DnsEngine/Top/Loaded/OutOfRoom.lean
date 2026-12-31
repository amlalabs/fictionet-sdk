import DnsEngine.Top.Loaded.Errors

/-! # A query fails for a loop, or because there is more to say than there is room for

`ErrsForLoopOrRoom` says all that `ErrsForAReason` says (`ErrsForLoopOrRoom.for_a_reason`), and more of the queries that fail for want of room:
the server gives what the standard query asks for, and the query leads to more records than there is room for, each counted once (`OutOfRoom`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The server `p`, which holds what was loaded, has more to say to `q` than the `most` records that a reply has room for. -/
structure OutOfRoom (loads : Loads) (p : Dns.Run.Responder) (most : Nat) (on : Dns.Transport) (q : Dns.Message) : Prop where
  standard : q.header.opcode.val = Dns.Opcode.query
  /-- The query asks for nothing that the server does not give. -/
  given : ∀ qn ∈ q.question, ¬ NotGiven loads qn
  /-- The query leads to more than `most` records of the server, and no two of them are the same. -/
  leads : ∃ told, OnlyTells p q told ∧ (recordsOf told).Pairwise (¬ Dns.SameRR · ·) ∧ most < (recordsOf told).length
  /-- There is a reply that the server owes. -/
  some : ∃ owed, Owed p on q owed
  /-- Each reply that it owes has more than `most` records. For ANY over UDP two owed replies may have no record in common, as each RRset of the
  name will do. -/
  more : ∀ owed, Owed p on q owed → most < (recordsOf owed).length

/-- Whatever was loaded, a reply says REFUSED only for a query that asks for what the server does not give, and SERVFAIL only when the query leads
into a loop or there is no room for the reply. `full` is the reply before it is cut to the size that the transport takes. -/
def ErrsForLoopOrRoom {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {s' : S} {q : Dns.Message},
    RustSlice query → RustSlice out → server.answer s on query out ask = ok (.Reply length, s', out') →
    Dns.decodeLenient (wireOf query.val) = .ok q →
    ∃ data full reply, Serves loads data ∧
      Allowed (authority data udp) (transportOf on) q full reply (wireOf (out'.val.take length.val)) ∧
      (reply.rcode = Dns.Rcode.refused → ∃ qn ∈ q.question, NotGiven loads qn) ∧
      (reply.rcode = Dns.Rcode.servFail → LeadsIntoLoop (authority data udp) q ∨
        OutOfRoom loads (authority data udp) limits.reply_records.val (transportOf on) q)

theorem ErrsForLoopOrRoom.for_a_reason {S : Type} {server : Calls S} (errs : ErrsForLoopOrRoom server) : ErrsForAReason server := by
  intro _ _ _ _ given _ _ _ _ _ _ _ _ isQuery isOut run read
  obtain ⟨data, full, reply, serves, allowed, refused, fails⟩ := errs given isQuery isOut run read
  exact ⟨data, full, reply, serves, allowed, refused, fun is => (fails is).elim .loop fun room => .tooLong room.some room.more⟩

end DnsLoaded

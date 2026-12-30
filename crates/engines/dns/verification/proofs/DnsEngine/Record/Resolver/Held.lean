import DnsEngine.Effect.Resolver.Again
import DnsEngine.Effect.Resolver.Begin
import DnsEngine.Record.Resolver.Shape
import DnsEngine.Top.Resolver.Choice

/-! # One lookup in the tables

`t.held set slot` is all that the tables `t` have of the lookup at `slot`. A call changes a
few of these. The relations here say how, one for each thing that can happen to a lookup. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type}

/-- A lookup, its servers, and its queries in flight. -/
structure Held where
  row : lookup.LookupRow
  servers : List lookup.ServerRow
  attempts : List lookup.Attempt

/-- What the tables have at `slot`. -/
def Tables.held (t : Tables) (set : resolver.Settings) (slot : Usize) : Option Held :=
  (t.lookups.val[slot.val]?).map fun row =>
    ⟨row, t.serversOf set slot row, t.attemptsOf set slot row⟩

theorem Tables.Going.held {t : Tables} {set : resolver.Settings} {slot : Usize}
    {row : lookup.LookupRow} (going : t.Going slot row) :
    t.held set slot = some ⟨row, t.serversOf set slot row, t.attemptsOf set slot row⟩ := by
  rw [Tables.held, going.1]; rfl

/-- Only the lookup at `slot` is another now: `x`. -/
def OnlyAt (set : resolver.Settings) (t t' : Tables) (slot : Usize) (x : Held) : Prop :=
  t'.held set slot = some x ∧ ∀ other, other ≠ slot → t'.held set other = t.held set other

/-- `Changed` holds between what each slot had and what it has. -/
def EachSlot (held held' : Usize → Option Held) (Changed : Held → Held → Prop) : Prop :=
  ∀ slot, match held slot with
    | none => held' slot = none
    | some x => ∃ x', held' slot = some x' ∧ Changed x x'

/-- `Changed` holds between each lookup of `t` and what `t'` has in its place. -/
abbrev Each (set : resolver.Settings) (t t' : Tables) : (Held → Held → Prop) → Prop :=
  EachSlot (t.held set) (t'.held set)

/-- What no call changes. -/
structure Keeps (r r' : resolver.Resolver M L S T C R D P) (t t' : Tables) : Prop where
  opened : r'.opened = r.opened
  settings : r'.settings = r.settings
  addresses : t'.addresses = t.addresses
  ports : t'.ports = t.ports

/-- The program calls the connection `key`: it is open, or it is to be closed. -/
def HasKey (key : U64) (conn : connections.ConnectionRow) : Prop :=
  conn.link = .Open key ∨ conn.link = .Closing key

/-- No two connections have one key. -/
def Distinct (conns : List connections.ConnectionRow) : Prop :=
  ∀ (i j : Nat) one two key, conns[i]? = some one → conns[j]? = some two →
    HasKey key one → HasKey key two → i = j

/-- In place of the connection `conn` there is `new`. -/
def Puts (was now : List connections.ConnectionRow) (conn new : connections.ConnectionRow) : Prop :=
  ∃ i, was[i]? = some conn ∧ now = was.set i new

/-- What the clock at `now` makes of a connection: it is as it was, or it had until then to open
and its place is free. -/
def Timed (now : U64) (conn conn' : connections.ConnectionRow) : Prop :=
  conn' = conn ∧ (∀ deadline, conn.link = .Opening deadline → now.val < deadline.val) ∨
  conn'.link = .Free ∧ ∃ deadline, conn.link = .Opening deadline ∧ deadline.val ≤ now.val

/-- The query went out on the connection `key`. -/
def onConnection (key : U64) (a : lookup.Attempt) : Bool :=
  match a.route with
  | .Tcp own => own = key
  | .Udp _ _ => false

namespace Held

variable (now : U64) (x x' : Held)

/-- The lookup in another state. -/
def become (state : lookup.State) : Held := { x with row := { x.row with state } }

/-- At `now`, the lookup is not over. -/
def Goes : Prop := lookup.over x.row now = ok none

/-- The clock came to `now`: a lookup that is over then has ended. -/
def Aged : Prop := ∃ over, lookup.over x.row now = ok over ∧
  x' = match over with
    | none => x
    | some why => x.become (.Ended why)

/-- Its connection `key` is gone, and the queries on it with it. When the last query is one
of these, the lookup acts at once. -/
def Forgot (key : U64) : Prop := ∃ count next,
  x' = { x with
    row := { x.row with attempts := count, next }
    attempts := x.attempts.filter (!onConnection key ·) } ∧
  next = if x.attempts.getLast?.any (onConnection key) then now else x.row.next

/-- The lookup only waits longer. Over TCP it stays as it is. -/
def Later : Prop := ∃ next : U64, x.row.next.val ≤ next.val ∧ (x.row.tcp = true → next = x.row.next) ∧
  x' = { x with row := { x.row with next } }

/-- It sent the query `a` and waits `wait` for its reply. When each server that could be asked had
its turn in the round, a new round starts first. -/
def Sent (sends : U32) (a : lookup.Attempt) (wait : U64) : Prop :=
  x'.attempts = x.attempts ++ [a] ∧
  (∃ next : U64, next.val = a.sent.val + wait.val ∧
    x'.row = { x.row with
      attempts := x'.row.attempts, next, remaining := x'.row.remaining, preferred := none
      middle_size_tried := x'.row.middle_size_tried }) ∧
  x.row.remaining.val = x'.row.remaining.val + 1 ∧
  x'.servers.length = x.servers.length ∧
  ∀ k s, x.servers[k]? = some s → ∃ tried next udp tcp,
    x'.servers[k]? = some { s with tried, next, udp_sends := udp, tcp_sends := tcp } ∧
    udp.val = s.udp_sends.val + (if k = a.server.val ∧ x.row.tcp = false then 1 else 0) ∧
    (tcp.val = s.tcp_sends.val + if k = a.server.val ∧ x.row.tcp = true then 1 else 0) ∧
    (k ≠ a.server.val → tried = true → s.tried = true ∧
      ¬ ∀ s' ∈ x.servers, askable x.row.tcp sends s' = true → s'.tried = true)

/-- What the lookup does with the reply `msg` to its query `a`, at `place` among those in
flight, and what the call says of it. `found` is what the answer section says, if it was
read, and `sends` how often a server may be asked. -/
inductive Replied (sends : U32) (a : lookup.Attempt) (place : Usize) (m : Dns.Message) (msg : message.Message) :
    Taken → Held → Prop
  | overTcp (host remote : fictionet_core.addresses.Endpoint) (left : Usize)
      (preferred : Option Usize) (cut : m.header.tc = true) (route : a.route = .Udp host remote)
      (less : left.val = x.row.remaining.val - 1)
      (prefers : ∀ place, preferred = some place →
        ∃ s, x.servers[place.val]? = some s ∧ askable true sends s = true) :
      Replied sends a place m msg .Again { x with
        row := { x.row with
          attempts := 0#usize, next := now, tcp := true, remaining := left, preferred }
        attempts := [] }
  | cut (key : U64) (cut : m.header.tc = true) (route : a.route = .Tcp key) :
      Replied sends a place m msg .Ended (x.become (.Ended .Truncated))
  | noEdns (whole : m.header.tc = false) (offers : x.row.edns = true)
      (needs : x.row.mode = .Required) (refuses : m.rcode = Dns.Rcode.badVers ∨ m.opt? = none) :
      Replied sends a place m msg .Ended (x.become (.Ended .EdnsUnavailable))
  | withoutEdns (left : Usize) (servers : List lookup.ServerRow) (whole : m.header.tc = false)
      (offers : x.row.edns = true) (needs : x.row.mode ≠ .Required)
      (refuses : m.rcode = Dns.Rcode.badVers ∨
        m.opt? = none ∧ (m.rcode = Dns.Rcode.formErr ∨ m.rcode = Dns.Rcode.notImp))
      (less : left.val = x.row.remaining.val - 1)
      (same : servers.map (fun s => (s.remote, s.local, s.removed, s.udp_sends, s.tcp_sends)) =
        x.servers.map fun s => (s.remote, s.local, s.removed, s.udp_sends, s.tcp_sends)) :
      Replied sends a place m msg .Again {
        row := { x.row with
          attempts := 0#usize, next := now, edns := false, remaining := left, preferred := none }
        servers, attempts := [] }
  | fault (taken : Taken) (after : Held) (s : lookup.ServerRow) (whole : m.header.tc = false)
      (well : ¬ (x.row.edns = true ∧ (m.rcode = Dns.Rcode.badVers ∨ m.opt? = none ∧
        (m.rcode = Dns.Rcode.formErr ∨ m.rcode = Dns.Rcode.notImp ∨ x.row.mode = .Required))))
      (bad : m.rcode ≠ Dns.Rcode.noError ∧ m.rcode ≠ Dns.Rcode.nxDomain ∨
        (m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain) ∧
          message.Message.found msg x.row.question = ok .Bizarre)
      (from_ : x.servers[a.server.val]? = some s)
      (servers : after.servers = x.servers.set a.server.val { s with removed := true })
      (goes : (∀ s ∈ after.servers, s.removed = true) ∧ taken = .Ended ∧
          after.row = { x.row with state := .Ended .NoServers } ∧ after.attempts = x.attempts ∨
        (∃ s ∈ after.servers, s.removed = false) ∧ taken = .Again ∧
          ∃ left count : Usize, left.val = x.row.remaining.val - 1 ∧
            after.row = { x.row with
              attempts := count, remaining := left, preferred := none
              next := if place.val + 1 = x.row.attempts.val then now else x.row.next } ∧
            after.attempts = x.attempts.eraseIdx place.val) :
      Replied sends a place m msg taken after
  | found (taken : Taken) (after : Held) (found : message.Found) (whole : m.header.tc = false)
      (well : ¬ (x.row.edns = true ∧ (m.rcode = Dns.Rcode.badVers ∨ m.opt? = none ∧
        (m.rcode = Dns.Rcode.formErr ∨ m.rcode = Dns.Rcode.notImp ∨ x.row.mode = .Required))))
      (fine : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain)
      (tells : message.Message.found msg x.row.question = ok found)
      (goes : match found with
        | .Data «name» => taken = .Answer x.row.handle «name» ∧ after = x.become .Free
        | .NameError => taken = .Ended ∧ after = x.become (.Ended .NameError)
        | .NoData => taken = .Ended ∧ after = x.become (.Ended .NoData)
        | .Loop => taken = .Ended ∧ after = x.become (.Ended .AliasLoop)
        | .LeadsTo «name» => taken = .Again ∧ after = {
            row := { x.row with
              question := { x.row.question with «name» }, attempts := 0#usize, next := now
              tcp := x.row.tcp_first, preferred := none }
            servers := x.servers.map (renewed now), attempts := [] }
        | .Bizarre => False) : Replied sends a place m msg taken after

end Held

end DnsResolver

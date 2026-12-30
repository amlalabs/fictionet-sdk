import FictionetEngineDns
import DnsEngine.Record.Notation
import DnsEngine.Record.Responder.Arena
import DnsEngine.Effect.Names.NameBytes
import Dns.Facts.ResponderData
import Dns.Facts.Liveness

/-! # The responder's runs, as `rfc/dns` sees them

A run of the responder (`crates/engines/dns/src/responder`) starts at
a builder's `build_in` and calls its entry points in any order: a UDP query answered
by `Server::answer` on `Transport::Udp` and sent back between the endpoints
`udp::udp_reply` picks; the octets of a TCP connection served by
`stream::serve`; and the zone data added by `Server::add_zone`,
`Server::add_record` and `Server::block`.

* `dataOf`: the data a server state serves (`Dns.Run.ServedData`), read
  as `store.rs` says: a zone row is the zone with that origin whose cuts are
  the owners of its NS records below the origin that are not below another
  such owner, and its configured data is its record rows.
* `respOf`: the responder the run is judged as: the receiver profile of
  `Dns.decodeLenient` (RFC 3597 4), the interface addresses it replies from, QUERY its only
  OPCODE, no recursion, nothing it vouches for, and the UDP payload it
  offers.
* `CallServes`: the queries one call serves, as `Dns.Run.Served` records:
  a UDP query with the reply the server sent, or the whole frames a TCP
  call took, whose reply frames are the octets it wrote.
* `MeetsRfc`: for every server a builder makes and every run,
  the served queries make a `Dns.Run.ResponderRunOkOver` run, each query
  judged with the data held when it was served.
* `meets_rfc_of`: `MeetsRfc` from four contracts: the constructor
  establishes the invariant (`NewContract`), adding data keeps it
  (`StoreContract`), and a UDP call and a TCP call each keep it and the
  data, and serve their queries as `ServedOk` asks (`UdpContract`,
  `TcpContract`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsResponderRun


variable {M Z R B O S X : Type}

/-! ## The spec's view of octets, endpoints and arenas -/

/-- Translated octets as the spec's octets. -/
def wireOf (x : List U8) : Dns.Bytes := x.map (fun b => UInt8.ofBitVec b.bv)

/-- `nm` is the spec's name `n`, valid, its octets in wire form. -/
structure IsName (nm : names.Name) (n : Dns.Name) : Prop where
  valid : n.Valid
  flat : wireOf (DnsEffect.Names.nameBytes nm).val = n.flat

/-- `nm` is a valid name. -/
def NameOk (nm : names.Name) : Prop := ∃ n, IsName nm n

/-- An endpoint as the spec sees it: the address's four or sixteen octets,
and the port. -/
def epOf (e : Endpoint) : Dns.Endpoint :=
  ⟨addrOf(e.address), ⟨e.port.bv.toNat, e.port.bv.isLt⟩⟩

/-- An address as the spec sees it. -/
def addrOf (a : Address) : Dns.Bytes := addrOf(a)

/-- The interface's addresses as the spec sees them. -/
def ownOf (addresses : Slice Address) : List Dns.Bytes := addresses.val.map addrOf

open Classical in
/-- What an arena holds, read through `as_ref`. -/
noncomputable def listOf {A T : Type} (r : core.convert.AsRef A (Slice T)) (x : A) : List T :=
  if h : ∃ s, r.as_ref x = ok s then (Classical.choose h).val else []

/-- A U16 as a spec field. -/
def fin16 (x : U16) : Fin (2 ^ 16) := ⟨x.bv.toNat, x.bv.isLt⟩

/-- A U32 as a spec field. -/
def fin32 (x : U32) : Fin (2 ^ 32) := ⟨x.bv.toNat, x.bv.isLt⟩

/-- The name in line at `at_` of the octets `o`, of `len` octets. -/
def nameAt (o : Dns.Bytes) (at_ len : Nat) : Option Dns.Name :=
  match Dns.decodeName o [] (at_ + len) at_ with
  | .ok (n, _, _) => some n
  | .error _ => none

/-- A record row as the RR it holds: its owner and RDATA read from the
octets arena `o` as the spec reads them, its TYPE, CLASS and TTL. -/
def rrOf (o : Dns.Bytes) (r : responder.RecordRow) : Option Dns.RR :=
  match nameAt o r.owner.val r.owner_len.val,
    Dns.decodeRData o false [] (Dns.rdataFormat r.kind.val r.class.val) r.data.val
      (r.data.val + r.data_len.val) with
  | some n, .ok (d, _) => some {
    «name» := n,
    type := fin16 r.kind,
    rclass := fin16 r.class,
    ttlRaw := fin32 r.ttl,
    rdata := d }
  | _, _ => none

section View

variable (MI : responder.Memory M Z R B O S X)

/-- The zone rows in use. -/
noncomputable def zoneRows (s : responder.Server M Z R B O S X) : List responder.ZoneRow :=
  (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).take s.zones_len.val

/-- The record rows in use. -/
noncomputable def recordRows (s : responder.Server M Z R B O S X) : List responder.RecordRow :=
  (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).take
    s.records_len.val

/-- The octets arena. -/
noncomputable def octetsOf (s : responder.Server M Z R B O S X) : Dns.Bytes :=
  wireOf (listOf MI.coreconvertAsRefSelf_OctetsSliceU8Inst s.arenas.octets)

/-- The blocked rows in use. -/
noncomputable def blockedRows (s : responder.Server M Z R B O S X) : List responder.BlockedRow :=
  (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).take
    s.blocked_len.val

/-- The names to block. -/
noncomputable def blockedNames (s : responder.Server M Z R B O S X) : List Dns.Name :=
  (blockedRows MI s).map fun row => (nameAt (octetsOf MI s) row.name.val row.len.val).getD []

/-- The RRs of zone `z`: its record rows. -/
noncomputable def zoneRRs (s : responder.Server M Z R B O S X) (z : Nat) : List Dns.RR :=
  ((recordRows MI s).filter (fun r => r.zone.val = z)).filterMap (rrOf (octetsOf MI s))

open Classical in
/-- The cuts of a zone with origin `origin` and RRs `rs`: the owners of its
NS records strictly below the origin that are not below another such owner,
each once. -/
noncomputable def cutsOf (origin : Dns.Name) (rs : List Dns.RR) : List Dns.Name :=
  let below := (rs.filter (fun r => r.type.val = Dns.RRType.ns ∧
    Dns.Name.AtOrBelow r.name origin ∧ ¬ Dns.Name.Equiv r.name origin)).map Dns.RR.name
  let top := below.filter (fun n => ∀ m ∈ below, Dns.Name.AtOrBelow n m → Dns.Name.Equiv n m)
  top.foldl (fun acc n => if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n]) []

/-- Zone row `z` as the spec's zone with its class and configured RRs. -/
noncomputable def zoneOf (s : responder.Server M Z R B O S X) (z : Nat) (row : responder.ZoneRow) :
    Dns.Zone × Fin (2 ^ 16) × List Dns.RR :=
  let origin := (nameAt (octetsOf MI s) row.origin.val row.origin_len.val).getD []
  (⟨origin, cutsOf origin (zoneRRs MI s z)⟩, fin16 row.class, zoneRRs MI s z)

/-- The data a server state serves: every zone it holds, every RR, and the names to block. -/
noncomputable def dataOf (s : responder.Server M Z R B O S X) : Dns.Run.ServedData :=
  ⟨(zoneRows MI s).zipIdx.map (fun p => zoneOf MI s p.2 p.1),
    (recordRows MI s).filterMap (rrOf (octetsOf MI s)), blockedNames MI s⟩

end View

/-- The responder a run is judged as: it reads queries as `Dns.decodeLenient`
does (the receiver RFC 3597 4 recommends, the one `read::read` runs: its
`whole` is exactly `Dns.decodeLenient` accepting, `DnsResponderRead.read_rfc`),
replies from the interface's addresses, implements QUERY only (the
default), offers no recursion (the default), vouches for nothing, and
offers `config.udp_payload` octets over UDP. Its zones and held RRs are
each query's `dataOf`. -/
def respOf (config : responder.Config) (addresses : Slice Address) : Dns.Run.Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun a => a ∈ ownOf addresses
    addresses := ownOf addresses
    udpPayload := min config.udp_payload.val config.udp_reply_bytes.val
    minimalAnyOnUdp := true }

/-! ## Calls and runs -/

/-- One call of the responder's entry points. -/
inductive Call where
  /-- The UDP datagram `query` from `remote` to `local_`, answered into `out`
  by `Server::answer` on `Transport::Udp`; its reply goes between the
  endpoints `udp::udp_reply` picks from the interface's `addresses`. -/
  | udp (local_ remote : Endpoint) (addresses : Slice Address) (query out : Slice U8)
      (ask : responder.Ask)
  /-- The octets `stream` received on TCP connection `conn` and not yet
  taken, served by `stream::serve` into `out` with `buffer`. -/
  | tcp (conn : Nat) (stream out buffer : Slice U8) (ask : responder.Ask)
  /-- `Server::add_zone`. -/
  | addZone (zone : responder.store.Zone)
  /-- `Server::add_record`. -/
  | addRecord (zone : responder.ZoneId) (rec : records.Record)
  /-- `Server::block`. -/
  | block (nm : names.Name)

/-- What a call returned. -/
inductive Returned where
  | udp (o : responder.Outcome) (out : Slice U8) (rep : Option responder.udp.UdpReply)
  | tcp (served : responder.stream.Served) (out buffer : Slice U8)
  | zone (r : core.result.Result responder.ZoneId responder.Refusal)
  | added (r : core.result.Result Unit responder.Refusal)

/-- The call `c` from state `s` returned `a` and left the state `s'`. -/
def Called (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (c : Call) (a : Returned)
    (s' : responder.Server M Z R B O S X) : Prop :=
  match c, a with
  | .udp l r addresses query out ask, .udp o out' rep =>
      responder.resolve.Server.answer MI s .Udp query out ask = ok (o, s', out') ∧
      responder.udp.udp_reply l r addresses = ok rep
  | .tcp _ stream out buffer ask, .tcp sv out' buffer' =>
      responder.stream.serve MI s stream out buffer ask = ok (sv, s', out', buffer')
  | .addZone zone, .zone res =>
      responder.store.Server.add_zone MI s zone = ok (res, s')
  | .addRecord zone rec, .added res =>
      responder.store.Server.add_record MI s zone rec = ok (res, s')
  | .block nm, .added res =>
      responder.store.Server.block MI s nm = ok (res, s')
  | _, _ => False

/-- What a run's caller provides: the interface's addresses are `addresses`
on every UDP call, and a UDP query came to one of them or to an address of
a family the interface holds (it was delivered to this host); every buffer
holds the largest reply (a TCP frame's 65,535 octets; `out` of a TCP call
one frame more); every slice is far from the end of the address space; and
a zone's origin, a record's owner and a blocked name are valid, as every
`Name` a program can have is (`Top/Responder/Names.lean`). -/
def CallFits (addresses : Slice Address) : Call → Prop
  | .udp _ _ addrs query out _ =>
      addrs = addresses ∧
      65535 ≤ out.length ∧ out.length + 65600 ≤ Usize.max ∧ query.length + 65600 ≤ Usize.max
  | .tcp _ stream out buffer _ =>
      65537 ≤ out.length ∧ out.length + 65600 ≤ Usize.max ∧
      65535 ≤ buffer.length ∧ buffer.length + 65600 ≤ Usize.max ∧
      stream.length + 65600 ≤ Usize.max
  | .addZone zone => NameOk zone.origin
  | .addRecord _ rec => NameOk rec.owner
  | .block nm => NameOk nm

/-- The queries one call served, as the spec records them. A UDP query
answered `Reply` or `Dropped` is served once, from `remote` to `local_`,
with the reply the server sent between the endpoints `udp_reply` picked; a
query handed back as `Missing`, with a valid name, is not served yet, and
`NoRoom` does not happen (`CallFits` gives the room). A TCP call served the
whole frames of the octets it took (`Dns.deframe`; it takes whole frames only), in order, on
connection `conn` between its endpoints `conns conn` (local, remote); its
replies go back on the connection between the same endpoints, and their
frames (`Dns.tcpFrame`) are the octets it wrote; a name it stopped at as
missing is valid. -/
def CallServes (conns : Nat → Endpoint × Endpoint) : Call → Returned → List Dns.Run.Served → Prop
  | .udp l r _ query _ _, .udp o out' rep, ss =>
      match o with
      | .Missing nm => ss = [] ∧ NameOk nm
      | .NoRoom _ => False
      | .Dropped => ss = [{
        on := .udp,
        src := epOf r,
        dst := epOf l,
        query := wireOf query.val,
        reply := none,
        sessionUnavailable := false }]
      | .Reply len => ss = [{
        on := .udp,
        src := epOf r,
        dst := epOf l,
        query := wireOf query.val,
        reply := rep.map (fun u => (epOf u.local, epOf u.remote, wireOf (out'.val.take len.val))),
        sessionUnavailable := false }]
  | .tcp conn stream _ _ _, .tcp sv out' _, ss =>
      ss.map Dns.Run.Served.query = (Dns.deframe (wireOf (stream.val.take sv.consumed.val))).1 ∧
      (Dns.deframe (wireOf (stream.val.take sv.consumed.val))).2 = [] ∧
      (∀ x ∈ ss, x.on = .tcp conn ∧ x.src = epOf (conns conn).2 ∧ x.dst = epOf (conns conn).1 ∧
        x.sessionUnavailable = false) ∧
      (ss.filterMap (fun x => x.reply.map (fun r => Dns.tcpFrame r.2.2))).flatten =
        wireOf (out'.val.take sv.written.val) ∧
      ∀ nm, sv.stop = .Missing nm → NameOk nm
  | _, _, ss => ss = []

/-- The octets call `c` took from TCP connection `conn`. -/
def takenOn (conn : Nat) : Call → Returned → Dns.Bytes
  | .tcp k stream _ _ _, .tcp sv _ _ =>
      if k = conn then wireOf (stream.val.take sv.consumed.val) else []
  | _, _ => []

/-- The connections a call uses. -/
def connOf : Call → List Nat
  | .tcp k _ _ _ _ => [k]
  | _ => []

/-- The spec's run of the first `n` calls: every query served, in order, and
for each connection used, the octets taken from it. -/
def runOf (call : Nat → Call) (ans : Nat → Returned) (ss : Nat → List Dns.Run.Served)
    (n : Nat) : Dns.Run.ResponderRun :=
  ⟨((List.range n).map ss).flatten,
    (((List.range n).map (fun i => connOf (call i))).flatten.dedup).map
      (fun c => (c, ((List.range n).map (fun i => takenOn c (call i) (ans i))).flatten))⟩

/-- The data each served query of the first `n` calls was served from: the
data of the state the call that served it started from. -/
noncomputable def dataAt (d : Nat → Dns.Run.ServedData) (ss : Nat → List Dns.Run.Served) :
    Nat → Nat → Dns.Run.ServedData
  | 0, _ => d 0
  | n + 1, j =>
      if j < ((List.range n).map ss).flatten.length then dataAt d ss n j else d n

/-- The top statement: from every server a builder makes, with lawful arenas,
every run of calls that fit (`CallFits`) serves queries that
make a run `Dns.Run.ResponderRunOkOver` allows for `respOf`, each query
judged with the data of the state it was served in. -/
def MeetsRfc (MI : responder.Memory M Z R B O S X) : Prop :=
  DnsResponderArena.MemoryLawful MI →
  ∀ {A : Type} (builder : responder.builder.Builder A) (arenas : responder.Arenas M Z R B O S X)
    (s0 : responder.Server M Z R B O S X),
    responder.builder.Builder.build_in MI builder arenas = ok (.Ok s0) →
  ∀ (addresses : Slice Address) (conns : Nat → Endpoint × Endpoint)
    (st : Nat → responder.Server M Z R B O S X) (call : Nat → Call) (ans : Nat → Returned)
    (n : Nat), st 0 = s0 →
    (∀ i < n, Called MI (st i) (call i) (ans i) (st (i + 1))) →
    (∀ i < n, CallFits addresses (call i)) →
    ∃ ss : Nat → List Dns.Run.Served,
      (∀ i < n, CallServes conns (call i) (ans i) (ss i)) ∧
      Dns.Run.ResponderRunOkOver (respOf builder.config addresses)
        (dataAt (fun i => dataOf MI (st i)) ss n) (runOf call ans ss n)

/-! ## The contracts -/

/-- The run's invariant: what `build_in` establishes and every call keeps.
`Good` is the invariant the contracts are proved with; the composition below
needs only that it holds at every state and the configuration stays. -/
structure Contracts (MI : responder.Memory M Z R B O S X) where
  /-- The invariant, for the configuration the server was made with. -/
  Good : responder.Config → responder.Server M Z R B O S X → Prop
  /-- `build_in` establishes it. -/
  built : ∀ {A : Type} (builder : responder.builder.Builder A) arenas s0,
    responder.builder.Builder.build_in MI builder arenas = ok (.Ok s0) → Good builder.config s0
  /-- Adding data keeps it. -/
  store : DnsResponderArena.MemoryLawful MI → ∀ config addresses s c a s', Good config s →
    CallFits addresses c →
    (∀ l r addrs q o k, c ≠ .udp l r addrs q o k) → (∀ k st o b a', c ≠ .tcp k st o b a') →
    Called MI s c a s' → Good config s'
  /-- A UDP call keeps it and the data, and serves its query as `ServedOk`
  asks. -/
  udp : DnsResponderArena.MemoryLawful MI → ∀ config addresses s l r q out ask a s' conns,
    Good config s → CallFits addresses (.udp l r addresses q out ask) →
    Called MI s (.udp l r addresses q out ask) a s' →
    Good config s' ∧ dataOf MI s' = dataOf MI s ∧
    ∃ ss, CallServes conns (.udp l r addresses q out ask) a ss ∧
      ∀ x ∈ ss, Dns.Run.ServedOk ((respOf config addresses).withData (dataOf MI s)) x
  /-- A TCP call keeps it and the data, and serves the whole frames it took as
  `ServedOk` asks. -/
  tcp : DnsResponderArena.MemoryLawful MI → ∀ config addresses s k st out buf ask a s' conns,
    Good config s → CallFits addresses (.tcp k st out buf ask) →
    Called MI s (.tcp k st out buf ask) a s' →
    Good config s' ∧ dataOf MI s' = dataOf MI s ∧
    ∃ ss, CallServes conns (.tcp k st out buf ask) a ss ∧
      ∀ x ∈ ss, Dns.Run.ServedOk ((respOf config addresses).withData (dataOf MI s)) x

/-- The connections of the first `n` calls, each once. -/
theorem runOf_streams_nodup (call : Nat → Call) (ans : Nat → Returned)
    (ss : Nat → List Dns.Run.Served) (n : Nat) :
    ((runOf call ans ss n).streams.map Prod.fst).Nodup := by
  simp only [runOf, List.map_map]
  have : (Prod.fst ∘ fun c => (c, ((List.range n).map (fun i => takenOn c (call i) (ans i))).flatten))
      = id := rfl
  rw [this, List.map_id]
  exact List.nodup_dedup _

/-! ## Composition -/

theorem flatten_range_succ {α : Type} (f : Nat → List α) (n : Nat) :
    ((List.range (n + 1)).map f).flatten = ((List.range n).map f).flatten ++ f n := by
  simp [List.range_succ, List.flatten_append]

/-- Every state of the run satisfies the invariant. -/
theorem good_all {MI : responder.Memory M Z R B O S X} (C : Contracts MI)
    (hlaw : DnsResponderArena.MemoryLawful MI) (config : responder.Config)
    (addresses : Slice Address) (conns : Nat → Endpoint × Endpoint)
    (st : Nat → responder.Server M Z R B O S X)
    (call : Nat → Call) (ans : Nat → Returned) (n : Nat) (h0 : C.Good config (st 0))
    (hcalls : ∀ i < n, Called MI (st i) (call i) (ans i) (st (i + 1)))
    (hfits : ∀ i < n, CallFits addresses (call i)) :
    ∀ i ≤ n, C.Good config (st i) := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    have hg := ih (by omega)
    have hc := hcalls i (by omega)
    have hf := hfits i (by omega)
    generalize hci : call i = c at hc hf
    cases c with
    | udp l r addrs q out ask =>
      obtain ⟨heq, hrest⟩ := hf
      subst heq
      exact (C.udp hlaw config addrs _ l r q out ask _ _ conns hg ⟨rfl, hrest⟩ hc).1
    | tcp k stm out buf ask =>
      exact (C.tcp hlaw config addresses _ k stm out buf ask _ _ conns hg hf hc).1
    | addZone zone =>
      exact C.store hlaw config addresses _ _ _ _ hg hf (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) hc
    | addRecord z rec =>
      exact C.store hlaw config addresses _ _ _ _ hg hf (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) hc
    | block nm =>
      exact C.store hlaw config addresses _ _ _ _ hg hf (fun _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) hc

/-- What one call serves, chosen with the facts the composition needs. -/
def CallFacts (conns : Nat → Endpoint × Endpoint) (p : Dns.Run.Responder) (d : Dns.Run.ServedData)
    (c : Call) (a : Returned) (ss : List Dns.Run.Served) : Prop :=
  CallServes conns c a ss ∧ ∀ x ∈ ss, Dns.Run.ServedOk (p.withData d) x

/-- The queries a call serves on connection `conn` are the whole frames it
took from it. -/
theorem onConn_of_serves (conns : Nat → Endpoint × Endpoint) (c : Call) (a : Returned)
    (ss : List Dns.Run.Served) (h : CallServes conns c a ss) (conn : Nat) :
    (ss.filter (fun x => x.on == .tcp conn)).map Dns.Run.Served.query =
        (Dns.deframe (takenOn conn c a)).1 ∧
      (Dns.deframe (takenOn conn c a)).2 = [] := by
  have hnil : Dns.deframe [] = ([], []) := Dns.Liveness.deframe_neg (by simp)
  match c, a with
  | .udp l r _ q _ _, .udp o out' rep =>
    simp only [takenOn, hnil, and_true]
    cases o <;> simp only [CallServes] at h <;> first | subst h | obtain ⟨rfl, -⟩ := h
    all_goals simp
  | .tcp k stm _ _ _, .tcp sv out' _ =>
    obtain ⟨hq, hrest, hall, -⟩ := h
    simp only [takenOn]
    by_cases hk : k = conn
    · subst hk
      simp only [↓reduceIte]
      refine ⟨?_, hrest⟩
      rw [List.filter_eq_self.mpr (fun x hx => by simp [(hall x hx).1]), hq]
    · simp only [hk, ↓reduceIte, hnil, and_true]
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [(hall x hx).1, hk])]
      rfl
  | .addZone .., .zone _ | .addRecord .., .added _ | .block _, .added _ =>
    simp only [CallServes] at h; subst h; simp [takenOn, hnil]
  | .udp .., .tcp .. | .udp .., .zone _ | .udp .., .added _
  | .tcp .., .udp .. | .tcp .., .zone _ | .tcp .., .added _
  | .addZone .., .udp .. | .addZone .., .tcp .. | .addZone .., .added _
  | .addRecord .., .udp .. | .addRecord .., .tcp .. | .addRecord .., .zone _
  | .block _, .udp .. | .block _, .tcp .. | .block _, .zone _ =>
    simp only [CallServes] at h; subst h; simp [takenOn, hnil]

/-- A TCP query a call serves is on a connection the call uses. -/
theorem conn_of_serves (conns : Nat → Endpoint × Endpoint) (c : Call) (a : Returned)
    (ss : List Dns.Run.Served) (h : CallServes conns c a ss) :
    ∀ x ∈ ss, ∀ k, x.on = .tcp k → k ∈ connOf c := by
  intro x hx k hk
  match c, a with
  | .udp l r _ q _ _, .udp o out' rep =>
    cases o <;> simp only [CallServes] at h <;> first | subst h | obtain ⟨rfl, -⟩ := h
    all_goals simp at hx
    all_goals subst hx; cases hk
  | .tcp k' stm _ _ _, .tcp sv out' _ =>
    obtain ⟨-, -, hall, -⟩ := h
    rw [(hall x hx).1] at hk
    cases hk
    simp [connOf]
  | .addZone .., .zone _ | .addRecord .., .added _ | .block _, .added _
  | .udp .., .tcp .. | .udp .., .zone _ | .udp .., .added _
  | .tcp .., .udp .. | .tcp .., .zone _ | .tcp .., .added _
  | .addZone .., .udp .. | .addZone .., .tcp .. | .addZone .., .added _
  | .addRecord .., .udp .. | .addRecord .., .tcp .. | .addRecord .., .zone _
  | .block _, .udp .. | .block _, .tcp .. | .block _, .zone _ =>
    simp only [CallServes] at h; subst h; simp at hx

/-- The run of per-call served lists that each meet their facts meets
`ResponderRunOkOver`. -/
theorem run_ok_of_facts (conns : Nat → Endpoint × Endpoint) (p : Dns.Run.Responder)
    (d : Nat → Dns.Run.ServedData) (call : Nat → Call) (ans : Nat → Returned)
    (ss : Nat → List Dns.Run.Served) (n : Nat)
    (hf : ∀ i < n, CallFacts conns p (d i) (call i) (ans i) (ss i)) :
    Dns.Run.ResponderRunOkOver p (dataAt d ss n) (runOf call ans ss n) := by
  refine ⟨?_, ?_, runOf_streams_nodup call ans ss n, ?_⟩
  · -- every served query, with the data of its call
    induction n with
    | zero => intro j hj; simp [runOf] at hj
    | succ n ih =>
      intro j hj
      have ih' := ih (fun i hi => hf i (by omega))
      simp only [runOf, flatten_range_succ, List.length_append] at hj ih' ⊢
      by_cases hlt : j < ((List.range n).map ss).flatten.length
      · rw [List.getElem_append_left hlt]
        simp only [dataAt, hlt, ↓reduceIte]
        exact ih' j hlt
      · simp only [dataAt, hlt, ↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        exact (hf n (by omega)).2 _ (List.getElem_mem _)
  · -- the queries on each connection are the whole frames taken from it
    intro c s hcs
    simp only [runOf, List.mem_map] at hcs
    obtain ⟨c', -, hc'⟩ := hcs
    cases hc'
    unfold Dns.PipelinedQueriesHandled Dns.Run.ResponderRun.onConnection
    simp only [runOf]
    suffices h : (((List.range n).map ss).flatten.filter (fun x => x.on == .tcp c)).map
          Dns.Run.Served.query =
        (Dns.deframe ((List.range n).map (fun i => takenOn c (call i) (ans i))).flatten).1 ∧
        (Dns.deframe ((List.range n).map (fun i => takenOn c (call i) (ans i))).flatten).2 = [] by
      exact h.1
    induction n with
    | zero => simp [Dns.Liveness.deframe_neg]
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun i hi => hf i (by omega))
      obtain ⟨h1, h2⟩ := onConn_of_serves conns (call n) (ans n) (ss n) (hf n (by omega)).1 c
      rw [flatten_range_succ, flatten_range_succ, Dns.Liveness.deframe_append, ih2,
        List.nil_append, List.filter_append, List.map_append, ih1, h1, h2]
      exact ⟨rfl, rfl⟩
  · -- every TCP query is on a connection of the run
    intro s hs c hc
    simp only [runOf, List.mem_flatten, List.mem_map, List.mem_range] at hs
    obtain ⟨l, ⟨i, hi, rfl⟩, hsl⟩ := hs
    have hk := conn_of_serves conns (call i) (ans i) (ss i) (hf i hi).1 s hsl c hc
    simp only [runOf, List.map_map, List.mem_map, List.mem_dedup, List.mem_flatten,
      List.mem_range]
    exact ⟨c, ⟨_, ⟨i, hi, rfl⟩, hk⟩, rfl⟩

/-- The top theorem from the contracts. -/
theorem meets_rfc_of {MI : responder.Memory M Z R B O S X}
    (C : Contracts MI) : MeetsRfc MI := by
  intro hlaw _ builder arenas s0 hbuilt addresses conns st call ans n hst hcalls hfits
  have hgood := good_all C hlaw builder.config addresses conns st call ans n (hst ▸ C.built builder arenas s0 hbuilt)
    hcalls hfits
  have hex : ∀ i, ∃ l, i < n → CallFacts conns (respOf builder.config addresses) (dataOf MI (st i))
      (call i) (ans i) l := by
    intro i
    by_cases hi : i < n
    · have hg := hgood i (by omega)
      have hc := hcalls i hi
      have hft := hfits i hi
      generalize hci : call i = c at hc hft ⊢
      cases c with
      | udp l r addrs q out ask =>
        obtain ⟨heq, hrest⟩ := hft
        subst heq
        obtain ⟨_, _, l', _hr2⟩ := C.udp hlaw builder.config addrs _ l r q out ask _ _ conns hg
          ⟨rfl, hrest⟩ hc
        obtain ⟨h1, h2⟩ := _hr2
        exact ⟨l', fun _ => ⟨h1, h2⟩⟩
      | tcp k stm out buf ask =>
        obtain ⟨_, _, l', _hr1⟩ := C.tcp hlaw builder.config addresses _ k stm out buf ask _ _ conns hg
          hft hc
        obtain ⟨h1, h2⟩ := _hr1
        exact ⟨l', fun _ => ⟨h1, h2⟩⟩
      | addZone zone =>
        generalize ans i = a at hc ⊢
        refine ⟨[], fun _ => ⟨?_, by simp⟩⟩
        cases a <;> simp [Called] at hc
        simp [CallServes]
      | addRecord z rec =>
        generalize ans i = a at hc ⊢
        refine ⟨[], fun _ => ⟨?_, by simp⟩⟩
        cases a <;> simp [Called] at hc
        simp [CallServes]
      | block nm =>
        generalize ans i = a at hc ⊢
        refine ⟨[], fun _ => ⟨?_, by simp⟩⟩
        cases a <;> simp [Called] at hc
        simp [CallServes]
    · exact ⟨[], fun h => absurd h hi⟩
  choose ss hss using hex
  exact ⟨ss, fun i hi => (hss i hi).1,
    run_ok_of_facts conns (respOf builder.config addresses) (fun i => dataOf MI (st i)) call ans ss n
      (fun i hi => hss i hi)⟩

end DnsResponderRun

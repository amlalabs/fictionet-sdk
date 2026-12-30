import RfcFormTcpHost
import RfcFormTcp.Theorems

open Machines

namespace TcpProtoSpec

variable {Message : Type}

namespace HostForm

open Lookup

open FictionetSpec.Ip.Host in
/-- RFC 8201 §§5.2 and 5.4. Given a validated reduction and its resulting
current IP state, an ordinary TCP send on the same IPv6 path uses the new
limit. IP's path representation decides which flows share the estimate.
The transport protocol of the packet that prompted the feedback is immaterial
to this read of the path limit. -/
def Ipv6PathMtuSendOk (cfg : HostConfig) (before after : HostPaths) (now : Nat)
    (observed : PathKey) (reported : Nat) (net : Network) (trafficClass : Nat)
    (localConfig : LocalConfig) (prior : List Event) (x : Tx) : Prop :=
  match net with
  | .ipv4 .. => True
  | .ipv6 src dst =>
    let path : PathKey :=
      ⟨true, FictionetSpec.Ip.natBytes 16 src.toNat, FictionetSpec.Ip.natBytes 16 dst.toNat, trafficClass⟩
    observed.ipv6 = true → observed.destination = path.destination →
      pmtuKey cfg observed = pmtuKey cfg path →
      TooBigReceived6 cfg before now observed reported true after →
      after.estimate cfg observed < before.estimate cfg observed →
      now ≤ x.t → x.pathProbeLimit = none →
      let limit := after.sendLimit cfg path - 40
      mmsSFor localConfig prior x ≤ limit ∧ x.bytes.length + x.loc.ipOptionSize ≤ limit

/-- A receive tag reads the segment's destination and source sockets. -/
theorem TagOk.received {Message : Type} {rx : Rx} {more : RecvMore} {pair : Pair Address}
    (localPort : rx.seg.header.dstPort = pair.localSocket.port)
    (remotePort : rx.seg.header.srcPort = pair.remoteSocket.port)
    (localAddress : more.localAddress = pair.localSocket.address) :
    TagOk pair (⟨some pair, none, .entry (.received rx more)⟩ : Tagged Message) := by
  unfold TagOk Fits
  refine ⟨fun q named => (Option.some.inj named).symm, fun _ => rfl, ?_, trivial⟩
  intro lp rp la address
  simp only [Ev.ends, localPort, remotePort, localAddress, Option.some.injEq, Prod.mk.injEq] at address
  obtain ⟨rfl, rfl, rfl⟩ := address
  exact ⟨rfl, rfl, rfl⟩

theorem RecReads.ownEvents {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff) :
    log.map Tagged.ev = (cs.map fun c => c.own).flatten := by
  obtain ⟨_, _, _, _, _, events, _, _, _⟩ := reads
  exact events

/-- Read the incarnation and its tag at an existing position in the record. -/
theorem RecReads.tagAt {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff)
    {i : Nat} {tag : Tagged Message} (found : log[i]? = some tag) :
    ∃ c, incAt cs i = some c ∧ TagOk c.pair tag := by
  obtain ⟨start, linked, pairs, reopens, last, events, times, tags, valid⟩ := reads
  exact tags i tag found

theorem RecReads.linked {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff) :
    Linked none (cs.map Inc.toConn) :=
  reads.2.1

theorem RecReads.incOk {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff)
    (c : Inc Message) (member : c ∈ cs) :
    c.Ok cfgOf secret tolPpm cfg (staleOffer c) (handedOff c) := by
  obtain ⟨_, _, _, _, _, _, _, _, allOk⟩ := reads
  exact allOk c member

theorem mem_names_of_conn_mem {nm : Nat} {x : Tagged Message} {l : List (HostEv Message)}
    (h : HostEv.conn nm x ∈ l) : nm ∈ names l := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · simp [names]
    · cases e <;> simp [names, ih hr]

theorem awaitsAt_eq_of_subLog {nm : Nat} {before after : List (HostEv Message)}
    (same : subLog nm before = subLog nm after) : awaitsAt nm before = awaitsAt nm after := by
  unfold awaitsAt
  rw [same]

theorem recordAt_eq (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) :
    recordAt cs pre nm = stateOf (cs nm) (subLog nm pre).length (awaitsAt nm pre) := rfl

theorem held_eq (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) :
    held cs pre =
      ⟨(names pre).flatMap fun nm => (recordAt cs pre nm).tcbs,
        (names pre).flatMap fun nm => (recordAt cs pre nm).listening⟩ := rfl

/-- The host holds the same connections when the reading of each named record agrees. -/
theorem held_eq_of_recordAt {cs cs' : Nat → List (Inc Message)} {log : List (HostEv Message)}
    (same : ∀ nm ∈ names log, recordAt cs' log nm = recordAt cs log nm) :
    held cs' log = held cs log := by
  rw [held_eq, held_eq]
  congr 1
  · apply List.flatMap_congr
    intro nm named
    rw [same nm named]
  · apply List.flatMap_congr
    intro nm named
    rw [same nm named]

theorem tsForNewAt_eq (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat) :
    tsForNewAt cs pre nm =
      match current (cs nm) (subLog nm pre).length with
      | some (c, log) => timestampOfferNow c.agreed (entries log)
      | none => false := rfl

theorem hostHandedOffAtOffset_receipt {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message} :
    hostHandedOffAtOffset log cs nm prior c = true ↔ Nonempty (HostHandoffAtOffset log cs nm prior c) := by
  simp only [hostHandedOffAtOffset, decide_eq_true_eq]

theorem HostHandoffAtOffset.initialSyn {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm prior : Nat} {c : Inc Message}
    (receipt : HostHandoffAtOffset log cs nm prior c) : receipt.syn.seg.isInitialSyn = true := by
  have eligible := receipt.eligible
  simp only [twSynMayReopen, Bool.and_eq_true] at eligible
  obtain ⟨⟨⟨_, initial⟩, _⟩, _⟩ := eligible
  exact initial

/-- A group destination permits the host to discard a decoded segment
before any record sees it. -/
theorem evOk_ignored_group {mmsS : TcpProtoSpec.IpVersion → Nat} (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (t : Nat) (a : Arriving) (localAddress : a.s.ip.localAddress = a.destination)
    (accepted : a.Accepted) (group : a.s.facts.broadcastDestination = true) :
    EvOk mmsS cs pre (.ignored t a) :=
  ⟨localAddress, accepted, dispatch_discard_group _ _ _ group⟩

theorem HostRules.handOffsOk {mmsS : TcpProtoSpec.IpVersion → Nat} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {dropSynFin : Bool} {cookies : Option Cookie.Keyed}
    (rules : HostRules mmsS log cs dropSynFin cookies) : HandOffsOk log cs := by
  obtain ⟨_, _, _, _, _, _, handoffs, _⟩ := rules
  exact handoffs

theorem HostRules.cookieOpensOk {mmsS : TcpProtoSpec.IpVersion → Nat} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {dropSynFin : Bool} {cookies : Option Cookie.Keyed}
    (rules : HostRules mmsS log cs dropSynFin cookies) :
    CookieOpensOk (cookies.map Cookie.Keyed.tag) log cs := by
  obtain ⟨_, _, _, _, _, _, _, opens⟩ := rules
  exact opens

/-- Without a cookie tag no cookie <SYN,ACK> is sent. -/
theorem evOk_cookie_none {mmsS : TcpProtoSpec.IpVersion → Nat} (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (t : Nat) (a : Arriving) (diffserv : Nat) (reply : Segment × Bytes) (dropSynFin : Bool) :
    ¬ EvOk mmsS cs pre (.cookie t a diffserv reply) dropSynFin none := by
  rintro ⟨-, -, -, -, -, -, -, k, net, none_eq, -⟩
  cases none_eq

/-- Without a cookie tag no <ACK> is held as a cookie confirmation. -/
theorem evOk_cookieHeld_none {mmsS : TcpProtoSpec.IpVersion → Nat} (cs : Nat → List (Inc Message)) (pre : List (HostEv Message))
    (t : Nat) (a : Arriving) (dropSynFin : Bool) :
    ¬ EvOk mmsS cs pre (.cookieHeld t a) dropSynFin none := by
  rintro ⟨-, -, -, -, -, -, k, net, none_eq, -⟩
  cases none_eq

/-- Without a cookie tag no record has a rebuilt entry. -/
theorem cookieOpensOk_none_iff (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) :
    CookieOpensOk none log cs ↔
      ∀ (i nm : Nat) (x : Tagged Message) (e : Entry Message),
        log[i]? = some (HostEv.conn nm x) → x.ev ≠ Ev.rebuilt e := by
  constructor
  · rintro ⟨opens, elsewhere⟩ i nm x e at_i rebuilt
    have received_none : ∀ (j : Nat) (y : Tagged Message) (r : Rx) (m : RecvMore),
        log[j]? = some (HostEv.conn nm y) → y.ev ≠ Ev.rebuilt (.received r m) := by
      intro j y r m at_j is_rebuilt
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, none_eq, _⟩ := opens j nm y r m at_j is_rebuilt
      cases none_eq
    rcases elsewhere i nm x e at_i rebuilt with ⟨r, m, rfl⟩ | ⟨s, sm, rfl, _, x', r, m, before, is_received⟩
    · exact received_none i x r m at_i rebuilt
    · exact received_none (i - 1) x' r m before is_received
  · intro none_rebuilt
    exact ⟨fun i nm x r m at_i rebuilt => absurd rebuilt (none_rebuilt i nm x _ at_i),
      fun i nm x e at_i rebuilt => absurd rebuilt (none_rebuilt i nm x e at_i)⟩

/- RFC 9293 §3.9.2, verbatim:

  When received options are passed up to TCP from the IP layer, a TCP
  implementation MUST ignore options that it does not understand (MUST-
  50).
-/

/-- The IP options passed up on any incoming segment event of the host
(`.conn` `.received`/`.dropped`/`.reset`, `.closed`, `.listen`, `.ignored`,
or `.discarded`). -/
def HostEv.ipOptions? : HostEv Message → Option (List (Nat × Bytes))
  | .conn _ x => x.ev.ipOptions?
  | .closed _ a _ | .listen _ _ a _ | .ignored _ a => some a.s.ip.ipOptions
  | .cookie _ a _ _ | .cookieHeld _ a | .dropped _ a _ => some a.s.ip.ipOptions
  | .discarded _ _ _ s _ => some s.ip.ipOptions
  | .refused .. => none

/-- Replace the IP options on an incoming segment event of the host. -/
def HostEv.setIpOptions (opts : List (Nat × Bytes)) : HostEv Message → HostEv Message
  | .conn nm x => .conn nm { x with ev := x.ev.setIpOptions opts }
  | .closed t a r => .closed t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } r
  | .listen t nm a r => .listen t nm { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } r
  | .ignored t a => .ignored t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } }
  | .cookie t a diffserv r => .cookie t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } diffserv r
  | .cookieHeld t a =>
    .cookieHeld t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } }
  | .dropped t a why =>
    .dropped t { a with s := { a.s with ip := { a.s.ip with ipOptions := opts } } } why
  | .discarded t src dst s e => .discarded t src dst { s with ip := { s.ip with ipOptions := opts } } e
  | e => e

/-- MUST-50 safety hyperproperty on whole-host logs: changing, adding, or
removing IP options TCP does not understand on any incoming segment
(across `.conn`, `.closed`, `.listen`, `.ignored`, and `.discarded`) leaves
a host log the implementation can produce. -/
def HostIpOptionsIgnored (runs : List (HostEv Message) → Prop) : Prop :=
  ∀ log i ev old opts, runs log → log[i]? = some ev → ev.ipOptions? = some old →
    opts.filter ipOptionUnderstood = old.filter ipOptionUnderstood →
    runs (log.set i (ev.setIpOptions opts))

section Facts

variable {Secret : Type} {cfgOf : Secret → HostForm.NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- A finished log is an allowed one. -/
theorem form_finished_allowed {log : List (HostEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Finished log) :
    (form Message cfgOf secret tolPpm cfg).Allowed log := by
  obtain ⟨cs, r, -⟩ := h
  exact ⟨cs, r⟩

/-- The empty log is allowed: a host that has done nothing holds no record. -/
theorem form_allowed_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies).Allowed [] :=
  ⟨fun _ => [], ⟨fun _ h => by simp [names] at h, ⟨fun _ _ h => by simp at h,
    ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩,
    fun _ _ _ _ _ h => by simp [recordAt, stateOf, current] at h,
    fun _ _ _ _ _ _ _ _ h => by simp at h,
    fun _ h => by simp [names] at h,
    List.Pairwise.nil,
    fun _ _ _ _ h => by simp at h,
    fun _ _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩⟩⟩

/-- The empty log is finished. -/
theorem form_finished_nil {cookies : Option Cookie.Tag} :
    (form Message cfgOf secret tolPpm cfg cookies).Finished [] := by
  obtain ⟨cs, h⟩ := (form_allowed_nil :
    (form Message cfgOf secret tolPpm cfg cookies).Allowed [])
  exact ⟨cs, h, fun _ hn => by simp [names] at hn, fun _ hn => by simp [names] at hn⟩

theorem foldl_own_length_eq (cs : List (Inc Message)) (init : Nat) :
    cs.foldl (fun acc x => acc + x.own.length) init =
      init + (cs.map fun x => x.own).flatten.length := by
  induction cs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.length_append]
    rw [ih]
    omega

theorem foldl_own_length_pos_of_ended {cs : List (Inc Message)} {idx : Nat} {c : Inc Message}
    (hfirst : ∃ c0 rest, cs = c0 :: rest ∧ c0.start = .fresh ∧ c0.carried = [])
    (hlink : Linked none (cs.map Inc.toConn))
    (hget : cs[idx]? = some c) (hend : ended c.proto = true) :
    1 ≤ (cs.take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 := by
  rw [foldl_own_length_eq, Nat.zero_add]
  by_contra h0
  have hz : ((cs.take (idx + 1)).map fun x => x.own).flatten.length = 0 := by omega
  have hall_nil : ∀ x ∈ cs.take (idx + 1), x.own = [] := by
    intro x hx
    have hflat : ((cs.take (idx + 1)).map fun y => y.own).flatten = [] :=
      List.eq_nil_of_length_eq_zero hz
    have hmem : x.own ∈ (cs.take (idx + 1)).map fun y => y.own := List.mem_map_of_mem hx
    by_contra hne
    obtain ⟨a, l, hxl⟩ := List.exists_cons_of_ne_nil hne
    have : a ∈ ((cs.take (idx + 1)).map fun y => y.own).flatten :=
      List.mem_flatten.mpr ⟨x.own, hmem, by rw [hxl]; exact List.mem_cons_self⟩
    rw [hflat] at this; cases this
  obtain ⟨c0, rest, rfl, -, hcar0⟩ := hfirst
  have hc0_own : c0.own = [] := hall_nil c0 (by simp)
  have hc0_proto : c0.proto = [] := by
    unfold Conn.proto Conn.log; rw [hcar0, hc0_own]; rfl
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; rw [hc0_proto] at hend; cases hend
  | succ j =>
    cases rest with
    | nil => simp at hget
    | cons d r =>
      have h1 := hlink.1.1
      rw [show c0.toConn.proto = c0.proto from rfl, hc0_proto] at h1
      cases h1

theorem ended_nil : ended ([] : List Event) = false := rfl

theorem incAt_of_mem : ∀ (cs : List (Inc Message)) (c : Inc Message), c ∈ cs → c.own ≠ [] →
    ∃ k, k < ((cs.map fun c => c.own).flatten).length ∧ incAt cs k = some c
  | [], _, h, _ => by cases h
  | d :: rest, c, h, hne => by
    rcases List.mem_cons.mp h with rfl | hr
    · have hpos := List.length_pos_of_ne_nil hne
      refine ⟨0, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append]
        omega
      · simp [incAt, hpos]
    · obtain ⟨k, hk, hi⟩ := incAt_of_mem rest c hr hne
      refine ⟨d.own.length + k, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append]
        omega
      · simp only [incAt]
        have hn : ¬ (d.own.length + k < d.own.length) := by omega
        simp only [hn, ↓reduceIte, Nat.add_sub_cancel_left]
        exact hi

theorem incAt_lt : ∀ (cs : List (Inc Message)) (k : Nat),
    k < ((cs.map fun c => c.own).flatten).length → ∃ c, incAt cs k = some c
  | [], _, h => by simp at h
  | d :: rest, k, h => by
    simp only [incAt]
    by_cases hk : k < d.own.length
    · exact ⟨d, by simp only [hk, ↓reduceIte]⟩
    · simp only [hk, ↓reduceIte]
      apply incAt_lt rest
      simp only [List.map_cons, List.flatten_cons, List.length_append] at h
      omega

theorem incAt_mem : ∀ (cs : List (Inc Message)) (k : Nat) (c : Inc Message),
    incAt cs k = some c → c ∈ cs
  | [], _, _, h => by simp [incAt] at h
  | d :: rest, k, c, h => by
    simp only [incAt] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (incAt_mem rest _ c h)

/-- Along linked logs, every log is for the first log's pair when every
log with events of its own is. -/
theorem pairs_eq (p : Pair Address) : ∀ (cs : List (Inc Message)) (c : Inc Message),
    PairsLinked (c :: cs) → c.pair = p → (∀ d ∈ cs, d.own ≠ [] → d.pair = p) →
      ∀ d ∈ c :: cs, d.pair = p
  | [], c, _, hc, _, d, hd => by
    rw [List.mem_singleton] at hd
    rw [hd]
    exact hc
  | e :: rest, c, hl, hc, hown, d, hd => by
    have hep : e.pair = p := by
      rcases hl.1 with h | ⟨-, hne⟩
      · rw [h, hc]
      · exact hown e List.mem_cons_self hne
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hc
    · exact pairs_eq p rest e hl.2 hep
        (fun d hd hne => hown d (List.mem_cons_of_mem _ hd) hne) d hd'

theorem pairsLinked_of_eq (p : Pair Address) : ∀ (cs : List (Inc Message)),
    (∀ c ∈ cs, c.pair = p) → PairsLinked cs
  | [], _ => trivial
  | [_], _ => trivial
  | c :: d :: rest, h =>
    ⟨Or.inl (by rw [h d (by simp), h c (by simp)]),
      pairsLinked_of_eq p (d :: rest) (fun e he => h e (List.mem_cons_of_mem _ he))⟩

theorem reopens_of_inc {cfgOf : Secret → LocalConfig} {p : Pair Address} {net : Network} (hnet : network p = some net) :
    ∀ (cs : List (Inc Message)), (∀ c ∈ cs, c.pair = p) → IncReopens cfgOf secret tolPpm cs →
      Reopens cfgOf secret net tolPpm (cs.map Inc.toConn)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | b :: c :: rest, hp, h =>
    ⟨fun hs => h.1 hs net (by rw [hp b (by simp)]; exact hnet),
      reopens_of_inc hnet (c :: rest) (fun d hd => hp d (List.mem_cons_of_mem _ hd)) h.2⟩

theorem incReopens_of {cfgOf : Secret → LocalConfig} {p : Pair Address} {net : Network} (hnet : network p = some net) :
    ∀ (cs : List (Inc Message)), (∀ c ∈ cs, c.pair = p) →
      Reopens cfgOf secret net tolPpm (cs.map Inc.toConn) → IncReopens cfgOf secret tolPpm cs
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | b :: c :: rest, hp, h =>
    ⟨fun hs n hn => by
      rw [hp b (by simp), hnet] at hn
      cases hn
      exact h.1 hs,
      incReopens_of hnet (c :: rest) (fun d hd => hp d (List.mem_cons_of_mem _ hd)) h.2⟩

theorem own_flatten (cs : List (Inc Message)) :
    ((cs.map Inc.toConn).map Conn.own).flatten = (cs.map fun c => c.own).flatten := by
  rw [List.map_map]
  rfl

/-- A record's reading, with one pair `p` named by all its events, gives
the connection form's reading over `p`'s IP layer, with the same logs: all
its logs are for `p`, and its events fit `p`. -/
theorem reads_of_recReads {cfgOf : Secret → LocalConfig} {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {p : Pair Address} {net : Network} (hnet : network p = some net) (hne : tl ≠ [])
    (hp : ∀ x ∈ tl, x.pair = some p) (h : RecReads cfgOf secret tolPpm cfg tl cs) :
    (∀ c ∈ cs, c.pair = p) ∧
      Reads cfgOf secret net tolPpm cfg (tl.map Tagged.ev) (cs.map Inc.toConn) ∧
      ∀ x ∈ tl, Fits p x := by
  obtain ⟨⟨c, rest, rfl, fresh, carried⟩, linked, pl, reopens, hlast, hlog, htime, tags, oks⟩ := h
  have hlen : tl.length = (((c :: rest).map fun c => c.own).flatten).length := by
    rw [← hlog, List.length_map]
  have hown : ∀ d ∈ c :: rest, d.own ≠ [] → d.pair = p := by
    intro d hd hne'
    obtain ⟨k, hk, hi⟩ := incAt_of_mem _ d hd hne'
    have hk' : k < tl.length := by rw [hlen]; exact hk
    have hx : tl[k]? = some tl[k] := List.getElem?_eq_getElem hk'
    obtain ⟨d', hd', tok⟩ := tags k tl[k] hx
    rw [hi] at hd'
    cases hd'
    exact (tok.1 p (hp tl[k] (List.getElem_mem hk'))).symm
  have hc : c.pair = p := by
    by_cases hcn : c.own = []
    · exfalso
      cases rest with
      | nil =>
        have h0 : tl = [] := by simpa [hcn] using hlog
        exact hne h0
      | cons d rest =>
        have hend := linked.1.1
        simp only [Conn.proto, Conn.log, carried, hcn, List.append_nil] at hend
        have h0 : proj (entries ([] : List (Ev Message))) = [] := rfl
        rw [h0, ended_nil] at hend
        cases hend
    · exact hown c List.mem_cons_self hcn
  have hall := pairs_eq p rest c pl hc (fun d hd hne' => hown d (List.mem_cons_of_mem _ hd) hne')
  have hnetOf : ∀ d ∈ c :: rest, ∀ n, network d.pair = some n → n = net := by
    intro d hd n hn
    rw [hall d hd, hnet] at hn
    exact (Option.some.inj hn).symm
  refine ⟨hall, ⟨⟨c.toConn, rest.map Inc.toConn, rfl, fresh, carried⟩, linked,
    reopens_of_inc hnet _ hall reopens, ?_, ?_, htime, ?_, ?_⟩, ?_⟩
  · intro d hd hend
    rw [List.getLast?_map] at hd
    cases hl : (c :: rest).getLast? with
    | none => rw [hl] at hd; cases hd
    | some c0 =>
      rw [hl] at hd
      obtain rfl := Option.some.inj hd
      exact hlast c0 hl hend
  · rw [hlog, own_flatten]
  · intro e he
    rw [hlog] at he
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    obtain ⟨n, hn, hok, -⟩ := oks d hd
    rw [← hnetOf d hd n hn]
    exact hok e hel
  · intro c' hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨n, hn, -, htr⟩ := oks d hd
    rw [← hnetOf d hd n hn]
    exact htr
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨d, hd, tok⟩ := tags k tl[k] (List.getElem?_eq_getElem hk)
    rw [← hall d (incAt_mem _ k d hd)]
    exact tok.2.2

/-- Conversely, connection logs all for `p` that the connection form reads
over `p`'s IP layer are a record's reading, when its events name `p` and
fit it. -/
theorem recReads_of_reads {cfgOf : Secret → LocalConfig} {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {p : Pair Address} {net : Network} (hnet : network p = some net)
    (hp : ∀ x ∈ tl, x.pair = some p) (hall : ∀ c ∈ cs, c.pair = p)
    (h : Reads cfgOf secret net tolPpm cfg (tl.map Tagged.ev) (cs.map Inc.toConn))
    (fits : ∀ x ∈ tl, Fits p x) : RecReads cfgOf secret tolPpm cfg tl cs := by
  obtain ⟨⟨c, rest, hcs, fresh, carried⟩, linked, reopens, hlast, hlog, htime, okLog, traces⟩ := h
  rw [own_flatten] at hlog
  have first : ∃ c rest, cs = c :: rest ∧ c.start = .fresh ∧ c.carried = [] := by
    cases cs with
    | nil => simp at hcs
    | cons c' rest' =>
      simp only [List.map_cons, List.cons.injEq] at hcs
      obtain ⟨rfl, -⟩ := hcs
      exact ⟨c', rest', rfl, fresh, carried⟩
  refine ⟨first, linked, pairsLinked_of_eq p cs hall, incReopens_of hnet cs hall reopens, ?_, hlog,
    htime, ?_, ?_⟩
  · intro d hd hend
    exact hlast d.toConn (by rw [List.getLast?_map, hd]; rfl) hend
  · intro k x hx
    have hxm : x ∈ tl := List.mem_of_getElem? hx
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hx
    have hk' : k < ((cs.map fun c => c.own).flatten).length := by
      rw [← hlog, List.length_map]
      exact hk
    obtain ⟨d, hd⟩ := incAt_lt cs k hk'
    refine ⟨d, hd, ?_⟩
    rw [hall d (incAt_mem cs k d hd)]
    exact ⟨fun q hq => by rw [hp x hxm] at hq; exact (Option.some.inj hq).symm,
      fun _ => hp x hxm, fits x hxm⟩
  · intro d hd
    refine ⟨net, by rw [hall d hd]; exact hnet, fun e he => okLog e ?_,
      traces d.toConn (List.mem_map_of_mem hd)⟩
    rw [hlog]
    exact List.mem_flatten.mpr ⟨d.own, List.mem_map_of_mem hd, he⟩

/-- A record's events read as connection logs for one pair `p`: the
connection logs for `p` the connection form reads over `p`'s IP layer. -/
def incsOf (p : Pair Address) (cs : List (Conn Message)) : List (Inc Message) :=
  cs.map fun c => ⟨c, p⟩

theorem incsOf_toConn (p : Pair Address) (cs : List (Conn Message)) :
    (incsOf p cs).map Inc.toConn = cs := by
  unfold incsOf
  rw [List.map_map]
  exact List.map_id cs

theorem incsOf_pair (p : Pair Address) (cs : List (Conn Message)) :
    ∀ c ∈ incsOf p cs, c.pair = p := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
  rfl

/-- A record whose events all name one pair `p` is read as the connection
form reads its events over `p`'s IP layer, both ways: nothing of the
endpoint rules is left out or added, and the record adds only that its
events fit `p`. -/
theorem record_iff_form {cfgOf : Secret → LocalConfig} {tl : List (Tagged Message)} {p : Pair Address} {net : Network}
    (hnet : network p = some net) (hne : tl ≠ []) (hp : ∀ x ∈ tl, x.pair = some p) :
    (∃ cs, RecReads cfgOf secret tolPpm cfg tl cs) ↔
      (TcpProtoSpec.form Message cfgOf secret net tolPpm cfg).Allowed (tl.map Tagged.ev) ∧
        ∀ x ∈ tl, Fits p x := by
  constructor
  · rintro ⟨cs, h⟩
    obtain ⟨-, r, f⟩ := reads_of_recReads hnet hne hp h
    exact ⟨⟨_, r⟩, f⟩
  · rintro ⟨⟨cs, r⟩, f⟩
    refine ⟨incsOf p cs, recReads_of_reads hnet hp (incsOf_pair p cs) ?_ f⟩
    rw [incsOf_toConn]
    exact r

theorem incLive_iff {cfgOf : Secret → LocalConfig} {p : Pair Address} {net : Network} (hnet : network p = some net) :
    ∀ (cs : List (Inc Message)), (∀ c ∈ cs, c.pair = p) →
      (IncLive (Inc.Finished cfgOf secret tolPpm cfg) cs ↔
        AllLive (fun c => EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
          (cs.map Inc.toConn))
  | [], _ => Iff.rfl
  | c :: rest, hp => by
    have hc : Inc.Finished cfgOf secret tolPpm cfg c ↔
        EndpointFinished cfgOf secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened (cookie := c.own.any Ev.isRebuilt) := by
      constructor
      · rintro ⟨n, hn, h⟩
        rw [hp c List.mem_cons_self, hnet] at hn
        cases hn
        exact h
      · intro h
        exact ⟨net, by rw [hp c List.mem_cons_self]; exact hnet, h⟩
    have ih := incLive_iff (cfgOf := cfgOf) hnet rest (fun d hd => hp d (List.mem_cons_of_mem _ hd))
    simp only [IncLive, List.map_cons, AllLive, hc, ih]

/-- The same for finished logs. -/
theorem record_finished_iff {cfgOf : Secret → LocalConfig} {tl : List (Tagged Message)} {p : Pair Address} {net : Network}
    (hnet : network p = some net) (hne : tl ≠ []) (hp : ∀ x ∈ tl, x.pair = some p) :
    (∃ cs, RecReads cfgOf secret tolPpm cfg tl cs ∧
        (∀ c ∈ cs, AckDeadlinesOk c.agreed c.proto) ∧
        IncLive (Inc.Finished cfgOf secret tolPpm cfg) cs) ↔
      (TcpProtoSpec.form Message cfgOf secret net tolPpm cfg).Finished (tl.map Tagged.ev) ∧
        ∀ x ∈ tl, Fits p x := by
  constructor
  · rintro ⟨cs, h, hack, live⟩
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp h
    refine ⟨⟨_, r, ?_, (incLive_iff hnet cs hall).mp live⟩, f⟩
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hack d hd
  · rintro ⟨⟨cs, r, hack, live⟩, f⟩
    refine ⟨incsOf p cs, recReads_of_reads hnet hp (incsOf_pair p cs) ?_ f, ?_, ?_⟩
    · rw [incsOf_toConn]
      exact r
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact hack d hd
    · rw [incLive_iff hnet _ (incsOf_pair p cs), incsOf_toConn]
      exact live

/-! ## A host of one record -/

theorem names_conn (nm : Nat) : ∀ tl : List (Tagged Message),
    names (tl.map (HostEv.conn nm)) = tl.map fun _ => nm
  | [] => rfl
  | _ :: rest => by simp [names, names_conn nm rest]

theorem subLog_conn (nm : Nat) : ∀ tl : List (Tagged Message),
    subLog nm (tl.map (HostEv.conn nm)) = tl
  | [] => rfl
  | x :: rest => by simp [subLog, subLog_conn nm rest]

theorem mem_names_conn {nm n : Nat} {tl : List (Tagged Message)} (hne : tl ≠ []) :
    n ∈ names (tl.map (HostEv.conn nm)) ↔ n = nm := by
  rw [names_conn]
  constructor
  · intro h
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    rfl
  · rintro rfl
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil tl hne
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-! ## Nothing of the endpoint rules is lost -/

theorem subLog_ne_nil {nm : Nat} : ∀ (log : List (HostEv Message)), nm ∈ names log →
    subLog nm log ≠ []
  | [], h => by simp [names] at h
  | .conn n x :: rest, h => by
    simp only [subLog]
    by_cases hn : n = nm
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hr : nm ∈ names rest := by
        simp only [names] at h
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hn
        · exact h
      exact subLog_ne_nil rest hr
  | .closed .. :: rest, h | .listen .. :: rest, h | .ignored .. :: rest, h
  | .discarded .. :: rest, h | .refused .. :: rest, h
  | .cookie .. :: rest, h | .cookieHeld .. :: rest, h | .dropped .. :: rest, h => by
    simp only [names] at h
    simp only [subLog]
    exact subLog_ne_nil rest h

theorem pickMin_mem : ∀ (xs : List Nat) (m : Nat),
    pickMin xs = some m → m ∈ xs
  | [], _, h => by simp [pickMin] at h
  | x :: rest, m, h => by
    simp only [pickMin] at h
    cases hb : pickMin rest with
    | none =>
      rw [hb] at h; cases h; exact List.mem_cons_self
    | some best =>
      rw [hb] at h; simp only [Option.some.injEq] at h
      subst h
      by_cases hle : x ≤ best
      · simp [hle]
      · have hmin : min x best = best := Nat.min_eq_right (Nat.le_of_not_ge hle)
        rw [hmin]
        exact List.mem_cons_of_mem _ (pickMin_mem rest best hb)

theorem pickMin_le : ∀ (xs : List Nat) (m : Nat),
    pickMin xs = some m → ∀ y ∈ xs, m ≤ y
  | [], _, h, _, hy => by cases hy
  | x :: rest, m, h, y, hy => by
    simp only [pickMin] at h
    cases hb : pickMin rest with
    | none =>
      rw [hb] at h; simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact Nat.le_refl _
      · have : rest = [] := by
          cases rest with
          | nil => rfl
          | cons a b =>
            simp only [pickMin] at hb
            split at hb <;> simp at hb
        subst this; cases hyr
    | some best =>
      rw [hb] at h; simp only [Option.some.injEq] at h
      have hbest : ∀ z ∈ rest, best ≤ z := pickMin_le rest best hb
      subst h
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (hbest y hyr)

theorem pickMin_eq_some {xs : List Nat} {nm₀ : Nat}
    (hmem : nm₀ ∈ xs) (hle : ∀ nm ∈ xs, nm₀ ≤ nm) :
    pickMin xs = some nm₀ := by
  have hne : xs ≠ [] := by intro h; subst h; cases hmem
  have hex : ∃ m, pickMin xs = some m := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a rest =>
      simp only [pickMin]
      cases pickMin rest <;> simp
  obtain ⟨m, hm⟩ := hex
  have h1 : m ≤ nm₀ := pickMin_le xs m hm nm₀ hmem
  have h2 : nm₀ ≤ m := hle m (pickMin_mem xs m hm)
  rw [hm, Nat.le_antisymm h1 h2]

/-- The listener a segment goes to is a matching one. -/
theorem firstMatchingListener_mem {cs : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    {pair : Pair Address} {nm : Nat} (selected : firstMatchingListener cs pre pair = some nm) :
    nm ∈ matchingListeners cs pre pair := by
  unfold firstMatchingListener at selected
  cases bound : pickMin (boundListeners cs pre pair) with
  | none => rw [bound] at selected; exact pickMin_mem _ nm selected
  | some best =>
    rw [bound] at selected
    cases selected
    exact (List.mem_filter.mp (pickMin_mem _ _ bound)).1

/-- A member that comes before every other is the one picked, those that have the property `p` before
those that do not, and of two alike the lower. -/
theorem pickMin_filter_or_eq_some {xs : List Nat} {p : Nat → Bool} {nm : Nat} (member : nm ∈ xs)
    (first : ∀ other ∈ xs, other ≠ nm → (p nm = true ∧ p other = false) ∨ (p nm = p other ∧ nm ≤ other)) :
    (pickMin (xs.filter p)).or (pickMin xs) = some nm := by
  have least : ∀ other ∈ xs, p other = p nm → nm ≤ other := fun other inside alike => by
    by_cases same : other = nm
    · exact Nat.le_of_eq same.symm
    · rcases first other inside same with ⟨yes, no⟩ | ⟨_, le⟩
      · rw [alike, yes] at no; cases no
      · exact le
  cases bound : p nm with
  | true =>
    rw [pickMin_eq_some (List.mem_filter.mpr ⟨member, bound⟩) fun other h => ?_, Option.some_or]
    obtain ⟨inside, yes⟩ := List.mem_filter.mp h
    exact least other inside (yes.trans bound.symm)
  | false =>
    have alike : ∀ other ∈ xs, p other = false := fun other inside => by
      by_cases same : other = nm
      · exact same ▸ bound
      · rcases first other inside same with ⟨yes, _⟩ | ⟨alike, _⟩
        · rw [bound] at yes; cases yes
        · exact alike.symm.trans bound
    rw [List.filter_eq_nil_iff.mpr fun other h => by simp [alike other h], pickMin, Option.none_or]
    exact pickMin_eq_some member fun other h => least other h ((alike other h).trans bound.symm)

/-- A matching listener that comes before every other is the one selected: one
bound to the address before one bound to none, and of two alike the lower. -/
theorem firstMatchingListener_eq_some {cs : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    {pair : Pair Address} {nm : Nat} (member : nm ∈ matchingListeners cs pre pair)
    (first : ∀ other ∈ matchingListeners cs pre pair, other ≠ nm →
      (nm ∈ boundListeners cs pre pair ∧ other ∉ boundListeners cs pre pair) ∨
      ((nm ∈ boundListeners cs pre pair ↔ other ∈ boundListeners cs pre pair) ∧ nm ≤ other)) :
    firstMatchingListener cs pre pair = some nm := by
  refine pickMin_filter_or_eq_some member fun other inside apart => ?_
  simpa only [boundListeners, List.mem_filter, member, inside, true_and, Bool.not_eq_true, Bool.coe_iff_coe]
    using first other inside apart

theorem recReads_congr_staleOffer {cfgOf : Secret → LocalConfig} {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)}
    {h₀ : Inc Message → Bool}
    (hagree : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → s₁ c i = s₂ c i)
    (h : RecReads cfgOf secret tolPpm cfg tl cs s₁ h₀) :
    RecReads cfgOf secret tolPpm cfg tl cs s₂ h₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
  obtain ⟨net, hnet, hev, htr⟩ := oks c hc
  exact ⟨net, hnet, hev, htr.congr_staleOffer (hagree c hc)⟩

theorem recReads_replace_handedOff {cfgOf : Secret → LocalConfig} {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)}
    {h₁ h₂ : Inc Message → Bool}
    (hagree : ∀ c ∈ cs, h₂ c = false → h₁ c = false)
    (h : RecReads cfgOf secret tolPpm cfg tl cs s h₁) :
    RecReads cfgOf secret tolPpm cfg tl cs s h₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
  obtain ⟨net, hnet, hev, htr⟩ := oks c hc
  exact ⟨net, hnet, hev, htr.replace_isnClockDrivenOk (fun hf => htr.isnClockDrivenOk (hagree c hc hf))⟩

theorem recReads_iff_of_all_none {cfgOf : Secret → LocalConfig} {tl : List (Tagged Message)} {cs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (hnone : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → ∀ o ∈ s c i, o = none) :
    RecReads cfgOf secret tolPpm cfg tl cs s h₀ ↔
      RecReads cfgOf secret tolPpm cfg tl cs (handedOff := h₀) := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
    obtain ⟨net, hnet, hev, htr⟩ := oks c hc
    exact ⟨net, hnet, hev, (EndpointTraceUntimed.iff_of_all_none (hnone c hc)).mp htr⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, oks⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc => ?_⟩
    obtain ⟨net, hnet, hev, htr⟩ := oks c hc
    exact ⟨net, hnet, hev, (EndpointTraceUntimed.iff_of_all_none (hnone c hc)).mpr htr⟩

theorem incLive_congr_staleOffer {cfgOf : Secret → LocalConfig} {s₁ s₂ : Inc Message → Nat → List (Option Bool)}
    {h₀ : Inc Message → Bool}
    (cs : List (Inc Message))
    (hagree : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → s₁ c i = s₂ c i) :
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s₁ c) (h₀ c)) cs →
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s₂ c) (h₀ c)) cs := by
  induction cs with
  | nil => intro h; exact h
  | cons c rest ih =>
    intro ⟨hc, hrest⟩
    refine ⟨fun hns => ?_, ih (fun d hd => hagree d (List.mem_cons_of_mem _ hd)) hrest⟩
    obtain ⟨net, hnet, hfin⟩ := hc hns
    refine ⟨net, hnet, ?_⟩
    have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s₁ c) (h₀ c) (c.own.any Ev.isRebuilt)).mp hfin.1
    exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s₂ c) (h₀ c) (c.own.any Ev.isRebuilt)).mpr
      ⟨hut.1.congr_staleOffer (hagree c List.mem_cons_self), hut.2⟩, hfin.2⟩

theorem incLive_replace_handedOff {cfgOf : Secret → LocalConfig} {s : Inc Message → Nat → List (Option Bool)}
    {h₁ h₂ : Inc Message → Bool}
    (cs : List (Inc Message))
    (hagree : ∀ c ∈ cs, h₂ c = false → h₁ c = false) :
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₁ c)) cs →
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₂ c)) cs := by
  induction cs with
  | nil => intro h; exact h
  | cons c rest ih =>
    intro ⟨hc, hrest⟩
    refine ⟨fun hns => ?_, ih (fun d hd => hagree d (List.mem_cons_of_mem _ hd)) hrest⟩
    obtain ⟨net, hnet, hfin⟩ := hc hns
    refine ⟨net, hnet, ?_⟩
    have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s c) (h₁ c) (c.own.any Ev.isRebuilt)).mp hfin.1
    exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
      c.agreed (entries c.log) c.start.isReopened (s c) (h₂ c) (c.own.any Ev.isRebuilt)).mpr
      ⟨hut.1.replace_isnClockDrivenOk (fun hf => hut.1.isnClockDrivenOk (hagree c List.mem_cons_self hf)),
       hut.2⟩, hfin.2⟩

theorem incLive_iff_of_all_none {cfgOf : Secret → LocalConfig} {s : Inc Message → Nat → List (Option Bool)}
    {h₀ : Inc Message → Bool}
    (cs : List (Inc Message))
    (hnone : ∀ c ∈ cs, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
      isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true → ∀ o ∈ s c i, o = none) :
    IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₀ c)) cs ↔
      IncLive (fun c => Inc.Finished cfgOf secret tolPpm cfg c (handedOff := h₀ c)) cs := by
  induction cs with
  | nil => exact Iff.rfl
  | cons c rest ih =>
    have hc : Inc.Finished cfgOf secret tolPpm cfg c (s c) (h₀ c) ↔
        Inc.Finished cfgOf secret tolPpm cfg c (handedOff := h₀ c) := by
      unfold Inc.Finished
      constructor
      · intro ⟨net, hnet, hfin⟩
        refine ⟨net, hnet, ?_⟩
        have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (s c) (h₀ c) (c.own.any Ev.isRebuilt)).mp hfin.1
        exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (handedOff := h₀ c)
          (cookie := c.own.any Ev.isRebuilt)).mpr
          ⟨(EndpointTraceUntimed.iff_of_all_none (hnone c List.mem_cons_self)).mp hut.1,
           hut.2⟩, hfin.2⟩
      · intro ⟨net, hnet, hfin⟩
        refine ⟨net, hnet, ?_⟩
        have hut := (endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (handedOff := h₀ c)
          (cookie := c.own.any Ev.isRebuilt)).mp hfin.1
        exact ⟨(endpointTrace_iff_untimed_and_ackDeadlines cfgOf secret net tolPpm cfg
          c.agreed (entries c.log) c.start.isReopened (s c) (h₀ c) (c.own.any Ev.isRebuilt)).mpr
          ⟨(EndpointTraceUntimed.iff_of_all_none (hnone c List.mem_cons_self)).mpr hut.1,
           hut.2⟩, hfin.2⟩
    have ihr := ih (fun d hd => hnone d (List.mem_cons_of_mem _ hd))
    simp only [IncLive, hc, ihr]

namespace PrivateHelpers
theorem receiveArrival_none_isSome_isSyn {a : Agreed} {p : List Event} {r : Rx}
    {st : ReceiveState} (h : receiveArrival a p none r = some st) :
    r.taken = true := by
  unfold receiveArrival at h
  cases ht : r.taken
  · simp [ht] at h
  · rfl
end PrivateHelpers
open PrivateHelpers

namespace PrivateHelpers
theorem rxs_append' (p q : List Event) : rxs (p ++ q) = rxs p ++ rxs q := by
  simp [rxs, List.filterMap_append]

theorem find?_append_isSome' {α : Type} (f : α → Bool) :
    ∀ (p q : List α), (p.find? f).isSome = true → ((p ++ q).find? f).isSome = true
  | [], _, h => by simp at h
  | x :: rest, q, h => by
    simp only [List.cons_append, List.find?] at h ⊢
    cases hx : f x
    · simp only [hx] at h ⊢
      exact find?_append_isSome' f rest q h
    · rfl
end PrivateHelpers

end Facts

end HostForm

end TcpProtoSpec

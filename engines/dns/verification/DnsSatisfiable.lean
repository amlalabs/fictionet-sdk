import DnsEngineSpec
import DnsCapacity

/-!
# Every DNS obligation at once

A plain Lean model of a DNS engine and its host that meets every field of
`DnsEngine.Interface.Obligations` together (`model_obligations`), with the
spec's own definitions, for every admitted configuration and every input the
layers below can supply:

* `codec`: the protocol spec's `Dns.Interface.Obligations` with the receiver
  profile the engine assumes (decode, encode, respond, frame, deframe);
* `start`: the spec's `Initial` state;
* `refines`: every step on an `InputBelow` input is a spec `Transition`. The
  transition relation carries the engine's progress rules (the mandatory
  scheduling pass `Service`, `AnswerAll`, expiry in `advance`), its capacity
  rule (`Config.maxPending` with the SERVFAIL refusal `Receive.busy`) and its
  closing rules (`loseConnection`, `closeIdle`);
* `deliver`, `read`: the host's reader and TCP stream reader;
* `writeSound`, `writeComplete`: the host's writer.

The model engine keeps its configuration and takes, at each step, a
transition the relation allows; `transition_total` shows one exists. The
host decodes with the spec's decoder and writes what `Writes` allows.

The runs below show the obligations are not met vacuously. They use one
admitted configuration (`modelConfig`: a listener, a source, both unicast
addresses, room for one held server question) and one valid zone. Each run
is stated for every engine and host that meet the obligations, so the
obligations force these outputs, and `model_witness` collects them for the
model.
* `serverRun`: a UDP query for a record in a loaded zone is held, answered
  on the next tick and drained as a response that carries the record with
  AA set. `server_write`: the host writes octets for it, and every write is
  an encoded response to the query within 512 octets that carries the record
  unless TC is set.
* `clientRun`: a lookup takes the next entropy draw, is sent on the next
  tick as a UDP query with the draw's ID and port, and the server's reply
  finishes it with the record. `client_write`: the host writes the query.
* `capacityRun`: with `maxPending` 1, a second pipelined TCP query is
  refused with SERVFAIL.
* `closeRun`, `idleRun`: connection loss drops the connection and its held
  question; an idle server connection is closed by the tick.
* `deliver_query`, `deliver_cut`, `read_stream`: the reader hands over a
  decoded query, a malformed one with its header and no invented OPT, and a
  TCP stream as one message per frame plus a partial read.
* `codec_works`: the codec decodes, encodes, packetizes, frames and
  deframes.
* `expiryRun`, `expiry_write`: a held question whose hold deadline passes
  before a tick answers it gets SERVFAIL from `expireAsked`.
* `busy_write`: the capacity refusal is written as one TCP frame.
* `notImpRun`: an OPCODE 2 request gets NOTIMP, which the host writes.
* `timeoutRun`, `retryRun`, `exhaustRun`: a sent lookup times out at its
  deadline, is sent again with the next draw once its retry delay passes,
  and, with one unit of work, ends `exhausted`.
* `tcRun`, `tcp_query_write`: a TC reply moves the lookup to TCP: connect,
  send on the confirmed connection as one frame, finish from the reply.
* `malformedRun`: octets with an OPT record that fail to decode are
  delivered as the recovered failure and answered with a FORMERR that is a
  `Dns.FormErrReply`, which the host writes.
* `protocol_rules`: the forced answers meet the protocol spec's rules the
  obligations do not bind: `Dns.AaOnlyForServedZones`,
  `Dns.ZoneAnswerComplete`, `Dns.RecursionResponseRules`,
  `Dns.NotImpResponse` and `Dns.FormErrReply`.
-/

namespace DnsEngine.Satisfiable

open Dns (Bytes Label Name Header RData Question RR Opt AdditionalRecord Message Endpoint)
open DnsEngine.Interface

/-! ## The model -/

/-- One step of the model engine: a transition the relation allows from `s`
on `i`, or no change when none does (which `transition_total` rules out on
every reachable state and supplied input). -/
noncomputable def modelStep (cfg : Config) (s : State) (i : Input) : Option Output × State := by
  classical
  exact if h : ∃ p : Option Output × State, Transition cfg s i p.1 p.2 then h.choose else (none, s)

theorem modelStep_transition {cfg : Config} (hc : Admitted cfg) {s : State}
    (hs : AskedConnected s) {i : Input} (hi : InputBelow cfg s i) :
    Transition cfg s i (modelStep cfg s i).1 (modelStep cfg s i).2 := by
  obtain ⟨o, t, ht⟩ := transition_total hc hs hi
  have hex : ∃ p : Option Output × State, Transition cfg s i p.1 p.2 := ⟨(o, t), ht⟩
  simp only [modelStep, dite_eq_left hex]
  exact hex.choose_spec

/-- The model engine: its configuration and the spec state. -/
noncomputable def modelEngine : Engine (Config × State) where
  start cfg := (cfg, {})
  step st i := let p := modelStep st.1 st.2 i; (p.1, st.1, p.2)
  view := Prod.snd

theorem modelEngine_reachable {cfg : Config} (hc : Admitted cfg)
    {st : Config × State} (hr : modelEngine.Reachable cfg st) :
    st.1 = cfg ∧ AskedConnected st.2 := by
  induction hr with
  | start => exact ⟨rfl, by intro a ha; cases ha⟩
  | step st i _ hi ih =>
    obtain ⟨heq, hinv⟩ := ih
    refine ⟨heq, ?_⟩
    change AskedConnected (modelStep st.1 st.2 i).2
    change InputBelow cfg st.2 i at hi
    rw [← heq] at hi
    exact transition_askedConnected (modelStep_transition (heq ▸ hc) hinv hi) hinv

/-- The model codec: the protocol spec's decoder and deframer, the frame
`Dns.Interface.frameOf`, and encodings and packetizations that `Dns.Encodes`
and `Dns.Truncation` allow. -/
noncomputable def modelCodec : Dns.Interface.Codec := by
  classical
  exact ⟨Dns.decodeWith receiverProfile,
    fun m => if h : ∃ b, Dns.Encodes m b then some h.choose else none,
    fun limit q full => if h : ∃ p : Message × Bytes, ∃ fb, Dns.Truncation limit q full fb p.1 p.2
      then some h.choose else none,
    Dns.Interface.frameOf, Dns.deframe⟩

theorem modelCodec_obligations : Dns.Interface.Obligations receiverProfile modelCodec := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; rfl
  · intro m b hb
    simp only [modelCodec] at hb
    split at hb
    · cases hb; rename_i h; exact h.choose_spec
    · cases hb
  · intro m hm
    simp [modelCodec, hm]
  · intro limit q full sent rb hr
    simp only [modelCodec] at hr
    split at hr
    · rename_i h
      have spec := h.choose_spec
      rw [Option.some.inj hr] at spec
      exact spec
    · cases hr
  · intro limit q full ⟨fb, sent, rb, ht⟩
    have : ∃ p : Message × Bytes, ∃ fb, Dns.Truncation limit q full fb p.1 p.2 :=
      ⟨(sent, rb), fb, ht⟩
    simp only [modelCodec, dite_eq_left this, Option.isSome_some]
  · intro b; rfl
  · intro s; rfl

/-- The model reader: the decoded message with its octet count, or the
failure with what the codec recovers (the header when 12 octets arrived,
the received questions and the OPT evidence). -/
def modelDeliver (route : Route) (b : Bytes) : Input :=
  match Dns.decodeWith receiverProfile b with
  | .ok m => .message route m b.length
  | .error _ => .malformed route
      ⟨if 12 ≤ b.length then some (Dns.decodeHeader b) else none,
        (Dns.receivedQuestions b).getD [],
        decide (1 ≤ (Dns.optScan receiverProfile b).count),
        Dns.Interface.recoveredOpt receiverProfile b⟩

theorem modelDeliver_delivers (route : Route) (b : Bytes) :
    Delivers route b (modelDeliver route b) := by
  unfold modelDeliver
  cases hd : Dns.decodeWith receiverProfile b with
  | ok m => exact ⟨rfl, hd, rfl⟩
  | error e =>
    refine ⟨rfl, ⟨e, hd⟩, rfl, rfl, ?_, ?_, rfl⟩
    · intro hc
      simp [hc]
    · intro hc _
      simp [hc]

/-- One reserved TCP poll consumes one complete frame; its suffix remains
with the provider for another poll after capacity has been checked. -/
def modelRead (key slots : Nat) (s : Bytes) : List Input × Bytes :=
  streamRead modelDeliver key slots s

/-- The model writer: octets `Writes` allows, whenever there are any, on the
output's own route. -/
noncomputable def modelWrite (o : Output) : Option (Route × Bytes) := by
  classical
  exact match o.wire? with
    | some r => if h : ∃ out, Writes o out then some (r, h.choose) else none
    | none => none

noncomputable def modelHost : Host :=
  ⟨modelCodec, fun zs => @decide (Provisioned zs) (Classical.propDecidable _),
    modelDeliver, modelRead, modelWrite⟩

/-- Every field of the engine spec's obligations, met at once by the model
engine and host. -/
theorem model_obligations : Obligations modelEngine modelHost := by
  classical
  refine ⟨modelCodec_obligations, ?_, ?_, ?_, modelDeliver_delivers, ?_, ?_, ?_⟩
  · intro zs; exact decide_eq_true_iff
  · intro cfg hc
    exact ⟨hc.1, rfl⟩
  · intro cfg hc st i hr hi
    obtain ⟨heq, hinv⟩ := modelEngine_reachable hc hr
    change Transition cfg st.2 i (modelStep st.1 st.2 i).1 (modelStep st.1 st.2 i).2
    rw [heq]
    exact modelStep_transition hc hinv hi
  · exact streamRead_sound modelDeliver_delivers
  · intro o w hw
    change modelWrite o = some w at hw
    simp only [modelWrite] at hw
    split at hw
    · rename_i r hr
      split at hw
      · cases hw
        rename_i h
        exact ⟨hr, h.choose_spec⟩
      · cases hw
    · cases hw
  · intro o ho
    change (modelWrite o).isSome
    obtain ⟨r, hr⟩ := writes_wire ho.choose_spec
    simp [modelWrite, hr, ho]


/-! ## A configuration, a zone and their checks -/

instance (e : Endpoint) : Decidable (Endpoint.Valid e) := by
  unfold Endpoint.Valid; infer_instance

instance (n : Name) : Decidable (Dns.Name.Valid n) := by
  unfold Dns.Name.Valid Dns.Label.Valid; infer_instance

/-- The host's address, where the server listens. -/
def serverAddr : Bytes := [192, 0, 2, 53]
/-- The host's address the stub resolver queries from. -/
def clientAddr : Bytes := [192, 0, 2, 1]
/-- The server's listener: port 53 (RFC 1035 section 4.2). -/
def listener : Endpoint := ⟨serverAddr, 53⟩
/-- The stub's bound source endpoint. -/
def source : Endpoint := ⟨clientAddr, 40000⟩
/-- A client of the server. -/
def peer : Endpoint := ⟨[192, 0, 2, 7], 50000⟩
/-- The recursive server the stub asks. -/
def upstream : Endpoint := ⟨[192, 0, 2, 99], 53⟩

/-- Both roles at once: a listener, a source and their unicast addresses,
with room for one held server question (`maxPending`). -/
def modelConfig : Config :=
  { maxPending := 1, maxPendingPositive := by decide,
    maxQueued := 2, maxQueuedPositive := by decide,
    listeners := [listener], sources := [source],
    unicastAddresses := [serverAddr, clientAddr] }

theorem modelConfig_admitted : Admitted modelConfig := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro _
    exact ⟨listener, List.mem_singleton.mpr rfl, rfl⟩
  · intro e he
    simp only [modelConfig, List.mem_singleton] at he
    subst he
    decide
  · intro e he
    simp only [modelConfig, List.mem_singleton] at he
    subst he
    decide
  · intro l hl
    simp only [modelConfig, List.mem_singleton] at hl
    subst hl
    exact Or.inl (by decide)

/-- `ex`, its name server `ns.ex` and the host `www.ex`. -/
def ex : Name := [[101, 120]]
def nsName : Name := [[110, 115], [101, 120]]
def www : Name := [[119, 119, 119], [101, 120]]
def soaRecord : RR := ⟨ex, 6, 1, 3600, .soa nsName nsName 1 7200 900 1209600 300⟩
def nsRecord : RR := ⟨ex, 2, 1, 3600, .ns nsName⟩
def nsAddress : RR := ⟨nsName, 1, 1, 3600, .a 3221226037⟩
/-- `www.ex` A 192.0.2.80. -/
def wwwAddress : RR := ⟨www, 1, 1, 300, .a 3221226064⟩
def zone : Zone := ⟨ex, 1, nsName, [soaRecord, nsRecord, nsAddress, wwwAddress]⟩

theorem zones_valid : ZonesValid [zone] := by
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    refine ⟨by decide, by decide, by decide, ⟨nsRecord, by decide, by decide, by decide⟩,
      ⟨soaRecord, by decide, by decide, nsName, nsName, 1, 7200, 900, 1209600, 300, rfl, by decide⟩,
      ?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro r hr
      simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, rfl, by decide, by decide, by decide,
          (fun h _ => absurd h (by decide)), by decide +kernel⟩
    · intro r hr h5
      simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact absurd h5 (by decide)
    · intro r hr ht
      simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact absurd ht (by decide)
  · decide +kernel

/-- The zone answers `www.ex` A IN authoritatively with its address. -/
theorem www_plan : authorityPlan [zone] modelConfig.workLimit ⟨www, 1, 1⟩ =
    ⟨true, 0, [wwwAddress], []⟩ := by decide

/-! ## What the transition relation allows on the inputs of the runs

Each lemma names the only transitions the relation has from a state of the
given shape on one input. -/

theorem listening_touch (cfg : Config) (s : State) (r r' : Route) :
    listening cfg (touch s r) r' = listening cfg s r' := by
  cases r with
  | udp => rfl
  | tcp c =>
    cases r' with
    | udp => rfl
    | tcp k =>
      simp only [listening, touch, List.any_map]
      congr 1
      funext x
      simp only [Function.comp]
      split <;> rfl

theorem serverRoute_tcp {cfg : Config} {c : Nat} {x : Route}
    (h : ServerRoute cfg (.tcp c) x) : x = .tcp c := by
  cases x with
  | tcp d => exact congrArg Route.tcp h.symm
  | udp => exact h.elim

theorem serverRoute_udp {cfg : Config} {l r : Endpoint} (hl : l.addr ∈ cfg.unicastAddresses)
    {x : Route} (h : ServerRoute cfg (.udp l r) x) : x = .udp l r := by
  cases x with
  | tcp => exact h.elim
  | udp src dst =>
    obtain ⟨rfl, _, hsrc⟩ := h
    rcases hsrc with ⟨rfl, _⟩ | ⟨hn, _⟩
    · rfl
    · exact absurd hl hn

theorem replyMatches_qr {s : State} {r : Route} {m : Message} {p : Pending} {size : Nat}
    (h : ReplyMatches s r m p size) : m.header.qr = true := by
  obtain ⟨_, _, _, a, _, hm, _⟩ := h
  exact hm.2.2.1

theorem tick_inv {cfg : Config} {s : State} {e : Nat} {o : Option Output} {t : State}
    (h : Transition cfg s (.tick e) o t) :
    o = none ∧ ∃ mid final, Service cfg (advance cfg s e).lookups (advance cfg s e) mid ∧
      AnswerAll cfg mid final ∧ t = closeIdle cfg final := by
  cases h with
  | tick =>
    rename_i mid final ha hs
    exact ⟨rfl, mid, final, hs, ha, rfl⟩

theorem service_nil_inv {cfg : Config} {s t : State} (h : Service cfg [] s t) : t = s := by
  cases h
  rfl

theorem service_one_inv {cfg : Config} {p : Pending} {s t : State}
    (h : Service cfg [p] s t) : ServiceOne cfg p s t := by
  cases h with
  | cons =>
    rename_i h1 h2
    cases h2
    exact h1

theorem answerAll_nil_inv {cfg : Config} {s t : State} (hs : s.asked = [])
    (h : AnswerAll cfg s t) : t = s := by
  cases h with
  | done => rfl
  | answer =>
    rename_i a ha _ _ _
    rw [hs] at ha
    cases ha

theorem answerAll_one_inv {cfg : Config} {s t : State} {a : Asked} (hs : s.asked = [a])
    (h : AnswerAll cfg s t) : t = touch (answerQuestion cfg s a) a.route := by
  cases h with
  | done =>
    rename_i hn
    rw [hs] at hn
    cases hn
  | answer =>
    rename_i a' ha' _ _ rest
    rw [hs, List.mem_singleton] at ha'
    subst ha'
    refine answerAll_nil_inv ?_ rest
    simp [touch_asked, answerQuestion, enqueue, hs]

theorem drain_inv {cfg : Config} {s : State} {x : Output} {rest : List Output}
    (hs : s.output = x :: rest) {o : Option Output} {t : State}
    (h : Transition cfg s .drain o t) : o = some x ∧ t = { s with output := rest } := by
  cases h with
  | drain =>
    rename_i ho
    rw [hs] at ho
    cases ho
    exact ⟨rfl, rfl⟩
  | drainEmpty =>
    rename_i ho
    rw [hs] at ho
    cases ho

theorem replaceZones_inv {cfg : Config} {s : State} {zs : List Zone} (hz : ZonesValid zs)
    {o : Option Output} {t : State} (h : Transition cfg s (.replaceZones zs) o t) :
    o = none ∧ t = { s with zones := zs } := by
  cases h with
  | replaceZones => exact ⟨rfl, rfl⟩
  | rejectZones =>
    rename_i hn
    exact absurd hz hn

theorem lookup_inv {cfg : Config} {s : State} {l : Lookup} (hv : l.Valid s)
    (hd : s.now < l.deadline) (hr : LookupRoom cfg s) {o : Option Output} {t : State}
    (h : Transition cfg s (.lookup l) o t) : o = none ∧ t = beginLookup cfg s l := by
  cases h with
  | lookup => exact ⟨rfl, rfl⟩
  | expiredLookup _ _ hle _ =>
    exact absurd hd (Nat.not_lt.mpr hle)
  | badLookup _ hn _ _ =>
    exact absurd hv hn
  | duplicateHandle _ hdup =>
    obtain ⟨p, hp, he⟩ := hdup
    exact absurd he (hv.2.2.2.2.2.2 p hp)
  | busyLookup _ _ hfull =>
    exact (hfull hr).elim

theorem lookup_busy_inv {cfg : Config} {s : State} {l : Lookup}
    (hfresh : ∀ p ∈ s.lookups, p.request.handle ≠ l.handle) (hr : ¬ LookupRoom cfg s)
    {o : Option Output} {t : State} (h : Transition cfg s (.lookup l) o t) :
    o = some (.result l.handle (.failed .busy)) ∧ t = s := by
  cases h with
  | lookup _ _ _ hroom | expiredLookup _ _ _ hroom | badLookup _ _ _ hroom =>
    exact (hr hroom).elim
  | duplicateHandle _ hd =>
    obtain ⟨p, hp, hk⟩ := hd
    exact (hfresh p hp hk).elim
  | busyLookup => exact ⟨rfl, rfl⟩

theorem entropy_inv {cfg : Config} {s : State} {id port : Fin (2^16)} {o : Option Output}
    {t : State} (h : Transition cfg s (.entropy id port) o t) :
    o = none ∧ t = { s with draws := s.draws ++ [(id, port)] } := by
  cases h
  exact ⟨rfl, rfl⟩

theorem established_inv {cfg : Config} {s : State} {c : Connection} {o : Option Output}
    {t : State} (h : Transition cfg s (.established c) o t) :
    o = none ∧ t = DnsEngine.established s c := by
  cases h
  exact ⟨rfl, rfl⟩

theorem closed_inv {cfg : Config} {s : State} {key : Nat} {o : Option Output} {t : State}
    (h : Transition cfg s (.closed key) o t) : o = none ∧ t = loseConnection s key := by
  cases h
  exact ⟨rfl, rfl⟩

/-- A server query with room to hold it is held, with its reply route. -/
theorem question_inv {cfg : Config} {s : State} {r reply : Route} {q : Message} {size : Nat}
    (hqr : q.header.qr = false) (hl : listening cfg s r = true) (hi : immediateError q = none)
    (hsz : serverSizeOk cfg r q size = true) (hcap : s.asked.length < cfg.maxPending)
    (hc : connected s r = true) (hreply : ∀ x, ServerRoute cfg r x → x = reply)
    {o : Option Output} {t : State} (h : Transition cfg s (.message r q size) o t) :
    o = none ∧ t = keepQuestion cfg (touch s r) reply q := by
  cases h with
  | staleMessage =>
    rename_i hn
    rw [hc] at hn
    cases hn
  | receive =>
    rename_i _ hR
    refine ⟨rfl, ?_⟩
    cases hR with
    | unrelated => rename_i hq _; rw [hqr] at hq; cases hq
    | finish => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | canonical => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | truncated => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | serverFault => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | ednsFallback => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | ednsFail => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | notForServer => rename_i hn; rw [listening_touch, hl] at hn; cases hn
    | serverOversize => rename_i hn; rw [hsz] at hn; cases hn
    | error => rename_i he _ _; rw [hi] at he; cases he
    | question => rename_i reply' _ _ _ _ _ hr; rw [hreply reply' hr]
    | busy =>
      rename_i hle _
      rw [touch_asked] at hle
      exact absurd hcap (Nat.not_lt.mpr hle)
    | busyUdpDrop =>
      rename_i hle
      rw [touch_asked] at hle
      exact absurd hcap (Nat.not_lt.mpr hle)

/-- A TCP server query beyond `maxPending` is refused with SERVFAIL. -/
theorem busy_inv {cfg : Config} {s : State} {key : Nat} {q : Message} {size : Nat}
    (hqr : q.header.qr = false) (hl : listening cfg s (.tcp key) = true)
    (hi : immediateError q = none) (hsz : serverSizeOk cfg (.tcp key) q size = true)
    (hcap : cfg.maxPending ≤ s.asked.length) (hc : connected s (.tcp key) = true)
    {o : Option Output} {t : State} (h : Transition cfg s (.message (.tcp key) q size) o t) :
    o = none ∧
      t = enqueue (touch s (.tcp key)) (serverOutput cfg (.tcp key) q ⟨false, 2, [], []⟩ []) := by
  cases h with
  | staleMessage =>
    rename_i hn
    rw [hc] at hn
    cases hn
  | receive =>
    rename_i _ hR
    refine ⟨rfl, ?_⟩
    cases hR with
    | unrelated => rename_i hq _; rw [hqr] at hq; cases hq
    | finish => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | canonical => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | truncated => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | serverFault => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | ednsFallback => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | ednsFail => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | notForServer => rename_i hn; rw [listening_touch, hl] at hn; cases hn
    | serverOversize => rename_i hn; rw [hsz] at hn; cases hn
    | error => rename_i he _ _; rw [hi] at he; cases he
    | question =>
      rename_i hlt _
      rw [touch_asked] at hlt
      exact absurd hlt (Nat.not_lt.mpr hcap)
    | busy => rename_i reply' _ _ _ _ _ hr; rw [serverRoute_tcp hr]
    | busyUdpDrop => rename_i hr _ _ _ _ _; cases hr

/-- A reply that matches exactly one lookup, and that `classify` finishes,
finishes that lookup. -/
theorem finish_inv {cfg : Config} {s : State} {r : Route} {m : Message} {size : Nat}
    {p : Pending} {res : Result} (hc : connected s r = true)
    (hp : ReplyMatches (touch s r) r m p size)
    (huniq : ∀ p', ReplyMatches (touch s r) r m p' size → p' = p)
    (hcl : classify cfg s.now p m = .finish res)
    {o : Option Output} {t : State} (h : Transition cfg s (.message r m size) o t) :
    o = none ∧ t = DnsEngine.finish (recordRtt (touch s r) p r) p res := by
  have hqr := replyMatches_qr hp
  have hcl' : classify cfg (touch s r).now p m = .finish res := by rw [touch_now]; exact hcl
  cases h with
  | staleMessage =>
    rename_i hn
    rw [hc] at hn
    cases hn
  | receive =>
    rename_i _ hR
    refine ⟨rfl, ?_⟩
    cases hR with
    | unrelated => rename_i hn; exact absurd ⟨p, hp⟩ hn
    | finish =>
      rename_i p' r' hm hk
      rw [huniq p' hm] at hk ⊢
      rw [hcl'] at hk
      cases hk
      rfl
    | canonical => rename_i p' _ _ _ hm hk; rw [huniq p' hm, hcl'] at hk; cases hk
    | truncated => rename_i p' _ hm hk _; rw [huniq p' hm, hcl'] at hk; cases hk
    | serverFault => rename_i p' _ _ hm hk _; rw [huniq p' hm, hcl'] at hk; cases hk
    | ednsFallback => rename_i p' hm hk _; rw [huniq p' hm, hcl'] at hk; cases hk
    | ednsFail => rename_i p' hm hk; rw [huniq p' hm, hcl'] at hk; cases hk
    | notForServer => rename_i hq _; rw [hqr] at hq; cases hq
    | serverOversize => rename_i hq _; rw [hqr] at hq; cases hq
    | error => rename_i hq _ _ _ _; rw [hqr] at hq; cases hq
    | question => rename_i hq _ _ _ _ _; rw [hqr] at hq; cases hq
    | busy => rename_i hq _ _ _ _ _; rw [hqr] at hq; cases hq
    | busyUdpDrop => rename_i _ hq _ _ _ _; rw [hqr] at hq; cases hq

/-- A due UDP lookup with a draw in hand, which some send allows, is sent:
the scheduling pass has no quiet step for it. -/
theorem serviceOne_send_inv {cfg : Config} {p : Pending} {s t : State}
    (hp : p ∈ s.lookups) (hn : p.next ≤ s.now) (htcp : p.tcp = false) (hdraw : s.draws ≠ [])
    (hallowed : ∃ e a d, SendAllowed cfg s p e a d) (h : ServiceOne cfg p s t) :
    ∃ e a d, SendAllowed cfg s p e a d ∧ t = sentState cfg s p a e d := by
  cases h with
  | absent => rename_i hn'; exact absurd hp hn'
  | early => rename_i hlt; exact absurd hn (Nat.not_le.mpr hlt)
  | send => rename_i e a d ha; exact ⟨e, a, d, ha, rfl⟩
  | awaitEntropy => rename_i hd _; exact absurd hd hdraw
  | discardDraw => rename_i hn'; exact absurd hallowed hn'
  | «open» => rename_i ht _ _ _ _ _; rw [htcp] at ht; cases ht
  | waitingOpen => rename_i ht _ _ _; rw [htcp] at ht; cases ht
  | exhaustedServers =>
    rename_i hn'
    obtain ⟨e, _, _, ha⟩ := hallowed
    exact absurd ⟨e, ha.1.2.2.2.2.1⟩ hn'
  | resourceFailure =>
    rename_i hn' _
    obtain ⟨e, a, d, ha⟩ := hallowed
    exact absurd ⟨e, a, d, ha.1⟩ hn'
  | busyConnection => rename_i ht _ _ _; rw [htcp] at ht; cases ht

/-! ## Following an implementation through the spec

`At impl cfg st S`: the implementation state `st` is reachable and shows
the spec state `S`. From there each supplied input steps as the relation
allows. -/

section Follow

variable {σ : Type} {impl : Engine σ} {host : Host} {cfg : Config}

def At (impl : Engine σ) (cfg : Config) (st : σ) (S : State) : Prop :=
  impl.Reachable cfg st ∧ impl.view st = S

theorem At.start (h : Obligations impl host) (hc : Admitted cfg) :
    At impl cfg (impl.start cfg) {} :=
  ⟨.start, (h.start cfg hc).2⟩

/-- When every transition from `S` on `i` outputs `O` and ends in a state
`P` admits, the implementation's step does too. -/
theorem At.next (h : Obligations impl host) (hc : Admitted cfg) {st : σ} {S : State}
    (ha : At impl cfg st S) {i : Input} (hi : InputBelow cfg S i) {O : Option Output}
    {P : State → Prop} (hinv : ∀ o t, Transition cfg S i o t → o = O ∧ P t) :
    (impl.step st i).1 = O ∧ ∃ T, P T ∧ At impl cfg (impl.step st i).2 T := by
  have hb : InputBelow cfg (impl.view st) i := by rw [ha.2]; exact hi
  have ht := h.refines cfg hc st i ha.1 hb
  rw [ha.2] at ht
  obtain ⟨ho, hp⟩ := hinv _ _ ht
  exact ⟨ho, _, hp, Engine.Reachable.step st i ha.1 hb, rfl⟩

theorem run_cons (st : σ) (i : Input) (is : List Input) :
    (impl.run st (i :: is)).1 = (impl.step st i).1 :: (impl.run (impl.step st i).2 is).1 := by
  simp only [Engine.run]

theorem run_nil (st : σ) : (impl.run st []).1 = [] := rfl

theorem run_cons_snd (st : σ) (i : Input) (is : List Input) :
    (impl.run st (i :: is)).2 = (impl.run (impl.step st i).2 is).2 := by
  simp only [Engine.run]

theorem run_nil_snd (st : σ) : (impl.run st []).2 = st := rfl

/-- A run of `xs ++ ys` is the run of `xs`, then the run of `ys` from where
it ended. -/
theorem run_append (st : σ) (xs ys : List Input) :
    (impl.run st (xs ++ ys)).1 = (impl.run st xs).1 ++ (impl.run (impl.run st xs).2 ys).1 := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, run_cons, run_cons, run_cons_snd, ih, List.cons_append]

theorem run_append_snd (st : σ) (xs ys : List Input) :
    (impl.run st (xs ++ ys)).2 = (impl.run (impl.run st xs).2 ys).2 := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, run_cons_snd, run_cons_snd, ih]

end Follow

/-! ## Server run: a held query is answered from the zone

RFC 1034 section 4.3.2, RFC 1035 sections 4.1.1 and 4.2.1, RFC 7766
section 6.2.1.1. -/

theorem decodes_to {b : Bytes} {m : Message}
    (h : (match Dns.decodeWith receiverProfile b with
      | .ok x => decide (x = m)
      | .error _ => false) = true) :
    Dns.decodeWith receiverProfile b = .ok m := by
  split at h
  · rename_i x hx
    rw [hx, of_decide_eq_true h]
  · cases h

theorem sender_decodes_to {b : Bytes} {m : Message}
    (h : (match Dns.decode b with
      | .ok x => decide (x = m)
      | .error _ => false) = true) :
    Dns.decode b = .ok m := by
  split at h
  · rename_i x hx
    rw [hx, of_decide_eq_true h]
  · cases h

def wwwQuestion : Question := ⟨www, 1, 1⟩

/-- A standard query for `www.ex` A IN, ID 1234, without OPT. -/
def wwwQuery : Message :=
  ⟨⟨1234, false, 0, false, false, false, false, 0, 0⟩, [wwwQuestion], [], [], []⟩

/-- Its 24 octets. -/
def wwwQueryBytes : Bytes :=
  [4, 210, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

theorem wwwQueryBytes_decode : Dns.decodeWith receiverProfile wwwQueryBytes = .ok wwwQuery :=
  decodes_to (by decide +kernel)

/-- The query arrives at the listener from `peer`. -/
def serverRoute : Route := .udp listener peer

def heldQuestion : Asked := ⟨0, serverRoute, wwwQuery, [zone], 5000⟩

def serverHeld : State := { zones := [zone], asked := [heldQuestion], nextHandle := 1 }

/-- The engine's response: QR and AA set, the question, and the address. -/
def wwwAnswer : Message := responseMessage modelConfig wwwQuery ⟨true, 0, [wwwAddress], []⟩

theorem wwwAnswer_eq : wwwAnswer =
    ⟨⟨1234, true, 0, true, false, false, false, 0, 0⟩, [wwwQuestion], [wwwAddress], [], []⟩ := by
  decide

/-- The response output: on the reply route, answering the query, within
the 512-octet UDP budget, with the zone's addresses for additional data. -/
def serverResponse : Output :=
  .respond serverRoute (.query wwwQuery) wwwAnswer 512 (availableAddresses [zone])

def serverInputs : List Input :=
  [.replaceZones [zone], .message serverRoute wwwQuery wwwQueryBytes.length, .tick 0, .drain]

/-- Each configured record has an actual sender encoding. This context
contains all four records; the zone itself has no section-count bound. -/
def zoneWireMessage : Message :=
  ⟨⟨0, true, 0, false, false, false, false, 0, 0⟩, [], zone.records, [], []⟩

def zoneWireBytes : Bytes :=
  [0, 0, 128, 0, 0, 0, 0, 4, 0, 0, 0, 0] ++
  [2, 101, 120, 0, 0, 6, 0, 1, 0, 0, 14, 16, 0, 34,
   2, 110, 115, 2, 101, 120, 0, 2, 110, 115, 2, 101, 120, 0,
   0, 0, 0, 1, 0, 0, 28, 32, 0, 0, 3, 132, 0, 18, 117, 0, 0, 0, 1, 44] ++
  [2, 101, 120, 0, 0, 2, 0, 1, 0, 0, 14, 16, 0, 7,
   2, 110, 115, 2, 101, 120, 0] ++
  [2, 110, 115, 2, 101, 120, 0, 0, 1, 0, 1, 0, 0, 14, 16, 0, 4, 192, 0, 2, 53] ++
  [3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1, 0, 0, 1, 44, 0, 4, 192, 0, 2, 80]

theorem zoneWire_encodes : Dns.Encodes zoneWireMessage zoneWireBytes := by
  refine ⟨⟨zoneWireMessage, sender_decodes_to (by decide +kernel), rfl⟩,
    by decide +kernel, ?_⟩
  simp +decide [Dns.SenderRules, zoneWireMessage, Dns.Message.records,
    Dns.Message.additionalRRs, zone, soaRecord, nsRecord, nsAddress, wwwAddress]

theorem zone_provisioned : Provisioned [zone] := by
  intro z hz r hr
  simp only [List.mem_singleton] at hz
  subst hz
  refine ⟨?_, zoneWireMessage, zoneWireBytes, zoneWire_encodes,
    by simpa [zoneWireMessage, Dns.Message.records, Dns.Message.additionalRRs] using hr⟩
  simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨[2, 110, 115, 2, 101, 120, 0, 2, 110, 115, 2, 101, 120, 0,
      0, 0, 0, 1, 0, 0, 28, 32, 0, 0, 3, 132, 0, 18, 117, 0, 0, 0, 1, 44],
      [], 0, 34, by decide +kernel⟩
  · exact ⟨[2, 110, 115, 2, 101, 120, 0], [], 0, 7, by decide +kernel⟩
  · exact ⟨[192, 0, 2, 53], [], 0, 4, by decide +kernel⟩
  · exact ⟨[192, 0, 2, 80], [], 0, 4, by decide +kernel⟩

def mismatchedZone : Zone :=
  { zone with records := [soaRecord, nsRecord, nsAddress, { wwwAddress with type := 28 }] }

/-- Zone-content validation alone misses the TYPE/RDATA mismatch; the
codec boundary rejects it before replaceZones is admitted. -/
theorem mismatchedZone_rejected : ¬ Provisioned [mismatchedZone] := by
  intro h
  exact Dns.RR.aaaa_not_a _ _ _
    (h mismatchedZone (by simp) { wwwAddress with type := 28 } (by simp [mismatchedZone]))

theorem provision_api {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) :
    host.provision [zone] = true ∧ host.provision [mismatchedZone] = false := by
  refine ⟨(h.provision _).mpr zone_provisioned, ?_⟩
  cases he : host.provision [mismatchedZone] with
  | false => rfl
  | true => exact (mismatchedZone_rejected ((h.provision _).mp he)).elim

section Server

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every engine that meets the obligations, loaded with the zone and sent
the query, holds it, answers it on the next tick, and drains the response:
the zone's address for `www.ex` with AA set, on the route it came from. -/
theorem serverRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) serverInputs).1 = [none, none, none, some serverResponse] := by
  have hc := modelConfig_admitted
  have a0 := At.start h hc
  obtain ⟨o1, T1, hT1, a1⟩ := a0.next h hc (i := .replaceZones [zone]) zone_provisioned
    (fun _ _ ht => replaceZones_inv zones_valid ht)
  subst hT1
  have hl : listener.addr ∈ modelConfig.unicastAddresses := by decide
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .message serverRoute wwwQuery wwwQueryBytes.length)
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩, by decide,
      ⟨wwwQueryBytes, rfl, by decide, wwwQueryBytes_decode⟩⟩
    (fun _ _ ht => question_inv rfl (by decide) (by decide) (by decide) (by decide) rfl
      (fun x hx => serverRoute_udp hl hx) ht)
  have hT2' : T2 = serverHeld := by rw [hT2]; decide
  subst hT2'
  have hadv : advance modelConfig serverHeld 0 = serverHeld := by decide
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc (i := .tick 0) trivial (P := fun t => t = { serverHeld with
      asked := [], output := [serverResponse] }) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    have hmid := service_nil_inv hs
    subst hmid
    have hfinal := answerAll_one_inv rfl ha
    subst hfinal
    exact ⟨ho, by decide⟩)
  subst hT3
  obtain ⟨o4, T4, _, _⟩ := a3.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv rfl ht)
  simp only [serverInputs, run_cons, run_nil, o1, o2, o3, o4]

end Server

/-! ## The host writes the server's response -/

/-- A response that fits its budget whole may be written whole: the full
response is its own packetization and goes out untruncated
(RFC 1035 section 4.2.1, RFC 2181 section 9). -/
theorem truncation_whole {q m : Message} {budget : Nat} {b : Bytes}
    (hr : Dns.ResponseTo q m) (htc : m.header.tc = false)
    (he : Dns.Encodes m b) (hlen : b.length ≤ budget) :
    Dns.Truncation budget q m (some b) m b := by
  refine ⟨hr, htc, he, hr, he, hlen, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [htc] at h
    cases h
  · refine ⟨?_, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
      List.Sublist.refl _⟩
    rcases m with ⟨⟨⟩, _, _, _, _⟩
    rfl
  · rw [htc]
    exact ⟨fun h => absurd h (by decide), fun ⟨r, hr, _, hn⟩ => absurd hr hn⟩
  · intro r hr hn
    exact absurd hr hn

theorem responseWire_whole {q m : Message} {budget : Nat} {held : List RR} {b : Bytes}
    (hp : Packetized held m m) (hr : Dns.ResponseTo q m) (htc : m.header.tc = false)
    (he : Dns.Encodes m b) (hlen : b.length ≤ budget) :
    ResponseWire (.query q) m budget held b :=
  ⟨m, some b, m, hp, truncation_whole hr htc he hlen⟩

theorem sameRR_refl (r : RR) : Dns.SameRR r r := ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

/-- The response's 40 octets: QR and AA, the question, and the answer with
its owner written out in full (RFC 1035 section 4.1.4 lets the encoder
avoid pointers). -/
def wwwAnswerBytes : Bytes :=
  [4, 210, 132, 0, 0, 1, 0, 1, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1, 0, 0, 1, 44, 0, 4, 192, 0, 2, 80]

theorem wwwAnswer_sender : Dns.SenderRules wwwAnswer := by
  rw [wwwAnswer_eq]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro r hr
    simp [Dns.Message.records, Dns.Message.additionalRRs] at hr
    subst hr
    decide
  · intro r hr
    simp [Dns.Message.records, Dns.Message.additionalRRs] at hr
    subst hr
    decide
  · intro r hr h33
    simp [Dns.Message.records, Dns.Message.additionalRRs] at hr
    subst hr
    exact absurd h33 (by decide)
  · intro r hr
    cases hr
  · intro r hr
    simp at hr
    subst hr
    decide
  · intro o ho
    cases ho
  · intro pre x post h
    rcases pre with _ | ⟨p, pre⟩ <;> simp at h

theorem wwwAnswer_responseTo : Dns.ResponseTo wwwQuery wwwAnswer := by
  have sender := wwwAnswer_sender
  rw [wwwAnswer_eq] at sender ⊢
  refine ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun _ => rfl, ?_, ?_, sender⟩
  · intro o ho
    simp [wwwQuery, Dns.Message.opt?] at ho
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb _
    simp [Dns.Message.records, Dns.Message.additionalRRs] at ha hb
    rw [ha, hb]
  · simp [Dns.Message.records, Dns.Message.additionalRRs]
  · intro a _ b hb
    simp [Dns.Message.additionalRRs] at hb
  · intro a ha
    cases ha
  · intro r hr
    simp [Dns.Message.additionalRRs] at hr

theorem wwwAnswer_encodes : Dns.Encodes wwwAnswer wwwAnswerBytes := by
  refine ⟨⟨wwwAnswer, sender_decodes_to ?_, rfl⟩, ?_, wwwAnswer_sender⟩
  · rw [wwwAnswer_eq]; decide +kernel
  · rw [wwwAnswer_eq]; decide +kernel

theorem wwwAnswer_packetized : Packetized (availableAddresses [zone]) wwwAnswer wwwAnswer := by
  rw [wwwAnswer_eq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨r, hr, sameRR_refl r⟩
  · intro r hr
    exact ⟨r, hr, rfl, rfl, rfl, rfl⟩
  · intro r hr
    simp at hr
  · intro r hr
    simp at hr
  · intro x hx
    simp [Dns.Message.additionalRRs] at hx
  · intro r hr n six ht
    simp at hr
    subst hr
    cases ht
  · intro x hx
    simp at hx
    subst hx
    refine ⟨wwwAddress, List.mem_singleton.mpr rfl, (sameRR_refl _).1, rfl, ?_⟩
    intro y hy _
    simp at hy
    subst hy
    exact Nat.le_refl _
  · intro x hx
    simp at hx
  · intro x hx
    simp [Dns.Message.additionalRRs] at hx

theorem serverResponse_writes : Writes serverResponse wwwAnswerBytes :=
  responseWire_whole wwwAnswer_packetized wwwAnswer_responseTo (by rw [wwwAnswer_eq])
    wwwAnswer_encodes (by decide)

section ServerWrite

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every host that meets the obligations writes the server's response, and
what it writes is an encoded response to the query within the UDP limit
that carries the address record unless TC says required data did not fit
(RFC 1035 sections 4.1.1 and 4.2.1, RFC 2181 section 9). -/
theorem server_write (h : Obligations impl host) :
    (host.write serverResponse).isSome ∧
    ∀ route out, host.write serverResponse = some (route, out) →
      ∃ sent, Dns.ResponseTo wwwQuery sent ∧ Dns.Encodes sent out ∧ out.length ≤ 512 ∧
        (sent.header.tc = false → ∃ x ∈ sent.records, Dns.SameRR x wwwAddress) := by
  refine ⟨h.writeComplete _ ⟨_, serverResponse_writes⟩, ?_⟩
  intro route out hw
  obtain ⟨full, fb, sent, hp, ht⟩ := (h.writeSound _ _ hw).2
  refine ⟨sent, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ?_⟩
  intro htc
  obtain ⟨x, hx, hsame⟩ := hp.2.2.1 wwwAddress (by rw [wwwAnswer_eq]; exact List.mem_singleton.mpr rfl)
  refine ⟨x, ?_, hsame⟩
  have tc := ht.2.2.2.2.2.2.2.2.2.1
  refine Classical.byContradiction fun hn => ?_
  have hfull : x ∈ full.records := by
    simp only [Dns.Message.records, List.mem_append]
    exact Or.inl (Or.inl hx)
  rw [tc.mpr ⟨x, hfull, Or.inl hx, hn⟩] at htc
  cases htc

end ServerWrite

/-! ## Client run: a lookup is sent and finished by its reply

RFC 1034 section 5.3.1, RFC 1035 sections 7.1-7.3, RFC 5452 sections 9.1
and 9.2. -/

/-- Look up `www.ex` A IN at `upstream`, over UDP, without EDNS, within
30 seconds. -/
def lookupReq : Lookup := ⟨7, wwwQuestion, [upstream], 30000, false, .off⟩

/-- The new lookup with `w` units of work (`Config.workLimit`). -/
def pendingW (w : Nat) : Pending :=
  { request := lookupReq, current := wwwQuestion, next := 0, remaining := w,
    tcp := false, edns := false, udpSize := 4096 }

def pending0 : Pending := pendingW 128

/-- The driver's entropy draw: a query ID and a UDP source port. -/
def drawId : Fin (2^16) := 4660
def drawPort : Fin (2^16) := 50001

def afterEntropyW (w : Nat) : State := { lookups := [pendingW w], draws := [(drawId, drawPort)] }

def afterEntropy : State := afterEntropyW 128

/-- The query goes from the stub's address with the drawn port. -/
def queryRoute : Route := .udp ⟨clientAddr, drawPort⟩ upstream

def sentAttempt : Attempt := ⟨queryRoute, drawId, wwwQuestion, none, 0⟩

/-- The lookup after the send, with retry delay `d`. -/
def pendingSent (d : Nat) : Pending :=
  { pending0 with
    attempts := [sentAttempt]
    round := nextRound modelConfig pending0 upstream
    sentTo := [(upstream, false)]
    middleSizeTried := false || (!false && false && 1280 ≤ 4096 && 4096 ≤ 1410)
    preferred := none
    next := 0 + d
    remaining := 128 - 1 }

def queryOut : Output := .query queryRoute (queryMessage sentAttempt)

/-- The state after the send, with retry delay `d`. -/
def afterSend (d : Nat) : State := sentState modelConfig afterEntropy pending0 sentAttempt upstream d

theorem afterSend_output (d : Nat) : (afterSend d).output = [queryOut] := rfl
theorem afterSend_lookups (d : Nat) : (afterSend d).lookups = [pendingSent d] := by
  simp [afterSend, sentState, enqueue, touch, sentAttempt, queryRoute, afterEntropy, afterEntropyW,
    pendingW, pendingSent,
    pending0]

/-- The state after the query is drained. -/
def afterDrain (d : Nat) : State := { afterSend d with output := [] }

/-- The server's reply: ID 4660, QR, AA, the question and the address. -/
def replyMsg : Message :=
  ⟨⟨drawId, true, 0, true, false, false, false, 0, 0⟩, [wwwQuestion], [wwwAddress], [], []⟩

def replyBytes : Bytes :=
  [18, 52, 132, 0, 0, 1, 0, 1, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1, 0, 0, 1, 44, 0, 4, 192, 0, 2, 80]

theorem replyBytes_decode : Dns.decodeWith receiverProfile replyBytes = .ok replyMsg :=
  decodes_to (by decide +kernel)

def lookupResult : Output := .result 7 (.data [wwwAddress] [])

def clientInputs : List Input :=
  [.lookup lookupReq, .entropy drawId drawPort, .tick 0, .drain,
    .message queryRoute replyMsg replyBytes.length, .drain]

theorem lookupReq_valid : lookupReq.Valid {} :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ hp => by cases hp⟩

theorem sentAttempt_allowedW (w : Nat) (hw : 0 < w) :
    SendAllowed modelConfig (afterEntropyW w) (pendingW w) upstream sentAttempt 7500 := by
  have hnext : NextServer modelConfig (pendingW w) upstream ↔ NextServer modelConfig pending0 upstream :=
    Iff.rfl
  refine ⟨⟨List.mem_singleton.mpr rfl, show (0 : Nat) < 30000 by decide,
    show (0 : Nat) ≤ 0 by decide, hw, hnext.mpr (by decide), rfl, rfl, rfl, ⟨?_, ?_⟩, rfl, rfl,
    ⟨source, List.mem_singleton.mpr rfl, rfl⟩, by decide, by decide,
    show RetryDelay modelConfig [] _ _ 7500 by unfold RetryDelay; decide⟩, drawPort, [], rfl, rfl⟩
  · intro other ho old hold
    simp only [afterEntropyW, List.mem_singleton] at ho
    subst ho
    cases hold
  · intro other ho _ old hold
    simp only [afterEntropyW, List.mem_singleton] at ho
    subst ho
    cases hold

theorem sentAttempt_allowed : SendAllowed modelConfig afterEntropy pending0 upstream sentAttempt 7500 :=
  sentAttempt_allowedW 128 (by decide)

/-- RFC 5452 section 9.2: the send is the next draw's ID and port, to the
one live server; only the retry delay is left to the engine. -/
theorem sendAllowed_forcedW (w : Nat) {e : Endpoint} {a : Attempt} {d : Nat}
    (h : SendAllowed modelConfig (afterEntropyW w) (pendingW w) e a d) :
    e = upstream ∧ a = sentAttempt := by
  obtain ⟨⟨_, _, _, _, hnext, hsent, hq, hopt, _, hroute⟩, port, rest, hdraw, hport⟩ := h
  have he : e = upstream := by
    have hmem := hnext.1
    have helig : eligibleServers modelConfig pending0 = [upstream] := by decide
    rw [show eligibleServers modelConfig (pendingW w) = [upstream] from helig] at hmem
    exact List.mem_singleton.mp hmem
  subst he
  refine ⟨rfl, ?_⟩
  simp only [afterEntropyW, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, hp⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | tcp k => exact absurd hroute.1 (by simp [pendingW])
  | udp l r =>
    obtain ⟨_, hr, ⟨src, hsrc, haddr⟩, _, _⟩ := hroute
    simp only [modelConfig, List.mem_singleton] at hsrc
    subst hsrc
    rcases l with ⟨laddr, lport⟩
    simp only [pendingW, afterEntropyW] at hid hport hr haddr hsent hq hopt
    subst hid hr hsent hq hopt
    rw [← hp] at hport
    subst hport
    rw [← haddr]
    rfl

theorem sendAllowed_forced {e : Endpoint} {a : Attempt} {d : Nat}
    (h : SendAllowed modelConfig afterEntropy pending0 e a d) : e = upstream ∧ a = sentAttempt :=
  sendAllowed_forcedW 128 h

theorem queryMatches (d : Nat) :
    ReplyMatches (afterDrain d) queryRoute replyMsg (pendingSent d) replyBytes.length := by
  refine ⟨?_, show (0 : Nat) < 30000 by decide, rfl, sentAttempt, List.mem_singleton.mpr rfl,
    ⟨rfl, rfl, rfl, rfl, Or.inr ⟨wwwQuestion, rfl, rfl, rfl, rfl⟩⟩,
    show replyBytes.length ≤ 512 by decide⟩
  show pendingSent d ∈ (afterSend d).lookups
  rw [afterSend_lookups]
  exact List.mem_singleton.mpr rfl

theorem reply_classify (d : Nat) :
    classify modelConfig 0 (pendingSent d) replyMsg = .finish (.data [wwwAddress] []) := by
  have : classify modelConfig 0 (pendingSent d) replyMsg =
      classify modelConfig 0 (pendingSent 0) replyMsg := rfl
  rw [this]
  decide

section Client

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- RFC 1035 section 7.2: with no RTT history the retry delay is at most
twice the 5-second default prediction. -/
theorem sentAttempt_delay {d : Nat}
    (h : SendAllowed modelConfig afterEntropy pending0 upstream sentAttempt d) : d ≤ 10000 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hroute⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, hdelay⟩ := hroute
  exact Nat.le_trans hdelay.2 (by decide)

/-- The lookup, the entropy draw, the tick that sends and the drain. -/
def clientPrefixInputs : List Input := [.lookup lookupReq, .entropy drawId drawPort, .tick 0, .drain]

theorem clientInputs_eq :
    clientInputs = clientPrefixInputs ++ [.message queryRoute replyMsg replyBytes.length, .drain] :=
  rfl

/-- Every engine that meets the obligations, given the lookup and one
entropy draw, sends the query on the next tick with the draw's ID and port
and drains it. It then shows `afterDrain d` for a retry delay `d` of at
most 10 seconds. -/
theorem clientPrefix (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) clientPrefixInputs).1 = [none, none, none, some queryOut] ∧
    ∃ d, d ≤ 10000 ∧
      At impl modelConfig (impl.run (impl.start modelConfig) clientPrefixInputs).2 (afterDrain d) := by
  have hc := modelConfig_admitted
  have a0 := At.start h hc
  obtain ⟨o1, T1, hT1, a1⟩ := a0.next h hc (i := .lookup lookupReq) trivial
    (fun _ _ ht => lookup_inv lookupReq_valid (by decide) (by decide) ht)
  subst hT1
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .entropy drawId drawPort) rfl
    (fun _ _ ht => entropy_inv ht)
  have hT2' : T2 = afterEntropy := by rw [hT2]; decide
  subst hT2'
  have hadv : advance modelConfig afterEntropy 0 = afterEntropy := by decide
  obtain ⟨o3, T3, ⟨d, hd, hT3⟩, a3⟩ := a2.next h hc (i := .tick 0) trivial
      (P := fun t => ∃ d, d ≤ 10000 ∧ t = afterSend d) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (by decide) rfl (by decide) ⟨_, _, _, sentAttempt_allowed⟩ (service_one_inv hs)
    obtain ⟨rfl, rfl⟩ := sendAllowed_forced hallowed
    rw [answerAll_nil_inv (s := afterSend d) rfl ha]
    exact ⟨ho, d, sentAttempt_delay hallowed, rfl⟩)
  subst hT3
  obtain ⟨o4, T4, hT4, a4⟩ := a3.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv (afterSend_output d) ht)
  change T4 = afterDrain d at hT4
  subst hT4
  refine ⟨by simp only [clientPrefixInputs, run_cons, run_nil, o1, o2, o3, o4], d, hd, ?_⟩
  simp only [clientPrefixInputs, run_cons_snd, run_nil_snd]
  exact a4

/-- An exact work reservation accepts one real lookup. Its separate
entropy slot remains available. A second lookup is refused directly; it cannot
grow the queue or prevent the first lookup from transmitting. -/
def creditConfig : Config :=
  { modelConfig with
    maxRetained := 257
    maxRetainedPositive := by decide
    maxLookups := 2
    maxLookupsPositive := by decide }

def extraLookup : Lookup := { lookupReq with handle := 8 }

def apiBusy : Output := .result 8 (.failed .busy)

def creditInputs : List Input :=
  [.lookup lookupReq, .lookup extraLookup, .entropy drawId drawPort, .tick 0, .drain]

theorem creditConfig_admitted : Admitted creditConfig := modelConfig_admitted

private theorem creditPrefix (h : Obligations impl host) :
    (impl.run (impl.start creditConfig) creditInputs).1 =
      [none, some apiBusy, none, none, some queryOut] ∧
    ∃ d, At impl creditConfig (impl.run (impl.start creditConfig) creditInputs).2 (afterDrain d) := by
  have hc := creditConfig_admitted
  obtain ⟨o1, T1, hT1, a1⟩ := (At.start h hc).next h hc (i := .lookup lookupReq) trivial
    (fun _ _ ht => lookup_inv lookupReq_valid (by decide) (by decide) ht)
  have heq : T1 = { lookups := [pending0] } := by rw [hT1]; decide
  subst heq
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .lookup extraLookup) trivial
    (fun _ _ ht => lookup_busy_inv
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; decide)
      (by decide) ht)
  subst hT2
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc (i := .entropy drawId drawPort) rfl
    (fun _ _ ht => entropy_inv ht)
  have heq : T3 = afterEntropy := by rw [hT3]; decide
  subst heq
  have hadv : advance creditConfig afterEntropy 0 = afterEntropy := by decide
  have hsend : SendAllowed creditConfig afterEntropy pending0 upstream sentAttempt 7500 := sentAttempt_allowed
  obtain ⟨o4, T4, ⟨d, hT4⟩, a4⟩ := a3.next h hc (i := .tick 0) trivial
      (P := fun t => ∃ d, t = afterSend d) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (by decide) rfl (by decide) ⟨_, _, _, hsend⟩ (service_one_inv hs)
    have hallowed' : SendAllowed modelConfig afterEntropy pending0 e a d := hallowed
    obtain ⟨rfl, rfl⟩ := sendAllowed_forced hallowed'
    rw [answerAll_nil_inv (s := afterSend d) rfl ha]
    exact ⟨ho, d, rfl⟩)
  subst hT4
  obtain ⟨o5, T5, hT5, a5⟩ := a4.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv (afterSend_output d) ht)
  change T5 = afterDrain d at hT5
  subst hT5
  refine ⟨?_, d, ?_⟩
  · simp only [creditInputs, run_cons, run_nil, o1, o2, o3, o4, o5]
    rfl
  · simpa only [creditInputs, run_cons_snd, run_nil_snd] using a5

theorem apiBusyRun (h : Obligations impl host) :
    (impl.run (impl.start creditConfig) creditInputs).1 =
      [none, some apiBusy, none, none, some queryOut] := (creditPrefix h).1

def cachedReady : State := { rtts := [(⟨clientAddr, drawPort⟩, upstream, 0)] }

def cachedReuseInputs : List Input := creditInputs ++
  [.message queryRoute replyMsg replyBytes.length, .drain, .lookup lookupReq, .entropy drawId drawPort]

/-- A cached RTT cannot consume the last work reservation permanently.
After a real reply completes the first lookup and its result is drained,
the same tight work budget accepts another lookup and its entropy draw. -/
theorem cachedReuseRun (h : Obligations impl host) :
    (impl.run (impl.start creditConfig) cachedReuseInputs).1 =
      [none, some apiBusy, none, none, some queryOut, none, some lookupResult, none, none] ∧
    impl.view (impl.run (impl.start creditConfig) cachedReuseInputs).2 =
      { cachedReady with lookups := [pending0], draws := [(drawId, drawPort)] } := by
  have hc := creditConfig_admitted
  obtain ⟨hpre, d, a0⟩ := creditPrefix h
  have hbelow : UdpBelow creditConfig ⟨clientAddr, drawPort⟩ upstream :=
    ⟨by decide, by decide, Or.inr ⟨source, List.mem_singleton.mpr rfl, rfl⟩⟩
  obtain ⟨o1, T1, hT1, a1⟩ := a0.next h hc (i := .message queryRoute replyMsg replyBytes.length)
    ⟨hbelow, by change 0 < 2 ∧ 255 < 257; decide,
      ⟨replyBytes, rfl, by decide, replyBytes_decode⟩⟩
    (P := fun t => t = { cachedReady with output := [lookupResult] }) (by
      intro o t ht
      have huniq : ∀ p', ReplyMatches (touch (afterDrain d) queryRoute) queryRoute replyMsg p'
          replyBytes.length → p' = pendingSent d := by
        intro p' hp'
        have hmem : p' ∈ (afterSend d).lookups := hp'.1
        rw [afterSend_lookups] at hmem
        exact List.mem_singleton.mp hmem
      obtain ⟨ho, rfl⟩ := finish_inv (s := afterDrain d) (p := pendingSent d) rfl (queryMatches d)
        huniq (show classify creditConfig 0 (pendingSent d) replyMsg = .finish (.data [wwwAddress] [])
          from reply_classify d) ht
      exact ⟨ho, rfl⟩)
  subst hT1
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv rfl ht)
  change T2 = cachedReady at hT2
  subst hT2
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc (i := .lookup lookupReq) trivial
    (fun _ _ ht => lookup_inv (cfg := creditConfig) (s := cachedReady)
      lookupReq_valid (by decide) (by decide) ht)
  subst hT3
  obtain ⟨o4, T4, hT4, a4⟩ := a3.next h hc (i := .entropy drawId drawPort) rfl
    (fun _ _ ht => entropy_inv ht)
  refine ⟨?_, ?_⟩
  · rw [cachedReuseInputs, run_append, hpre]
    simp only [run_cons, run_nil, o1, o2, o3, o4, List.cons_append, List.nil_append]
  · simp only [cachedReuseInputs, run_append_snd, run_cons_snd, run_nil_snd]
    rw [a4.2, hT4]
    rfl

theorem cachedRefusal_rejected :
    ¬ Transition creditConfig cachedReady (.lookup lookupReq)
      (some (.result lookupReq.handle (.failed .busy))) cachedReady := by
  intro h
  have ho := lookup_inv (cfg := creditConfig) (s := cachedReady)
    lookupReq_valid (by decide) (by decide) h
  cases ho.1

#print axioms apiBusyRun
#print axioms cachedReuseRun
#print axioms cachedRefusal_rejected

/-- Every engine that meets the obligations, given the lookup and one
entropy draw, sends the query on the next tick with the draw's ID and port
and drains it; the server's reply then finishes the lookup with the
address. -/
theorem clientRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) clientInputs).1 =
      [none, none, none, some queryOut, none, some lookupResult] := by
  have hc := modelConfig_admitted
  obtain ⟨hpre, d, _, a4⟩ := clientPrefix h
  have hbelow : UdpBelow modelConfig ⟨clientAddr, drawPort⟩ upstream :=
    ⟨by decide, by decide, Or.inr ⟨source, List.mem_singleton.mpr rfl, rfl⟩⟩
  obtain ⟨o5, T5, hT5, a5⟩ := a4.next h hc (i := .message queryRoute replyMsg replyBytes.length)
      ⟨hbelow, by change 0 < 2 ∧ 255 < 65536; decide,
        ⟨replyBytes, rfl, by decide, replyBytes_decode⟩⟩
      (P := fun t => t.output = [lookupResult]) (by
    intro o t ht
    have huniq : ∀ p', ReplyMatches (touch (afterDrain d) queryRoute) queryRoute replyMsg p'
        replyBytes.length → p' = pendingSent d := by
      intro p' hp'
      have hmem : p' ∈ (afterSend d).lookups := hp'.1
      rw [afterSend_lookups] at hmem
      exact List.mem_singleton.mp hmem
    obtain ⟨ho, rfl⟩ := finish_inv (s := afterDrain d) (p := pendingSent d) rfl (queryMatches d)
      huniq (reply_classify d) ht
    exact ⟨ho, rfl⟩)
  obtain ⟨o6, T6, _, _⟩ := a5.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv hT5 ht)
  rw [clientInputs_eq, run_append, hpre]
  simp only [run_cons, run_nil, o5, o6, List.cons_append, List.nil_append]

/-- The query's 24 octets: ID 4660, RD, the question. -/
def queryBytes : Bytes :=
  [18, 52, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

/-- Every host that meets the obligations writes the query, as an encoding
of it that fits 512 octets (RFC 1035 sections 4.1 and 4.2.1). -/
theorem client_write (h : Obligations impl host) :
    (host.write queryOut).isSome ∧
    ∀ route out, host.write queryOut = some (route, out) →
      Dns.Encodes (queryMessage sentAttempt) out ∧ out.length ≤ 512 := by
  have rules := queryMessage_querySenderRules sentAttempt (Or.inl rfl)
  refine ⟨h.writeComplete _ ⟨queryBytes, rules,
    ⟨⟨queryMessage sentAttempt, sender_decodes_to (by decide +kernel), rfl⟩,
      by decide +kernel, rules.1⟩, Or.inl (by decide)⟩, ?_⟩
  intro route out hw
  obtain ⟨_, he, hfits⟩ := (h.writeSound _ _ hw).2
  refine ⟨he, ?_⟩
  rcases hfits with hl | ⟨_, hn, _⟩
  · exact hl
  · cases hn

end Client

/-! ## The lookup times out, or is sent again

RFC 1035 section 7.2: a resolver bounds the time a request may take and
retransmits after its retry delay; RFC 1034 section 5.3.1 has the stub do
the same. The engine's `advance` finishes a lookup at its deadline before
the scheduling pass, and the pass must resend a due lookup that has a draw
(`ServiceOne` has no quiet step for it). -/

theorem afterDrain_eq (d : Nat) : afterDrain d = { lookups := [pendingSent d] } := rfl

def timeoutOut : Output := .result 7 (.failed .timeout)

def timeoutInputs : List Input := clientPrefixInputs ++ [.tick 30000, .drain]

/-- `advance` from time 0 on a state holding one lookup that is past its
deadline: the lookup is finished with `timeout`. -/
theorem advance_timeout (cfg : Config) (p : Pending) (e : Nat) (hdl : p.request.deadline ≤ e) :
    advance cfg { lookups := [p] } e =
      { now := e, output := [.result p.request.handle (.failed .timeout)] } := by
  simp [advance, expireAsked, finish, clearQueries, enqueue, hdl]

/-- `advance` from time 0 on a state holding one lookup before its deadline
with work left: only the clock moves. -/
theorem advance_keep (cfg : Config) (p : Pending) (ds : List (Fin (2^16) × Fin (2^16))) (e : Nat)
    (hdl : e < p.request.deadline) (hr : p.remaining ≠ 0) :
    advance cfg { lookups := [p], draws := ds } e = { now := e, lookups := [p], draws := ds } := by
  have hdl' : ¬ p.request.deadline ≤ e := by omega
  simp [advance, expireAsked, hdl', hr]

theorem timeout_advance (d : Nat) :
    advance modelConfig (afterDrain d) 30000 = { now := 30000, output := [timeoutOut] } :=
  advance_timeout modelConfig (pendingSent d) 30000 (show lookupReq.deadline ≤ 30000 by decide)

/-- The second entropy draw, for the retransmission. -/
def drawId2 : Fin (2^16) := 4661
def drawPort2 : Fin (2^16) := 50002

def retryRoute : Route := .udp ⟨clientAddr, drawPort2⟩ upstream
def retryAttempt : Attempt := ⟨retryRoute, drawId2, wwwQuestion, none, 10000⟩
def retryOut : Output := .query retryRoute (queryMessage retryAttempt)

def retryInputs : List Input := clientPrefixInputs ++ [.entropy drawId2 drawPort2, .tick 10000, .drain]

/-- After the second draw and ten seconds. -/
def beforeRetry (d : Nat) : State :=
  { now := 10000, lookups := [pendingSent d], draws := [(drawId2, drawPort2)] }

theorem retry_advance (d : Nat) :
    advance modelConfig { lookups := [pendingSent d], draws := [(drawId2, drawPort2)] } 10000 =
      beforeRetry d :=
  advance_keep modelConfig (pendingSent d) _ 10000 (show 10000 < lookupReq.deadline by decide)
    (show 128 - 1 ≠ 0 by decide)

theorem pendingSent_eligible (d : Nat) : eligibleServers modelConfig (pendingSent d) = [upstream] := by
  have : eligibleServers modelConfig (pendingSent d) = eligibleServers modelConfig (pendingSent 0) :=
    rfl
  rw [this]
  decide

theorem retryAttempt_allowed {d : Nat} (hd : d ≤ 10000) :
    SendAllowed modelConfig (beforeRetry d) (pendingSent d) upstream retryAttempt 7500 := by
  have hnext : NextServer modelConfig (pendingSent d) upstream := by
    have : NextServer modelConfig (pendingSent d) upstream ↔
        NextServer modelConfig (pendingSent 0) upstream := Iff.rfl
    rw [this]
    decide
  refine ⟨⟨List.mem_singleton.mpr rfl, show (10000 : Nat) < 30000 by decide,
    show 0 + d ≤ 10000 by omega, show 0 < 128 - 1 by decide, hnext, rfl, rfl, rfl, ⟨?_, ?_⟩, rfl, rfl,
    ⟨source, List.mem_singleton.mpr rfl, rfl⟩, by decide, by decide, show RetryDelay modelConfig [] _ _ 7500 by
      unfold RetryDelay; decide⟩, drawPort2, [], rfl, rfl⟩
  · intro other ho old hold hroute
    simp only [beforeRetry, List.mem_singleton] at ho
    subst ho
    simp only [pendingSent, List.mem_singleton] at hold
    subst hold
    exact absurd hroute (by decide)
  · intro other ho hne
    simp only [beforeRetry, List.mem_singleton] at ho
    subst ho
    exact absurd rfl hne

/-- RFC 5452 section 9.2: the retransmission takes the next draw's ID and
port, to the one live server. -/
theorem retry_forced {d d' : Nat} {e : Endpoint} {a : Attempt}
    (h : SendAllowed modelConfig (beforeRetry d) (pendingSent d) e a d') :
    e = upstream ∧ a = retryAttempt := by
  obtain ⟨⟨_, _, _, _, hnext, hsent, hq, hopt, _, hroute⟩, port, rest, hdraw, hport⟩ := h
  have he : e = upstream := by
    have hmem := hnext.1
    rw [pendingSent_eligible] at hmem
    exact List.mem_singleton.mp hmem
  subst he
  refine ⟨rfl, ?_⟩
  simp only [beforeRetry, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, hp⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | tcp k => exact absurd hroute.1 (by simp [pendingSent, pending0, pendingW])
  | udp l r =>
    obtain ⟨_, hr, ⟨src, hsrc, haddr⟩, _, _⟩ := hroute
    simp only [modelConfig, List.mem_singleton] at hsrc
    subst hsrc
    rcases l with ⟨laddr, lport⟩
    simp only [pendingSent, pending0, pendingW, beforeRetry] at hid hport hr haddr hsent hq hopt
    subst hid hr hsent hq hopt
    rw [← hp] at hport
    subst hport
    rw [← haddr]
    rfl

section Retry

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every engine that meets the obligations finishes the lookup with
`timeout` on the tick that reaches its deadline, whatever retry delay it
chose. -/
theorem timeoutRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) timeoutInputs).1 =
      [none, none, none, some queryOut, none, some timeoutOut] := by
  have hc := modelConfig_admitted
  obtain ⟨hpre, d, _, a4⟩ := clientPrefix h
  obtain ⟨o5, T5, hT5, a5⟩ := a4.next h hc (i := .tick 30000) trivial
      (P := fun t => t = { now := 30000, output := [timeoutOut] }) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [timeout_advance] at hs
    have hmid := service_nil_inv hs
    subst hmid
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, by decide⟩)
  subst hT5
  obtain ⟨o6, _, _, _⟩ := a5.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv rfl ht)
  rw [timeoutInputs, run_append, hpre]
  simp only [run_cons, run_nil, o5, o6, List.cons_append, List.nil_append]

/-- Every engine that meets the obligations, given a second draw, sends the
lookup again once its retry delay has passed and the deadline has not: a new
transmission with the second draw's ID and port. -/
theorem retryRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) retryInputs).1 =
      [none, none, none, some queryOut, none, none, some retryOut] := by
  have hc := modelConfig_admitted
  obtain ⟨hpre, d, hd, a4⟩ := clientPrefix h
  obtain ⟨o5, T5, hT5, a5⟩ := a4.next h hc (i := .entropy drawId2 drawPort2)
    rfl
    (fun _ _ ht => entropy_inv ht)
  rw [afterDrain_eq] at hT5
  change T5 = { lookups := [pendingSent d], draws := [(drawId2, drawPort2)] } at hT5
  subst hT5
  obtain ⟨o6, T6, hT6, a6⟩ := a5.next h hc (i := .tick 10000) trivial
      (P := fun t => t.output = [retryOut]) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [retry_advance] at hs
    obtain ⟨e, a, d', hallowed, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (show 0 + d ≤ 10000 by omega) rfl (by simp [beforeRetry])
      ⟨_, _, _, retryAttempt_allowed hd⟩ (service_one_inv hs)
    obtain ⟨rfl, rfl⟩ := retry_forced hallowed
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, rfl⟩)
  obtain ⟨o7, _, _, _⟩ := a6.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv hT6 ht)
  rw [retryInputs, run_append, hpre]
  simp only [run_cons, run_nil, o5, o6, o7, List.cons_append, List.nil_append]

end Retry

/-! ## The lookup runs out of work

RFC 1035 section 7.1: a resolver bounds the work a request may cause; the
engine's budget is `Config.workLimit`, charged one unit per transmission.
`advance` finishes a lookup with no work left with `exhausted`, before the
scheduling pass. The run uses a configuration with one unit of work, the
same as `modelConfig` otherwise. -/

/-- `modelConfig` with one unit of work per lookup. -/
def tightConfig : Config := { modelConfig with workLimit := 1, workPositive := by decide }

theorem tightConfig_admitted : Admitted tightConfig := modelConfig_admitted

/-- `advance` from time 0 on a state holding one lookup before its deadline
with no work left: the lookup is finished with `exhausted`. -/
theorem advance_exhausted (cfg : Config) (p : Pending) (e : Nat) (hdl : e < p.request.deadline)
    (hr : p.remaining = 0) :
    advance cfg { lookups := [p] } e =
      { now := e, output := [.result p.request.handle (.failed .exhausted)] } := by
  have hdl' : ¬ p.request.deadline ≤ e := by omega
  simp [advance, expireAsked, finish, clearQueries, enqueue, hdl', hr]

/-- The one-unit lookup after its send, with retry delay `d`: no work left. -/
def pendingSentT (d : Nat) : Pending :=
  { pendingW 1 with
    attempts := [sentAttempt]
    round := nextRound tightConfig (pendingW 1) upstream
    sentTo := [(upstream, false)]
    middleSizeTried := false || (!false && false && 1280 ≤ 4096 && 4096 ≤ 1410)
    preferred := none
    next := 0 + d
    remaining := 1 - 1 }

def exhaustedOut : Output := .result 7 (.failed .exhausted)

def exhaustInputs : List Input :=
  [.lookup lookupReq, .entropy drawId drawPort, .tick 0, .drain, .tick 0, .drain]

section Exhaust

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every engine that meets the obligations, with one unit of work per
lookup, spends it on the first transmission and finishes the lookup with
`exhausted` on the next tick, well before its deadline. -/
theorem exhaustRun (h : Obligations impl host) :
    (impl.run (impl.start tightConfig) exhaustInputs).1 =
      [none, none, none, some queryOut, none, some exhaustedOut] := by
  have hc := tightConfig_admitted
  obtain ⟨o1, T1, hT1, a1⟩ := (At.start h hc).next h hc (i := .lookup lookupReq) trivial
    (fun _ _ ht => lookup_inv lookupReq_valid (by decide) (by decide) ht)
  have hT1' : T1 = { lookups := [pendingW 1] } := by rw [hT1]; decide
  subst hT1'
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .entropy drawId drawPort) rfl
    (fun _ _ ht => entropy_inv ht)
  have hT2' : T2 = afterEntropyW 1 := by rw [hT2]; decide
  subst hT2'
  have hadv : advance tightConfig (afterEntropyW 1) 0 = afterEntropyW 1 := by decide
  obtain ⟨o3, T3, ⟨d, hT3⟩, a3⟩ := a2.next h hc (i := .tick 0) trivial
      (P := fun t => ∃ d, t = sentState tightConfig (afterEntropyW 1) (pendingW 1) sentAttempt upstream d)
      (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    have hallowed : SendAllowed tightConfig (afterEntropyW 1) (pendingW 1) upstream sentAttempt 7500 :=
      sentAttempt_allowedW 1 (by decide)
    obtain ⟨e, a, d, hsend, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (by decide) rfl (by decide) ⟨_, _, _, hallowed⟩ (service_one_inv hs)
    obtain ⟨rfl, rfl⟩ := sendAllowed_forcedW 1 hsend
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, d, rfl⟩)
  subst hT3
  obtain ⟨o4, T4, hT4, a4⟩ := a3.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv (show (sentState tightConfig (afterEntropyW 1) (pendingW 1) sentAttempt
      upstream d).output = [queryOut] from rfl) ht)
  change T4 = { lookups := [pendingSentT d] } at hT4
  subst hT4
  obtain ⟨o5, T5, hT5, a5⟩ := a4.next h hc (i := .tick 0) trivial
      (P := fun t => t = { now := 0, output := [exhaustedOut] }) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [advance_exhausted tightConfig (pendingSentT d) 0 (show 0 < lookupReq.deadline by decide)
      (show 1 - 1 = 0 from rfl)] at hs
    have hmid := service_nil_inv hs
    subst hmid
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, rfl⟩)
  subst hT5
  obtain ⟨o6, _, _, _⟩ := a5.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv rfl ht)
  simp only [exhaustInputs, run_cons, run_nil, o1, o2, o3, o4, o5, o6]

end Exhaust

/-! ## TC sends the lookup over TCP

RFC 2181 section 9: a client that receives a reply with TC set "should
ignore that response, and query again, using a mechanism, such as a TCP
connection, that will permit larger replies". RFC 7766 sections 5 and 6:
the stub opens a TCP connection to the server that truncated, sends the
query as one frame once TCP confirms the connection, and matches the reply
on that connection. -/

/-- The server's truncated reply: ID 4660, QR and TC, the question. -/
def tcMsg : Message :=
  ⟨⟨drawId, true, 0, false, true, false, false, 0, 0⟩, [wwwQuestion], [], [], []⟩

def tcBytes : Bytes :=
  [18, 52, 130, 0, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

/-- The lookup after the TC reply: TCP to the server that truncated, its
earlier attempts dropped, one unit of work spent. -/
def pendingTc : Pending :=
  { pendingSent 0 with
    tcp := true
    preferred := some upstream
    next := 0
    attempts := []
    remaining := 128 - 1 - 1 }

/-- The state after the TC reply: the RTT sample of the unambiguous first
transmission is kept (RFC 1035 section 7.2). -/
def afterTc : State :=
  { lookups := [pendingTc], rtts := [(⟨clientAddr, drawPort⟩, upstream, 0)] }

theorem tcMsg_matches (d : Nat) :
    ReplyMatches (afterDrain d) queryRoute tcMsg (pendingSent d) 24 := by
  refine ⟨?_, show (0 : Nat) < 30000 by decide, rfl, sentAttempt, List.mem_singleton.mpr rfl,
    ⟨rfl, rfl, rfl, rfl, Or.inr ⟨wwwQuestion, rfl, rfl, rfl, rfl⟩⟩, show 24 ≤ 512 by decide⟩
  show pendingSent d ∈ (afterSend d).lookups
  rw [afterSend_lookups]
  exact List.mem_singleton.mpr rfl

theorem tcMsg_classify (d : Nat) : classify modelConfig 0 (pendingSent d) tcMsg = .tcp := by
  have : classify modelConfig 0 (pendingSent d) tcMsg = classify modelConfig 0 (pendingSent 0) tcMsg :=
    rfl
  rw [this]
  decide

theorem tc_state (d : Nat) :
    retryTcp (recordRtt (afterDrain d) (pendingSent d) queryRoute) (pendingSent d) upstream = afterTc := by
  simp [retryTcp, recordRtt, Admission.eraseKey, clearQueries, afterDrain_eq, afterTc, pendingTc,
    pendingSent, queryRoute,
    sentAttempt]

/-- A reply that matches exactly one lookup, and that `classify` sends to
TCP, moves that lookup to TCP at the server it came from. -/
theorem truncated_inv {cfg : Config} {s : State} {r : Route} {m : Message} {size : Nat}
    {p : Pending} {e : Endpoint} (hc : connected s r = true)
    (hp : ReplyMatches (touch s r) r m p size)
    (huniq : ∀ p', ReplyMatches (touch s r) r m p' size → p' = p)
    (hcl : classify cfg s.now p m = .tcp) (hre : remoteFor (touch s r) r = some e)
    {o : Option Output} {t : State} (h : Transition cfg s (.message r m size) o t) :
    o = none ∧ t = retryTcp (recordRtt (touch s r) p r) p e := by
  have hqr := replyMatches_qr hp
  have hcl' : classify cfg (touch s r).now p m = .tcp := by rw [touch_now]; exact hcl
  cases h with
  | staleMessage =>
    rename_i hn
    rw [hc] at hn
    cases hn
  | receive =>
    rename_i _ hR
    refine ⟨rfl, ?_⟩
    cases hR with
    | unrelated => rename_i hn; exact absurd ⟨p, hp⟩ hn
    | finish => rename_i p' _ hm hk; rw [huniq p' hm, hcl'] at hk; cases hk
    | canonical => rename_i p' _ _ _ hm hk; rw [huniq p' hm, hcl'] at hk; cases hk
    | truncated =>
      rename_i p' e' hm _ he'
      rw [hre] at he'
      cases he'
      rw [huniq p' hm]
    | serverFault => rename_i p' _ _ hm hk _; rw [huniq p' hm, hcl'] at hk; cases hk
    | ednsFallback => rename_i p' hm hk _; rw [huniq p' hm, hcl'] at hk; cases hk
    | ednsFail => rename_i p' hm hk; rw [huniq p' hm, hcl'] at hk; cases hk
    | notForServer => rename_i hq _; rw [hqr] at hq; cases hq
    | serverOversize => rename_i hq _; rw [hqr] at hq; cases hq
    | error => rename_i hq _ _ _ _; rw [hqr] at hq; cases hq
    | question => rename_i hq _ _ _ _ _; rw [hqr] at hq; cases hq
    | busy => rename_i hq _ _ _ _ _; rw [hqr] at hq; cases hq
    | busyUdpDrop => rename_i _ hq _ _ _ _; rw [hqr] at hq; cases hq

/-- No send has a shape on TCP without a connection, nor on UDP for a TCP
lookup. -/
theorem no_shape_unconnected {cfg : Config} {s : State} {p : Pending} {e : Endpoint} {a : Attempt}
    {d : Nat} (hconn : s.connections = []) (htcp : p.tcp = true) : ¬ SendShape cfg s p e a d := by
  intro ⟨_, _, _, _, _, _, _, _, _, hroute⟩
  revert hroute
  cases a.route with
  | udp l r => intro hr; rw [htcp] at hr; cases hr.1
  | tcp k =>
    intro ⟨_, _, c, hc, _⟩
    rw [hconn] at hc
    cases hc

/-- A due TCP lookup with no connection and no open in progress to its one
next server opens a connection from the one source: no other scheduling
step applies. -/
theorem serviceOne_open_inv {cfg : Config} {p : Pending} {s t : State} {l e : Endpoint}
    (hp : p ∈ s.lookups) (hn : p.next ≤ s.now) (htcp : p.tcp = true) (hconn : s.connections = [])
    (hopen : s.opening = []) (hdraws : s.draws = []) (hsrc : cfg.sources = [l])
    (hfam : SameFamily l e) (hnext : ∀ x, NextServer cfg p x ↔ x = e) (h : ServiceOne cfg p s t) :
    t = startOpen cfg s p l e := by
  cases h with
  | absent => rename_i hn'; exact absurd hp hn'
  | early => rename_i hlt; exact absurd hn (Nat.not_le.mpr hlt)
  | send => rename_i ha; exact absurd ha.1 (no_shape_unconnected hconn htcp)
  | awaitEntropy =>
    rename_i hs
    obtain ⟨_, _, _, hs⟩ := hs
    exact absurd hs (no_shape_unconnected hconn htcp)
  | discardDraw => rename_i hd _ _; rw [hdraws] at hd; cases hd
  | «open» =>
    rename_i l' e' _ _ _ hns hl' _ _ _
    rw [hsrc, List.mem_singleton] at hl'
    rw [hl', (hnext e').mp hns]
  | waitingOpen => rename_i _ _ _ _ _ _ ho; simp [hasOpening, hopen] at ho
  | exhaustedServers => rename_i hn'; exact absurd ⟨e, (hnext e).mpr rfl⟩ hn'
  | resourceFailure =>
    rename_i hor
    rcases hor with ht | hs
    · rw [htcp] at ht; cases ht
    · exact absurd ⟨e, l, (hnext e).mpr rfl, by rw [hsrc]; exact List.mem_singleton.mpr rfl, hfam⟩ hs
  | busyConnection => rename_i _ _ _ _ _ hc _; simp [hasConnection, hconn] at hc

/-- A due lookup with a draw in hand, whose every next server has a
connection a send can use, is sent: neither waiting nor opening applies. -/
theorem serviceOne_sendConnected_inv {cfg : Config} {p : Pending} {s t : State}
    (hp : p ∈ s.lookups) (hn : p.next ≤ s.now) (hdraw : s.draws ≠ [])
    (hallowed : ∃ e a d, SendAllowed cfg s p e a d)
    (hconn : ∀ e, NextServer cfg p e → hasConnection s e = true ∧ ∃ a d, SendShape cfg s p e a d)
    (h : ServiceOne cfg p s t) :
    ∃ e a d, SendAllowed cfg s p e a d ∧ t = sentState cfg s p a e d := by
  cases h with
  | absent => rename_i hn'; exact absurd hp hn'
  | early => rename_i hlt; exact absurd hn (Nat.not_le.mpr hlt)
  | send => rename_i e a d ha; exact ⟨e, a, d, ha, rfl⟩
  | awaitEntropy => rename_i hd _; exact absurd hd hdraw
  | discardDraw => rename_i hn'; exact absurd hallowed hn'
  | «open» => rename_i _ e _ _ _ hns _ _ hhc _; rw [(hconn e hns).1] at hhc; cases hhc
  | waitingOpen => rename_i e _ _ _ hns hhc _; rw [(hconn e hns).1] at hhc; cases hhc
  | exhaustedServers =>
    rename_i hn'
    obtain ⟨e, _, _, ha⟩ := hallowed
    exact absurd ⟨e, ha.1.2.2.2.2.1⟩ hn'
  | resourceFailure =>
    rename_i hn' _
    obtain ⟨e, a, d, ha⟩ := hallowed
    exact absurd ⟨e, a, d, ha.1⟩ hn'
  | busyConnection => rename_i e _ _ _ hns _ hn'; exact absurd (hconn e hns).2 hn'

theorem pendingTc_next (x : Endpoint) : NextServer modelConfig pendingTc x ↔ x = upstream := by
  constructor
  · intro hx
    have hmem := hx.1
    rw [show eligibleServers modelConfig pendingTc = [upstream] by decide] at hmem
    exact List.mem_singleton.mp hmem
  · rintro rfl
    decide

/-- After the open: the lookup charged one more unit, the open pending for
`tcpWait`, and the connect request queued. -/
def afterOpen : State := startOpen modelConfig afterTc pendingTc source upstream

def pendingOpen : Pending := { pendingTc with remaining := 128 - 1 - 1 - 1 }

theorem afterOpen_eq : afterOpen =
    { lookups := [pendingOpen], rtts := afterTc.rtts, opening := [(source, upstream, 10000)],
      output := [.connect source upstream] } := by
  decide

/-- The client connection TCP confirms, from the stub's source endpoint. -/
def clientConn : Connection := ⟨1, source, upstream, true, 0, none⟩

def connectedState : State :=
  { lookups := [pendingOpen], rtts := afterTc.rtts, connections := [clientConn] }

/-- The third draw; only its ID matters on TCP. -/
def drawId3 : Fin (2^16) := 4662
def drawPort3 : Fin (2^16) := 50003

def withDraw3 : State := { connectedState with draws := [(drawId3, drawPort3)] }

def tcpAttempt : Attempt := ⟨.tcp 1, drawId3, wwwQuestion, none, 0⟩
def tcpQueryOut : Output := .query (.tcp 1) (queryMessage tcpAttempt)

theorem pendingOpen_next (x : Endpoint) : NextServer modelConfig pendingOpen x ↔ x = upstream := by
  constructor
  · intro hx
    have hmem := hx.1
    rw [show eligibleServers modelConfig pendingOpen = [upstream] by decide] at hmem
    exact List.mem_singleton.mp hmem
  · rintro rfl
    decide

theorem tcpAttempt_shape :
    SendShape modelConfig withDraw3 pendingOpen upstream tcpAttempt modelConfig.tcpWait := by
  refine ⟨List.mem_singleton.mpr rfl, by decide, by decide, by decide, (pendingOpen_next _).mpr rfl,
    rfl, rfl, rfl, ⟨?_, ?_⟩, rfl, rfl, clientConn, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  · intro other ho old hold
    simp only [withDraw3, connectedState, List.mem_singleton] at ho
    subst ho
    rw [show pendingOpen.attempts = [] from rfl] at hold; cases hold
  · intro other ho _ old hold
    simp only [withDraw3, connectedState, List.mem_singleton] at ho
    subst ho
    rw [show pendingOpen.attempts = [] from rfl] at hold; cases hold

theorem tcpAttempt_allowed :
    SendAllowed modelConfig withDraw3 pendingOpen upstream tcpAttempt modelConfig.tcpWait :=
  ⟨tcpAttempt_shape, drawPort3, [], rfl, trivial⟩

/-- RFC 5452 section 9.2 and RFC 7766 section 6.2.1: the TCP send uses the
one connection to the server, the next draw's ID, and the TCP wait. -/
theorem tcp_forced {e : Endpoint} {a : Attempt} {d : Nat}
    (h : SendAllowed modelConfig withDraw3 pendingOpen e a d) : e = upstream ∧ a = tcpAttempt ∧
      d = modelConfig.tcpWait := by
  obtain ⟨⟨_, _, _, _, hnext, hsent, hq, hopt, _, hroute⟩, port, rest, hdraw, _⟩ := h
  have he := (pendingOpen_next e).mp hnext
  subst he
  simp only [withDraw3, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, _⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | udp l r => exact absurd hroute.1 (by decide)
  | tcp k =>
    obtain ⟨_, hd, c, hc, hk, _, _⟩ := hroute
    simp only [withDraw3, connectedState, List.mem_singleton] at hc
    subst hc
    simp only at hid hsent hq hopt hk
    subst hid hsent hq hopt hk
    exact ⟨rfl, rfl, hd⟩

def afterTcpSend : State :=
  sentState modelConfig withDraw3 pendingOpen tcpAttempt upstream modelConfig.tcpWait

/-- The lookup after the TCP send: the attempt kept, the TCP wait armed. -/
def pendingTcpSent : Pending :=
  { pendingOpen with
    attempts := [tcpAttempt]
    round := []
    sentTo := pendingOpen.sentTo ++ [(upstream, true)]
    preferred := none
    next := modelConfig.tcpWait
    remaining := pendingOpen.remaining - 1 }

/-- The server's reply on the connection: ID 4662, QR, AA, the question and
the address. -/
def tcpReply : Message :=
  ⟨⟨drawId3, true, 0, true, false, false, false, 0, 0⟩, [wwwQuestion], [wwwAddress], [], []⟩

def tcpReplyBytes : Bytes :=
  [18, 54, 132, 0, 0, 1, 0, 1, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1,
   192, 12, 0, 1, 0, 1, 0, 0, 1, 44, 0, 4, 192, 0, 2, 80]

def tcInputs : List Input :=
  clientPrefixInputs ++
    [.message queryRoute tcMsg 24, .tick 0, .drain, .established clientConn,
      .entropy drawId3 drawPort3, .tick 0, .drain, .message (.tcp 1) tcpReply 40, .drain]

/-- The 24 octets of the TCP query, in its frame: length 24, ID 4662, RD,
the question. -/
def tcpQueryFrame : Bytes :=
  [0, 24, 18, 54, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

section Tc

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every engine that meets the obligations, after the UDP query of
`clientPrefix`, takes the TC reply as a reason to use TCP: on the next tick
it asks TCP to connect from its source to the server that truncated; once
TCP confirms the connection and a draw arrives, it sends the query on that
connection with the draw's ID; the reply on the connection finishes the
lookup with the address. -/
theorem tcRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) tcInputs).1 =
      [none, none, none, some queryOut, none, none, some (.connect source upstream), none, none,
        none, some tcpQueryOut, none, some lookupResult] := by
  have hc := modelConfig_admitted
  obtain ⟨hpre, d, _, a4⟩ := clientPrefix h
  have hbelow : UdpBelow modelConfig ⟨clientAddr, drawPort⟩ upstream :=
    ⟨by decide, by decide, Or.inr ⟨source, List.mem_singleton.mpr rfl, rfl⟩⟩
  obtain ⟨o5, T5, hT5, a5⟩ := a4.next h hc (i := .message queryRoute tcMsg 24)
      ⟨hbelow, by change 0 < 2 ∧ 255 < 65536; decide,
        ⟨tcBytes, by decide, by decide, decodes_to (by decide +kernel)⟩⟩
      (P := fun t => t = afterTc) (by
    intro o t ht
    have huniq : ∀ p', ReplyMatches (touch (afterDrain d) queryRoute) queryRoute tcMsg p' 24 →
        p' = pendingSent d := by
      intro p' hp'
      have hmem : p' ∈ (afterSend d).lookups := hp'.1
      rw [afterSend_lookups] at hmem
      exact List.mem_singleton.mp hmem
    obtain ⟨ho, rfl⟩ := truncated_inv (s := afterDrain d) (p := pendingSent d) (e := upstream) rfl
      (tcMsg_matches d) huniq (tcMsg_classify d) rfl ht
    exact ⟨ho, tc_state d⟩)
  subst hT5
  obtain ⟨o6, T6, hT6, a6⟩ := a5.next h hc (i := .tick 0) trivial (P := fun t => t = afterOpen) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [show advance modelConfig afterTc 0 = afterTc by decide] at hs
    have hmid := serviceOne_open_inv (List.mem_singleton.mpr rfl) (by decide) rfl rfl rfl rfl rfl
      (by decide)
      pendingTc_next (service_one_inv hs)
    subst hmid
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, by decide⟩)
  subst hT6
  obtain ⟨o7, T7, hT7, a7⟩ := a6.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv (by rw [afterOpen_eq]) ht)
  subst hT7
  obtain ⟨o8, T8, hT8, a8⟩ := a7.next h hc (i := .established clientConn)
    ⟨(show Establishment modelConfig { afterOpen with output := [] } clientConn by
      rw [afterOpen_eq]
      exact ⟨fun _ hold => absurd hold (by simp), rfl, rfl,
        Or.inl ⟨rfl, 10000, List.mem_singleton.mpr rfl⟩, by decide, by decide⟩), by decide⟩
    (P := fun t => t = connectedState) (fun _ _ ht => by
      obtain ⟨ho, rfl⟩ := established_inv ht
      exact ⟨ho, by rw [afterOpen_eq]; decide⟩)
  subst hT8
  obtain ⟨o9, T9, hT9, a9⟩ := a8.next h hc (i := .entropy drawId3 drawPort3) rfl
    (P := fun t => t = withDraw3) (fun _ _ ht => by
      obtain ⟨ho, rfl⟩ := entropy_inv ht
      exact ⟨ho, rfl⟩)
  subst hT9
  obtain ⟨o10, T10, hT10, a10⟩ := a9.next h hc (i := .tick 0) trivial
      (P := fun t => t = afterTcpSend) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [show advance modelConfig withDraw3 0 = withDraw3 by decide] at hs
    obtain ⟨e, a, d', hallowed, rfl⟩ := serviceOne_sendConnected_inv (List.mem_singleton.mpr rfl)
      (by decide) (by decide) ⟨_, _, _, tcpAttempt_allowed⟩
      (fun e he => by
        rw [(pendingOpen_next e).mp he]
        exact ⟨by decide, _, _, tcpAttempt_shape⟩)
      (service_one_inv hs)
    obtain ⟨rfl, rfl, rfl⟩ := tcp_forced hallowed
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, by decide⟩)
  subst hT10
  obtain ⟨o11, T11, hT11, a11⟩ := a10.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv (show afterTcpSend.output = [tcpQueryOut] by decide) ht)
  subst hT11
  obtain ⟨o12, T12, hT12, a12⟩ := a11.next h hc (i := .message (.tcp 1) tcpReply 40)
      ⟨by decide, ⟨tcpReplyBytes, by decide, by decide, decodes_to (by decide +kernel)⟩⟩
      (P := fun t => t.output = [lookupResult]) (by
    intro o t ht
    have hlookups : (touch { afterTcpSend with output := [] } (.tcp 1)).lookups = [pendingTcpSent] := by
      decide
    have hmatch : ReplyMatches (touch { afterTcpSend with output := [] } (.tcp 1)) (.tcp 1) tcpReply
        pendingTcpSent 40 := by
      refine ⟨by rw [hlookups]; exact List.mem_singleton.mpr rfl, by decide, by decide, tcpAttempt,
        List.mem_singleton.mpr rfl, ⟨rfl, rfl, rfl, rfl, Or.inr ⟨wwwQuestion, rfl, rfl, rfl, rfl⟩⟩,
        show 40 ≤ 65535 by decide⟩
    obtain ⟨ho, rfl⟩ := finish_inv (s := { afterTcpSend with output := [] })
      (res := .data [wwwAddress] []) rfl hmatch
      (fun p' hp' => by
        have hmem := hp'.1
        rw [hlookups] at hmem
        exact List.mem_singleton.mp hmem)
      (by decide) ht
    exact ⟨ho, by decide⟩)
  obtain ⟨o13, _, _, _⟩ := a12.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv hT12 ht)
  rw [tcInputs, run_append, hpre]
  simp only [run_cons, run_nil, o5, o6, o7, o8, o9, o10, o11, o12, o13, List.cons_append,
    List.nil_append]

/-- Every host that meets the obligations writes the TCP query, and every
write is one frame: the two-octet length and an encoding of the query
(RFC 1035 section 4.2.2, RFC 7766 section 8). -/
theorem tcp_query_write (h : Obligations impl host) :
    (host.write tcpQueryOut).isSome ∧
    ∀ route out, host.write tcpQueryOut = some (route, out) →
      ∃ b, Dns.Encodes (queryMessage tcpAttempt) b ∧ out = Dns.tcpFrame b := by
  have rules := queryMessage_querySenderRules tcpAttempt (Or.inl rfl)
  refine ⟨h.writeComplete _ ⟨tcpQueryFrame, rules, tcpQueryFrame.drop 2,
    ⟨⟨queryMessage tcpAttempt, sender_decodes_to (by decide +kernel), rfl⟩, by decide +kernel,
      rules.1⟩, by decide, by decide⟩, ?_⟩
  intro route out hw
  obtain ⟨_, b, he, _, hout⟩ := (h.writeSound _ _ hw).2
  exact ⟨b, he, hout⟩

end Tc

/-! ## Capacity and closing runs (TCP)

RFC 7766 sections 6.2.1.1, 6.2.3 and 6.2.4. -/

/-- A server connection from `peer` accepted on the listener. -/
def serverConn : Connection := ⟨1, listener, peer, false, 0, none⟩

/-- A second pipelined query, ID 1235. -/
def secondQuery : Message :=
  { wwwQuery with header := { wwwQuery.header with id := 1235 } }

def connOpen : State := { connections := [serverConn] }

def connHeld : State :=
  { connections := [serverConn], asked := [⟨0, .tcp 1, wwwQuery, [], 5000⟩], nextHandle := 1 }

/-- The refusal: SERVFAIL for the second query, on its connection. -/
def busyOut : Output := serverOutput modelConfig (.tcp 1) secondQuery ⟨false, 2, [], []⟩ []

theorem busyOut_servFail :
    busyOut = .respond (.tcp 1) (.query secondQuery)
      (responseMessage modelConfig secondQuery ⟨false, 2, [], []⟩) 65535 [] ∧
    (responseMessage modelConfig secondQuery ⟨false, 2, [], []⟩).rcode = Dns.Rcode.servFail ∧
    (responseMessage modelConfig secondQuery ⟨false, 2, [], []⟩).header.id = 1235 := by
  decide

def capacityInputs : List Input :=
  [.established serverConn, .message (.tcp 1) wwwQuery wwwQueryBytes.length,
    .message (.tcp 1) secondQuery wwwQueryBytes.length, .drain]

def closeInputs : List Input :=
  [.established serverConn, .message (.tcp 1) wwwQuery wwwQueryBytes.length, .closed 1]

def idleInputs : List Input := [.established serverConn, .tick 5000, .drain]

theorem serverConn_establishment : Establishment modelConfig {} serverConn := by
  refine ⟨?_, rfl, rfl, Or.inr ⟨rfl, List.mem_singleton.mpr rfl⟩, by decide, by decide⟩
  intro old hold
  cases hold

section Tcp

variable {σ : Type} {impl : Engine σ} {host : Host}

theorem step_established (h : Obligations impl host) :
    (impl.step (impl.start modelConfig) (.established serverConn)).1 = none ∧
    At impl modelConfig (impl.step (impl.start modelConfig) (.established serverConn)).2 connOpen := by
  have hc := modelConfig_admitted
  obtain ⟨o, T, hT, a⟩ := (At.start h hc).next h hc (i := .established serverConn)
    ⟨serverConn_establishment, by decide⟩ (fun _ _ ht => established_inv ht)
  have hT' : T = connOpen := by rw [hT]; decide
  subst hT'
  exact ⟨o, a⟩

theorem step_held (h : Obligations impl host) {st : σ} (ha : At impl modelConfig st connOpen) :
    (impl.step st (.message (.tcp 1) wwwQuery wwwQueryBytes.length)).1 = none ∧
    At impl modelConfig (impl.step st (.message (.tcp 1) wwwQuery wwwQueryBytes.length)).2
      connHeld := by
  have hc := modelConfig_admitted
  obtain ⟨o, T, hT, a⟩ := ha.next h hc (i := .message (.tcp 1) wwwQuery wwwQueryBytes.length)
    ⟨by decide, ⟨wwwQueryBytes, rfl, by decide, wwwQueryBytes_decode⟩⟩
    (fun _ _ ht => question_inv rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun x hx => serverRoute_tcp hx) ht)
  have hT' : T = connHeld := by rw [hT]; decide
  subst hT'
  exact ⟨o, a⟩

/-- RFC 7766 section 6.2.1.1 and the capacity rule: with room for one held
query, every engine that meets the obligations holds the first pipelined
query and refuses the second with SERVFAIL on the same connection, rather
than growing without bound or dropping it silently. -/
theorem capacityRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) capacityInputs).1 = [none, none, none, some busyOut] := by
  have hc := modelConfig_admitted
  obtain ⟨o1, a1⟩ := step_established h
  obtain ⟨o2, a2⟩ := step_held h a1
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc
    (i := .message (.tcp 1) secondQuery wwwQueryBytes.length)
    ⟨by decide, ⟨4 :: 211 :: wwwQueryBytes.drop 2, by decide, by decide,
      decodes_to (by decide +kernel)⟩⟩
    (P := fun t => t.output = [busyOut])
    (fun _ _ ht => by
      obtain ⟨ho, rfl⟩ := busy_inv rfl (by decide) (by decide) (by decide) (by decide)
        (by decide) ht
      exact ⟨ho, rfl⟩)
  obtain ⟨o4, T4, _, _⟩ := a3.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv hT3 ht)
  simp only [capacityInputs, run_cons, run_nil, o1, o2, o3, o4]

/-- The old flood retained one held question and another refusal for every
unread query. The admitted witness reaches the first refusal, fills its
two reservations, and leaves further TCP messages with the provider. -/
def floodState (n : Nat) : State := { connHeld with output := List.replicate n busyOut }

theorem floodState_retained (n : Nat) : serverRetained (floodState n) = 1 + n := by
  have hbusy : busyOut.isResponse = true := rfl
  simp [floodState, connHeld, serverRetained, hbusy]

/-- The raw relation formerly admitted another appended refusal for every
message. Its provider admission requirement now rules this schedule out. -/
theorem busyFlood_transition (n : Nat) :
    Transition modelConfig (floodState n)
      (.message (.tcp 1) secondQuery wwwQueryBytes.length) none (floodState (n + 1)) := by
  have hstate : floodState (n + 1) = enqueue (touch (floodState n) (.tcp 1)) busyOut := by
    simp [floodState, enqueue, touch, connHeld, serverConn, List.replicate_succ']
  rw [hstate]
  apply Transition.receive _ _ _ _ _ (by rfl)
  apply Receive.busy
  · rfl
  · rfl
  · decide
  · decide
  · change 1 ≤ 1
    decide
  · rfl

theorem busyFlood_rejected (n : Nat) (hn : 1 ≤ n) :
    ¬ InputBelow modelConfig (floodState n)
      (.message (.tcp 1) secondQuery wwwQueryBytes.length) := by
  apply tcp_flood_rejected
  rw [floodState_retained]
  change 2 ≤ 1 + n
  omega

/-- This is a run of every engine meeting the obligations, including the
model. It both reaches the output limit and resumes receiving after drain;
the bound is exercised while a real query is still held. -/
theorem capacitySaturation (h : Obligations impl host) :
    impl.view (impl.run (impl.start modelConfig) (capacityInputs.take 3)).2 = floodState 1 ∧
    ¬ InputBelow modelConfig
      (impl.view (impl.run (impl.start modelConfig) (capacityInputs.take 3)).2)
      (.message (.tcp 1) secondQuery wwwQueryBytes.length) ∧
    ServerRoom modelConfig (impl.view (impl.run (impl.start modelConfig) capacityInputs).2) := by
  have hc := modelConfig_admitted
  obtain ⟨o1, a1⟩ := step_established h
  obtain ⟨o2, a2⟩ := step_held h a1
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc
    (i := .message (.tcp 1) secondQuery wwwQueryBytes.length)
    ⟨by decide, ⟨4 :: 211 :: wwwQueryBytes.drop 2, by decide, by decide,
      decodes_to (by decide +kernel)⟩⟩
    (fun _ _ ht => busy_inv rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) ht)
  have heq : T3 = floodState 1 := by rw [hT3]; decide
  subst heq
  obtain ⟨o4, T4, hT4, a4⟩ := a3.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv (show (floodState 1).output = busyOut :: [] from rfl) ht)
  have hs : impl.view (impl.run (impl.start modelConfig) (capacityInputs.take 3)).2 =
      floodState 1 := by
    simpa only [capacityInputs, List.take_succ_cons, List.take_zero, run_cons_snd,
      run_nil_snd] using a3.2
  refine ⟨hs, hs ▸ busyFlood_rejected 1 (by decide), ?_⟩
  simp only [capacityInputs, run_cons_snd, run_nil_snd]
  rw [a4.2, hT4]
  decide

#print axioms busyFlood_rejected
#print axioms busyFlood_transition
#print axioms capacitySaturation

/-- RFC 7766 section 6.2.4: when the connection closes, every engine that
meets the obligations drops it and the question held on it; no reply is
left to send. -/
theorem closeRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) closeInputs).1 = [none, none, none] ∧
    impl.view (impl.run (impl.start modelConfig) closeInputs).2 =
      { nextHandle := 1 } := by
  have hc := modelConfig_admitted
  obtain ⟨o1, a1⟩ := step_established h
  obtain ⟨o2, a2⟩ := step_held h a1
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc (i := .closed 1) trivial
    (fun _ _ ht => closed_inv ht)
  have hT3' : T3 = { nextHandle := 1 } := by rw [hT3]; decide
  subst hT3'
  refine ⟨?_, ?_⟩
  · simp only [closeInputs, run_cons, run_nil, o1, o2, o3]
  · simp only [closeInputs, run_cons_snd, run_nil_snd]
    exact a3.2

/-- RFC 7766 section 6.2.3: an idle server connection is closed by every
engine that meets the obligations once the idle timeout has passed, and
the close is drained for TCP. -/
theorem idleRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) idleInputs).1 = [none, none, some (.close 1)] ∧
    (impl.view (impl.run (impl.start modelConfig) idleInputs).2).connections = [] := by
  have hc := modelConfig_admitted
  obtain ⟨o1, a1⟩ := step_established h
  have hadv : advance modelConfig connOpen 5000 = { connOpen with now := 5000 } := by decide
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .tick 5000) trivial
      (P := fun t => t = { now := 5000, output := [.close 1] }) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    have hmid := service_nil_inv hs
    subst hmid
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, by decide⟩)
  subst hT2
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv rfl ht)
  subst hT3
  refine ⟨?_, ?_⟩
  · simp only [idleInputs, run_cons, run_nil, o1, o2, o3]
  · simp only [idleInputs, run_cons_snd, run_nil_snd]
    rw [a3.2]

end Tcp

/-! ## The host's readers

RFC 1035 sections 4.1.1 and 4.2.2, RFC 7766 sections 6.2.1.1 and 8. -/

theorem delivers_decoded {r : Route} {b : Bytes} {m : Message} {i : Input}
    (hd : Dns.decodeWith receiverProfile b = .ok m) (h : Delivers r b i) :
    i = .message r m b.length := by
  cases i with
  | message r' m' n =>
    obtain ⟨rfl, hm, rfl⟩ := h
    rw [hd] at hm
    cases hm
    rfl
  | malformed r' f =>
    obtain ⟨_, ⟨e, he⟩, _⟩ := h
    rw [hd] at he
    cases he
  | _ => exact h.elim

section Readers

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every host that meets the obligations hands the engine the received
query, decoded, with its 24 octets. -/
theorem deliver_query (h : Obligations impl host) :
    host.deliver serverRoute wwwQueryBytes = .message serverRoute wwwQuery 24 :=
  delivers_decoded wwwQueryBytes_decode (h.deliver _ _)

/-- Cut to its header, the query does not decode; every host that meets the
obligations hands over a failure that keeps the header for a FORMERR and
invents no OPT. -/
theorem deliver_cut (h : Obligations impl host) :
    ∃ f, host.deliver serverRoute (wwwQueryBytes.take 12) = .malformed serverRoute f ∧
      f.header = some wwwQuery.header ∧ f.knownOpt = none := by
  have hd := h.deliver serverRoute (wwwQueryBytes.take 12)
  have hfail : ∃ e, Dns.decodeWith receiverProfile (wwwQueryBytes.take 12) = .error e := by
    have hb : (match Dns.decodeWith receiverProfile (wwwQueryBytes.take 12) with
        | .ok _ => false
        | .error _ => true) = true := by decide +kernel
    split at hb
    · cases hb
    · rename_i e he
      exact ⟨e, he⟩
  generalize host.deliver serverRoute (wwwQueryBytes.take 12) = i at hd
  cases i with
  | message r m n =>
    obtain ⟨_, hm, _⟩ := hd
    obtain ⟨e, he⟩ := hfail
    rw [he] at hm
    cases hm
  | malformed r f =>
    obtain ⟨rfl, _, hh, _, _, _, hopt⟩ := hd
    refine ⟨f, rfl, ?_, ?_⟩
    · rw [hh]; decide
    · rw [hopt]; decide +kernel
  | _ => exact hd.elim

/-- A reserved TCP read consumes one complete query and leaves the first
octet of the next prefix for another provider poll. -/
theorem read_stream (h : Obligations impl host) (key : Nat) :
    host.read key 1 (Dns.tcpFrame wwwQueryBytes ++ [0]) =
      ([.message (.tcp key) wwwQuery 24], [0]) := by
  have hdef : Dns.Interface.readFrame (Dns.tcpFrame wwwQueryBytes ++ [0]) = some (wwwQueryBytes, [0]) := by
    decide +kernel
  have hr := h.read key 1 (Dns.tcpFrame wwwQueryBytes ++ [0])
  simp only [StreamDelivers, Nat.one_ne_zero, ↓reduceIte, hdef] at hr
  obtain ⟨⟨i, hdel, hi⟩, hrest⟩ := hr
  rw [delivers_decoded wwwQueryBytes_decode hdel] at hi
  exact Prod.ext hi hrest

/-- A second complete pipelined query stays byte-for-byte with TCP after
the first reserved poll. A later poll consumes it; the partial suffix is
reported only on its own poll and is never consumed as a query. -/
theorem read_pipeline (h : Obligations impl host) (key : Nat) :
    host.read key 1 (Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0]) =
      ([.message (.tcp key) wwwQuery 24], Dns.tcpFrame wwwQueryBytes ++ [0]) ∧
    host.read key 1 (Dns.tcpFrame wwwQueryBytes ++ [0]) =
      ([.message (.tcp key) wwwQuery 24], [0]) ∧
    host.read key 1 [0] = ([.partialRead key], [0]) := by
  refine ⟨?_, read_stream h key, ?_⟩
  · have hdef : Dns.Interface.readFrame (Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0]) =
        some (wwwQueryBytes, Dns.tcpFrame wwwQueryBytes ++ [0]) := by decide +kernel
    have hr := h.read key 1
      (Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0])
    simp only [StreamDelivers, Nat.one_ne_zero, ↓reduceIte, hdef] at hr
    obtain ⟨⟨i, hdel, hi⟩, hrest⟩ := hr
    rw [delivers_decoded wwwQueryBytes_decode hdel] at hi
    exact Prod.ext hi hrest
  · have hr := h.read key 1 [0]
    simp only [StreamDelivers, Nat.one_ne_zero, ↓reduceIte, Dns.Interface.readFrame] at hr
    exact Prod.ext hr.1 hr.2

/-- No reservation means no consumption, even when complete pipelined
messages are already waiting with the TCP provider. -/
theorem read_zero_slots (h : Obligations impl host) (key : Nat) (b : Bytes) :
    host.read key 0 b = ([], b) := by
  have hr := h.read key 0 b
  simp only [StreamDelivers, ↓reduceIte] at hr
  exact Prod.ext hr.1 hr.2

/-- A real saturated run pauses TCP reads before the next complete frame.
The already consumed query and its refusal remain bounded in DNS state. -/
theorem capacity_read_paused (h : Obligations impl host) (key : Nat) :
    host.readAvailable modelConfig
      (impl.view (impl.run (impl.start modelConfig) (capacityInputs.take 3)).2) key
      (Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0]) =
        ([], Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0]) := by
  rw [(capacitySaturation h).1]
  have hs : readSlots modelConfig (floodState 1) = 0 := by decide
  unfold Host.readAvailable
  rw [hs]
  exact read_zero_slots h key _

/-- The codec decodes the query, encodes and packetizes the response,
frames and deframes, as every host that meets the obligations must. -/
theorem codec_works (h : Obligations impl host) :
    host.codec.decode wwwQueryBytes = .ok wwwQuery ∧
    (host.codec.encode wwwAnswer).isSome ∧
    (host.codec.respond 512 wwwQuery wwwAnswer).isSome ∧
    host.codec.frame wwwQueryBytes = some (Dns.tcpFrame wwwQueryBytes) ∧
    host.codec.deframe (Dns.tcpFrame wwwQueryBytes ++ [0]) = ([wwwQueryBytes], [0]) := by
  refine ⟨(h.codec.decode wwwQueryBytes).trans wwwQueryBytes_decode,
    h.codec.encodeComplete _ ⟨_, wwwAnswer_encodes⟩,
    h.codec.respondComplete _ _ _ ⟨_, _, _, truncation_whole wwwAnswer_responseTo
      (by rw [wwwAnswer_eq]) wwwAnswer_encodes (by decide)⟩, ?_, ?_⟩
  · rw [h.codec.frame, Dns.Interface.frameOf, ite_eq_left (by decide)]
  · rw [h.codec.deframe]; decide +kernel

end Readers

/-! ## Responses without records

SERVFAIL and NOTIMP answers carry the header and the question and nothing
else (RFC 1035 section 4.1.1). -/

theorem bare_sender (hd : Header) (qs : List Question) (hqr : hd.qr = true) (hz : hd.z.val < 4)
    (hr : hd.rcode.val ≤ Dns.Rcode.refused) (hqs : hd.opcode.val = 0 → qs.length ≤ 1) :
    Dns.SenderRules ⟨hd, qs, [], [], []⟩ := by
  have hlimit : Dns.Rcode.refused ≤ Dns.Rcode.baseLimit hd.qr := by rw [hqr]; decide
  refine ⟨hz, Or.inl (by simpa [Dns.Message.rcode, Dns.Message.opt?] using Nat.le_trans hr hlimit), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hqs⟩ <;> simp [Dns.Message.records, Dns.Message.additionalRRs, Dns.Message.opt?]

theorem bare_responseTo {q : Message} (hq : q.opt? = none) (hd : Header) (qs : List Question)
    (hqr : hd.qr = true) (hid : hd.id = q.header.id) (hop : hd.opcode = q.header.opcode)
    (hrd : hd.rd = q.header.rd) (hz : hd.z.val < 4) (hr : hd.rcode.val ≤ Dns.Rcode.refused)
    (hqs : hd.opcode.val = 0 → qs.length ≤ 1)
    (hecho : Dns.ResponseQuestions q.header.opcode hd.rcode.val q.question qs) :
    Dns.ResponseTo q ⟨hd, qs, [], [], []⟩ := by
  refine ⟨hqr, hid, hop, hrd, hecho, fun _ => rfl, ?_, ?_, bare_sender hd qs hqr hz hr hqs⟩
  · intro o ho
    rw [hq] at ho
    cases ho
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Dns.Message.records, Dns.Message.additionalRRs]

theorem bare_packetized (hd : Header) (qs : List Question) :
    Packetized [] ⟨hd, qs, [], [], []⟩ ⟨hd, qs, [], [], []⟩ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Dns.Message.additionalRRs, Dns.AdditionalAddresses]

/-- What the encoder sends for a response without records keeps its RCODE:
`Dns.Truncates` changes no header field but TC and adds no OPT. -/
theorem bare_truncates_rcode {hd : Header} {qs : List Question} {sent : Message}
    (h : Dns.Truncates ⟨hd, qs, [], [], []⟩ sent) : sent.rcode = hd.rcode.val := by
  obtain ⟨hh, _, _, _, had⟩ := h
  have hnil : sent.additional = [] := List.sublist_nil.mp had
  simp only [Dns.Message.rcode, Dns.Message.opt?, hnil, List.findSome?_nil]
  rw [hh]

/-- The SERVFAIL the engine builds for a query. -/
def servFailFor (q : Message) : Message := responseMessage modelConfig q ⟨false, 2, [], []⟩

theorem wwwServFail_eq : servFailFor wwwQuery =
    ⟨⟨1234, true, 0, false, false, false, false, 0, 2⟩, [wwwQuestion], [], [], []⟩ := by
  decide

/-- Its 24 octets: QR, RCODE 2 and the question. -/
def wwwServFailBytes : Bytes :=
  [4, 210, 128, 2, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

theorem wwwServFail_encodes : Dns.Encodes (servFailFor wwwQuery) wwwServFailBytes := by
  rw [wwwServFail_eq]
  exact ⟨⟨_, sender_decodes_to (by decide +kernel), rfl⟩, by decide +kernel,
    bare_sender _ _ rfl (by decide) (by decide) (by decide)⟩

theorem wwwServFail_responseTo : Dns.ResponseTo wwwQuery (servFailFor wwwQuery) := by
  rw [wwwServFail_eq]
  exact bare_responseTo (by decide) _ _ rfl rfl rfl rfl (by decide) (by decide) (by decide) (Or.inl rfl)

/-- Whatever a host that meets the obligations writes for a query's
response without records is an encoded response to that query, within the
budget, that keeps the RCODE. -/
theorem bare_write_sound {σ : Type} {impl : Engine σ} {host : Host} (h : Obligations impl host)
    {r : Route} {q : Message} {hd : Header} {qs : List Question} {budget : Nat} {out : Bytes}
    {w : Route}
    (hw : host.write (.respond r (.query q) ⟨hd, qs, [], [], []⟩ budget []) = some (w, out)) :
    ∃ rb sent, Dns.ResponseTo q sent ∧ Dns.Encodes sent rb ∧ rb.length ≤ budget ∧
      sent.rcode = hd.rcode.val ∧
      (match r with | .udp _ _ => out = rb | .tcp _ => out = Dns.tcpFrame rb) := by
  have hs := (h.writeSound _ _ hw).2
  have core : ∀ rb, ResponseWire (.query q) ⟨hd, qs, [], [], []⟩ budget [] rb →
      ∃ sent, Dns.ResponseTo q sent ∧ Dns.Encodes sent rb ∧ rb.length ≤ budget ∧
        sent.rcode = hd.rcode.val := by
    intro rb ⟨full, fb, sent, hp, ht⟩
    refine ⟨sent, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ?_⟩
    have hfull : full = ⟨hd, qs, [], [], []⟩ := by
      obtain ⟨hh, hq, _, hans, _, haut, hopt, hadd, _⟩ := hp
      rcases full with ⟨fh, fq, fan, fau, fad⟩
      simp only at hh hq hans haut hadd hopt
      subst hh hq
      have h1 : fan = [] := by
        cases fan with
        | nil => rfl
        | cons x _ => obtain ⟨_, hx, _⟩ := hans x (List.mem_cons_self ..); cases hx
      have h2 : fau = [] := by
        cases fau with
        | nil => rfl
        | cons x _ => obtain ⟨_, hx, _⟩ := haut x (List.mem_cons_self ..); cases hx
      subst h1 h2
      have h3 : fad = [] := by
        cases fad with
        | nil => rfl
        | cons x rest =>
          cases x with
          | opt o => simp [Dns.Message.opt?] at hopt
          | rr x =>
            obtain ⟨_, hx, _⟩ := hadd x (by simp [Dns.Message.additionalRRs])
            cases hx
      rw [h3]
    subst hfull
    exact bare_truncates_rcode ht.2.2.2.2.2.2.2.2.1
  cases r with
  | udp l r =>
    obtain ⟨sent, h1, h2, h3, h4⟩ := core out hs
    exact ⟨out, sent, h1, h2, h3, h4, rfl⟩
  | tcp c =>
    obtain ⟨rb, hrb, rfl⟩ := hs
    obtain ⟨sent, h1, h2, h3, h4⟩ := core rb hrb
    exact ⟨rb, sent, h1, h2, h3, h4, rfl⟩

/-! ## A held question expires with SERVFAIL

RFC 1035 sections 7.1 and 7.2 bound resolver work and allow a temporary
error when a request cannot be completed. The engine's `Config.serverHold`
sets the local hold deadline. `advance` expires the held question with
SERVFAIL on the same transport (`expireAsked`). -/

def expiredOut : Output := serverOutput modelConfig serverRoute wwwQuery ⟨false, 2, [], []⟩ []

theorem expiredOut_eq : expiredOut = .respond serverRoute (.query wwwQuery) (servFailFor wwwQuery) 512 [] :=
  rfl

def expiryInputs : List Input :=
  [.message serverRoute wwwQuery wwwQueryBytes.length, .tick 5000, .drain]

def heldNoZone : State := { asked := [⟨0, serverRoute, wwwQuery, [], 5000⟩], nextHandle := 1 }

section Expiry

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every engine that meets the obligations holds the query and, when the
tick reaches its hold deadline before any answer, sends SERVFAIL on the
route it came from: the expiry runs before the scheduling pass. -/
theorem expiryRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) expiryInputs).1 = [none, none, some expiredOut] := by
  have hc := modelConfig_admitted
  have hl : listener.addr ∈ modelConfig.unicastAddresses := by decide
  obtain ⟨o1, T1, hT1, a1⟩ := (At.start h hc).next h hc
    (i := .message serverRoute wwwQuery wwwQueryBytes.length)
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩, by decide,
      ⟨wwwQueryBytes, rfl, by decide, wwwQueryBytes_decode⟩⟩
    (fun _ _ ht => question_inv rfl (by decide) (by decide) (by decide) (by decide) rfl
      (fun x hx => serverRoute_udp hl hx) ht)
  have hT1' : T1 = heldNoZone := by rw [hT1]; decide
  subst hT1'
  have hadv : advance modelConfig heldNoZone 5000 =
      { now := 5000, nextHandle := 1, output := [expiredOut] } := by decide
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .tick 5000) trivial
      (P := fun t => t = { now := 5000, nextHandle := 1, output := [expiredOut] }) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    have hmid := service_nil_inv hs
    subst hmid
    rw [answerAll_nil_inv rfl ha]
    exact ⟨ho, by decide⟩)
  subst hT2
  obtain ⟨o3, T3, _, _⟩ := a2.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv rfl ht)
  simp only [expiryInputs, run_cons, run_nil, o1, o2, o3]

/-- The host writes the expiry's SERVFAIL, and every write is an encoded
response to the query within 512 octets with RCODE 2. -/
theorem expiry_write (h : Obligations impl host) :
    (host.write expiredOut).isSome ∧
    ∀ route out, host.write expiredOut = some (route, out) →
      ∃ sent, Dns.ResponseTo wwwQuery sent ∧ Dns.Encodes sent out ∧ out.length ≤ 512 ∧
        sent.rcode = Dns.Rcode.servFail := by
  have hw : Writes expiredOut wwwServFailBytes := by
    rw [expiredOut_eq, wwwServFail_eq]
    exact responseWire_whole (bare_packetized _ _) (wwwServFail_eq ▸ wwwServFail_responseTo) rfl
      (wwwServFail_eq ▸ wwwServFail_encodes) (by decide)
  refine ⟨h.writeComplete _ ⟨_, hw⟩, ?_⟩
  intro route out hout
  rw [expiredOut_eq, wwwServFail_eq] at hout
  obtain ⟨rb, sent, h1, h2, h3, h4, h5⟩ := bare_write_sound h hout
  change out = rb at h5
  subst h5
  exact ⟨sent, h1, h2, h3, h4⟩

end Expiry

/-! ## The capacity refusal goes out as one TCP frame

RFC 1035 section 4.2.2 and RFC 7766 section 8: a TCP response is one frame,
the two-octet length and the message. -/

theorem secondServFail_eq : servFailFor secondQuery =
    ⟨⟨1235, true, 0, false, false, false, false, 0, 2⟩, [wwwQuestion], [], [], []⟩ := by
  decide

def secondServFailBytes : Bytes :=
  [4, 211, 128, 2, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

theorem busyOut_eq : busyOut = .respond (.tcp 1) (.query secondQuery) (servFailFor secondQuery) 65535 [] :=
  rfl

theorem busyOut_writes : Writes busyOut (Dns.tcpFrame secondServFailBytes) := by
  rw [busyOut_eq, secondServFail_eq]
  refine ⟨secondServFailBytes, responseWire_whole (bare_packetized _ _)
    (bare_responseTo (by decide) _ _ rfl rfl rfl rfl (by decide) (by decide) (by decide) (Or.inl rfl)) rfl
    ⟨⟨_, sender_decodes_to (by decide +kernel), rfl⟩, by decide +kernel,
      bare_sender _ _ rfl (by decide) (by decide) (by decide)⟩ (by decide), rfl⟩

section BusyWrite

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every host that meets the obligations writes the refusal, as one TCP
frame holding an encoded SERVFAIL response to the second query. -/
theorem busy_write (h : Obligations impl host) :
    (host.write busyOut).isSome ∧
    ∀ route out, host.write busyOut = some (route, out) →
      ∃ rb sent, out = Dns.tcpFrame rb ∧ Dns.ResponseTo secondQuery sent ∧ Dns.Encodes sent rb ∧
        sent.rcode = Dns.Rcode.servFail := by
  refine ⟨h.writeComplete _ ⟨_, busyOut_writes⟩, ?_⟩
  intro route out hout
  rw [busyOut_eq, secondServFail_eq] at hout
  obtain ⟨rb, sent, h1, h2, _, h4, h5⟩ := bare_write_sound h hout
  exact ⟨rb, sent, h5, h1, h2, h4⟩

end BusyWrite

/-! ## An unsupported operation gets NOTIMP

RFC 1035 section 4.1.1: a server that "does not support the requested kind
of query" answers RCODE 4. The engine answers only standard queries
(`immediateError`). -/

/-- A server status request (OPCODE 2) for `www.ex` A IN, ID 1236. -/
def statusQuery : Message :=
  ⟨⟨1236, false, 2, false, false, false, false, 0, 0⟩, [wwwQuestion], [], [], []⟩

def statusQueryBytes : Bytes :=
  [4, 212, 16, 0, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

theorem statusQueryBytes_decode :
    Dns.decodeWith receiverProfile statusQueryBytes = .ok statusQuery :=
  decodes_to (by decide +kernel)

def notImpMessage : Message := responseMessage modelConfig statusQuery ⟨false, 4, [], []⟩

theorem notImpMessage_eq : notImpMessage =
    ⟨⟨1236, true, 2, false, false, false, false, 0, 4⟩, [wwwQuestion], [], [], []⟩ := by
  decide

def notImpOut : Output := serverOutput modelConfig serverRoute statusQuery ⟨false, 4, [], []⟩ []

theorem notImpOut_eq : notImpOut = .respond serverRoute (.query statusQuery) notImpMessage 512 [] :=
  rfl

def notImpBytes : Bytes :=
  [4, 212, 144, 4, 0, 1, 0, 0, 0, 0, 0, 0,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1]

/-- The protocol's NOTIMP rule holds of the engine's answer. -/
theorem notImpMessage_rule : Dns.NotImpResponse statusQuery notImpMessage := by
  rw [notImpMessage_eq]
  refine ⟨bare_responseTo (by decide) _ _ rfl rfl rfl rfl (by decide) (by decide) (by decide) (Or.inl rfl), ?_, ?_⟩
  · rintro ⟨o, ho, _⟩
    cases ho
  · intro _
    rfl

/-- A server query that `immediateError` rejects is answered at once with
that error, on its reply route. -/
theorem error_inv {cfg : Config} {s : State} {r reply : Route} {q : Message} {size : Nat}
    {code : Nat} (hqr : q.header.qr = false) (hl : listening cfg s r = true)
    (hi : immediateError q = some code) (hsz : serverSizeOk cfg r q size = true)
    (hc : connected s r = true) (hreply : ∀ x, ServerRoute cfg r x → x = reply)
    {o : Option Output} {t : State} (h : Transition cfg s (.message r q size) o t) :
    o = none ∧ t = enqueue (touch s r) (serverOutput cfg reply q ⟨false, code, [], []⟩ []) := by
  cases h with
  | staleMessage =>
    rename_i hn
    rw [hc] at hn
    cases hn
  | receive =>
    rename_i _ hR
    refine ⟨rfl, ?_⟩
    cases hR with
    | unrelated => rename_i hq _; rw [hqr] at hq; cases hq
    | finish => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | canonical => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | truncated => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | serverFault => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | ednsFallback => rename_i hm _ _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | ednsFail => rename_i hm _; exact absurd (replyMatches_qr hm) (by simp [hqr])
    | notForServer => rename_i hn; rw [listening_touch, hl] at hn; cases hn
    | serverOversize => rename_i hn; rw [hsz] at hn; cases hn
    | error =>
      rename_i code' reply' _ _ he _ hr
      rw [hi] at he
      cases he
      rw [hreply reply' hr]
    | question => rename_i he _ _ _; rw [hi] at he; cases he
    | busy => rename_i he _ _ _; rw [hi] at he; cases he
    | busyUdpDrop => rename_i _ _ _ he _; rw [hi] at he; cases he

def notImpInputs : List Input := [.message serverRoute statusQuery statusQueryBytes.length, .drain]

section NotImp

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every engine that meets the obligations answers the status request with
NOTIMP on its route, and every host writes that answer: an encoded response
to the request, within 512 octets, with RCODE 4. -/
theorem notImpRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) notImpInputs).1 = [none, some notImpOut] ∧
    (host.write notImpOut).isSome ∧
    ∀ route out, host.write notImpOut = some (route, out) →
      ∃ sent, Dns.ResponseTo statusQuery sent ∧ Dns.Encodes sent out ∧ out.length ≤ 512 ∧
        sent.rcode = Dns.Rcode.notImp := by
  have hc := modelConfig_admitted
  have hl : listener.addr ∈ modelConfig.unicastAddresses := by decide
  obtain ⟨o1, T1, hT1, a1⟩ := (At.start h hc).next h hc
    (i := .message serverRoute statusQuery statusQueryBytes.length)
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩, by decide,
      ⟨statusQueryBytes, rfl, by decide, statusQueryBytes_decode⟩⟩
    (fun _ _ ht => error_inv (code := 4) rfl (by decide) (by decide) (by decide) rfl
      (fun x hx => serverRoute_udp hl hx) ht)
  subst hT1
  obtain ⟨o2, T2, _, _⟩ := a1.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv rfl ht)
  have hw : Writes notImpOut notImpBytes := by
    rw [notImpOut_eq, notImpMessage_eq]
    exact responseWire_whole (bare_packetized _ _)
      (bare_responseTo (by decide) _ _ rfl rfl rfl rfl (by decide) (by decide) (by decide) (Or.inl rfl)) rfl
      ⟨⟨_, sender_decodes_to (by decide +kernel), rfl⟩, by decide +kernel,
        bare_sender _ _ rfl (by decide) (by decide) (by decide)⟩ (by decide)
  refine ⟨?_, h.writeComplete _ ⟨_, hw⟩, ?_⟩
  · simp only [notImpInputs, run_cons, run_nil, o1, o2]
    rfl
  · intro route out hout
    rw [notImpOut_eq, notImpMessage_eq] at hout
    obtain ⟨rb, sent, h1, h2, h3, h4, h5⟩ := bare_write_sound h hout
    change out = rb at h5
    subst h5
    exact ⟨sent, h1, h2, h3, h4⟩

end NotImp

/-! ## A malformed EDNS query gets FORMERR

RFC 1035 section 4.1.1: a query the server cannot interpret gets FORMERR,
with the ID, OPCODE and RD copied from its header. RFC 6891 section 7:
when the octets show an OPT record, "compliant responders MUST include an
OPT record in their respective responses", and the minimal response is
"the DNS header, question section, and an OPT record". The octets below are
the query for `www.ex` A with an OPT record whose option data is one byte,
too short for an option header. The codec recovers the header, the question
and OPT presence; RFC 6891 section 7 requires FORMERR. -/

def badBytes : Bytes :=
  [4, 210, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1,
   0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 1, 255]

def badHeader : Header := ⟨1234, false, 0, false, false, false, false, 0, 0⟩

/-- What the codec recovers from `badBytes`. -/
def badFailure : DecodeFailure := ⟨some badHeader, [wwwQuestion], true, none⟩

theorem badBytes_mustReply : Dns.MustReplyFormErr receiverProfile badBytes := by
  unfold Dns.MustReplyFormErr
  decide +kernel

def formErrMsg : Message := responseMessage modelConfig (failureMessage badFailure badHeader) ⟨false, 1, [], []⟩

theorem formErrMsg_eq : formErrMsg =
    ⟨⟨1234, true, 0, false, false, false, false, 0, 1⟩, [wwwQuestion], [], [],
      [.opt ⟨4096, 0, 0, false, 0, []⟩]⟩ := by
  decide

def formErrOut : Output := malformedOutput modelConfig serverRoute badFailure badHeader

theorem formErrOut_eq : formErrOut = .respond serverRoute (.malformed badFailure) formErrMsg 512 [] := by
  decide

/-- Its 35 octets: QR and RCODE 1, the question and an OPT record offering
4096 octets. -/
def formErrBytes : Bytes :=
  [4, 210, 128, 1, 0, 1, 0, 0, 0, 0, 0, 1,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1,
   0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 0]

/-- The header fields a FORMERR copies are those of `Dns.decodeHeader`
(RFC 1035 section 4.1.1). -/
theorem decodeHeader_facts (b : Bytes) (hlen : 3 ≤ b.length) :
    ((Dns.decodeHeader b).qr = false → Dns.octet b 2 / 128 = 0) ∧
    (Dns.decodeHeader b).id.val = Dns.be16 b 0 ∧
    (Dns.decodeHeader b).opcode.val = Dns.octet b 2 / 8 % 16 ∧
    (Dns.decodeHeader b).rd = (Dns.octet b 2 % 2 == 1) := by
  match b, hlen with
  | x0 :: x1 :: x2 :: rest, _ =>
    have h0 := UInt8.toNat_lt x0
    have h1 := UInt8.toNat_lt x1
    have h2 := UInt8.toNat_lt x2
    refine ⟨?_, ?_, ?_, rfl⟩
    · intro hq
      simp [Dns.decodeHeader, Dns.octet] at hq ⊢
      omega
    · simp [Dns.decodeHeader, Dns.bits, Dns.be16, Dns.slice, Dns.beNat]
      omega
    · simp [Dns.decodeHeader, Dns.bits, Dns.octet]

theorem formErrMsg_sender : Dns.SenderRules formErrMsg := by
  rw [formErrMsg_eq]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;>
    simp [Dns.Message.records, Dns.Message.additionalRRs, Dns.Message.opt?]
  intro pre x post h _
  rcases pre with _ | ⟨p, pre⟩ <;> simp_all

theorem formErrMsg_encodes : Dns.Encodes formErrMsg formErrBytes := by
  refine ⟨⟨formErrMsg, sender_decodes_to ?_, rfl⟩, ?_, formErrMsg_sender⟩
  · rw [formErrMsg_eq]; decide +kernel
  · rw [formErrMsg_eq]; decide +kernel

/-- The engine's FORMERR is a `Dns.FormErrReply` to every octet string that
fails to decode and recovers to `badFailure`: the header it copies is that
string's, and so is the question section it echoes. -/
theorem formErr_rule : ∀ b, (∃ e, Dns.decodeWith receiverProfile b = .error e) →
    Recovers b badFailure → Dns.FormErrReply receiverProfile b formErrMsg := by
  intro b he ⟨hh, hq, _, hopt0, _⟩
  have hlen : 12 ≤ b.length := by
    refine Classical.byContradiction fun hn => ?_
    simp [badFailure, hn] at hh
  have hdec : Dns.decodeHeader b = badHeader := by
    simp [badFailure, hlen] at hh
    exact hh.symm
  obtain ⟨hqr, hid, hop, hrd⟩ := decodeHeader_facts b (by omega)
  rw [hdec] at hqr hid hop hrd
  have sender := formErrMsg_sender
  rw [formErrMsg_eq] at sender ⊢
  refine ⟨hlen, hqr rfl, he, rfl, hid, hop, hrd, rfl, ?_, ?_, ?_, sender⟩
  · intro qs hqs
    rw [hqs] at hq
    exact Or.inl (by simpa [badFailure] using hq)
  · intro _
    exact ⟨⟨4096, 0, 0, false, 0, []⟩, rfl, rfl⟩
  · intro h0 hc
    exact absurd (hopt0 h0 hc) (by simp [badFailure])

theorem formErrOut_writes : Writes formErrOut formErrBytes := by
  rw [formErrOut_eq]
  exact ⟨formErrMsg_encodes, by decide, formErr_rule⟩

/-- A malformed query with a header asking for an answer, and OPT evidence,
is answered with FORMERR on its reply route: neither ignoring rule
applies. -/
theorem malformed_inv {cfg : Config} {s : State} {r reply : Route} {f : DecodeFailure} {hd : Header}
    (hl : listening cfg s r = true) (hc : connected s r = true) (hh : f.header = some hd)
    (hqr : hd.qr = false) (hopt : f.optPresent = true) (hreply : ∀ x, ServerRoute cfg r x → x = reply)
    {o : Option Output} {t : State} (h : Transition cfg s (.malformed r f) o t) :
    o = none ∧ t = enqueue (touch s r) (malformedOutput cfg reply f hd) := by
  cases h with
  | malformed =>
    rename_i reply' hd' _ _ _ hr' hh'
    rw [hh] at hh'
    cases hh'
    rw [hreply _ hr']
    exact ⟨rfl, rfl⟩
  | malformedIgnored =>
    rename_i hn
    rcases hn with hn | hn | hn | ⟨hd', hh', hq'⟩
    · rw [hl] at hn; cases hn
    · rw [hc] at hn; cases hn
    · rw [hh] at hn; cases hn
    · rw [hh] at hh'
      cases hh'
      rw [hqr] at hq'
      cases hq'
  | malformedClassicIgnored =>
    rename_i hn
    rw [hopt] at hn
    cases hn

section Malformed

variable {σ : Type} {impl : Engine σ} {host : Host}

/-- Every host that meets the obligations hands the engine the recovered
failure for `badBytes`: its header, its question, OPT seen, and the OPT. -/
theorem deliver_bad (h : Obligations impl host) :
    host.deliver serverRoute badBytes = .malformed serverRoute badFailure := by
  have hd := h.deliver serverRoute badBytes
  have hfail : ∃ e, Dns.decodeWith receiverProfile badBytes = .error e := by
    have hb : (match Dns.decodeWith receiverProfile badBytes with
        | .ok _ => false
        | .error _ => true) = true := by decide +kernel
    split at hb
    · cases hb
    · rename_i e he
      exact ⟨e, he⟩
  generalize host.deliver serverRoute badBytes = i at hd
  cases i with
  | message r m n =>
    obtain ⟨_, hm, _⟩ := hd
    obtain ⟨e, he⟩ := hfail
    rw [he] at hm
    cases hm
  | malformed r f =>
    obtain ⟨rfl, _, hh, hq, hopt1, _, hk⟩ := hd
    rcases f with ⟨fh, fq, fo, fk⟩
    have e1 : fh = some badHeader := hh.trans (by decide +kernel)
    have e2 : fq = [wwwQuestion] := hq.trans (by decide +kernel)
    have e3 : fo = true := hopt1 (by decide +kernel)
    have e4 : fk = none := hk.trans (by decide +kernel)
    subst e1 e2 e3 e4
    rfl
  | _ => exact hd.elim

/-- Every engine and host that meet the obligations, given what the host
delivers for `badBytes`, answer it with the FORMERR, and the host writes
it: an encoding of the FORMERR within the 512-octet budget that is a
`Dns.FormErrReply` to `badBytes`, with the question and an OPT record. -/
theorem malformedRun (h : Obligations impl host) :
    (impl.run (impl.start modelConfig) [host.deliver serverRoute badBytes, .drain]).1 =
      [none, some formErrOut] ∧
    (host.write formErrOut).isSome ∧
    ∀ route out, host.write formErrOut = some (route, out) →
      Dns.Encodes formErrMsg out ∧ out.length ≤ 512 ∧
        Dns.FormErrReply receiverProfile badBytes formErrMsg := by
  have hc := modelConfig_admitted
  have hl : listener.addr ∈ modelConfig.unicastAddresses := by decide
  rw [deliver_bad h]
  obtain ⟨o1, T1, hT1, a1⟩ := (At.start h hc).next h hc (i := .malformed serverRoute badFailure)
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩, by decide,
      ⟨badBytes, by decide, (by
        have hb : (match Dns.decodeWith receiverProfile badBytes with
          | .ok _ => false | .error _ => true) = true := by decide +kernel
        split at hb
        · cases hb
        · rename_i e he; exact ⟨e, he⟩),
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩⟩
    (fun _ _ ht => malformed_inv (by decide) rfl rfl rfl rfl (fun x hx => serverRoute_udp hl hx) ht)
  subst hT1
  obtain ⟨o2, _, _, _⟩ := a1.next h hc (i := .drain) trivial (fun _ _ ht => drain_inv rfl ht)
  refine ⟨?_, h.writeComplete _ ⟨_, formErrOut_writes⟩, ?_⟩
  · simp only [run_cons, run_nil, o1, o2]
    rfl
  · intro route out hout
    have hw := (h.writeSound _ _ hout).2
    rw [formErrOut_eq] at hw
    obtain ⟨he, hlen, hrule⟩ := hw
    have hbad : Recovers badBytes badFailure := by
      have hd := h.deliver serverRoute badBytes
      rw [deliver_bad h] at hd
      exact hd.2.2
    have hfail : ∃ e, Dns.decodeWith receiverProfile badBytes = .error e := by
      have hd := h.deliver serverRoute badBytes
      rw [deliver_bad h] at hd
      exact hd.2.1
    exact ⟨he, hlen, hrule badBytes hfail hbad⟩

end Malformed

/-! ## The protocol's response rules on the server's answer

The engine's answer `wwwAnswer`, which every engine that meets the
obligations sends in `serverRun`, meets the protocol spec's rules for an
authoritative response from a server that offers no recursion. -/

/-- The zone `ex` in the protocol's terms: its origin and no child cuts. -/
def protoZone : Dns.Zone := ⟨ex, []⟩

theorem zone_cuts : zone.cuts = protoZone.cuts := by decide

/-- RFC 2181 sections 6.1 and 6.2: AA is set only for names in the zone
the engine serves. -/
theorem wwwAnswer_aa : Dns.AaOnlyForServedZones [(protoZone, 1)] wwwAnswer := by
  rw [wwwAnswer_eq]
  intro _
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨(protoZone, 1), List.mem_singleton.mpr rfl,
      ⟨by unfold Dns.Name.AtOrBelow; decide, fun c hc => absurd hc (by simp [protoZone])⟩, Or.inl rfl⟩
  · intro a ha _
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨(protoZone, 1), List.mem_singleton.mpr rfl,
      ⟨by unfold Dns.Name.AtOrBelow; decide, fun c hc => absurd hc (by simp [protoZone])⟩, rfl⟩

/-- RFC 1035 section 4.1.1, RFC 2181 sections 5.1 and 6.1: answering from
its zone, the engine sets AA and returns every record the question
selects. -/
theorem wwwAnswer_complete :
    Dns.ZoneAnswerComplete protoZone 1 zone.records wwwQuery wwwAnswer := by
  rw [wwwAnswer_eq]
  refine ⟨⟨by decide, ⟨nsRecord, by decide, rfl, rfl, rfl⟩,
    ⟨soaRecord, by decide, rfl, rfl, rfl, ?_⟩, fun c hc => absurd hc (by simp [protoZone]), List.Pairwise.nil, ?_, ?_⟩,
    fun _ _ => rfl, ?_⟩
  · intro r hr _ _ ht
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact sameRR_refl _
    all_goals exact absurd ht (by decide)
  · intro r hr _ ht hb hne
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact absurd ht (by decide)
    · exact absurd rfl hne
    all_goals exact absurd ht (by decide)
  · intro a ha ht
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact absurd ht (by decide)
  · intro _ qn hq _ _ _ a ha _ hname hsel
    simp only [wwwQuery, List.mem_singleton] at hq
    subst hq
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact absurd hname (by unfold Dns.Name.Equiv; decide)
    · exact absurd hname (by unfold Dns.Name.Equiv; decide)
    · exact absurd hname (by unfold Dns.Name.Equiv; decide)
    · exact ⟨wwwAddress, List.mem_singleton.mpr rfl, sameRR_refl _⟩

/-- RFC 1035 section 4.1.1: RA reports that the engine offers no recursion
(it is a primary and a stub, not a recursive server). -/
theorem wwwAnswer_recursion : Dns.RecursionResponseRules false false wwwQuery wwwAnswer := by
  rw [wwwAnswer_eq]
  exact ⟨rfl, fun _ _ h => absurd h (by decide)⟩

/-! ## Repairing oversized invalid standard requests

RFC 9619 section 4 requires FORMERR and prohibits more than one response
question. RFC 6891 section 7 retains the permitted question section and
OPT. An empty question section resolves the former size conflict without
violating the sender prohibition or the requestor's UDP budget. -/

def oversizedQuestions : List Question :=
  [120, 121, 122].map fun c =>
    ⟨[List.replicate 61 97, List.replicate 61 97,
      List.replicate 61 97, List.replicate 61 c], 1, 1⟩

def oversizedQuery : Message :=
  ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩, oversizedQuestions, [], [],
    [.opt ⟨512, 0, 0, false, 0, []⟩]⟩

def oversizedBytes : Bytes :=
  [0, 42, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1] ++
    (oversizedQuestions.map fun q => q.qname.flat ++ [0, 1, 0, 1]).flatten ++
    [0, 0, 41, 2, 0, 0, 0, 0, 0, 0, 0]

def oversizedOut : Output :=
  serverOutput modelConfig serverRoute oversizedQuery ⟨false, 1, [], []⟩ []

def oversizedMessage : Message :=
  responseMessage modelConfig oversizedQuery ⟨false, 1, [], []⟩

def oversizedResponseBytes : Bytes :=
  [0, 42, 128, 1, 0, 0, 0, 0, 0, 0, 0, 1,
   0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 0]

theorem oversizedMessage_eq : oversizedMessage =
    ⟨⟨42, true, 0, false, false, false, false, 0, 1⟩, [], [], [],
      [.opt ⟨4096, 0, 0, false, 0, []⟩]⟩ := by decide +kernel

theorem oversizedMessage_sender : Dns.SenderRules oversizedMessage := by
  rw [oversizedMessage_eq]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;>
    simp [Dns.Message.records, Dns.Message.additionalRRs, Dns.Message.opt?]
  intro pre x post h _
  rcases pre with _ | ⟨p, pre⟩ <;> simp_all

theorem oversizedMessage_response : Dns.ResponseTo oversizedQuery oversizedMessage := by
  refine ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, by decide +kernel, List.nil_sublist _⟩),
    (fun h => absurd h (by decide +kernel)), ?_, ?_,
    oversizedMessage_sender⟩
  · intro o ho
    have he : o = ⟨512, 0, 0, false, 0, []⟩ := by
      simpa [oversizedQuery, Dns.Message.opt?] using ho.symm
    subst he
    exact ⟨⟨_, rfl, rfl, rfl⟩,
      by decide +kernel⟩
  · rw [oversizedMessage_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Dns.Message.records, Dns.Message.additionalRRs]

theorem oversized_writes : Writes oversizedOut oversizedResponseBytes := by
  have encodes : Dns.Encodes oversizedMessage oversizedResponseBytes := by
    refine ⟨⟨oversizedMessage, sender_decodes_to ?_, rfl⟩, ?_, oversizedMessage_sender⟩
    · rw [oversizedMessage_eq]; decide +kernel
    · rw [oversizedMessage_eq]; decide +kernel
  have packetized : Packetized [] oversizedMessage oversizedMessage := by
    rw [oversizedMessage_eq]
    simp [Packetized, Dns.Message.additionalRRs, Dns.AdditionalAddresses]
  exact responseWire_whole packetized oversizedMessage_response rfl encodes (by decide +kernel)

/-- Copying the old three-question section into the FORMERR violates the
sender rule even though its received query decodes. -/
theorem oversized_unwritable :
    ¬ Dns.SenderRules { oversizedMessage with question := oversizedQuestions } := by
  intro h
  have bound := h.2.2.2.2.2.2.2.2.2 rfl
  exact absurd bound (by decide +kernel)

set_option maxRecDepth 4096 in
/-- The real oversized invalid request is answered with a writable FORMERR
containing an empty question section and OPT within the advertised budget. -/
theorem oversizedRun {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) :
    (impl.run (impl.start modelConfig)
      [host.deliver serverRoute oversizedBytes, .drain]).1 = [none, some oversizedOut] ∧
    (host.write oversizedOut).isSome := by
  have hd : host.deliver serverRoute oversizedBytes =
      .message serverRoute oversizedQuery 782 :=
    delivers_decoded (decodes_to (by decide +kernel)) (h.deliver _ _)
  have hc := modelConfig_admitted
  have hl : listener.addr ∈ modelConfig.unicastAddresses := by decide
  rw [hd]
  obtain ⟨o1, T1, hT1, a1⟩ := (At.start h hc).next h hc
    (i := .message serverRoute oversizedQuery 782)
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩,
      by decide, ⟨oversizedBytes, by decide +kernel, by decide, decodes_to (by decide +kernel)⟩⟩
    (fun _ _ ht => error_inv (code := 1) rfl (by decide) (by decide +kernel)
      (by decide +kernel) rfl (fun x hx => serverRoute_udp hl hx) ht)
  subst hT1
  obtain ⟨o2, _, _, _⟩ := a1.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv rfl ht)
  refine ⟨?_, ?_⟩
  · simp only [run_cons, run_nil, o1, o2]
    rfl
  · exact h.writeComplete _ ⟨_, oversized_writes⟩

/-- No response can both copy the old invalid question section and obey
RFC 9619 section 4. This is the conflict in the former retention rule. -/
theorem copied_questions_conflict (r : Message) :
    ¬ (r.header.opcode.val = 0 ∧ r.question = oversizedQuestions ∧ Dns.SenderRules r) := by
  rintro ⟨hop, hqs, hs⟩
  have bound := hs.2.2.2.2.2.2.2.2.2 hop
  rw [hqs] at bound
  exact absurd bound (by decide +kernel)

/-- The former oversized response has no permitted wire representation,
including any packetization or truncation the writer could choose. -/
theorem copied_response_unwritable (origin : Origin) :
    ¬ ∃ out, Writes (.respond serverRoute origin
      { oversizedMessage with question := oversizedQuestions }
      (responseBudget modelConfig serverRoute oversizedQuery) []) out := by
  cases origin with
  | query q =>
    rintro ⟨out, full, fb, sent, hp, ht⟩
    apply copied_questions_conflict full
    exact ⟨by rw [hp.1]; rfl, hp.2.1, ht.1.2.2.2.2.2.2.2.2⟩
  | malformed f =>
    rintro ⟨out, encoded, _, _⟩
    exact oversized_unwritable encoded.2.2

/-- For every engine and sound host, emitting the former response and
requiring delivery of that step's wire output are incompatible. Delivery
supplies actual bytes; the protocol sender rules reject every such write
by RFC 9619 section 4. No encoding-existence premise is assumed. -/
theorem copied_questions_engine_conflict {σ : Type} (impl : Engine σ) (host : Host)
    (st : σ) (i : Input) (origin : Origin)
    (sound : ∀ o wire, host.write o = some wire → Sends o wire) :
    ¬ ((impl.step st i).1 = some (.respond serverRoute origin
        { oversizedMessage with question := oversizedQuestions }
        (responseBudget modelConfig serverRoute oversizedQuery) []) ∧
      ∀ o, (impl.step st i).1 = some o → o.wire?.isSome = true →
        ∃ wire, host.write o = some wire) := by
  rintro ⟨emitted, required⟩
  obtain ⟨wire, hw⟩ := required _ emitted rfl
  exact copied_response_unwritable origin ⟨wire.2, (sound _ _ hw).2⟩

/-! ## The simultaneous engine witness -/

/-- The simultaneous engine obligations and the concrete progress and
delivery evidence, collected so further universal contracts can be joined
without losing any of the actual runs. -/
def ModelExample : Prop :=
    Obligations modelEngine modelHost ∧
    (modelEngine.run (modelEngine.start modelConfig) serverInputs).1 =
      [none, none, none, some serverResponse] ∧
    (modelHost.write serverResponse).isSome ∧
    (modelEngine.run (modelEngine.start modelConfig) clientInputs).1 =
      [none, none, none, some queryOut, none, some lookupResult] ∧
    (modelHost.write queryOut).isSome ∧
    (modelEngine.run (modelEngine.start modelConfig) capacityInputs).1 =
      [none, none, none, some busyOut] ∧
    modelEngine.view (modelEngine.run (modelEngine.start modelConfig) closeInputs).2 =
      { nextHandle := 1 } ∧
    (modelEngine.run (modelEngine.start modelConfig) idleInputs).1 =
      [none, none, some (.close 1)] ∧
    modelHost.deliver serverRoute wwwQueryBytes = .message serverRoute wwwQuery 24 ∧
    modelHost.read 1 1 (Dns.tcpFrame wwwQueryBytes ++ [0]) =
      ([.message (.tcp 1) wwwQuery 24], [0]) ∧
    modelHost.read 1 1 (Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0]) =
      ([.message (.tcp 1) wwwQuery 24], Dns.tcpFrame wwwQueryBytes ++ [0]) ∧
    modelHost.read 1 1 [0] = ([.partialRead 1], [0]) ∧
    modelHost.readAvailable modelConfig
      (modelEngine.view (modelEngine.run (modelEngine.start modelConfig) (capacityInputs.take 3)).2) 1
      (Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0]) =
        ([], Dns.tcpFrame wwwQueryBytes ++ Dns.tcpFrame wwwQueryBytes ++ [0]) ∧
    (modelEngine.run (modelEngine.start modelConfig) expiryInputs).1 =
      [none, none, some expiredOut] ∧
    (modelHost.write expiredOut).isSome ∧
    (modelHost.write busyOut).isSome ∧
    (modelEngine.run (modelEngine.start modelConfig) notImpInputs).1 = [none, some notImpOut] ∧
    (modelHost.write notImpOut).isSome ∧
    (modelEngine.run (modelEngine.start modelConfig) timeoutInputs).1 =
      [none, none, none, some queryOut, none, some timeoutOut] ∧
    (modelEngine.run (modelEngine.start modelConfig) retryInputs).1 =
      [none, none, none, some queryOut, none, none, some retryOut] ∧
    (modelEngine.run (modelEngine.start tightConfig) exhaustInputs).1 =
      [none, none, none, some queryOut, none, some exhaustedOut] ∧
    (modelEngine.run (modelEngine.start modelConfig) tcInputs).1 =
      [none, none, none, some queryOut, none, none, some (.connect source upstream), none, none,
        none, some tcpQueryOut, none, some lookupResult] ∧
    (modelHost.write tcpQueryOut).isSome ∧
    (modelEngine.run (modelEngine.start modelConfig)
      [modelHost.deliver serverRoute badBytes, .drain]).1 = [none, some formErrOut] ∧
    (modelHost.write formErrOut).isSome ∧
    Dns.AaOnlyForServedZones [(protoZone, 1)] wwwAnswer ∧
    Dns.ZoneAnswerComplete protoZone 1 zone.records wwwQuery wwwAnswer ∧
    Dns.RecursionResponseRules false false wwwQuery wwwAnswer ∧
    Dns.NotImpResponse statusQuery notImpMessage ∧
    (∀ b, (∃ e, Dns.decodeWith receiverProfile b = .error e) →
      Recovers b badFailure → Dns.FormErrReply receiverProfile b formErrMsg) ∧
    Dns.MustReplyFormErr receiverProfile badBytes ∧
    (∀ cfg, Admitted cfg → ∀ st, modelEngine.Reachable cfg st →
      serverRetained (modelEngine.view st) ≤ cfg.maxQueued) ∧
    (∀ n, 1 ≤ n → ¬ InputBelow modelConfig (floodState n)
      (.message (.tcp 1) secondQuery wwwQueryBytes.length)) ∧
    modelEngine.view (modelEngine.run (modelEngine.start modelConfig)
      (capacityInputs.take 3)).2 = floodState 1 ∧
    ServerRoom modelConfig (modelEngine.view (modelEngine.run
      (modelEngine.start modelConfig) capacityInputs).2) ∧
    (modelEngine.run (modelEngine.start modelConfig)
      [modelHost.deliver serverRoute oversizedBytes, .drain]).1 = [none, some oversizedOut] ∧
    (modelHost.write oversizedOut).isSome

/-- The model meets the engine obligations and all exhibited progress,
delivery and capacity runs together. -/
theorem model_witness : ModelExample :=
  have h := model_obligations
  ⟨h, serverRun h, (server_write h).1, clientRun h, (client_write h).1, capacityRun h,
    (closeRun h).2, (idleRun h).1, deliver_query h, read_stream h 1,
    (read_pipeline h 1).1, (read_pipeline h 1).2.2, capacity_read_paused h 1, expiryRun h,
    (expiry_write h).1, (busy_write h).1, (notImpRun h).1, (notImpRun h).2.1, timeoutRun h,
    retryRun h, exhaustRun h, tcRun h, (tcp_query_write h).1, (malformedRun h).1,
    (malformedRun h).2.1, wwwAnswer_aa, wwwAnswer_complete, wwwAnswer_recursion,
    notImpMessage_rule, formErr_rule, badBytes_mustReply,
    (fun _ hc _ hr => h.serverRetained_bound hc hr), busyFlood_rejected,
    (capacitySaturation h).1, (capacitySaturation h).2.2,
    (oversizedRun h).1, (oversizedRun h).2⟩

/-- The protocol spec's response rules hold of the answers every engine
that meets the obligations sends: `serverRun`'s answer meets the AA,
zone-completeness and RA rules, and `notImpRun`'s answer the NOTIMP rule.
The FORMERR of `malformedRun` meets `Dns.FormErrReply` (`formErr_rule`),
and every response the host writes meets `Dns.ResponseTo` and
`Dns.Truncation` through `writeSound`. -/
theorem protocol_rules :
    Dns.AaOnlyForServedZones [(protoZone, 1)] wwwAnswer ∧
    Dns.ZoneAnswerComplete protoZone 1 zone.records wwwQuery wwwAnswer ∧
    Dns.RecursionResponseRules false false wwwQuery wwwAnswer ∧
    Dns.NotImpResponse statusQuery notImpMessage ∧
    Dns.FormErrReply receiverProfile badBytes formErrMsg :=
  ⟨wwwAnswer_aa, wwwAnswer_complete, wwwAnswer_recursion, notImpMessage_rule,
    formErr_rule badBytes (by
      have hb : (match Dns.decodeWith receiverProfile badBytes with
          | .ok _ => false
          | .error _ => true) = true := by decide +kernel
      split at hb
      · cases hb
      · rename_i e he
        exact ⟨e, he⟩)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩⟩

/-! ## Logical responses larger than a section count -/

def addressRecord (hi lo : UInt8) : RR :=
  ⟨[], 1, 1, 60, .a (Dns.bits 32 (Dns.beNat [192, 0, hi, lo]))⟩

def addressMessage (hi lo : UInt8) : Message :=
  ⟨⟨0, true, 0, false, false, false, false, 0, 0⟩, [], [addressRecord hi lo], [], []⟩

def addressBytes (hi lo : UInt8) : Bytes :=
  [0, 0, 128, 0, 0, 0, 0, 1, 0, 0, 0, 0,
   0, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 192, 0, hi, lo]

set_option maxRecDepth 4096 in
theorem addressMessage_encodes (hi lo : UInt8) :
    Dns.Encodes (addressMessage hi lo) (addressBytes hi lo) := by
  have hn : Dns.decodeName (addressBytes hi lo) [] 27 12 = .ok ([], 13, [(12, [])]) := by
    simp [Dns.decodeName, Dns.readLabels, addressBytes, Dns.octet, Dns.Name.wireLength,
      Dns.suffixEntries, bind, Except.bind, pure, Except.pure]
  have hd : Dns.decodeRecord (addressBytes hi lo) false [] 12 =
      .ok (.rr (addressRecord hi lo), 27, [(12, [])]) := by
    simp [Dns.decodeRecord, addressBytes, Dns.decodeName, Dns.readLabels,
      Dns.Name.wireLength, Dns.suffixEntries, Dns.octet, Dns.be16, Dns.be32, Dns.slice,
      Dns.beNat, Dns.decodeRData, Dns.rdataFormat, Dns.RRType.a, Dns.RRClass.inet,
      Dns.expectEnd, addressRecord, Dns.RRType.opt, Dns.bits,
      bind, Except.bind, pure, Except.pure]
  simp only [addressBytes] at hn hd
  refine ⟨⟨addressMessage hi lo, ?_, rfl⟩, ?_, ?_⟩
  · simp [Dns.decode, Dns.decodeWith, Dns.decodeQuestions, Dns.decodeRecords, hd,
      Dns.plainRRs, Dns.optCount, Dns.decodeHeader, Dns.be16, Dns.slice, Dns.beNat,
      Dns.octet, addressBytes, addressMessage, Dns.bits, bind, Except.bind, pure, Except.pure]
  · simp only [Dns.Message.literalSpelling, addressMessage, Dns.questionSpellings,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    simp [Dns.recordSpellings, hd, hn, addressBytes, addressRecord, Dns.Name.literalSpelling,
      Dns.RData.literalSpelling, Dns.octet]
  · simp +decide [Dns.SenderRules, addressMessage, addressRecord, Dns.Message.records,
      Dns.Message.additionalRRs, Dns.Message.rcode, Dns.Message.opt?]

theorem addressRecord_valid (hi lo : UInt8) : (addressRecord hi lo).WireValid :=
  ⟨⟨[192, 0, hi, lo], [], 0, 4, by
      change ((addressRecord hi lo).rdata == (addressRecord hi lo).rdata) = true
      simp⟩,
    addressMessage hi lo, addressBytes hi lo, addressMessage_encodes hi lo,
    by simp [addressMessage, Dns.Message.records, Dns.Message.additionalRRs]⟩

@[irreducible] def addressRecords (size : Nat) : List RR :=
  (List.finRange size).map fun n => addressRecord (n.val / 256).toUInt8 n.val.toUInt8

theorem addressRecords_length (size : Nat) : (addressRecords size).length = size := by
  simp only [addressRecords, List.length_map, List.length_finRange]

theorem addressRecords_mem {size : Nat} {r : RR} :
    r ∈ addressRecords size ↔
      ∃ n : Fin size, addressRecord (n.val / 256).toUInt8 n.val.toUInt8 = r := by
  simp only [addressRecords, List.mem_map, List.mem_finRange, true_and]

def manyAddresses : List RR := addressRecords (2 ^ 16)

theorem manyAddresses_length : manyAddresses.length = 65536 := by
  exact addressRecords_length _

theorem addressRecord_index_injective {size : Nat} (hs : size ≤ 2 ^ 16) {a b : Fin size}
    (h : Dns.SameRR (addressRecord (a.val / 256).toUInt8 a.val.toUInt8)
      (addressRecord (b.val / 256).toUInt8 b.val.toUInt8)) : a = b := by
  have he := h.2
  simp only [addressRecord, Dns.RData.canon, Dns.RData.a.injEq, Dns.bits, Fin.mk.injEq,
    Dns.beNat, List.foldl_cons, List.foldl_nil, Nat.toUInt8, UInt8.toNat_ofNat'] at he
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  omega

theorem addressRecords_distinct (size : Nat) (hs : size ≤ 2 ^ 16) :
    (addressRecords size).Pairwise (fun a b => ¬ Dns.SameRR a b) := by
  simp only [addressRecords, List.pairwise_map]
  exact (List.pairwise_lt_finRange _).imp fun hlt hsame =>
    (Fin.ne_of_lt hlt) (addressRecord_index_injective hs hsame)

theorem manyAddresses_distinct : manyAddresses.Pairwise (fun a b => ¬ Dns.SameRR a b) :=
  addressRecords_distinct _ (Nat.le_refl _)

def manyQuery : Message :=
  ⟨⟨0, false, 0, false, false, false, false, 0, 0⟩, [⟨[], 1, 1⟩], [], [], []⟩

def manyFull : Message :=
  ⟨⟨0, true, 0, false, false, false, false, 0, 0⟩, manyQuery.question, manyAddresses, [], []⟩

def manySent : Message :=
  ⟨⟨0, true, 0, false, true, false, false, 0, 0⟩, manyQuery.question, [], [], []⟩

def manySentBytes : Bytes :=
  [0, 0, 130, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]

theorem manyFull_response : Dns.ResponseTo manyQuery manyFull := by
  have fields : ∀ r ∈ manyAddresses, r.type.val = 1 ∧ r.rclass.val = 1 ∧ r.ttlRaw.val = 60 := by
    intro r hr
    obtain ⟨n, rfl⟩ := addressRecords_mem.mp hr
    exact ⟨rfl, rfl, rfl⟩
  have records : manyFull.records = manyAddresses := by
    simp [manyFull, Dns.Message.records, Dns.Message.additionalRRs]
  refine ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro o ho; cases ho
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb _
      rw [records] at ha hb
      apply Fin.ext
      rw [(fields a ha).2.2, (fields b hb).2.2]
    · rw [records]; exact manyAddresses_distinct
    all_goals simp [manyFull, Dns.Message.additionalRRs]
  · refine ⟨(show (0 : Nat) < 4 by decide), by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [records] at hr; rw [(fields r hr).2.2]; decide
    · intro r hr; rw [records] at hr; simp [Dns.RRType.isQueryOnly, (fields r hr).1]
    · intro r hr ht; rw [records] at hr; rw [(fields r hr).1] at ht; cases ht
    · intro r hr; cases hr
    · intro r hr
      simp only [manyFull, List.append_nil] at hr
      rw [(fields r hr).2.1]; decide
    · intro o ho; cases ho
    · intro pre x post he
      simp [manyFull] at he
    · intro _
      simp [manyFull, manyQuery]

theorem manySent_response : Dns.ResponseTo manyQuery manySent :=
  bare_responseTo (by decide) _ _ rfl rfl rfl rfl (by decide) (by decide) (by decide) (Or.inl rfl)

theorem manySent_encodes : Dns.Encodes manySent manySentBytes :=
  ⟨⟨manySent, sender_decodes_to (by decide +kernel), rfl⟩,
    by decide +kernel, manySent_response.2.2.2.2.2.2.2.2⟩

/-- A required RRSet with 65,536 distinct A records is truncated before
wire counts are encoded. The same seventeen-octet response works on UDP
and in a TCP frame, without a full-message encoding witness. -/
theorem many_truncation (limit : Nat) (hl : 17 ≤ limit) :
    Dns.Truncation limit manyQuery manyFull none manySent manySentBytes := by
  have overflow : ¬ Dns.CountsFit manyFull := by
    intro h
    have hc := h.2.1
    change manyAddresses.length < 2 ^ 16 at hc
    rw [manyAddresses_length] at hc
    omega
  refine ⟨manyFull_response, rfl, ⟨overflow, ?_, ?_⟩,
    manySent_response, manySent_encodes, hl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [manyFull, Dns.Message.records, Dns.Message.additionalRRs,
      List.filterMap_nil, List.append_nil] at hr
    obtain ⟨n, rfl⟩ := addressRecords_mem.mp hr
    exact addressRecord_valid _ _
  · intro q hq
    simp only [manyFull, manyQuery, List.mem_singleton] at hq
    subst hq
    decide
  · intro b hb; cases hb
  · intro _
    exact Or.inl (by simpa [Dns.RequiredPart, manyFull] using overflow)
  · exact ⟨rfl, List.Sublist.refl _, List.nil_sublist _, List.Sublist.refl _, List.Sublist.refl _⟩
  · constructor
    · intro _
      let r := addressRecord 0 0
      have hr : r ∈ manyFull.answer := by
        change r ∈ manyAddresses
        exact addressRecords_mem.mpr ⟨(0 : Fin (2 ^ 16)), rfl⟩
      exact ⟨r, by simpa [Dns.Message.records, manyFull, Dns.Message.additionalRRs] using hr,
        Or.inl hr, by simp [manySent, Dns.Message.records, Dns.Message.additionalRRs]⟩
    · intro _; rfl
  · intro r _ _
    exact Or.inl (by simp [manySent, Dns.Message.records, Dns.Message.additionalRRs])

theorem manyFull_not_encodable (b : Bytes) : ¬ Dns.Encodes manyFull b := by
  intro h
  have hc := Dns.encodes_answer_count h
  change manyAddresses.length < 2 ^ 16 at hc
  rw [manyAddresses_length] at hc
  omega

theorem manyFull_packetized : Packetized [] manyFull manyFull := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; exact ⟨r, hr, sameRR_refl r⟩
  · intro r hr; exact ⟨r, hr, rfl, rfl, rfl, rfl⟩
  · intro r hr; cases hr
  · intro r hr; cases hr
  · intro r hr; cases hr
  · intro r hr n six ht a ha; cases ha
  · intro r hr
    refine ⟨r, hr, (sameRR_refl r).1, rfl, ?_⟩
    intro y hy _
    change r ∈ manyAddresses at hr
    change y ∈ manyAddresses at hy
    obtain ⟨a, rfl⟩ := addressRecords_mem.mp hr
    obtain ⟨b, rfl⟩ := addressRecords_mem.mp hy
    exact Nat.le_refl _
  · intro r hr; cases hr
  · intro r hr; cases hr

theorem many_writes :
    Writes (.respond serverRoute (.query manyQuery) manyFull 512 []) manySentBytes ∧
    Writes (.respond (.tcp 1) (.query manyQuery) manyFull Dns.tcpMessageLimit [])
      (Dns.tcpFrame manySentBytes) :=
  ⟨⟨manyFull, none, manySent, manyFull_packetized, many_truncation 512 (by decide)⟩,
    ⟨manySentBytes, ⟨manyFull, none, manySent, manyFull_packetized,
      many_truncation Dns.tcpMessageLimit (by decide)⟩, rfl⟩⟩

/-- Completeness now forces a host to send both responses, despite the
absence of any encoding of the full logical response. -/
theorem many_host_writes {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) :
    (host.write (.respond serverRoute (.query manyQuery) manyFull 512 [])).isSome ∧
    (host.write (.respond (.tcp 1) (.query manyQuery) manyFull Dns.tcpMessageLimit [])).isSome :=
  ⟨h.writeComplete _ ⟨_, many_writes.1⟩, h.writeComplete _ ⟨_, many_writes.2⟩⟩

/-! ## Axioms

Each final theorem depends on `propext`, `Classical.choice` and
`Quot.sound` only. -/

#print axioms model_obligations
#print axioms serverRun
#print axioms server_write
#print axioms clientRun
#print axioms client_write
#print axioms capacityRun
#print axioms closeRun
#print axioms idleRun
#print axioms deliver_query
#print axioms deliver_cut
#print axioms read_stream
#print axioms read_pipeline
#print axioms read_zero_slots
#print axioms capacity_read_paused
#print axioms codec_works
#print axioms expiryRun
#print axioms expiry_write
#print axioms busy_write
#print axioms notImpRun
#print axioms timeoutRun
#print axioms retryRun
#print axioms exhaustRun
#print axioms tcRun
#print axioms tcp_query_write
#print axioms malformedRun
#print axioms badBytes_mustReply
#print axioms protocol_rules
#print axioms model_witness
#print axioms provision_api
#print axioms Dns.RR.aaaa_not_a
#print axioms Dns.encodes_answer_count
#print axioms manyFull_not_encodable
#print axioms many_truncation
#print axioms many_writes
#print axioms many_host_writes
#print axioms Obligations.provision_record
#print axioms oversized_unwritable
#print axioms oversizedRun
#print axioms oversizedMessage_sender
#print axioms oversizedMessage_eq
#print axioms oversizedMessage_response
#print axioms oversized_writes
#print axioms copied_questions_conflict
#print axioms copied_response_unwritable
#print axioms copied_questions_engine_conflict
end DnsEngine.Satisfiable

import DnsEngineRust.Witness

/-! # Runs from `Dns::new` through the other branches of a tick

Two more runs of the translated engine, started by `Dns::new` with
`config` (agreeing with `creditConfig`: one IPv4 source, one listener) and
driven only through `step_refines`, as in `Witness.lean`.

* `exhausted_run`: a lookup whose one server is an IPv6 address. No
  source has its family, so no send has a shape (`v6_no_shape`), and the
  only scheduling step the spec allows is `resourceFailure`. `Tick 0`
  finishes the lookup, and the drain returns `Failed { handle: 7, why:
  Exhausted }`.
* `tcp_run`: a TCP-first lookup with EDNS. `Tick 0` opens a connection from the
  source to the server (`serviceOne_open_inv`), and the drain returns
  `Connect`. TCP confirms it (`Established`), a draw arrives, and the next
  `Tick 0` sends on the connection: the only allowed send is the query on
  connection 1 with the draw's ID and the TCP wait (`tcp_send_forced`). The
  drain returns `Query` on `Route::Tcp` with the lookup's question.
* `discard_run`, continuing `tcp_run`: a draw whose ID is in flight on
  the connection allows no send (`pS_no_allowed`), so at the retry time the
  tick uses it up unsent (`discard_inv`, the spec's `discardDraw`). The
  driver's EDNS size fallback to 1280 octets (`ReduceUdp`, which
  `ReduceAllowed` admits: the lookup is due with a transmission in flight)
  charges one unit of work, and the next draw is sent on the same
  connection with its ID and an OPT offering 1280.
* `lost_run`, from `tcp_run`'s send with the query still queued: `Closed`
  for connection 1 removes the transmission (the lookup is due at once),
  drops the queued query and removes the connection row; the drain then
  returns nothing.

The UDP form of the refusal (a draw whose source port another lookup's
transmission holds) is `PortRun.port_run`, under a configuration with room
for two lookups at once. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig lookupReq pending0 upstream clientAddr source
  wwwQuestion tick_inv service_one_inv answerAll_nil_inv drain_inv lookup_inv entropy_inv
  established_inv serviceOne_open_inv serviceOne_sendConnected_inv clientConn drawId3 drawPort3
  closed_inv)

set_option linter.unusedSimpArgs false

namespace DnsEngineRust.Witness

/-! ## A server of the other family -/

/-- `2001:db8::1` port 53 in the engine's 16-octet field. -/
def v6Ep : Endpoint :=
  { addr := Array.from ([32#u8, 1#u8, 13#u8, 184#u8] ++ List.replicate 11 0#u8 ++ [1#u8]) (by simp),
    wide := true, port := 53#u16 }

def v6Server : Dns.Endpoint := ⟨[32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 53⟩

theorem v6Ep_view : epView v6Ep = v6Server := by
  simp only [epView, addrView, v6Ep, width]
  rfl

def v6Request : Lookup 1#usize := { request with servers := Array.repeat 1#usize v6Ep }

def v6Req : DnsEngine.Lookup := { lookupReq with servers := [v6Server] }

theorem v6Request_view : lookupView v6Request = v6Req := by
  simp only [v6Request, request, lookupView, Array.repeat_val, questionView, wwwName_view, ednsView]
  simp [v6Ep_view]
  rfl

def v6Pending : DnsEngine.Pending := { pending0 with request := v6Req }

def v6Begun : DnsEngine.State := { lookups := [v6Pending] }

theorem v6Req_valid : v6Req.Valid {} := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, fun _ hp => by cases hp⟩
  intro e he
  simp only [v6Req, List.mem_singleton] at he
  subst he
  decide

theorem v6Pending_next : DnsEngine.NextServer creditConfig v6Pending v6Server := by decide

/-- No send to a server has a shape: the one source is IPv4, the one server
IPv6, and a UDP query goes from a source address of the server's family. -/
theorem v6_no_shape {s : DnsEngine.State} {e : Dns.Endpoint} {a : DnsEngine.Attempt} {d : Nat} :
    ¬ DnsEngine.SendShape creditConfig s v6Pending e a d := by
  intro ⟨_, _, _, _, hnext, _, _, _, _, hroute⟩
  have he : e = v6Server := by
    have hmem := hnext.1
    rw [show DnsEngine.eligibleServers creditConfig v6Pending = [v6Server] by decide] at hmem
    exact List.mem_singleton.mp hmem
  subst he
  revert hroute
  cases a.route with
  | tcp k => intro hr; exact absurd hr.1 (by decide)
  | udp l r =>
    intro ⟨_, hr, ⟨src, hsrc, haddr⟩, hfam, _⟩
    simp only [creditConfig, DnsEngine.Satisfiable.modelConfig, List.mem_singleton] at hsrc
    subst hsrc hr
    have hl : l.addr.length = 4 := by rw [← haddr]; rfl
    have hfam' : l.addr.length = v6Server.addr.length := hfam
    rw [hl] at hfam'
    exact absurd hfam' (by decide)

/-- The spec's only scheduling step for the lookup is `resourceFailure`. -/
theorem v6_service {t : DnsEngine.State} (h : DnsEngine.ServiceOne creditConfig v6Pending v6Begun t) :
    t = DnsEngine.finish v6Begun v6Pending (.failed .exhausted) := by
  cases h with
  | absent => rename_i hn; exact absurd (List.mem_singleton.mpr rfl) hn
  | early => rename_i hlt; exact absurd hlt (by decide)
  | send => rename_i ha; exact absurd ha.1 v6_no_shape
  | awaitEntropy =>
    rename_i hs
    obtain ⟨_, _, _, hs⟩ := hs
    exact absurd hs v6_no_shape
  | discardDraw =>
    rename_i hs _
    obtain ⟨_, _, _, hs⟩ := hs
    exact absurd hs v6_no_shape
  | «open» => rename_i ht _ _ _ _ _; exact absurd ht (by decide)
  | waitingOpen => rename_i ht _ _ _; exact absurd ht (by decide)
  | exhaustedServers => rename_i hn; exact absurd ⟨v6Server, v6Pending_next⟩ hn
  | resourceFailure => rfl
  | busyConnection => rename_i ht _ _ _; exact absurd ht (by decide)

/-- The run from `Dns::new` in which the lookup finishes `Exhausted`: its
server is IPv6 and the only source IPv4. -/
theorem exhausted_run : ∃ (st0 st1 st2 st3 : WEngine) (k : U64) (why : Failure),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup v6Request) = ok (none, st1) ∧ Rel creditConfig st1 v6Begun ∧
    Dns.step sliceOctets st1 (.Tick 0#u64) = ok (none, st2) ∧
      Rel creditConfig st2 { output := [.result 7 (.failed .exhausted)] } ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Failed k why), st3) ∧ k.val = 7 ∧
      failureView why = .exhausted ∧ Rel creditConfig st3 {} ∧ st3.lookups.count.val = 0 := by
  obtain ⟨st0, hnew, h0⟩ := run_start
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup v6Request) trivial trivial
  have hin1 : inputView (.Lookup v6Request : Input (Slice U8) 1#usize) = .lookup v6Req := by
    simp only [inputView, v6Request_view]
  rw [hin1] at t1
  obtain ⟨ho1, hs1⟩ := lookup_inv v6Req_valid (by decide) (by decide) t1
  have heq1 : DnsEngine.beginLookup creditConfig {} v6Req = v6Begun := by decide
  rw [heq1] at hs1
  subst hs1
  have ho1 := output_none ho1
  subst ho1
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ :=
    step_refines h1 r1 (.Tick 0#u64) trivial (show 0 + 0 < clockLimit by decide)
  have hin2 : inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 := rfl
  rw [hin2] at t2
  have hs2 : o2.map (emitView creditConfig) = none ∧ s2 = { output := [.result 7 (.failed .exhausted)] } := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t2
    rw [show DnsEngine.advance creditConfig v6Begun 0 = v6Begun by decide] at hs
    have hmid := v6_service (service_one_inv hs)
    subst hmid
    rw [answerAll_nil_inv (by decide) ha]
    exact ⟨ho, by decide⟩
  obtain ⟨ho2, hs2⟩ := hs2
  subst hs2
  have ho2 := output_none ho2
  subst ho2
  obtain ⟨o3, st3, s3, run3, t3, h3, r3⟩ := step_refines h2 r2 .Drain trivial trivial
  obtain ⟨ho3, hs3⟩ := drain_inv (x := .result 7 (.failed .exhausted)) (rest := []) rfl t3
  have hs3' : s3 = {} := by rw [hs3]
  subst hs3'
  have hcount : st3.lookups.count.val = 0 := by
    have := h3.lookups_length
    simpa using this
  cases o3 with
  | none => simp at ho3
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho3
    cases x with
    | Failed k why =>
      simp only [emitView, DnsEngine.Output.result.injEq, DnsEngine.Result.failed.injEq] at ho3
      exact ⟨st0, st1, st2, st3, k, why, hnew, run1, h1, run2, h2, run3, ho3.1, ho3.2, h3, hcount⟩
    | Query r id q opt => simp [emitView] at ho3
    | Connect l r => simp [emitView] at ho3
    | Close k => simp [emitView] at ho3
    | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, respondView, DnsEngine.malformedOutput] at ho3

/-! ## A TCP-first lookup -/

def tcpRequest : Lookup 1#usize := { request with tcp_first := true, edns := .Optional }

def tcpReq : DnsEngine.Lookup := { lookupReq with tcpFirst := true, edns := .optional }

theorem tcpRequest_view : lookupView tcpRequest = tcpReq := by
  simp only [tcpRequest, request, lookupView, Array.repeat_val, questionView, wwwName_view,
    ednsView]
  simp [upstreamEp_view]
  rfl

theorem tcpReq_valid : tcpReq.Valid {} :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ hp => by cases hp⟩

def tcpPending : DnsEngine.Pending := { pending0 with request := tcpReq, tcp := true, edns := true }

def tcpBegun : DnsEngine.State := { lookups := [tcpPending] }

/-- The lookup after the open: one unit of work charged. -/
def tcpOpenPending : DnsEngine.Pending := { tcpPending with remaining := 127 }

def tcpOpened : DnsEngine.State :=
  { lookups := [tcpOpenPending], opening := [(source, upstream, 10000)],
    output := [.connect source upstream] }

/-- After the connect is drained and TCP confirms the connection. -/
def tcpConnected : DnsEngine.State := { lookups := [tcpOpenPending], connections := [clientConn] }

def tcpDrawn : DnsEngine.State := { tcpConnected with draws := [(drawId3, drawPort3)] }

/-- The OPT a lookup offering `size` octets sends (`queryOpt`). -/
def optOf (size : Fin (2^16)) : Dns.Opt := ⟨size, 0, 0, false, 0, []⟩

/-- The query on connection 1 with the draw's ID, offering 4096 octets. -/
def tcpAttempt : DnsEngine.Attempt := ⟨.tcp 1, drawId3, wwwQuestion, some (optOf 4096), 0⟩

def tcpQueryOut : DnsEngine.Output := .query (.tcp 1) (DnsEngine.queryMessage tcpAttempt)

def tcpSent : DnsEngine.State :=
  DnsEngine.sentState creditConfig tcpDrawn tcpOpenPending tcpAttempt upstream creditConfig.tcpWait

/-- The connection TCP confirms, as the engine receives it. -/
def clientConnR : Connection :=
  { key := 1#u64, «local» := clientEp 40000#u16, remote := upstreamEp, client := true,
    activity := 0#u64 }

theorem clientConnR_view : connView clientConnR = clientConn := by
  simp only [connView, clientConnR, clientEp_view, upstreamEp_view]
  rfl

theorem next_upstream (p : DnsEngine.Pending) (hp : DnsEngine.eligibleServers creditConfig p = [upstream])
    (hround : p.round = []) (hpref : p.preferred = none) (x : Dns.Endpoint) :
    DnsEngine.NextServer creditConfig p x ↔ x = upstream := by
  constructor
  · intro hx
    have hmem := hx.1
    rw [hp] at hmem
    exact List.mem_singleton.mp hmem
  · rintro rfl
    refine ⟨by rw [hp]; exact List.mem_singleton.mpr rfl, Or.inr ⟨hpref, Or.inl ?_⟩⟩
    rw [hround]
    exact List.not_mem_nil

theorem tcpPending_next (x : Dns.Endpoint) : DnsEngine.NextServer creditConfig tcpPending x ↔ x = upstream :=
  next_upstream _ (by decide) rfl rfl x

theorem tcpOpenPending_next (x : Dns.Endpoint) :
    DnsEngine.NextServer creditConfig tcpOpenPending x ↔ x = upstream :=
  next_upstream _ (by decide) rfl rfl x

theorem tcp_shape :
    DnsEngine.SendShape creditConfig tcpDrawn tcpOpenPending upstream tcpAttempt creditConfig.tcpWait := by
  refine ⟨List.mem_singleton.mpr rfl, by decide, by decide, by decide, (tcpOpenPending_next _).mpr rfl,
    rfl, rfl, rfl, ⟨?_, ?_⟩, rfl, rfl, clientConn, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  · intro other ho old hold
    simp only [tcpDrawn, tcpConnected, List.mem_singleton] at ho
    subst ho
    cases hold
  · intro other ho _ old hold
    simp only [tcpDrawn, tcpConnected, List.mem_singleton] at ho
    subst ho
    cases hold

theorem tcp_allowed :
    DnsEngine.SendAllowed creditConfig tcpDrawn tcpOpenPending upstream tcpAttempt creditConfig.tcpWait :=
  ⟨tcp_shape, drawPort3, [], rfl, trivial⟩

/-- RFC 5452 section 9.2 and RFC 7766 section 6.2.1: the only allowed send
uses the one connection to the server, the draw's ID and the TCP wait. -/
theorem tcp_send_forced {e : Dns.Endpoint} {a : DnsEngine.Attempt} {d : Nat}
    (h : DnsEngine.SendAllowed creditConfig tcpDrawn tcpOpenPending e a d) :
    e = upstream ∧ a = tcpAttempt ∧ d = creditConfig.tcpWait := by
  obtain ⟨⟨_, _, _, _, hnext, hsent, hq, hopt, _, hroute⟩, port, rest, hdraw, _⟩ := h
  have he := (tcpOpenPending_next e).mp hnext
  subst he
  simp only [tcpDrawn, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, _⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | udp l r => exact absurd hroute.1 (by decide)
  | tcp k =>
    obtain ⟨_, hd, c, hc, hk, _, _⟩ := hroute
    simp only [tcpDrawn, tcpConnected, List.mem_singleton] at hc
    subst hc
    simp only at hid hsent hq hopt hk
    subst hid hsent hq hopt hk
    exact ⟨rfl, rfl, hd⟩

/-- The run from `Dns::new` for a TCP-first lookup: open, connect, send on
the connection. -/
theorem tcp_run : ∃ (st0 st1 st2 st3 st4 st5 st6 st7 : WEngine) (l r : Endpoint) (k : U64) (id : U16)
    (q : Question) (opt : Option U16),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup tcpRequest) = ok (none, st1) ∧ Rel creditConfig st1 tcpBegun ∧
    Dns.step sliceOctets st1 (.Tick 0#u64) = ok (none, st2) ∧ Rel creditConfig st2 tcpOpened ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Connect l r), st3) ∧ epView l = source ∧ epView r = upstream ∧
      Rel creditConfig st3 { tcpOpened with output := [] } ∧
    Dns.step sliceOctets st3 (.Established clientConnR) = ok (none, st4) ∧ Rel creditConfig st4 tcpConnected ∧
    Dns.step sliceOctets st4 (.Entropy 4662#u16 50003#u16) = ok (none, st5) ∧ Rel creditConfig st5 tcpDrawn ∧
    Dns.step sliceOctets st5 (.Tick 0#u64) = ok (none, st6) ∧ Rel creditConfig st6 tcpSent ∧
      DnsEngine.Interface.Reachable creditConfig tcpSent ∧
    Dns.step sliceOctets st6 .Drain = ok (some (.Query (.Tcp k) id q opt), st7) ∧
      Rel creditConfig st7 { tcpSent with output := [] } ∧
      DnsEngine.Interface.Reachable creditConfig { tcpSent with output := [] } ∧
    k.val = 1 ∧ fin16 id = drawId3 ∧ questionView q = wwwQuestion ∧ opt.map (·.val) = some 4096 ∧
    emitView (B := Slice U8) creditConfig (.Query (.Tcp k) id q opt) = tcpQueryOut := by
  obtain ⟨st0, hnew, h0⟩ := run_start
  -- Lookup.
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup tcpRequest) trivial trivial
  have hin1 : inputView (.Lookup tcpRequest : Input (Slice U8) 1#usize) = .lookup tcpReq := by
    simp only [inputView, tcpRequest_view]
  rw [hin1] at t1
  obtain ⟨ho1, hs1⟩ := lookup_inv tcpReq_valid (by decide) (by decide) t1
  rw [show DnsEngine.beginLookup creditConfig {} tcpReq = tcpBegun by decide] at hs1
  subst hs1
  have ho1 := output_none ho1
  subst ho1
  -- Tick 0: open a connection.
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ :=
    step_refines h1 r1 (.Tick 0#u64) trivial (show 0 + 0 < clockLimit by decide)
  rw [show inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 from rfl] at t2
  have hs2 : o2.map (emitView creditConfig) = none ∧ s2 = tcpOpened := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t2
    rw [show DnsEngine.advance creditConfig tcpBegun 0 = tcpBegun by decide] at hs
    have hmid := serviceOne_open_inv (List.mem_singleton.mpr rfl) (by decide) rfl rfl rfl rfl rfl
      (by decide) tcpPending_next (service_one_inv hs)
    subst hmid
    rw [answerAll_nil_inv (by decide) ha]
    exact ⟨ho, by decide⟩
  obtain ⟨ho2, hs2⟩ := hs2
  subst hs2
  have ho2 := output_none ho2
  subst ho2
  -- Drain: the connect request.
  obtain ⟨o3, st3, s3, run3, t3, h3, r3⟩ := step_refines h2 r2 .Drain trivial trivial
  obtain ⟨ho3, hs3⟩ := drain_inv (x := .connect source upstream) (rest := []) rfl t3
  subst hs3
  obtain ⟨l, r, ho3', hl, hr⟩ : ∃ l r, o3 = some (.Connect l r) ∧ epView l = source ∧
      epView r = upstream := by
    cases o3 with
    | none => simp at ho3
    | some x =>
      simp only [Option.map_some, Option.some.injEq] at ho3
      cases x with
      | Connect l r =>
        simp only [emitView, DnsEngine.Output.connect.injEq] at ho3
        exact ⟨l, r, rfl, ho3.1, ho3.2⟩
      | Query r id q opt => simp [emitView] at ho3
      | Close k => simp [emitView] at ho3
      | Failed h w => simp [emitView] at ho3
      | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, respondView, DnsEngine.malformedOutput] at ho3
  subst ho3'
  -- Established: TCP confirms the open.
  have hest : DnsEngine.Establishment creditConfig { tcpOpened with output := [] } clientConn := by
    refine ⟨?_, rfl, rfl, Or.inl ⟨rfl, 10000, List.mem_singleton.mpr rfl⟩, by decide, by decide⟩
    intro old hold
    simp [tcpOpened] at hold
  obtain ⟨o4, st4, s4, run4, t4, h4, r4⟩ :=
    step_refines h3 r3 (.Established clientConnR)
      ⟨show DnsEngine.Establishment creditConfig _ (connView clientConnR) by
        rw [clientConnR_view]; exact hest, by decide⟩ trivial
  rw [show inputView (.Established clientConnR : Input (Slice U8) 1#usize) = .established clientConn by
    simp only [inputView, clientConnR_view]] at t4
  obtain ⟨ho4, hs4⟩ := established_inv t4
  rw [show DnsEngine.established { tcpOpened with output := [] } clientConn = tcpConnected by
    decide] at hs4
  subst hs4
  have ho4 := output_none ho4
  subst ho4
  -- Entropy.
  obtain ⟨o5, st5, s5, run5, t5, h5, r5⟩ :=
    step_refines h4 r4 (.Entropy 4662#u16 50003#u16) rfl trivial
  rw [show inputView (.Entropy 4662#u16 50003#u16 : Input (Slice U8) 1#usize) = .entropy drawId3 drawPort3
    from rfl] at t5
  obtain ⟨ho5, hs5⟩ := entropy_inv t5
  rw [show ({ tcpConnected with draws := tcpConnected.draws ++ [(drawId3, drawPort3)] } :
    DnsEngine.State) = tcpDrawn by decide] at hs5
  subst hs5
  have ho5 := output_none ho5
  subst ho5
  -- Tick 0: send on the connection.
  obtain ⟨o6, st6, s6, run6, t6, h6, r6⟩ :=
    step_refines h5 r5 (.Tick 0#u64) trivial (show 0 + 0 < clockLimit by decide)
  rw [show inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 from rfl] at t6
  have hs6 : o6.map (emitView creditConfig) = none ∧ s6 = tcpSent := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t6
    rw [show DnsEngine.advance creditConfig tcpDrawn 0 = tcpDrawn by decide] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_sendConnected_inv (List.mem_singleton.mpr rfl)
      (by decide) (by decide) ⟨_, _, _, tcp_allowed⟩
      (fun e he => by
        rw [(tcpOpenPending_next e).mp he]
        exact ⟨by decide, _, _, tcp_shape⟩)
      (service_one_inv hs)
    obtain ⟨rfl, rfl, rfl⟩ := tcp_send_forced hallowed
    rw [answerAll_nil_inv (by decide) ha]
    exact ⟨ho, by decide⟩
  obtain ⟨ho6, hs6⟩ := hs6
  subst hs6
  have ho6 := output_none ho6
  subst ho6
  -- Drain: the query on the connection.
  obtain ⟨o7, st7, s7, run7, t7, h7, r7⟩ := step_refines h6 r6 .Drain trivial trivial
  obtain ⟨ho7, hs7⟩ := drain_inv (x := tcpQueryOut) (rest := []) (by decide) t7
  subst hs7
  cases o7 with
  | none => simp at ho7
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho7
    cases x with
    | Query route id q opt =>
      have hq := ho7
      simp only [emitView, tcpQueryOut, DnsEngine.Output.query.injEq] at hq
      obtain ⟨hroute, hm⟩ := hq
      cases route with
      | Udp l' r' => simp [routeView] at hroute
      | Tcp k =>
        simp only [routeView, DnsEngine.Route.tcp.injEq] at hroute
        have hid := congrArg (fun m : Dns.Message => m.header.id) hm
        have hques := congrArg (fun m : Dns.Message => m.question) hm
        have hadd := congrArg (fun m : Dns.Message => m.additional) hm
        simp only [DnsEngine.queryMessage, tcpAttempt] at hid hques hadd
        have hopt : opt.map (·.val) = some 4096 := by
          cases opt with
          | none => simp [optView] at hadd
          | some v =>
            simp only [optView, Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
              List.cons.injEq, and_true, Dns.AdditionalRecord.opt.injEq, optOf] at hadd
            have := congrArg (fun o : Dns.Opt => o.udpPayloadSize.val) hadd
            simpa [fin16] using this
        simp only [List.cons.injEq, and_true] at hques
        exact ⟨st0, st1, st2, st3, st4, st5, st6, st7, l, r, k, id, q, opt, hnew, run1, h1, run2,
          h2, run3, hl, hr, h3, run4, h4, run5, h5, run6, h6, r6, run7, h7, r7, hroute, hid, hques, hopt,
          ho7⟩
    | Connect l r => simp [emitView, tcpQueryOut] at ho7
    | Close k => simp [emitView, tcpQueryOut] at ho7
    | Failed h w => simp [emitView, tcpQueryOut] at ho7
    | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, tcpQueryOut, respondView, DnsEngine.malformedOutput] at ho7

/-! ## A draw that collides is used up unsent; the size fallback

RFC 7766 section 6.2.1 and RFC 5452 section 9.2 (`FreshAttempt`): no
in-flight ID is reused on a connection. After `tcp_run` the lookup's
transmission with ID 4662 is in flight on connection 1, and its retry is
due at 10000 ms. A draw with ID 4662 then allows no send, so the tick
throws it away (`discardDraw`).

RFC 6891 section 6.2.5: the driver then asks for a smaller offer, 1280
octets (`ReduceUdp`). The lookup is due, has a transmission in flight and
EDNS on, so `ReduceAllowed` holds: the row offers 1280 for one unit of
work and its two credits. The next draw (ID 4663) is sent on the same
connection, and its OPT offers 1280. -/

/-- The lookup after its TCP send, waiting for the reply or the retry. -/
def pS : DnsEngine.Pending :=
  { tcpOpenPending with
    attempts := [tcpAttempt]
    round := []
    sentTo := [(upstream, true)]
    preferred := none
    next := 10000
    remaining := 126 }

theorem tcpWaiting_eq : ({ tcpSent with output := [] } : DnsEngine.State) =
    { lookups := [pS], connections := [clientConn] } := by decide

def dupDrawn : DnsEngine.State :=
  { lookups := [pS], connections := [clientConn], draws := [(drawId3, 50004)] }

/-- After the discard: the clock at the retry time, no draw left. -/
def tcpRetry : DnsEngine.State := { lookups := [pS], connections := [clientConn], now := 10000 }

/-- The lookup after the size fallback. -/
def pR : DnsEngine.Pending := { pS with udpSize := 1280, remaining := 125 }

def tcpReduced : DnsEngine.State := { lookups := [pR], connections := [clientConn], now := 10000 }

def drawId4 : Fin (2^16) := 4663

def retryDrawn : DnsEngine.State := { tcpReduced with draws := [(drawId4, 50005)] }

def retryAttempt : DnsEngine.Attempt := ⟨.tcp 1, drawId4, wwwQuestion, some (optOf 1280), 10000⟩

def retrySent : DnsEngine.State :=
  DnsEngine.sentState creditConfig retryDrawn pR retryAttempt upstream creditConfig.tcpWait

def retryQueryOut : DnsEngine.Output := .query (.tcp 1) (DnsEngine.queryMessage retryAttempt)

theorem pS_next (x : Dns.Endpoint) : DnsEngine.NextServer creditConfig pS x ↔ x = upstream :=
  next_upstream _ (by decide) rfl rfl x

theorem pR_next (x : Dns.Endpoint) : DnsEngine.NextServer creditConfig pR x ↔ x = upstream :=
  next_upstream _ (by decide) rfl rfl x

/-- At 10000 ms a send on connection 1 of any ID but 4662 has a shape, for
a due lookup whose one transmission is `tcpAttempt`. -/
theorem conn_shape {s : DnsEngine.State} {p : DnsEngine.Pending} (hl : s.lookups = [p])
    (hc : s.connections = [clientConn]) (hnow : s.now = 10000) (hatt : p.attempts = [tcpAttempt])
    (hnext : ∀ x, DnsEngine.NextServer creditConfig p x ↔ x = upstream)
    (hdl : 10000 < p.request.deadline) (hdue : p.next ≤ 10000) (hrem : 0 < p.remaining)
    (htcp : p.tcp = true) {id : Fin (2^16)} (hid : id ≠ drawId3) :
    DnsEngine.SendShape creditConfig s p upstream
      ⟨.tcp 1, id, p.current, DnsEngine.queryOpt p.udpSize p.edns, 10000⟩ creditConfig.tcpWait := by
  refine ⟨by rw [hl]; exact List.mem_singleton.mpr rfl, by rw [hnow]; exact hdl,
    by rw [hnow]; exact hdue, hrem, (hnext _).mpr rfl, hnow.symm, rfl, rfl, ⟨?_, ?_⟩, htcp, rfl,
    clientConn, by rw [hc]; exact List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  · intro other ho old hold _
    rw [hl, List.mem_singleton] at ho
    subst ho
    rw [hatt, List.mem_singleton] at hold
    subst hold
    exact hid
  · intro _ _ _ _ _ _ _ _ _ hr
    cases hr

/-- A draw with ID 4662 allows no send: the only route is connection 1,
where 4662 is in flight. -/
theorem pS_no_allowed {s : DnsEngine.State} (hl : s.lookups = [pS])
    (hc : s.connections = [clientConn]) {port : Fin (2^16)}
    {rest : List (Fin (2^16) × Fin (2^16))} (hd : s.draws = (drawId3, port) :: rest) :
    ¬ ∃ e a d, DnsEngine.SendAllowed creditConfig s pS e a d := by
  rintro ⟨e, a, d, ⟨_, _, _, _, _, _, _, _, hfresh, hroute⟩, port', rest', hdraw, _⟩
  rw [hd, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, _⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | udp l r => exact absurd hroute.1 (by decide)
  | tcp k =>
    obtain ⟨_, _, c, hcm, hk, _, _⟩ := hroute
    rw [hc, List.mem_singleton] at hcm
    subst hcm
    have hne := hfresh.1 pS (by rw [hl]; exact List.mem_singleton.mpr rfl) tcpAttempt
      (List.mem_singleton.mpr rfl) (by rw [← hk]; rfl)
    exact hne hid.symm

/-- The spec's only scheduling step at 10000 ms with the colliding draw
is `discardDraw`. -/
theorem discard_inv {t : DnsEngine.State}
    (h : DnsEngine.ServiceOne creditConfig pS { dupDrawn with now := 10000 } t) : t = tcpRetry := by
  have hshape := conn_shape (s := { dupDrawn with now := 10000 }) (p := pS) rfl rfl rfl rfl pS_next
    (by decide) (by decide) (by decide) rfl (id := drawId4) (by decide)
  have hnone := pS_no_allowed (s := { dupDrawn with now := 10000 }) rfl rfl rfl
  cases h with
  | absent => rename_i hn; exact absurd (List.mem_singleton.mpr rfl) hn
  | early => rename_i hlt; exact absurd hlt (by decide)
  | send => rename_i e a d ha; exact absurd ⟨e, a, d, ha⟩ hnone
  | awaitEntropy => rename_i hd _; exact absurd hd (by decide)
  | discardDraw =>
    rename_i d rest hdr _ _
    simp only [dupDrawn, List.cons.injEq] at hdr
    obtain ⟨_, rfl⟩ := hdr
    rfl
  | «open» =>
    rename_i l' e' _ _ _ hns _ _ hhc _
    rw [(pS_next e').mp hns] at hhc
    exact absurd hhc (by decide)
  | waitingOpen =>
    rename_i e' _ _ _ hns hhc _
    rw [(pS_next e').mp hns] at hhc
    exact absurd hhc (by decide)
  | exhaustedServers => rename_i hn; exact absurd ⟨upstream, (pS_next _).mpr rfl⟩ hn
  | resourceFailure => rename_i hn _; exact absurd ⟨_, _, _, hshape⟩ hn
  | busyConnection =>
    rename_i e' _ _ _ hns _ hn
    rw [(pS_next e').mp hns] at hn
    exact absurd ⟨_, _, hshape⟩ hn

theorem retry_shape :
    DnsEngine.SendShape creditConfig retryDrawn pR upstream retryAttempt creditConfig.tcpWait :=
  conn_shape (p := pR) rfl rfl rfl rfl pR_next (by decide) (by decide) (by decide) rfl (by decide)

theorem retry_allowed :
    DnsEngine.SendAllowed creditConfig retryDrawn pR upstream retryAttempt creditConfig.tcpWait :=
  ⟨retry_shape, 50005, [], rfl, trivial⟩

/-- The only allowed send after the discard and the fallback is ID 4663 on
connection 1, offering 1280. -/
theorem retry_forced {e : Dns.Endpoint} {a : DnsEngine.Attempt} {d : Nat}
    (h : DnsEngine.SendAllowed creditConfig retryDrawn pR e a d) :
    e = upstream ∧ a = retryAttempt ∧ d = creditConfig.tcpWait := by
  obtain ⟨⟨_, _, _, _, hnext, hsent, hq, hopt, _, hroute⟩, port, rest, hdraw, _⟩ := h
  have he := (pR_next e).mp hnext
  subst he
  simp only [retryDrawn, tcpReduced, List.cons.injEq, Prod.mk.injEq] at hdraw
  obtain ⟨⟨hid, _⟩, _⟩ := hdraw
  rcases a with ⟨route, id, question, opt, sent⟩
  cases route with
  | udp l r => exact absurd hroute.1 (by decide)
  | tcp k =>
    obtain ⟨_, hd, c, hc, hk, _, _⟩ := hroute
    simp only [retryDrawn, tcpReduced, List.mem_singleton] at hc
    subst hc
    simp only at hid hsent hq hopt hk
    subst hid hsent hq hopt hk
    exact ⟨rfl, rfl, hd⟩

/-- From every engine state related to the state `tcp_run` ends in, which
the spec reaches: a draw that collides with the in-flight ID is used up
unsent at the retry time; the size fallback to 1280 is taken; the next
draw is sent on the same connection with its ID and an OPT offering 1280.
`discard_run` starts these steps from `Dns::new`. -/
theorem discard_steps (st7 : WEngine)
    (h7 : Rel creditConfig st7 { lookups := [pS], connections := [clientConn] })
    (r7 : DnsEngine.Interface.Reachable creditConfig { lookups := [pS], connections := [clientConn] }) :
    ∃ (st8 st9 st10 st11 st12 st13 : WEngine) (k : U64) (id : U16) (q : Question) (opt : Option U16),
    Dns.step sliceOctets st7 (.Entropy 4662#u16 50004#u16) = ok (none, st8) ∧ Rel creditConfig st8 dupDrawn ∧
    Dns.step sliceOctets st8 (.Tick 10000#u64) = ok (none, st9) ∧ Rel creditConfig st9 tcpRetry ∧
    Dns.step sliceOctets st9 (.ReduceUdp 7#u64 1280#u16) = ok (none, st10) ∧ Rel creditConfig st10 tcpReduced ∧
    Dns.step sliceOctets st10 (.Entropy 4663#u16 50005#u16) = ok (none, st11) ∧
      Rel creditConfig st11 retryDrawn ∧
    Dns.step sliceOctets st11 (.Tick 0#u64) = ok (none, st12) ∧ Rel creditConfig st12 retrySent ∧
    Dns.step sliceOctets st12 .Drain = ok (some (.Query (.Tcp k) id q opt), st13) ∧
      Rel creditConfig st13 { retrySent with output := [] } ∧
    k.val = 1 ∧ fin16 id = drawId4 ∧ questionView q = wwwQuestion ∧ opt.map (·.val) = some 1280 ∧
    emitView (B := Slice U8) creditConfig (.Query (.Tcp k) id q opt) = retryQueryOut := by
  -- Entropy: a draw with the in-flight ID.
  obtain ⟨o8, st8, s8, run8, t8, h8, r8⟩ :=
    step_refines h7 r7 (.Entropy 4662#u16 50004#u16) rfl trivial
  rw [show inputView (.Entropy 4662#u16 50004#u16 : Input (Slice U8) 1#usize) = .entropy drawId3 50004
    from rfl] at t8
  obtain ⟨ho8, hs8⟩ := entropy_inv t8
  rw [show ({ ({ lookups := [pS], connections := [clientConn] } : DnsEngine.State) with
    draws := ([] : List (Fin (2^16) × Fin (2^16))) ++ [(drawId3, 50004)] } : DnsEngine.State) =
    dupDrawn by decide] at hs8
  subst hs8
  have ho8 := output_none ho8
  subst ho8
  -- Tick 10000: the retry is due, and the draw is discarded.
  obtain ⟨o9, st9, s9, run9, t9, h9, r9⟩ :=
    step_refines h8 r8 (.Tick 10000#u64) trivial (show 0 + 10000 < clockLimit by decide)
  rw [show inputView (.Tick 10000#u64 : Input (Slice U8) 1#usize) = .tick 10000 from rfl] at t9
  have hs9 : o9.map (emitView creditConfig) = none ∧ s9 = tcpRetry := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t9
    rw [show DnsEngine.advance creditConfig dupDrawn 10000 = { dupDrawn with now := 10000 } by
      decide] at hs
    have hmid := discard_inv (service_one_inv hs)
    subst hmid
    rw [answerAll_nil_inv (by decide) ha]
    exact ⟨ho, by decide⟩
  obtain ⟨ho9, hs9⟩ := hs9
  subst hs9
  have ho9 := output_none ho9
  subst ho9
  -- ReduceUdp: the size fallback to 1280.
  have hallow : DnsEngine.Interface.ReduceAllowed creditConfig tcpRetry 7 (fin16 1280#u16) :=
    (reduceAllowed_iff _ _ _ _).mpr ⟨pS, List.mem_singleton.mpr rfl, rfl, by decide⟩
  obtain ⟨o10, st10, s10, run10, t10, h10, r10⟩ :=
    step_refines h9 r9 (.ReduceUdp 7#u64 1280#u16) hallow trivial
  obtain ⟨ho10, p', hp', hph', hs10⟩ := reduceUdp_inv t10 rfl
  rw [show tcpRetry.lookups = [pS] from rfl, List.mem_singleton] at hp'
  subst hp'
  rw [show ({ tcpRetry with lookups := tcpRetry.lookups.map fun x =>
      if x.request.handle = pS.request.handle then
        { pS with udpSize := fin16 1280#u16, remaining := pS.remaining - 1 }
      else x } : DnsEngine.State) = tcpReduced by decide] at hs10
  subst hs10
  have ho10 := output_none ho10
  subst ho10
  -- Entropy: a fresh ID.
  obtain ⟨o11, st11, s11, run11, t11, h11, r11⟩ :=
    step_refines h10 r10 (.Entropy 4663#u16 50005#u16) rfl trivial
  rw [show inputView (.Entropy 4663#u16 50005#u16 : Input (Slice U8) 1#usize) = .entropy drawId4 50005
    from rfl] at t11
  obtain ⟨ho11, hs11⟩ := entropy_inv t11
  rw [show ({ tcpReduced with draws := tcpReduced.draws ++ [(drawId4, 50005)] } :
    DnsEngine.State) = retryDrawn by decide] at hs11
  subst hs11
  have ho11 := output_none ho11
  subst ho11
  -- Tick 0: the retry is sent with the fresh ID and the smaller offer.
  obtain ⟨o12, st12, s12, run12, t12, h12, r12⟩ :=
    step_refines h11 r11 (.Tick 0#u64) trivial (show 10000 + 0 < clockLimit by decide)
  rw [show inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 from rfl] at t12
  have hs12 : o12.map (emitView creditConfig) = none ∧ s12 = retrySent := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t12
    rw [show DnsEngine.advance creditConfig retryDrawn 0 = retryDrawn by decide] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_sendConnected_inv (List.mem_singleton.mpr rfl)
      (by decide) (by decide) ⟨_, _, _, retry_allowed⟩
      (fun e he => by
        rw [(pR_next e).mp he]
        exact ⟨by decide, _, _, retry_shape⟩)
      (service_one_inv hs)
    obtain ⟨rfl, rfl, rfl⟩ := retry_forced hallowed
    rw [answerAll_nil_inv (by decide) ha]
    exact ⟨ho, by decide⟩
  obtain ⟨ho12, hs12⟩ := hs12
  subst hs12
  have ho12 := output_none ho12
  subst ho12
  -- Drain: the retry on the connection.
  obtain ⟨o13, st13, s13, run13, t13, h13, r13⟩ := step_refines h12 r12 .Drain trivial trivial
  obtain ⟨ho13, hs13⟩ := drain_inv (x := retryQueryOut) (rest := []) (by decide) t13
  subst hs13
  cases o13 with
  | none => simp at ho13
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho13
    cases x with
    | Query route id q opt =>
      have hq := ho13
      simp only [emitView, retryQueryOut, DnsEngine.Output.query.injEq] at hq
      obtain ⟨hroute, hm⟩ := hq
      cases route with
      | Udp l' r' => simp [routeView] at hroute
      | Tcp k =>
        simp only [routeView, DnsEngine.Route.tcp.injEq] at hroute
        have hid := congrArg (fun m : Dns.Message => m.header.id) hm
        have hques := congrArg (fun m : Dns.Message => m.question) hm
        have hadd := congrArg (fun m : Dns.Message => m.additional) hm
        simp only [DnsEngine.queryMessage, retryAttempt] at hid hques hadd
        have hopt : opt.map (·.val) = some 1280 := by
          cases opt with
          | none => simp [optView] at hadd
          | some v =>
            simp only [optView, Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
              List.cons.injEq, and_true, Dns.AdditionalRecord.opt.injEq, optOf] at hadd
            have := congrArg (fun o : Dns.Opt => o.udpPayloadSize.val) hadd
            simpa [fin16] using this
        simp only [List.cons.injEq, and_true] at hques
        exact ⟨st8, st9, st10, st11, st12, st13, k, id, q, opt, run8, h8, run9, h9, run10,
          h10, run11, h11, run12, h12, run13, h13, hroute, hid, hques, hopt, ho13⟩
    | Connect l r => simp [emitView, retryQueryOut] at ho13
    | Close k => simp [emitView, retryQueryOut] at ho13
    | Failed h w => simp [emitView, retryQueryOut] at ho13
    | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, retryQueryOut, respondView, DnsEngine.malformedOutput] at ho13

/-- The run from `Dns::new` through `tcp_run`'s seven steps and on through
`discard_steps`: thirteen steps, each the engine's, ending in the retry on
the TCP connection with the draw's ID and the reduced offer. -/
theorem discard_run : ∃ (st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 st11 st12 st13 : WEngine)
    (l r : Endpoint) (k0 : U64) (id0 : U16) (q0 : Question) (opt0 : Option U16)
    (k : U64) (id : U16) (q : Question) (opt : Option U16),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup tcpRequest) = ok (none, st1) ∧
    Dns.step sliceOctets st1 (.Tick 0#u64) = ok (none, st2) ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Connect l r), st3) ∧
    Dns.step sliceOctets st3 (.Established clientConnR) = ok (none, st4) ∧
    Dns.step sliceOctets st4 (.Entropy 4662#u16 50003#u16) = ok (none, st5) ∧
    Dns.step sliceOctets st5 (.Tick 0#u64) = ok (none, st6) ∧
    Dns.step sliceOctets st6 .Drain = ok (some (.Query (.Tcp k0) id0 q0 opt0), st7) ∧
    Rel creditConfig st7 { lookups := [pS], connections := [clientConn] } ∧
    Dns.step sliceOctets st7 (.Entropy 4662#u16 50004#u16) = ok (none, st8) ∧ Rel creditConfig st8 dupDrawn ∧
    Dns.step sliceOctets st8 (.Tick 10000#u64) = ok (none, st9) ∧ Rel creditConfig st9 tcpRetry ∧
    Dns.step sliceOctets st9 (.ReduceUdp 7#u64 1280#u16) = ok (none, st10) ∧ Rel creditConfig st10 tcpReduced ∧
    Dns.step sliceOctets st10 (.Entropy 4663#u16 50005#u16) = ok (none, st11) ∧
      Rel creditConfig st11 retryDrawn ∧
    Dns.step sliceOctets st11 (.Tick 0#u64) = ok (none, st12) ∧ Rel creditConfig st12 retrySent ∧
    Dns.step sliceOctets st12 .Drain = ok (some (.Query (.Tcp k) id q opt), st13) ∧
      Rel creditConfig st13 { retrySent with output := [] } ∧
    k.val = 1 ∧ fin16 id = drawId4 ∧ questionView q = wwwQuestion ∧ opt.map (·.val) = some 1280 ∧
    emitView (B := Slice U8) creditConfig (.Query (.Tcp k) id q opt) = retryQueryOut := by
  obtain ⟨st0, st1, st2, st3, st4, st5, st6, st7, l, r, k0, id0, q0, opt0, hnew, run1, -, run2, -,
    run3, -, -, -, run4, -, run5, -, run6, -, -, run7, h7, r7, -⟩ := tcp_run
  rw [tcpWaiting_eq] at h7 r7
  obtain ⟨st8, st9, st10, st11, st12, st13, k, id, q, opt, rest⟩ := discard_steps st7 h7 r7
  exact ⟨st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, l, r, k0, id0, q0,
    opt0, k, id, q, opt, hnew, run1, run2, run3, run4, run5, run6, run7, h7, rest⟩

/-! ## The connection drops with the query on it still queued

RFC 7766 section 6.2.4 (`loseConnection`): after `tcp_run`'s send on
connection 1, and before the query is drained, TCP reports the connection
closed. The lookup's transmission on it is gone and the lookup is due at
once (`next = now`), the queued query that would use the connection is
dropped, and the connection row is removed. The drain that follows returns
nothing. -/

/-- The lookup after the loss: no transmission in flight, due now. -/
def pLost : DnsEngine.Pending := { pS with attempts := [], next := 0 }

def tcpLost : DnsEngine.State := { lookups := [pLost] }

theorem tcpSent_eq : tcpSent = { lookups := [pS], connections := [clientConn], output := [tcpQueryOut] } := by
  decide

theorem lose_eq : DnsEngine.loseConnection tcpSent 1 = tcpLost := by decide

/-- A spec lookup under `Rel` is the view of a live engine row, whose
transmission count and next time are the spec row's. -/
theorem row_of_view {st : WEngine} {s : DnsEngine.State} (h : Rel creditConfig st s)
    {q : DnsEngine.Pending} (hq : q ∈ s.lookups) :
    ∃ p ∈ live st.lookups, p.attempt_count.val = q.attempts.length ∧ p.next.val = q.next := by
  rw [h.lookups] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  refine ⟨p, hp, ?_, rfl⟩
  simp only [pendView, List.length_map]
  rw [take_length_le p.attempts _ (h.attemptsBound p hp)]

/-- The run from `Dns::new` through `tcp_run`'s first six steps, then
`Closed` for connection 1 and a drain. -/
theorem lost_run : ∃ (st0 st1 st2 st3 st4 st5 st6 st7 st8 : WEngine) (l r : Endpoint),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup tcpRequest) = ok (none, st1) ∧
    Dns.step sliceOctets st1 (.Tick 0#u64) = ok (none, st2) ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Connect l r), st3) ∧
    Dns.step sliceOctets st3 (.Established clientConnR) = ok (none, st4) ∧
    Dns.step sliceOctets st4 (.Entropy 4662#u16 50003#u16) = ok (none, st5) ∧
    Dns.step sliceOctets st5 (.Tick 0#u64) = ok (none, st6) ∧
    Rel creditConfig st6 { lookups := [pS], connections := [clientConn], output := [tcpQueryOut] } ∧
    (live st6.lookups).length = 1 ∧ st6.connection_count.val = 1 ∧
    Dns.step sliceOctets st6 (.Closed 1#u64) = ok (none, st7) ∧ Rel creditConfig st7 tcpLost ∧
      DnsEngine.Interface.Reachable creditConfig tcpLost ∧
    (∃ p ∈ live st6.lookups, p.attempt_count.val = 1 ∧ p.next.val = 10000) ∧
    (∃ p ∈ live st7.lookups, p.attempt_count.val = 0 ∧ p.next.val = 0) ∧
    (live st7.lookups).length = 1 ∧ st7.connection_count.val = 0 ∧
    Dns.step sliceOctets st7 .Drain = ok (none, st8) ∧ Rel creditConfig st8 tcpLost := by
  obtain ⟨st0, st1, st2, st3, st4, st5, st6, st7, l, r, k0, id0, q0, opt0, hnew, run1, -, run2, -,
    run3, -, -, -, run4, -, run5, -, run6, h6, r6, -⟩ := tcp_run
  have hcount : ∀ {st : WEngine} {s : DnsEngine.State}, Rel creditConfig st s →
      st.connection_count.val = s.connections.length := by
    intro st s h
    rw [h.connections, List.length_map, List.length_take, array_length]
    have := h.connectionCount
    omega
  have hlen : ∀ {st : WEngine} {s : DnsEngine.State}, Rel creditConfig st s →
      (live st.lookups).length = s.lookups.length := by
    intro st s h
    rw [h.lookups, List.length_map]
  -- Closed: connection 1 is lost.
  obtain ⟨o7, st7', s7, run7, t7, h7, r7⟩ := step_refines h6 r6 (.Closed 1#u64) trivial trivial
  rw [show inputView (.Closed 1#u64 : Input (Slice U8) 1#usize) = .closed 1 from rfl] at t7
  obtain ⟨ho7, hs7⟩ := closed_inv t7
  rw [lose_eq] at hs7
  subst hs7
  have ho7 := output_none ho7
  subst ho7
  -- Drain: the query was dropped, so nothing comes out.
  obtain ⟨o8, st8, s8, run8, t8, h8, -⟩ := step_refines h7 r7 .Drain trivial trivial
  have hs8 : o8.map (emitView creditConfig) = none ∧ s8 = tcpLost := by
    generalize o8.map (emitView creditConfig) = o at t8
    cases t8 with
    | drain o rest ho => simp [tcpLost] at ho
    | drainEmpty => exact ⟨rfl, rfl⟩
  obtain ⟨ho8, hs8⟩ := hs8
  subst hs8
  have ho8 := output_none ho8
  subst ho8
  rw [tcpSent_eq] at h6
  obtain ⟨p6, hp6, hc6, hn6⟩ := row_of_view h6 (q := pS) (List.mem_cons_self ..)
  obtain ⟨p7, hp7, hc7, hn7⟩ := row_of_view h7 (q := pLost) (List.mem_cons_self ..)
  exact ⟨st0, st1, st2, st3, st4, st5, st6, st7', st8, l, r, hnew, run1, run2, run3, run4, run5, run6,
    h6, hlen h6, hcount h6, run7, h7, r7, ⟨p6, hp6, hc6, hn6⟩, ⟨p7, hp7, hc7, hn7⟩, hlen h7,
    hcount h7, run8, h8⟩

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.exhausted_run
#print axioms DnsEngineRust.Witness.tcp_run
#print axioms DnsEngineRust.Witness.discard_steps
#print axioms DnsEngineRust.Witness.discard_run
#print axioms DnsEngineRust.Witness.lost_run

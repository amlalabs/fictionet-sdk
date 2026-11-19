import DnsEngineRust.Run
import DnsSpecTrace
import DnsEngineRust.Reply

/-! # Runs from `Dns::new` that send a query and close an idle connection

Two runs of the translated engine, each started by the translated
`Dns::new` and driven only through `step_refines`. Nothing here evaluates
the translated code by hand: at each step the spec has one transition (up
to the retry delay, which `RetryDelay` leaves to the engine), and the
refinement forces the engine's answer.

The engine is `Dns<2, 1, 128, 257, 257, 1, 1>` with the configuration
`config`, which agrees with `creditConfig` of `DnsSatisfiable`: one source
(`192.0.2.1:40000`), one listener (`192.0.2.53:53`), 128 units of work per
lookup, 257 credits and two lookups at once.

* `send_run`: `Lookup` (`www.ex.` A IN at `192.0.2.99:53`), `Entropy`
  (ID 4660, port 50001), `Tick 0`, `Drain`. The tick sends: the spec's
  `ServiceOne` on the one lookup can only be `send` (`serviceOne_send_inv`),
  and every allowed send is the same query (`sendAllowed_forced`: one live
  server, one source, and `Drawn` fixes the ID and port). The drain returns
  `Output::Query` with the lookup's question, the draw's ID and the draw's
  port. The spec states passed through are `afterSend d` and `afterDrain d`
  of `DnsSatisfiable`, the states `DnsSpecTrace.reach_send` and
  `reach_drain` reach for `d = 7500`.
* `idle_run`: `Established` (a server connection on the listener at time
  0), `Tick 4999` (the connection is kept: `idleDue` is false), `Tick 1`
  (the server idle timeout of 5000 ms is due, so `closeIdle` closes it),
  `Drain`. The drain returns `Output::Close` for the connection's key, and
  the engine's connection table is then empty. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig creditConfig_admitted lookupReq lookupReq_valid pending0
  afterEntropy drawId drawPort sentAttempt sentAttempt_allowed afterSend afterSend_output afterDrain
  queryRoute upstream clientAddr serverAddr listener peer source wwwQuestion www tick_inv
  service_one_inv service_nil_inv answerAll_nil_inv drain_inv lookup_inv entropy_inv
  established_inv serviceOne_send_inv sendAllowed_forced sentAttempt_delay)

set_option linter.unusedSimpArgs false

open DnsEngine.Trace

namespace DnsEngineRust.Witness

/-! ## The configuration and the inputs -/

/-- An IPv4 address in the engine's 16-octet field. -/
def ip4 (a b c d : U8) : Array U8 16#usize := Array.from ([a, b, c, d] ++ List.replicate 12 0#u8) (by simp)

def clientEp (port : U16) : Endpoint := { addr := ip4 192#u8 0#u8 2#u8 1#u8, wide := false, port }

def upstreamEp : Endpoint := { addr := ip4 192#u8 0#u8 2#u8 99#u8, wide := false, port := 53#u16 }

def serverEp : Endpoint := { addr := ip4 192#u8 0#u8 2#u8 53#u8, wide := false, port := 53#u16 }

def peerEp : Endpoint := { addr := ip4 192#u8 0#u8 2#u8 7#u8, wide := false, port := 50000#u16 }

/-- `www.ex.` in wire form. -/
def wwwName : names.Name :=
  { len := 8#u8, wire := Array.from ([3#u8, 119#u8, 119#u8, 119#u8, 2#u8, 101#u8, 120#u8, 0#u8] ++
      List.replicate 247 0#u8) (by rw [List.length_append, List.length_replicate]; rfl) }

/-- Look up `www.ex.` A IN at `192.0.2.99:53` over UDP, within 30 seconds. -/
def request : Lookup 1#usize :=
  { handle := 7#u64, question := ⟨wwwName, 1#u16, 1#u16⟩, servers := Array.repeat 1#usize upstreamEp,
    server_count := 1#usize, deadline := 30000#u64, tcp_first := false, edns := .Off }

/-- A client of the server, connected to the listener at time 0. -/
def serverConn : Connection :=
  { key := 5#u64, «local» := serverEp, remote := peerEp, client := false, activity := 0#u64 }

/-- The server's and the client's addresses, the host's unicast ones. -/
def serverA : Address := { addr := ip4 192#u8 0#u8 2#u8 53#u8, wide := false }

def clientA : Address := { addr := ip4 192#u8 0#u8 2#u8 1#u8, wide := false }

def config : Config 2#usize 1#usize :=
  { work_limit := 128#u32, max_retained := 257#u64, max_lookups := 2#u32, udp_receive := 4096#u16,
    udp_minimum := 2000#u32, no_history := 5000#u32, retry_limit := 4#u32, tcp_wait := 10000#u64,
    server_idle := 5000#u64, sources := Array.repeat 2#usize (clientEp 40000#u16),
    source_count := 1#usize, excluded := Array.repeat 1#usize 0#u16, excluded_count := 0#usize,
    listeners := Array.repeat 2#usize serverEp, listener_count := 1#usize,
    unicast := Array.from [serverA, clientA] (by rfl), unicast_count := 2#usize,
    server_hold_ms := 5000#u64, held_max := 1#u32 }

abbrev WEngine := Dns (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize 2#usize 1#usize

/-! ## Views -/

theorem clientEp_view (port : U16) : epView (clientEp port) = ⟨clientAddr, fin16 port⟩ := by
  simp only [epView, addrView, clientEp, ip4, width]
  rfl

theorem upstreamEp_view : epView upstreamEp = upstream := by
  simp only [epView, addrView, upstreamEp, ip4, width]
  rfl

theorem serverEp_view : epView serverEp = listener := by
  simp only [epView, addrView, serverEp, ip4, width]
  rfl

theorem peerEp_view : epView peerEp = peer := by
  simp only [epView, addrView, peerEp, ip4, width]
  rfl

theorem wwwName_view : nameView wwwName = www := by
  have h : wwwName.wire.val.take wwwName.len.val =
      [3#u8, 119#u8, 119#u8, 119#u8, 2#u8, 101#u8, 120#u8, 0#u8] := by
    simp only [wwwName, Array.from_val]
    rfl
  rw [nameView, h]
  rfl

theorem request_view : lookupView request = lookupReq := by
  simp only [request, lookupView, Array.repeat_val, questionView, wwwName_view, ednsView]
  simp [upstreamEp_view]
  rfl

/-- The connection as the spec sees it. -/
def serverConnView : DnsEngine.Connection :=
  { key := 5, localEndpoint := listener, remote := peer, client := false, activity := 0 }

theorem serverConn_view : connView serverConn = serverConnView := by
  simp only [connView, serverConn, serverEp_view, peerEp_view, serverConnView]
  rfl

theorem config_agrees : Agrees config creditConfig := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [config], ?_, by simp [config], ?_,
    by simp [config], ?_, by simp [config], ?_, rfl, rfl⟩
  · simp [config, Array.repeat_val, clientEp_view]; rfl
  · simp [config, Array.repeat_val]; rfl
  · simp [config, Array.repeat_val, serverEp_view]; rfl
  · simp only [config, Array.from_val]
    simp [addressView, serverA, clientA, ip4, width]
    rfl

theorem config_accepts : Accepts 2#usize 1#usize 128#usize 257#usize 257#usize config := by
  unfold Accepts TablesValid config
  simp [clockLimit, Array.repeat_val, clientEp, serverEp]
  right
  rfl

/-- `Dns::new` starts in the spec's start state. -/
theorem run_start : ∃ st : WEngine,
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st) ∧
      Rel creditConfig st {} := by
  obtain ⟨st, hnew, _, h⟩ := new_initial (B := Slice U8) config creditConfig config_agrees creditConfig_admitted
    config_accepts
  exact ⟨st, hnew, h⟩

theorem output_none {o : Option (Output (Slice U8))} {f : Output (Slice U8) → DnsEngine.Output} (h : o.map f = none) :
    o = none := by
  cases o with
  | none => rfl
  | some _ => simp at h

/-! ## The run that sends -/

/-- The run from `Dns::new` that sends a query. Each step is `step_refines`;
the spec state after each is forced, and the drained output is the query
for the lookup's question with the draw's ID and port. -/
theorem send_run : ∃ (st0 st1 st2 st3 st4 : WEngine) (d : Nat) (r : Route) (id : U16)
    (q : Question) (opt : Option U16),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup request) = ok (none, st1) ∧ Rel creditConfig st1 { lookups := [pending0] } ∧
    Dns.step sliceOctets st1 (.Entropy 4660#u16 50001#u16) = ok (none, st2) ∧ Rel creditConfig st2 afterEntropy ∧
    Dns.step sliceOctets st2 (.Tick 0#u64) = ok (none, st3) ∧ Rel creditConfig st3 (afterSend d) ∧
      Reach (afterSend d) ∧ d ≤ 10000 ∧
    Dns.step sliceOctets st3 .Drain = ok (some (.Query r id q opt), st4) ∧ Rel creditConfig st4 (afterDrain d) ∧
      Reach (afterDrain d) ∧
    routeView r = queryRoute ∧ fin16 id = drawId ∧ questionView q = wwwQuestion ∧ opt = none ∧
    emitView (B := Slice U8) creditConfig (.Query r id q opt) = DnsEngine.Satisfiable.queryOut := by
  obtain ⟨st0, hnew, h0⟩ := run_start
  -- Lookup: the spec begins it.
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup request) trivial trivial
  have hin1 : inputView (.Lookup request : Input (Slice U8) 1#usize) = .lookup lookupReq := by
    simp only [inputView, request_view]
  rw [hin1] at t1
  obtain ⟨ho1, hs1⟩ := lookup_inv lookupReq_valid (by decide) (by decide) t1
  have heq1 : DnsEngine.beginLookup creditConfig {} lookupReq = { lookups := [pending0] } := by
    decide
  rw [heq1] at hs1
  subst hs1
  have ho1 := output_none ho1
  subst ho1
  -- Entropy: the draw is held.
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ :=
    step_refines h1 r1 (.Entropy 4660#u16 50001#u16) rfl trivial
  have hin2 : inputView (.Entropy 4660#u16 50001#u16 : Input (Slice U8) 1#usize) = .entropy drawId drawPort :=
    rfl
  rw [hin2] at t2
  obtain ⟨ho2, hs2⟩ := entropy_inv t2
  have heq2 : ({ ({ lookups := [pending0] } : DnsEngine.State) with
      draws := ([] : List (Fin (2^16) × Fin (2^16))) ++ [(drawId, drawPort)] } : DnsEngine.State) =
      afterEntropy := by decide
  rw [heq2] at hs2
  subst hs2
  have ho2 := output_none ho2
  subst ho2
  -- Tick 0: the one lookup is sent, and only one send is allowed.
  obtain ⟨o3, st3, s3, run3, t3, h3, r3⟩ :=
    step_refines h2 r2 (.Tick 0#u64) trivial (show 0 + 0 < clockLimit by decide)
  have hin3 : inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 := rfl
  rw [hin3] at t3
  have hadv : DnsEngine.advance creditConfig afterEntropy 0 = afterEntropy := by decide
  have hsend : DnsEngine.SendAllowed creditConfig afterEntropy pending0 upstream sentAttempt 7500 :=
    sentAttempt_allowed
  obtain ⟨ho3, d, hd, hs3⟩ : o3.map (emitView creditConfig) = none ∧ ∃ d, d ≤ 10000 ∧ s3 = afterSend d := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t3
    rw [hadv] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (by decide) rfl (by decide) ⟨_, _, _, hsend⟩ (service_one_inv hs)
    have hallowed' : DnsEngine.SendAllowed DnsEngine.Satisfiable.modelConfig afterEntropy pending0
        e a d := hallowed
    obtain ⟨rfl, rfl⟩ := sendAllowed_forced hallowed'
    rw [answerAll_nil_inv (s := afterSend d) rfl ha]
    exact ⟨ho, d, sentAttempt_delay hallowed', rfl⟩
  subst hs3
  have ho3 := output_none ho3
  subst ho3
  -- Drain: the queued query comes out.
  obtain ⟨o4, st4, s4, run4, t4, h4, r4⟩ := step_refines h3 r3 .Drain trivial trivial
  obtain ⟨ho4, hs4⟩ := drain_inv (afterSend_output d) t4
  have hs4' : s4 = afterDrain d := hs4
  subst hs4'
  cases o4 with
  | none => simp at ho4
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho4
    cases x with
    | Query r id q opt =>
      have hq := ho4
      simp only [emitView, DnsEngine.Satisfiable.queryOut, DnsEngine.Output.query.injEq] at hq
      obtain ⟨hr, hm⟩ := hq
      have hid := congrArg (fun m : Dns.Message => m.header.id) hm
      have hques := congrArg (fun m : Dns.Message => m.question) hm
      have hadd := congrArg (fun m : Dns.Message => m.additional) hm
      simp only [DnsEngine.queryMessage, sentAttempt] at hid hques hadd
      have hopt : opt = none := by
        cases opt with
        | none => rfl
        | some v => simp [optView] at hadd
      simp only [List.cons.injEq, and_true] at hques
      exact ⟨st0, st1, st2, st3, st4, d, r, id, q, opt, hnew, run1, h1, run2, h2, run3, h3, r3, hd,
        run4, h4, r4, hr, hid, hques, hopt, ho4⟩
    | Connect l r =>
      simp [emitView, DnsEngine.Satisfiable.queryOut] at ho4
    | Close k =>
      simp [emitView, DnsEngine.Satisfiable.queryOut] at ho4
    | Failed h w =>
      simp [emitView, DnsEngine.Satisfiable.queryOut] at ho4
    | Respond rr oo =>
      cases oo <;> simp [DnsEngine.serverOutput, emitView, DnsEngine.Satisfiable.queryOut, respondView, DnsEngine.malformedOutput] at ho4

/-- The server's reply of the spec trace (`replyMsg`), held in a Rust
message with the engine's table size (`replyMsg_fits`), received on the
route `send_run` drained its query from: `reply_lookup` picks position 0,
the one lookup, which is the matching branch of `reply_lookup_spec`. The
count is ruled out because the spec's `queryMatches` gives a lookup the
reply matches. -/
theorem send_run_reply : ∃ (st0 st1 st2 st3 st4 : WEngine) (r : Route) (id : U16) (q : Question)
    (opt : Option U16) (m : message.Message (Slice U8) message.RECORDS),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup request) = ok (none, st1) ∧
    Dns.step sliceOctets st1 (.Entropy 4660#u16 50001#u16) = ok (none, st2) ∧
    Dns.step sliceOctets st2 (.Tick 0#u64) = ok (none, st3) ∧
    Dns.step sliceOctets st3 .Drain = ok (some (.Query r id q opt), st4) ∧
    MessageFits sliceOctets m DnsEngine.Satisfiable.replyMsg
      DnsEngine.Satisfiable.replyBytes.length ∧
    reply.Dns.reply_lookup sliceOctets st4 r m = ok 0#usize := by
  obtain ⟨st0, st1, st2, st3, st4, d, r, id, q, opt, hnew, run1, -, run2, -, run3, -, -, -,
    run4, h4, r4, hr, -⟩ := send_run
  obtain ⟨m, hf⟩ := replyMsg_fits
  obtain ⟨x, hx, hle, -, hcount⟩ := reply_lookup_spec h4 r4 m hf r
  have hlen : (afterDrain d).lookups.length = 1 := by
    show (afterSend d).lookups.length = 1
    rw [DnsEngine.Satisfiable.afterSend_lookups]
    rfl
  rw [hlen] at hle hcount
  rw [hr] at hcount
  have hne : x.val ≠ 1 := fun h1 => hcount h1 ⟨_, DnsEngine.Satisfiable.queryMatches d⟩
  have hx0 : x = 0#usize := UScalar.eq_of_val_eq (by show x.val = 0; omega)
  subst hx0
  exact ⟨st0, st1, st2, st3, st4, r, id, q, opt, m, hnew, run1, run2, run3, run4, hf, hx⟩

/-! ## The run that closes an idle server connection -/

/-- The spec state with the connection at time `now`. -/
def connAt (now : Nat) : DnsEngine.State := { now := now, connections := [serverConnView] }

/-- The spec's tick on a state with one connection and nothing else: the
clock moves, nothing is serviced or answered, and `closeIdle` runs. -/
theorem quiet_tick {s t : DnsEngine.State} {e : Nat} {o : Option DnsEngine.Output}
    (hl : (DnsEngine.advance creditConfig s e).lookups = [])
    (ha : (DnsEngine.advance creditConfig s e).asked = [])
    (h : DnsEngine.Transition creditConfig s (.tick e) o t) :
    o = none ∧ t = DnsEngine.closeIdle creditConfig (DnsEngine.advance creditConfig s e) := by
  obtain ⟨ho, mid, final, hs, hans, rfl⟩ := tick_inv h
  rw [hl] at hs
  have hmid := service_nil_inv hs
  subst hmid
  rw [answerAll_nil_inv ha hans]
  exact ⟨ho, rfl⟩

/-- The run from `Dns::new` that keeps, then closes, an idle server
connection. At 4999 ms the connection is not due (5000 ms server idle
timeout), so the tick keeps it; at 5000 ms it is due, so the tick queues
its close and drops it from the table. -/
theorem idle_run : ∃ (st0 st1 st2 st3 st4 : WEngine) (k : U64),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Established serverConn) = ok (none, st1) ∧ Rel creditConfig st1 (connAt 0) ∧
    Dns.step sliceOctets st1 (.Tick 4999#u64) = ok (none, st2) ∧ Rel creditConfig st2 (connAt 4999) ∧
    Dns.step sliceOctets st2 (.Tick 1#u64) = ok (none, st3) ∧
      Rel creditConfig st3 { now := 5000, output := [.close 5] } ∧
    Dns.step sliceOctets st3 .Drain = ok (some (.Close k), st4) ∧ k.val = serverConn.key.val ∧
      Rel creditConfig st4 { now := 5000 } ∧ st4.connection_count.val = 0 ∧
      DnsEngine.Interface.Reachable creditConfig { now := 5000 } := by
  obtain ⟨st0, hnew, h0⟩ := run_start
  -- Established: the listener accepts the connection.
  have hest : DnsEngine.Establishment creditConfig {} serverConnView := by
    refine ⟨?_, rfl, rfl, Or.inr ⟨rfl, List.mem_singleton.mpr rfl⟩, ?_, ?_⟩
    · intro old hold
      simp at hold
    · show DnsEngine.Endpoint.Valid listener; decide
    · show DnsEngine.Endpoint.Valid peer; decide
  have hroom : DnsEngine.CreditRoom creditConfig {} := by decide
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Established serverConn)
      ⟨show DnsEngine.Establishment creditConfig {} (connView serverConn) by
        rw [serverConn_view]; exact hest, hroom⟩ trivial
  have hin1 : inputView (.Established serverConn : Input (Slice U8) 1#usize) = .established serverConnView := by
    simp only [inputView, serverConn_view]
  rw [hin1] at t1
  obtain ⟨ho1, hs1⟩ := established_inv t1
  have heq1 : DnsEngine.established {} serverConnView = connAt 0 := by decide
  rw [heq1] at hs1
  subst hs1
  have ho1 := output_none ho1
  subst ho1
  -- Tick 4999: not yet due, the connection stays.
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ :=
    step_refines h1 r1 (.Tick 4999#u64) trivial (show 0 + 4999 < clockLimit by decide)
  have hin2 : inputView (.Tick 4999#u64 : Input (Slice U8) 1#usize) = .tick 4999 := rfl
  rw [hin2] at t2
  obtain ⟨ho2, hs2⟩ := quiet_tick (by decide) (by decide) t2
  have heq2 : DnsEngine.closeIdle creditConfig (DnsEngine.advance creditConfig (connAt 0) 4999) =
      connAt 4999 := by decide
  rw [heq2] at hs2
  subst hs2
  have ho2 := output_none ho2
  subst ho2
  -- Tick 1: due, the connection is closed.
  obtain ⟨o3, st3, s3, run3, t3, h3, r3⟩ :=
    step_refines h2 r2 (.Tick 1#u64) trivial (show 4999 + 1 < clockLimit by decide)
  have hin3 : inputView (.Tick 1#u64 : Input (Slice U8) 1#usize) = .tick 1 := rfl
  rw [hin3] at t3
  obtain ⟨ho3, hs3⟩ := quiet_tick (by decide) (by decide) t3
  have heq3 : DnsEngine.closeIdle creditConfig (DnsEngine.advance creditConfig (connAt 4999) 1) =
      { now := 5000, output := [.close 5] } := by decide
  rw [heq3] at hs3
  subst hs3
  have ho3 := output_none ho3
  subst ho3
  -- Drain: the close comes out, and the table is empty.
  obtain ⟨o4, st4, s4, run4, t4, h4, r4⟩ := step_refines h3 r3 .Drain trivial trivial
  obtain ⟨ho4, hs4⟩ := drain_inv (x := .close 5) (rest := []) rfl t4
  have hs4' : s4 = { now := 5000 } := by rw [hs4]
  subst hs4'
  have hcount : st4.connection_count.val = 0 := by
    have hc := h4.connections
    have hcc := h4.connectionCount
    have hlen := congrArg List.length hc
    simp only [List.length_nil, List.length_map, List.length_take] at hlen
    have hcap : st4.connection_count.val ≤ st4.connections.val.length := by
      rw [array_length]; exact hcc
    omega
  cases o4 with
  | none => simp at ho4
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho4
    cases x with
    | Close k =>
      simp only [emitView, DnsEngine.Output.close.injEq] at ho4
      exact ⟨st0, st1, st2, st3, st4, k, hnew, run1, h1, run2, h2, run3, h3, run4, ho4, h4, hcount,
        r4⟩
    | Query r id q opt => simp [emitView] at ho4
    | Connect l r => simp [emitView] at ho4
    | Failed h w => simp [emitView] at ho4
    | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, respondView, DnsEngine.malformedOutput] at ho4


/-! ## A send from a state with an RTT row of 3000 ms

No run from `Dns::new` holds an RTT row yet: the spec writes `rtts` only
on a reply, and the engine has no `Message` input. Until a run from
`Dns::new` writes the row through a reply (brief Checks 3, after step 4),
`witness` is a hand-built engine state related to `again`, a state the spec
reaches (`reach_again`: a lookup sent, answered 3000 ms later, which
writes the RTT row with 3000 ms, then a second lookup for the same name
with its draw). From there the engine runs: `witness_steps` takes `Tick 0`
and `Drain` through `step_refines`.

* `witness`: an engine state `st` with `Rel creditConfig st again`. Its one
  lookup lives in slot 1 at list position 0 (the order after slot 0 was
  released), it holds the draw, and its RTT cache holds the row for the
  source address and the server with 3000 ms.
* `witness_steps`: the tick sends the lookup's query, and the spec state is
  `sent d` with `4500 ≤ d ≤ 6000` (`again_forced`: RFC 1035 section 7.2
  with the prediction 3000 ms). That range excludes the 2000 ms floor and
  the 7500 ms an engine would arm without the row, so the step executes
  `Config::udp_delay` on the cached prediction. The engine's row arms its
  retry at `3000 + d`. The drain returns the query with the lookup's
  question, the draw's ID and port. -/



def engineRoute : Route := .Udp (clientEp 50001#u16) upstreamEp

/-- The second lookup, begun at 3000 ms: nothing sent yet, 128 units of
work. -/
def rowA : Pending 1#usize 128#usize :=
  { request := request, current := wwwName,
    attempts := Array.repeat 128#usize Attempt.ZERO, attempt_count := 0#usize,
    removed := 0#u64, round := Array.repeat 1#usize 0#u8, round_count := 0#usize,
    sent := Array.repeat 128#usize Sent.ZERO, sent_count := 0#usize,
    udp_sends := Array.repeat 1#usize 0#u32, tcp_sends := Array.repeat 1#usize 0#u32,
    next := 3000#u64, remaining := 128#u32, tcp := false, edns := false, udp_size := 4096#u16,
    middle_size_tried := false, preferred := none }

/-- Slot 1 holds the lookup at list position 0; slot 0 is free. -/
def lookupSlots : slots.Slots (Pending 1#usize 128#usize) 2#usize :=
  { rows := Array.from [rowA, rowA] rfl, order := Array.from [1#u16, 0#u16] rfl, count := 1#usize }

/-- The RTT row the reply wrote: 3000 ms for the source address and the
server. -/
def rttRow : Rtt := { «local» := clientEp 50001#u16, remote := upstreamEp, value := 3000#u64 }

theorem route_view : routeView engineRoute = queryRoute := by
  simp only [routeView, engineRoute, clientEp_view, upstreamEp_view]
  rfl

theorem rowA_view : pendView rowA = pendingA := by
  have hreq : lookupView rowA.request = lookupReq := request_view
  have hcur : currentView rowA = wwwQuestion := by
    simp only [currentView, questionView, rowA, request, wwwName_view]
    rfl
  have hR : removedView lookupReq.servers rowA.removed.val = [] := by
    simp [rowA, removedView, DnsEngine.Satisfiable.lookupReq]
  unfold pendView
  simp only [hreq, hcur, hR]
  simp [rowA, pendingA, pending0, DnsEngine.Satisfiable.pendingW]
  rfl

theorem lookupSlots_ok : SlotsOk lookupSlots := ⟨by decide, by decide, by decide⟩

theorem lookupSlots_live : live lookupSlots = [rowA] := rfl

/-- The engine state: slot 1 the second lookup, the draw held, the RTT
cache one row, the clock at 3000 ms, the queue empty. -/
theorem witness : ∃ st : WEngine, Rel creditConfig st again ∧ Reach again ∧
    st.lookups = lookupSlots ∧ liveSlots lookupSlots = [1#u16] ∧ live st.lookups = [rowA] ∧
    st.draw = some (4660#u16, 50001#u16) ∧ live st.rtts = [rttRow] ∧
    again.rtts = [rttView rttRow] := by
  obtain ⟨q0, -, h0⟩ := QueueProofs.new_spec (Queued (Slice U8)) 257#usize
  obtain ⟨qa0, -, ha0⟩ := QueueProofs.new_spec (Asked (Slice U8)) 257#usize
  obtain ⟨rt0, -, hok0, hc0, hl0⟩ := new_spec (N := 1024#usize) Rtt.Insts.CoreMarkerCopy Rtt.ZERO
    (by simp)
  have hlt : rt0.count.val < (1024#usize).val := by rw [hc0]; simp
  obtain ⟨j, -, hj, -, -⟩ := free_spec Rtt.Insts.CoreMarkerCopy rt0 hok0 hlt
  obtain ⟨rt, -, hok, -, -, hlive, -⟩ := take_free_spec Rtt.Insts.CoreMarkerCopy rt0 hok0 hlt j hj
    rttRow
  rw [hl0, List.nil_append] at hlive
  have hrtt : again.rtts = [rttView rttRow] := by
    simp only [rttView, rttRow, clientEp_view, upstreamEp_view]
    rfl
  refine ⟨⟨3000#u64, 0#usize, 0#usize, 257#u64, some (4660#u16, 50001#u16), none, q0, qa0, 0#u64,
    config,
    lookupSlots, rt, Array.repeat 257#usize Connection.ZERO, Array.repeat 257#usize Open.ZERO⟩, ?_,
    reach_again, rfl, rfl, rfl, rfl, hlive, hrtt⟩
  have hcfg : creditConfig.maxRetained = 257 ∧ creditConfig.workLimit = 128 ∧
      creditConfig.excludedPorts = [] ∧ creditConfig.maxLookups = 2 := ⟨rfl, rfl, rfl, rfl⟩
  refine
    { agrees := config_agrees
      capL := by simp [hcfg]
      capC := by simp [hcfg]
      capQ := by simp [hcfg]
      capA := by simp [hcfg]
      capS := by simp
      ports := by simp [hcfg]
      clock := by simp [clockLimit]
      tcpWait := by simp [clockLimit, config]
      hold := by simp [clockLimit, config]
      replies := Or.inl (by simp [config])
      now := rfl
      zones := rfl
      asked := ⟨[], ha0, rfl⟩
      askedOne := by intro a ha; rw [show again.asked = [] from rfl] at ha; cases ha
      askedHandles := by rw [show again.asked = [] from rfl]; simp
      askedBelow := by intro a ha; rw [show again.asked = [] from rfl] at ha; cases ha
      nextHandle := rfl
      rttsOk := hok
      rtts := by rw [hlive]; exact hrtt
      rttValues := by
        rw [hlive]; intro r hr; rw [List.mem_singleton] at hr; subst hr; simp [rttRow, clockLimit]
      idle := rfl
      draws := rfl
      lookupsOk := lookupSlots_ok
      lookups := ?_
      lookupCount := by simp [hcfg, again]
      rows := ?_
      handles := by decide
      credits := by show (257#u64).val = DnsEngine.clientCredits [pendingA]; rfl
      connectionCount := by simp
      connections := by simp; rfl
      openingCount := by simp
      opening := by simp; rfl
      output := ⟨[], h0, rfl, by simp⟩
      keys := by decide }
  · show [pendingA] = (live lookupSlots).map pendView
    rw [lookupSlots_live, List.map_singleton, rowA_view]
  · intro p hp
    rw [lookupSlots_live, List.mem_singleton] at hp
    subst hp
    have hreq : lookupView rowA.request = lookupReq := request_view
    refine
      { servers := ?_
        attempts := by decide
        work := by decide
        roundCount := by decide
        roundIndex := by simp [rowA]
        roundNodup := by simp [rowA]
        sentIndex := by simp [rowA]
        udpSends := ?_
        tcpSends := ?_
        preferredIndex := by intro j hj; cases hj }
    · rw [hreq]; simp [DnsEngine.Satisfiable.lookupReq]
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this
      simp [rowA, sendsTo, Array.repeat_val]
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this
      simp [rowA, sendsTo, Array.repeat_val]

/-- From the witness, the engine's tick sends with the RTT-based delay and
the drain returns the query. -/
theorem witness_steps : ∃ (st st1 st2 : WEngine) (d : Nat) (r : Route) (id : U16) (q : Question)
    (opt : Option U16),
    Rel creditConfig st again ∧ live st.rtts = [rttRow] ∧ rttRow.value.val = 3000 ∧
    Dns.step sliceOctets st (.Tick 0#u64) = ok (none, st1) ∧ Rel creditConfig st1 (sent d) ∧ Reach (sent d) ∧
      4500 ≤ d ∧ d ≤ 6000 ∧ (∃ p ∈ live st1.lookups, p.next.val = 3000 + d) ∧
    Dns.step sliceOctets st1 .Drain = ok (some (.Query r id q opt), st2) ∧
      Rel creditConfig st2 { sent d with output := [] } ∧ Reach { sent d with output := [] } ∧
    routeView r = queryRoute ∧ fin16 id = drawId ∧ questionView q = wwwQuestion ∧ opt = none ∧
    emitView (B := Slice U8) creditConfig (.Query r id q opt) = againOut := by
  obtain ⟨st, h, hr, -, -, -, -, hrt, -⟩ := witness
  -- Tick 0: the second lookup is sent with the cached prediction.
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h hr (.Tick 0#u64) trivial (show 3000 + 0 < clockLimit by decide)
  rw [show inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 from rfl] at t1
  obtain ⟨ho1, d, hd1, hd2, hs1⟩ : o1.map (emitView creditConfig) = none ∧ ∃ d, 4500 ≤ d ∧ d ≤ 6000 ∧ s1 = sent d := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t1
    rw [show DnsEngine.advance creditConfig again 0 = again by decide] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (by decide) rfl (by decide) ⟨_, _, _, again_allowed 4500 (by decide) (by decide)⟩
      (service_one_inv hs)
    obtain ⟨rfl, rfl, hd1, hd2⟩ := again_forced hallowed
    rw [answerAll_nil_inv (s := sent d) rfl ha]
    exact ⟨ho, d, hd1, hd2, closeIdle_none rfl⟩
  subst hs1
  have ho1 := output_none ho1
  subst ho1
  have hnext : ∃ p ∈ live st1.lookups, p.next.val = 3000 + d := by
    have hl := h1.lookups
    rw [sent_eq] at hl
    obtain ⟨p, hp, hpv⟩ := List.mem_map.mp (show pendingSentA d ∈ (live st1.lookups).map pendView by
      rw [← hl]; exact List.mem_singleton.mpr rfl)
    refine ⟨p, hp, ?_⟩
    have := congrArg DnsEngine.Pending.next hpv
    simpa [pendView, pendingSentA] using this
  -- Drain: the queued query comes out.
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ := step_refines h1 r1 .Drain trivial trivial
  obtain ⟨ho2, hs2⟩ := drain_inv (x := againOut) (rest := []) (by rw [sent_eq]) t2
  subst hs2
  cases o2 with
  | none => simp at ho2
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho2
    cases x with
    | Query r id q opt =>
      have hq := ho2
      simp only [emitView, againOut, DnsEngine.Output.query.injEq] at hq
      obtain ⟨hr', hm⟩ := hq
      have hid := congrArg (fun m : Dns.Message => m.header.id) hm
      have hques := congrArg (fun m : Dns.Message => m.question) hm
      have hadd := congrArg (fun m : Dns.Message => m.additional) hm
      simp only [DnsEngine.queryMessage, againAttempt] at hid hques hadd
      have hopt : opt = none := by
        cases opt with
        | none => rfl
        | some v => simp [optView] at hadd
      simp only [List.cons.injEq, and_true] at hques
      exact ⟨st, st1, st2, d, r, id, q, opt, h, hrt, rfl, run1, h1, r1, hd1, hd2, hnext, run2, h2,
        r2, hr', hid, hques, hopt, ho2⟩
    | Connect l r => simp [emitView, againOut] at ho2
    | Close k => simp [emitView, againOut] at ho2
    | Failed h w => simp [emitView, againOut] at ho2
    | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, againOut, respondView, DnsEngine.malformedOutput] at ho2

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.send_run
#print axioms DnsEngineRust.Witness.send_run_reply
#print axioms DnsEngineRust.Witness.idle_run
#print axioms DnsEngineRust.Witness.witness
#print axioms DnsEngineRust.Witness.witness_steps

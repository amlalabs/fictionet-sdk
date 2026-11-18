import DnsEngineRust.Run
import DnsSpecTrace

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

def config : Config 1#usize 1#usize :=
  { work_limit := 128#u32, max_retained := 257#u64, max_lookups := 2#u32, udp_receive := 4096#u16,
    udp_minimum := 2000#u32, no_history := 5000#u32, retry_limit := 4#u32, tcp_wait := 10000#u64,
    server_idle := 5000#u64, sources := Array.repeat 1#usize (clientEp 40000#u16),
    source_count := 1#usize, excluded := Array.repeat 1#usize 0#u16, excluded_count := 0#usize }

abbrev WEngine := Dns 2#usize 1#usize 128#usize 257#usize 257#usize 1#usize 1#usize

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
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [config], ?_, by simp [config], ?_⟩
  · simp [config, Array.repeat_val, clientEp_view]; rfl
  · simp [config, Array.repeat_val]; rfl

theorem config_accepts : Accepts 2#usize 1#usize 128#usize 257#usize 257#usize config := by
  unfold Accepts config
  simp [clockLimit, Array.repeat_val, clientEp]

/-- `Dns::new` starts in the spec's start state. -/
theorem run_start : ∃ st : WEngine,
    Dns.new 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st) ∧
      Rel creditConfig st {} := by
  obtain ⟨st, hnew, _, h⟩ := new_initial config creditConfig config_agrees creditConfig_admitted
    config_accepts
  exact ⟨st, hnew, h⟩

theorem output_none {o : Option Output} {f : Output → DnsEngine.Output} (h : o.map f = none) :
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
    Dns.new 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step st0 (.Lookup request) = ok (none, st1) ∧ Rel creditConfig st1 { lookups := [pending0] } ∧
    Dns.step st1 (.Entropy 4660#u16 50001#u16) = ok (none, st2) ∧ Rel creditConfig st2 afterEntropy ∧
    Dns.step st2 (.Tick 0#u64) = ok (none, st3) ∧ Rel creditConfig st3 (afterSend d) ∧
      Reach (afterSend d) ∧ d ≤ 10000 ∧
    Dns.step st3 .Drain = ok (some (.Query r id q opt), st4) ∧ Rel creditConfig st4 (afterDrain d) ∧
      Reach (afterDrain d) ∧
    routeView r = queryRoute ∧ fin16 id = drawId ∧ questionView q = wwwQuestion ∧ opt = none ∧
    emitView (.Query r id q opt) = DnsEngine.Satisfiable.queryOut := by
  obtain ⟨st0, hnew, h0⟩ := run_start
  -- Lookup: the spec begins it.
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup request) trivial trivial
  have hin1 : inputView (.Lookup request : Input 1#usize) = .lookup lookupReq := by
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
  have hin2 : inputView (.Entropy 4660#u16 50001#u16 : Input 1#usize) = .entropy drawId drawPort :=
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
  have hin3 : inputView (.Tick 0#u64 : Input 1#usize) = .tick 0 := rfl
  rw [hin3] at t3
  have hadv : DnsEngine.advance creditConfig afterEntropy 0 = afterEntropy := by decide
  have hsend : DnsEngine.SendAllowed creditConfig afterEntropy pending0 upstream sentAttempt 7500 :=
    sentAttempt_allowed
  obtain ⟨ho3, d, hd, hs3⟩ : o3.map emitView = none ∧ ∃ d, d ≤ 10000 ∧ s3 = afterSend d := by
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
    Dns.new 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step st0 (.Established serverConn) = ok (none, st1) ∧ Rel creditConfig st1 (connAt 0) ∧
    Dns.step st1 (.Tick 4999#u64) = ok (none, st2) ∧ Rel creditConfig st2 (connAt 4999) ∧
    Dns.step st2 (.Tick 1#u64) = ok (none, st3) ∧
      Rel creditConfig st3 { now := 5000, output := [.close 5] } ∧
    Dns.step st3 .Drain = ok (some (.Close k), st4) ∧ k.val = serverConn.key.val ∧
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
  have hin1 : inputView (.Established serverConn : Input 1#usize) = .established serverConnView := by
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
  have hin2 : inputView (.Tick 4999#u64 : Input 1#usize) = .tick 4999 := rfl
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
  have hin3 : inputView (.Tick 1#u64 : Input 1#usize) = .tick 1 := rfl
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

/-! ## A state with an RTT row and a second lookup in slot 1

No run here holds an RTT row yet: the spec writes `rtts` only on a reply,
and the engine has no `Message` input. Until a run from `Dns::new` writes
an RTT row through a reply and sends a second lookup with the RTT-based
delay (brief Checks 3, after step 4), `witness` keeps the `Rel` clauses
`rttsOk`, `rtts` and `rttValues`, and the RTT branch of the retry delay,
from holding only of an empty cache.

* `reach_sent` (`DnsSpecTrace`): a spec state the spec reaches from its
  start under `creditConfig`: a lookup is sent, answered (which writes the
  RTT row) and drained, and a second lookup for the same name is sent with
  the RTT-based retry delay (2000 ms). It holds one RTT row, one lookup
  with one send in its log and one transmission, and the query in the
  output queue.
* `witness`: an engine state `st` with `Rel creditConfig st sent`. Its one
  lookup lives in slot 1 at list position 0 (the order after slot 0 was
  released), its queued `Query` names slot 1, its RTT cache holds one row,
  and the lookup's UDP send counter for its server is 1.
* `witness_steps`: `closed_step` and `drain_query` from that state. The
  drained query carries the question copied from slot 1 and is the spec's
  query of the second lookup. -/

open DnsEngine.Satisfiable (pendingSent queryOut)

def engineRoute : Route := .Udp (clientEp 50001#u16) upstreamEp

def attempt : Attempt := { route := engineRoute, id := 4660#u16, opt := none, sent := 0#u64 }

/-- The sent lookup: one transmission, one send to server 0 over UDP, the
next retry at 2000 ms (the RTT-based delay). -/
def row : Pending 1#usize 128#usize :=
  { request := request, current := wwwName,
    attempts := Array.from (attempt :: List.replicate 127 Attempt.ZERO) (by simp), attempt_count := 1#usize,
    removed := 0#u64, round := Array.repeat 1#usize 0#u8, round_count := 0#usize,
    sent := Array.from (⟨0#u8, false⟩ :: List.replicate 127 Sent.ZERO) (by simp), sent_count := 1#usize,
    udp_sends := Array.repeat 1#usize 1#u32, tcp_sends := Array.repeat 1#usize 0#u32,
    next := 2000#u64, remaining := 127#u32, tcp := false, edns := false, udp_size := 4096#u16,
    middle_size_tried := false, preferred := none }

/-- Slot 1 holds the lookup at list position 0; slot 0 is free. -/
def lookupSlots : slots.Slots (Pending 1#usize 128#usize) 2#usize :=
  { rows := Array.from [row, row] rfl, order := Array.from [1#u16, 0#u16] rfl, count := 1#usize }

def rttRow : Rtt := { «local» := clientEp 50001#u16, remote := upstreamEp, value := 0#u64 }

def query : Queued := .Query engineRoute 4660#u16 1#u16 none

theorem route_view : routeView engineRoute = queryRoute := by
  simp only [routeView, engineRoute, clientEp_view, upstreamEp_view]
  rfl

theorem row_current : currentView row = wwwQuestion := by
  simp only [currentView, questionView, row, request, wwwName_view]
  rfl

theorem row_view : pendView row = pendingSent 2000 := by
  have ha : attemptView wwwQuestion attempt = sentAttempt := by
    simp only [attemptView, attempt, route_view, optView]
    rfl
  have hA : (row.attempts.val.take row.attempt_count.val).map (attemptView wwwQuestion) =
      [sentAttempt] := by
    simp [row, Array.from_val, ha]
  have hR : removedView lookupReq.servers row.removed.val = [] := by
    simp [row, removedView, DnsEngine.Satisfiable.lookupReq]
  have hRound : (row.round.val.take row.round_count.val).map (serverAt lookupReq.servers) = [] := by
    simp [row]
  have hS : (row.sent.val.take row.sent_count.val).map (sentView lookupReq.servers) =
      [(upstream, false)] := by
    simp [row, Array.from_val, sentView, serverAt, DnsEngine.Satisfiable.lookupReq]
  have hround : DnsEngine.nextRound DnsEngine.Satisfiable.modelConfig pending0 upstream = [] := by
    decide
  have hreq : lookupView row.request = lookupReq := request_view
  unfold pendView
  simp only [hreq, row_current, hA, hR, hRound, hS]
  simp only [pendingSent, hround]
  rfl

theorem lookupSlots_ok : SlotsOk lookupSlots := ⟨by decide, by decide, by decide⟩

theorem lookupSlots_live : live lookupSlots = [row] := rfl

/-- The engine state: the queue holds the query naming slot 1, the RTT cache
one row, and slot 1 the sent lookup. -/
theorem witness : ∃ st : WEngine, Rel creditConfig st sent ∧ Reach sent ∧
    st.lookups = lookupSlots ∧ liveSlots lookupSlots = [1#u16] ∧ QueueProofs.Holds st.output [query] ∧
    live st.lookups = [row] ∧ row.sent_count.val = 1 ∧ (row.udp_sends.val.getD 0 0#u32).val = 1 ∧
    live st.rtts = [rttRow] ∧ sent.rtts = [rttView rttRow] := by
  obtain ⟨q0, -, h0⟩ := QueueProofs.new_spec Queued 257#usize
  obtain ⟨r, q, -, hq⟩ := QueueProofs.push_spec q0 [] h0 query
  have hq' : QueueProofs.Holds q [query] := by
    rcases hq with ⟨_, _, h⟩ | ⟨h, _, _⟩
    · simpa using h
    · simp at h
  obtain ⟨rt0, -, hok0, hc0, hl0⟩ := new_spec (N := 1024#usize) Rtt.Insts.CoreMarkerCopy Rtt.ZERO
    (by simp)
  have hlt : rt0.count.val < (1024#usize).val := by rw [hc0]; simp
  obtain ⟨j, -, hj, -, -⟩ := free_spec Rtt.Insts.CoreMarkerCopy rt0 hok0 hlt
  obtain ⟨rt, -, hok, -, -, hlive, -⟩ := take_free_spec Rtt.Insts.CoreMarkerCopy rt0 hok0 hlt j hj
    rttRow
  rw [hl0, List.nil_append] at hlive
  have hrtt : sent.rtts = [rttView rttRow] := by
    rw [sent_eq]
    simp only [rttView, rttRow, clientEp_view, upstreamEp_view]
    rfl
  refine ⟨⟨0#u64, 0#usize, 0#usize, 255#u64, none, none, q, config, lookupSlots, rt,
    Array.repeat 257#usize Connection.ZERO, Array.repeat 257#usize Open.ZERO⟩, ?_, reach_sent, rfl,
    rfl, hq', rfl, rfl, rfl, hlive, hrtt⟩
  rw [sent_eq] at hrtt ⊢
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
      now := rfl
      zones := rfl
      asked := rfl
      nextHandle := rfl
      rttsOk := hok
      rtts := ?_
      rttValues := by rw [hlive]; intro r hr; rw [List.mem_singleton] at hr; subst hr; simp [rttRow, clockLimit]
      idle := rfl
      draws := rfl
      lookupsOk := lookupSlots_ok
      lookups := ?_
      lookupCount := by simp [hcfg]
      rows := ?_
      handles := by decide
      credits := by show (255#u64).val = DnsEngine.clientCredits [pendingSent 2000]; rfl
      connectionCount := by simp
      connections := by simp; rfl
      openingCount := by simp
      opening := by simp; rfl
      output := ⟨[query], hq', ?_, ?_⟩
      keys := by decide }
  · rw [hlive]; exact hrtt
  · show [pendingSent 2000] = (live lookupSlots).map pendView
    rw [lookupSlots_live, List.map_singleton, row_view]
  · intro p hp
    rw [show live lookupSlots = [row] from rfl, List.mem_singleton] at hp
    subst hp
    have hreq : lookupView row.request = lookupReq := request_view
    refine
      { servers := ?_
        attempts := by decide
        work := by decide
        roundCount := by decide
        roundIndex := by simp [row]
        roundNodup := by simp [row]
        sentIndex := ?_
        udpSends := ?_
        tcpSends := ?_
        preferredIndex := by intro j hj; cases hj }
    · rw [hreq]; simp [DnsEngine.Satisfiable.lookupReq]
    · intro x hx
      simp [row, Array.from_val] at hx
      rw [hx, hreq]
      simp [DnsEngine.Satisfiable.lookupReq]
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this
      simp [row, sendsTo, Array.repeat_val]
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this
      simp [row, sendsTo, Array.repeat_val]
  · show [queryOut] = [outView lookupSlots.rows query]
    simp only [List.map_singleton, query, outView, slotQuestion]
    show [queryOut] = [_]
    simp only [show lookupSlots.rows.val[(1#u16).val]? = some row from rfl, row_current, route_view]
    rfl
  · intro o ho
    rw [List.mem_singleton] at ho
    subst ho
    refine ⟨by show (1#u16) ∈ liveSlots lookupSlots; simp [liveSlots, lookupSlots, Array.from_val], row, rfl, ?_⟩
    rw [row_view, route_view]
    decide

/-- `closed_step` and `drain_query` from the witness: a connection loss
keeps the relation, and the drain returns the query of slot 1 with its
question copied in, the second lookup's question, which is the spec's
drained query. -/
theorem witness_steps : ∃ st : WEngine, Rel creditConfig st sent ∧
    (∃ st', Dns.lose_connection st 5#u64 = ok st' ∧
      Rel creditConfig st' (DnsEngine.loseConnection sent 5)) ∧
    ∃ st' q s', Dns.step st .Drain = ok (some (.Query engineRoute 4660#u16 q none), st') ∧
      questionView q = wwwQuestion ∧
      DnsEngine.Transition creditConfig sent .drain (some queryOut) s' ∧
      Rel creditConfig st' s' ∧ Reach s' := by
  obtain ⟨st, h, hr, hsl, -, hq, -⟩ := witness
  refine ⟨st, h, closed_step h 5#u64, ?_⟩
  obtain ⟨q', hpop0, _⟩ := QueueProofs.pop_spec st.output [query] hq
  obtain ⟨q, hquest, hqv⟩ := question_spec { st with output := q' } 1#u16
  have hrun : Dns.step st .Drain =
      ok (some (.Query engineRoute 4660#u16 q none), { st with output := q' }) := by
    simp [Dns.step, hpop0, Dns.emit, query, hquest]
  obtain ⟨s'', ht', hrel', hr'⟩ := drain_query h hr hrun
  have hqw : questionView q = wwwQuestion := by
    rw [hqv, slotQuestion]
    have : st.lookups.rows.val[(1#u16).val]? = some row := by
      rw [hsl]; simp [lookupSlots, Array.from_val]
    simp only [this]; exact row_current
  refine ⟨_, q, s'', hrun, hqw, ?_, hrel', hr'⟩
  rw [hqw, route_view] at ht'
  exact ht'

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.send_run
#print axioms DnsEngineRust.Witness.idle_run
#print axioms DnsEngineRust.Witness.witness
#print axioms DnsEngineRust.Witness.witness_steps

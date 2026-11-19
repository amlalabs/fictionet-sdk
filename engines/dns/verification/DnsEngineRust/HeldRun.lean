import DnsEngineRust.MalformedRun
import DnsEngineRust.Serve

/-! # Runs with a held question, from `Dns::new`

The engine is the one of `Witness` (`config`: one listener, `held_max` 1,
`server_hold_ms` 5000, agreeing with `creditConfig`). The query is
`wwwQueryBytes` (`www.ex` A IN, QR clear, one question, no OPT) on the UDP
route from `192.0.2.7:50000` to the listener, as a Rust message with the
engine's table size (`messageFits_of_below_records`).

* `held_start`: `serve_query` on the started engine holds the query as
  handle 0 (`Receive.question`, the spec's one transition there), so the
  engine is related to `heldState`, which the spec reaches by `receive`.
* `held_answer_run`: `Answer 0` is the spec's `answer` (not
  `staleAnswer`); the drain returns `Output::Respond` on the listener's
  route with REFUSED and no data, and nothing is held after.
* `held_expire_run`: `Tick 5000` reaches the question's deadline: the
  drain returns SERVFAIL on that route (`expireAsked`).
* `held_tick_run`: `Tick 0` answers the live question in the tick
  (`AnswerAll.answer`): the drain returns REFUSED on that route.

Each step after `serve_query` goes through `step_refines`. `serve_query`
has no caller from `Dns::step` until `Input::Message` lands; then these
runs go through `rustEngine` from its start. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig listener peer serverRoute drain_inv wwwQuery
  wwwQueryBytes wwwQueryBytes_decode wwwQuestion)

set_option linter.unusedSimpArgs false

namespace DnsEngineRust.Witness

/-! ## The spec side -/

/-- The held question: handle 0, the listener's route, the query, no zone,
deadline 5000 ms. -/
def heldRow : DnsEngine.Asked := ⟨0, serverRoute, wwwQuery, [], 5000⟩

/-- The spec state holding it. -/
def heldState : DnsEngine.State := { asked := [heldRow], nextHandle := 1 }

/-- The reply to the held question with an RCODE and no data. -/
noncomputable def heldOut (rcode : Nat) : DnsEngine.Output :=
  DnsEngine.serverOutput creditConfig serverRoute wwwQuery ⟨false, rcode, [], []⟩ []

theorem wwwQuery_below : DnsEngine.Interface.MessageBelow wwwQuery wwwQueryBytes.length :=
  ⟨wwwQueryBytes, rfl, by decide, wwwQueryBytes_decode⟩

theorem serverRoute_eq : routeView (.Udp serverEp peerEp) = serverRoute := by
  simp only [routeView, serverEp_view, peerEp_view]; rfl

theorem wwwQuery_ok : DnsEngine.immediateError wwwQuery = none := by decide +kernel

theorem wwwQuery_size : DnsEngine.serverSizeOk creditConfig serverRoute wwwQuery
    wwwQueryBytes.length = true := by decide +kernel

theorem listening_start : DnsEngine.listening creditConfig {} serverRoute = true := by decide

/-- From the start, the spec's one `Receive` for the query holds it. -/
theorem keep_inv {s t : DnsEngine.State} (hs : s = {})
    (h : DnsEngine.Receive creditConfig serverRoute wwwQuery wwwQueryBytes.length s t) :
    t = heldState := by
  cases h with
  | unrelated hqr _ => exact absurd hqr (by decide)
  | finish p _ hm => subst hs; exact absurd hm.1 (by simp)
  | canonical p _ _ _ hm => subst hs; exact absurd hm.1 (by simp)
  | truncated p _ hm => subst hs; exact absurd hm.1 (by simp)
  | serverFault p _ _ hm => subst hs; exact absurd hm.1 (by simp)
  | ednsFallback p hm => subst hs; exact absurd hm.1 (by simp)
  | ednsFail p hm => subst hs; exact absurd hm.1 (by simp)
  | notForServer _ hl => subst hs; rw [listening_start] at hl; cases hl
  | serverOversize _ hz => rw [wwwQuery_size] at hz; cases hz
  | error c _ _ _ he => rw [wwwQuery_ok] at he; cases he
  | question reply _ _ _ _ _ hsr =>
    subst hs
    rw [serverRoute_forced hsr]
    rfl
  | busy _ _ _ _ _ hfull => subst hs; exact absurd hfull (by decide)
  | busyUdpDrop _ _ _ _ _ _ _ hfull => subst hs; exact absurd hfull (by decide)

theorem message_below : DnsEngine.Interface.InputBelow creditConfig {}
    (.message serverRoute wwwQuery wwwQueryBytes.length) :=
  ⟨⟨by decide, by decide, Or.inl (by decide)⟩, by decide, wwwQuery_below⟩

/-- The spec reaches `heldState` from its start by `receive`. -/
theorem held_reach : DnsEngine.Interface.Reachable creditConfig heldState := by
  have hq : DnsEngine.Receive creditConfig serverRoute wwwQuery wwwQueryBytes.length
      (DnsEngine.touch {} serverRoute) heldState := by
    have := DnsEngine.Receive.question (cfg := creditConfig) (route := serverRoute) (m := wwwQuery)
      (size := wwwQueryBytes.length) {} serverRoute (by decide) listening_start wwwQuery_ok
      wwwQuery_size (by decide) (by simp [DnsEngine.ServerRoute, serverRoute]; decide)
    exact this
  exact .step .start message_below (.receive _ _ _ _ _ (by decide) hq)

/-- After the reply to the held question: nothing held, the reply queued. -/
noncomputable def answeredState (now rcode : Nat) : DnsEngine.State :=
  { now, nextHandle := 1, output := [heldOut rcode] }

/-- The spec's one transition on `answer 0` in `heldState` is `answer`
(the question is live and connected, so not `staleAnswer`): REFUSED, the
zone list being empty, and the question leaves the table. -/
theorem answer_inv {s t : DnsEngine.State} {o : Option DnsEngine.Output} {handle : Nat}
    (hs : s = heldState) (hh : handle = 0)
    (h : DnsEngine.Transition creditConfig s (.answer handle) o t) :
    o = none ∧ t = answeredState 0 5 := by
  cases h with
  | answer a ha =>
    subst hs
    have ha' : a = heldRow := List.mem_singleton.mp ha
    subst ha'
    refine ⟨rfl, ?_⟩
    rw [answerQuestion_no_zone (cfg := creditConfig) _ _ (by decide) rfl]
    rfl
  | staleAnswer _ hn =>
    subst hs; subst hh
    exact absurd ⟨heldRow, List.mem_singleton_self _, rfl, by decide, by decide⟩ hn

theorem service_nil {cfg : DnsEngine.Config} {ps : List DnsEngine.Pending}
    {s t : DnsEngine.State} (hp : ps = []) (h : DnsEngine.Service cfg ps s t) : t = s := by
  cases h with
  | nil => rfl
  | cons => cases hp

theorem answerAll_done {cfg : DnsEngine.Config} {s t : DnsEngine.State} (hs : s.asked = [])
    (h : DnsEngine.AnswerAll cfg s t) : t = s := by
  cases h with
  | done => rfl
  | answer _ _ a ha => rw [hs] at ha; cases ha

theorem closeIdle_nil {cfg : DnsEngine.Config} {s : DnsEngine.State} (h : s.connections = []) :
    DnsEngine.closeIdle cfg s = s := by
  simp [DnsEngine.closeIdle, h]

theorem advance_expire : DnsEngine.advance creditConfig heldState 5000 = answeredState 5000 2 := by
  rfl

theorem advance_live : DnsEngine.advance creditConfig heldState 0 = heldState := by
  rfl

/-- `tick 5000` in `heldState`: the question's deadline is reached, so
`advance` expires it (`expireAsked`: SERVFAIL on its connected route) and
nothing is left to answer. -/
theorem expire_inv {s t : DnsEngine.State} {o : Option DnsEngine.Output} {e : Nat}
    (hs : s = heldState) (he : e = 5000)
    (h : DnsEngine.Transition creditConfig s (.tick e) o t) :
    o = none ∧ t = answeredState 5000 2 := by
  cases h with
  | tick =>
    rename_i hans hserv
    subst hs; subst he
    rw [advance_expire] at hserv
    have hmid := service_nil rfl hserv
    subst hmid
    have hfin := answerAll_done rfl hans
    subst hfin
    exact ⟨rfl, closeIdle_nil rfl⟩

/-- `tick 0` in `heldState`: the question is live, so the tick's
`AnswerAll` answers it (`AnswerAll.answer`, REFUSED with no zone). -/
theorem tick_answer_inv {s t : DnsEngine.State} {o : Option DnsEngine.Output} {e : Nat}
    (hs : s = heldState) (he : e = 0)
    (h : DnsEngine.Transition creditConfig s (.tick e) o t) :
    o = none ∧ t = answeredState 0 5 := by
  cases h with
  | tick =>
    rename_i hans hserv
    subst hs; subst he
    rw [advance_live] at hserv
    have hmid := service_nil rfl hserv
    subst hmid
    cases hans with
    | done _ hd => cases hd
    | answer _ _ a ha _ _ rest =>
      have ha' : a = heldRow := List.mem_singleton.mp ha
      subst ha'
      have hans' : DnsEngine.touch (DnsEngine.answerQuestion creditConfig heldState heldRow)
          heldRow.route = answeredState 0 5 := by
        rw [answerQuestion_no_zone (cfg := creditConfig) _ _ (by decide) rfl]
        rfl
      rw [hans'] at rest
      have hfin := answerAll_done rfl rest
      subst hfin
      exact ⟨rfl, closeIdle_nil rfl⟩

/-! ## The Rust side -/

/-- The drained reply to the held question: `Output::Respond` on the
listener's route with `Origin::Query` holding the query's octets and the
RCODE. -/
theorem respond_of_view {o : Option (Output (Slice U8))} {c : Nat} (hc : c < 16)
    (h : o.map (emitView creditConfig) = some (heldOut c)) :
    ∃ r b k, o = some (.Respond r (.Query b k)) ∧ routeView r = serverRoute ∧
      msgOf (ob := sliceOctets) b = wwwQuery ∧ k.val % 16 = c ∧
      emitView creditConfig (.Respond r (.Query b k)) = heldOut c := by
  cases o with
  | none => simp at h
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at h
    cases x with
    | Respond rr oo =>
      cases oo with
      | Malformed b opt =>
        simp [emitView, respondView, heldOut, DnsEngine.malformedOutput,
          DnsEngine.serverOutput] at h
      | Query b k =>
        refine ⟨rr, b, k, rfl, ?_, ?_, ?_, h⟩
        · simp only [emitView, respondView, heldOut, DnsEngine.serverOutput,
            DnsEngine.Output.respond.injEq] at h
          exact h.1
        · simp only [emitView, respondView, heldOut, DnsEngine.serverOutput,
            DnsEngine.Output.respond.injEq, DnsEngine.Origin.query.injEq] at h
          exact h.2.1
        · simp only [emitView, respondView, heldOut, DnsEngine.serverOutput,
            DnsEngine.Output.respond.injEq] at h
          have := congrArg (fun m : Dns.Message => m.header.rcode.val) h.2.2.1
          simp only [DnsEngine.responseMessage] at this
          rw [Nat.mod_eq_of_lt hc] at this
          exact this
    | Query r id q opt => simp [emitView, heldOut, DnsEngine.serverOutput] at h
    | Connect l r => simp [emitView, heldOut, DnsEngine.serverOutput] at h
    | Close k => simp [emitView, heldOut, DnsEngine.serverOutput] at h
    | Failed hd w => simp [emitView, heldOut, DnsEngine.serverOutput] at h

/-- `serve_query` on the started engine, with the query on the listener's
UDP route, holds it as handle 0: the engine is related to `heldState`. -/
theorem held_start : ∃ (st0 st1 : WEngine) (m : message.Message (Slice U8) message.RECORDS),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    MessageFits sliceOctets m wwwQuery wwwQueryBytes.length ∧
    server.Dns.serve_query sliceOctets st0 (.Udp serverEp peerEp) m 24#usize = ok st1 ∧
    Rel creditConfig st1 heldState := by
  obtain ⟨st0, hnew, h0⟩ := run_start
  obtain ⟨m, hm⟩ := messageFits_of_below_records wwwQuery_below
  have hhandle : st0.next_handle.val + 1 < 2^64 := by
    have := h0.nextHandle
    simp only at this
    omega
  obtain ⟨st1, s1, run, hrecv, h1⟩ :=
    serve_query_spec h0 (.Udp serverEp peerEp) hm (by decide +kernel) 24#usize (by decide)
      (fun _ => hhandle)
  rw [serverRoute_eq, show (24#usize).val = wwwQueryBytes.length from rfl] at hrecv
  have hs1 := keep_inv rfl hrecv
  subst hs1
  exact ⟨st0, st1, m, hnew, hm, run, h1⟩

/-- (a) The application answers handle 0: the spec's `answer`; the drain
returns REFUSED with no data on the listener's route, and nothing is held
after. -/
theorem held_answer_run : ∃ (st0 st1 st2 st3 : WEngine) (m : message.Message (Slice U8) message.RECORDS)
    (r : Route) (b : Slice U8) (k : U16),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    MessageFits sliceOctets m wwwQuery wwwQueryBytes.length ∧
    server.Dns.serve_query sliceOctets st0 (.Udp serverEp peerEp) m 24#usize = ok st1 ∧
    Rel creditConfig st1 heldState ∧
    Dns.step sliceOctets st1 (.Answer 0#u64) = ok (none, st2) ∧
    Rel creditConfig st2 (answeredState 0 5) ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Respond r (.Query b k)), st3) ∧
    routeView r = serverRoute ∧ msgOf (ob := sliceOctets) b = wwwQuery ∧ k.val % 16 = 5 ∧
    emitView creditConfig (.Respond r (.Query b k)) = heldOut 5 ∧
    Rel creditConfig st3 { nextHandle := 1 } := by
  obtain ⟨st0, st1, m, hnew, hm, hserve, h1⟩ := held_start
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ :=
    step_refines h1 held_reach (.Answer 0#u64) trivial trivial
  obtain ⟨ho2, hs2⟩ := answer_inv rfl rfl t2
  subst hs2
  have ho2 := output_none ho2
  subst ho2
  obtain ⟨o3, st3, s3, run3, t3, h3, -⟩ := step_refines h2 r2 .Drain trivial trivial
  obtain ⟨ho3, hs3⟩ := drain_inv (x := heldOut 5) (rest := []) rfl t3
  subst hs3
  obtain ⟨r, b, k, hr, hrv, hb, hk, hv⟩ := respond_of_view (by decide) ho3
  subst hr
  exact ⟨st0, st1, st2, st3, m, r, b, k, hnew, hm, hserve, h1, run2, h2, run3, hrv, hb, hk, hv, h3⟩

/-- (b) `Tick 5000` reaches the held question's deadline: the drain
returns SERVFAIL on the listener's route (`expireAsked`). -/
theorem held_expire_run : ∃ (st0 st1 st2 st3 : WEngine) (m : message.Message (Slice U8) message.RECORDS)
    (r : Route) (b : Slice U8) (k : U16),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    MessageFits sliceOctets m wwwQuery wwwQueryBytes.length ∧
    server.Dns.serve_query sliceOctets st0 (.Udp serverEp peerEp) m 24#usize = ok st1 ∧
    Rel creditConfig st1 heldState ∧
    Dns.step sliceOctets st1 (.Tick 5000#u64) = ok (none, st2) ∧
    Rel creditConfig st2 (answeredState 5000 2) ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Respond r (.Query b k)), st3) ∧
    routeView r = serverRoute ∧ msgOf (ob := sliceOctets) b = wwwQuery ∧ k.val % 16 = 2 ∧
    emitView creditConfig (.Respond r (.Query b k)) = heldOut 2 ∧
    Rel creditConfig st3 { now := 5000, nextHandle := 1 } := by
  obtain ⟨st0, st1, m, hnew, hm, hserve, h1⟩ := held_start
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ :=
    step_refines h1 held_reach (.Tick 5000#u64) trivial
      (show heldState.now + 5000 < clockLimit by unfold clockLimit; decide)
  obtain ⟨ho2, hs2⟩ := expire_inv rfl rfl t2
  subst hs2
  have ho2 := output_none ho2
  subst ho2
  obtain ⟨o3, st3, s3, run3, t3, h3, -⟩ := step_refines h2 r2 .Drain trivial trivial
  obtain ⟨ho3, hs3⟩ := drain_inv (x := heldOut 2) (rest := []) rfl t3
  subst hs3
  obtain ⟨r, b, k, hr, hrv, hb, hk, hv⟩ := respond_of_view (by decide) ho3
  subst hr
  exact ⟨st0, st1, st2, st3, m, r, b, k, hnew, hm, hserve, h1, run2, h2, run3, hrv, hb, hk, hv, h3⟩

/-- (c) `Tick 0` with the question live: the tick's `AnswerAll` answers
it; the drain returns REFUSED on the listener's route. -/
theorem held_tick_run : ∃ (st0 st1 st2 st3 : WEngine) (m : message.Message (Slice U8) message.RECORDS)
    (r : Route) (b : Slice U8) (k : U16),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    MessageFits sliceOctets m wwwQuery wwwQueryBytes.length ∧
    server.Dns.serve_query sliceOctets st0 (.Udp serverEp peerEp) m 24#usize = ok st1 ∧
    Rel creditConfig st1 heldState ∧
    Dns.step sliceOctets st1 (.Tick 0#u64) = ok (none, st2) ∧
    Rel creditConfig st2 (answeredState 0 5) ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Respond r (.Query b k)), st3) ∧
    routeView r = serverRoute ∧ msgOf (ob := sliceOctets) b = wwwQuery ∧ k.val % 16 = 5 ∧
    emitView creditConfig (.Respond r (.Query b k)) = heldOut 5 ∧
    Rel creditConfig st3 { nextHandle := 1 } := by
  obtain ⟨st0, st1, m, hnew, hm, hserve, h1⟩ := held_start
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ :=
    step_refines h1 held_reach (.Tick 0#u64) trivial
      (show heldState.now + 0 < clockLimit by unfold clockLimit; decide)
  obtain ⟨ho2, hs2⟩ := tick_answer_inv rfl rfl t2
  subst hs2
  have ho2 := output_none ho2
  subst ho2
  obtain ⟨o3, st3, s3, run3, t3, h3, -⟩ := step_refines h2 r2 .Drain trivial trivial
  obtain ⟨ho3, hs3⟩ := drain_inv (x := heldOut 5) (rest := []) rfl t3
  subst hs3
  obtain ⟨r, b, k, hr, hrv, hb, hk, hv⟩ := respond_of_view (by decide) ho3
  subst hr
  exact ⟨st0, st1, st2, st3, m, r, b, k, hnew, hm, hserve, h1, run2, h2, run3, hrv, hb, hk, hv, h3⟩

/-! ## The handle limit is not empty

`serve_query_refused` (owner decision 1: the handle counter is a machine
limit on the run) assumes a related state, `next_handle = u64::MAX` and a
query the spec holds. A run cannot reach that state (it takes 2^64 - 1
held questions), so the witness is built directly: the started engine with
its counter set to `u64::MAX` (`rel_next_handle`, nothing held), and the
query of the runs above. On it the engine changes nothing while the spec's
`Receive.question` is enabled. -/

/-- The started spec state with the handle counter at the limit. -/
def limitState : DnsEngine.State := { nextHandle := core.num.U64.MAX.val }

theorem limit_keep : specAct creditConfig limitState (routeView (.Udp serverEp peerEp)) wwwQuery
    (24#usize).val (decide (creditConfig.maxPending ≤ limitState.asked.length)) = .keep := by
  rw [serverRoute_eq, show (24#usize).val = wwwQueryBytes.length from rfl,
    show decide (creditConfig.maxPending ≤ limitState.asked.length) = false by decide]
  have hl : DnsEngine.listening creditConfig limitState serverRoute =
      DnsEngine.listening creditConfig {} serverRoute := rfl
  simp only [specAct, hl, listening_start, wwwQuery_size, wwwQuery_ok]
  rfl

/-- The premises of `serve_query_refused` hold together, and its
conclusion on them: the engine keeps its state and the spec can hold the
query. -/
theorem refused_witness : ∃ (st : WEngine) (m : message.Message (Slice U8) message.RECORDS),
    Rel creditConfig st limitState ∧ st.next_handle = core.num.U64.MAX ∧
    MessageFits sliceOctets m wwwQuery wwwQueryBytes.length ∧
    specAct creditConfig limitState (routeView (.Udp serverEp peerEp)) wwwQuery (24#usize).val
      (decide (creditConfig.maxPending ≤ limitState.asked.length)) = .keep ∧
    server.Dns.serve_query sliceOctets st (.Udp serverEp peerEp) m 24#usize = ok st ∧
    ∃ reply, DnsEngine.ServerRoute creditConfig serverRoute (routeView reply) ∧
      DnsEngine.Receive creditConfig serverRoute wwwQuery wwwQueryBytes.length limitState
        (DnsEngine.keepQuestion creditConfig limitState (routeView reply) wwwQuery) := by
  obtain ⟨st0, -, h0⟩ := run_start
  obtain ⟨m, hm⟩ := messageFits_of_below_records wwwQuery_below
  have h : Rel creditConfig { st0 with next_handle := core.num.U64.MAX } limitState :=
    rel_next_handle h0 rfl core.num.U64.MAX
  obtain ⟨hrun, reply, hroute, hrecv⟩ :=
    serve_query_refused h (.Udp serverEp peerEp) hm (by decide +kernel) 24#usize rfl limit_keep
  rw [show (24#usize).val = wwwQueryBytes.length from rfl] at hrecv
  exact ⟨_, m, h, rfl, hm, limit_keep, hrun, reply, hroute, hrecv⟩

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.limit_keep
#print axioms DnsEngineRust.Witness.refused_witness
#print axioms DnsEngineRust.Witness.keep_inv
#print axioms DnsEngineRust.Witness.held_reach
#print axioms DnsEngineRust.Witness.held_start
#print axioms DnsEngineRust.Witness.held_answer_run
#print axioms DnsEngineRust.Witness.held_expire_run
#print axioms DnsEngineRust.Witness.held_tick_run

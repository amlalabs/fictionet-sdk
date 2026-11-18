import DnsEngineRust.Run
import DnsSatisfiable

/-! # The relation holds on a state with a queued query, an RTT row and a sent lookup

The nine whole-step theorems keep `Rel`, but no step the engine has yet
(Tick is not wired) queues a query, writes an RTT row or counts a send. So
the clauses of `Rel` about those (`QueryLive`, the `.Query` branch of
`outView`, `rtts`, `RowOk.udpSends`) would hold of every state the engine
reaches only because those parts stay empty. This file shows they are not
vacuous:

* `reach_sent`: a spec state the spec reaches from its start, under the
  admitted configuration `creditConfig` of `DnsSatisfiable`: a lookup is
  sent, answered (which writes the RTT row) and drained, and a second lookup
  for the same name is sent with the RTT-based retry delay. It holds one
  RTT row, one lookup with one send in its log and one transmission, and
  the query in the output queue.
* `witness`: an engine state `st` with `Rel creditConfig st sent` for that
  state. Its one lookup lives in slot 1 at list position 0 (the order after
  slot 0 was released), its queued `Query` names slot 1, its RTT cache
  holds one row, and the lookup's UDP send counter for its server is 1.
* `witness_steps`: `closed_step` and `drain_query` run from that state.
  The drained query reads its question from slot 1 and is the spec's query
  of the second lookup. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig creditConfig_admitted lookupReq lookupReq_valid pending0
  afterEntropy drawId drawPort sentAttempt sentAttempt_allowed afterSend afterSend_output afterDrain
  queryRoute replyMsg replyBytes replyBytes_decode queryMatches reply_classify upstream clientAddr
  source cachedReady pendingSent queryOut lookupResult wwwQuestion wwwAddress www)

set_option linter.unusedSimpArgs false

namespace DnsEngineRust.Witness

abbrev Reach := DnsEngine.Interface.Reachable creditConfig

/-! ## The spec trace -/

theorem reach_lookup : Reach { lookups := [pending0] } := by
  have ht := DnsEngine.Transition.lookup (cfg := creditConfig) {} lookupReq lookupReq_valid
    (by decide) (by decide)
  have heq : DnsEngine.beginLookup creditConfig {} lookupReq = { lookups := [pending0] } := by decide
  rw [heq] at ht
  exact .step (i := .lookup lookupReq) .start trivial ht

theorem reach_entropy : Reach afterEntropy := by
  have ht := DnsEngine.Transition.entropy (cfg := creditConfig) { lookups := [pending0] } drawId drawPort
  have heq : ({ ({ lookups := [pending0] } : DnsEngine.State) with
      draws := ([] : List (Fin (2^16) × Fin (2^16))) ++ [(drawId, drawPort)] } : DnsEngine.State) =
      afterEntropy := by decide
  rw [heq] at ht
  exact .step (i := .entropy drawId drawPort) reach_lookup rfl ht

/-- The scheduling pass of a tick that sends `a` to `upstream` for the one
lookup `p` of `s`, when nothing expires and nothing else is held. -/
theorem tick_send {s : DnsEngine.State} {p : DnsEngine.Pending} {a : DnsEngine.Attempt} {d : Nat}
    (hadv : DnsEngine.advance creditConfig s 0 = s) (hl : s.lookups = [p])
    (hsend : DnsEngine.SendAllowed creditConfig s p upstream a d)
    (hasked : (DnsEngine.sentState creditConfig s p a upstream d).asked = [])
    (hidle : DnsEngine.closeIdle creditConfig (DnsEngine.sentState creditConfig s p a upstream d) =
      DnsEngine.sentState creditConfig s p a upstream d) :
    DnsEngine.Transition creditConfig s (.tick 0) none
      (DnsEngine.sentState creditConfig s p a upstream d) := by
  have hs : DnsEngine.Service creditConfig (DnsEngine.advance creditConfig s 0).lookups
      (DnsEngine.advance creditConfig s 0) (DnsEngine.sentState creditConfig s p a upstream d) := by
    rw [hadv, hl]
    exact .cons p [] _ _ _ (.send s upstream a d hsend) (.nil _)
  have ht := DnsEngine.Transition.tick _ _ _ 0 hs (.done _ hasked)
  rwa [hidle] at ht

theorem reach_send : Reach (afterSend 7500) := by
  have ht := tick_send (s := afterEntropy) (by decide) rfl sentAttempt_allowed rfl (by decide)
  exact .step (i := .tick 0) reach_entropy trivial ht

theorem reach_drain : Reach (afterDrain 7500) :=
  .step (i := .drain) reach_send trivial (.drain _ queryOut [] (afterSend_output 7500))

/-- The answer finishes the first lookup and writes the RTT row. -/
def answered : DnsEngine.State := { cachedReady with output := [lookupResult] }

theorem reach_answer : Reach answered := by
  have hbelow : DnsEngine.Interface.UdpBelow creditConfig ⟨clientAddr, drawPort⟩ upstream :=
    ⟨by decide, by decide, Or.inr ⟨source, List.mem_singleton.mpr rfl, rfl⟩⟩
  have hR : DnsEngine.Receive creditConfig queryRoute replyMsg replyBytes.length
      (DnsEngine.touch (afterDrain 7500) queryRoute) answered :=
    .finish _ (pendingSent 7500) (.data [wwwAddress] []) (queryMatches 7500) (reply_classify 7500)
  exact .step (i := .message queryRoute replyMsg replyBytes.length) reach_drain
    ⟨hbelow, by change 0 < 2 ∧ 255 < 257; decide, ⟨replyBytes, rfl, by decide, replyBytes_decode⟩⟩
    (.receive _ _ _ _ _ rfl hR)

theorem reach_cached : Reach cachedReady :=
  .step (i := .drain) reach_answer trivial (.drain answered lookupResult [] rfl)

/-- The second lookup for the same name, with its draw. -/
def again : DnsEngine.State := { cachedReady with lookups := [pending0], draws := [(drawId, drawPort)] }

theorem reach_again : Reach again := by
  have ht := DnsEngine.Transition.lookup (cfg := creditConfig) cachedReady lookupReq
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ hp => by cases hp⟩
    (by decide) (by decide)
  have heq : DnsEngine.beginLookup creditConfig cachedReady lookupReq =
      { cachedReady with lookups := [pending0] } := by decide
  rw [heq] at ht
  have r1 : Reach { cachedReady with lookups := [pending0] } :=
    .step (i := .lookup lookupReq) reach_cached trivial ht
  have ht2 := DnsEngine.Transition.entropy (cfg := creditConfig)
    { cachedReady with lookups := [pending0] } drawId drawPort
  exact .step (i := .entropy drawId drawPort) r1 rfl ht2

/-- With the RTT row's prediction of 0 ms, the retry delay is the 2000 ms
floor. -/
theorem again_allowed : DnsEngine.SendAllowed creditConfig again pending0 upstream sentAttempt 2000 := by
  refine ⟨⟨List.mem_singleton.mpr rfl, show (0 : Nat) < 30000 by decide,
    show (0 : Nat) ≤ 0 by decide, show 0 < 128 by decide, by decide, rfl, rfl, rfl, ⟨?_, ?_⟩, rfl,
    rfl, ⟨source, List.mem_singleton.mpr rfl, rfl⟩, by decide, by unfold DnsEngine.RetryDelay; decide⟩,
    drawPort, [], rfl, rfl⟩
  · intro other ho old hold
    simp only [again, List.mem_singleton] at ho
    subst ho
    cases hold
  · intro other ho _ old hold
    simp only [again, List.mem_singleton] at ho
    subst ho
    cases hold

/-- The state the witness stands for. -/
def sent : DnsEngine.State := DnsEngine.sentState creditConfig again pending0 sentAttempt upstream 2000

theorem reach_sent : Reach sent :=
  .step (i := .tick 0) reach_again trivial
    (tick_send (by decide) rfl again_allowed rfl (by decide))

theorem sent_eq : sent =
    { cachedReady with lookups := [pendingSent 2000], output := [queryOut] } := by decide

/-! ## The engine state -/

/-- An IPv4 address in the engine's 16-octet field. -/
def ip4 (a b c d : U8) : Array U8 16#usize := Array.from ([a, b, c, d] ++ List.replicate 12 0#u8) (by simp)

def clientEp (port : U16) : Endpoint := { addr := ip4 192#u8 0#u8 2#u8 1#u8, wide := false, port }

def upstreamEp : Endpoint := { addr := ip4 192#u8 0#u8 2#u8 99#u8, wide := false, port := 53#u16 }

/-- `www.ex.` in wire form. -/
def wwwName : names.Name :=
  { len := 8#u8, wire := Array.from ([3#u8, 119#u8, 119#u8, 119#u8, 2#u8, 101#u8, 120#u8, 0#u8] ++
      List.replicate 247 0#u8) (by rw [List.length_append, List.length_replicate]; rfl) }

def engineRoute : Route := .Udp (clientEp 50001#u16) upstreamEp

def request : Lookup 1#usize :=
  { handle := 7#u64, question := ⟨wwwName, 1#u16, 1#u16⟩, servers := Array.repeat 1#usize upstreamEp,
    server_count := 1#usize, deadline := 30000#u64, tcp_first := false, edns := .Off }

def attempt : Attempt := { route := engineRoute, id := 4660#u16, opt := none, sent := 0#u64 }

/-- The sent lookup: one transmission, one send to server 0 over UDP. -/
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

def query : Output := .Query engineRoute 4660#u16 1#u16 none

def config : Config 1#usize 1#usize :=
  { work_limit := 128#u32, max_retained := 257#u64, udp_receive := 4096#u16,
    udp_minimum := 2000#u32, no_history := 5000#u32, retry_limit := 4#u32, tcp_wait := 10000#u64,
    server_idle := 5000#u64, sources := Array.repeat 1#usize (clientEp 40000#u16),
    source_count := 1#usize, excluded := Array.repeat 1#usize 0#u16, excluded_count := 0#usize }

abbrev WEngine := Dns 2#usize 1#usize 128#usize 257#usize 257#usize 1#usize 1#usize

theorem clientEp_view (port : U16) : epView (clientEp port) = ⟨clientAddr, fin16 port⟩ := by
  simp only [epView, addrView, clientEp, ip4, width]
  rfl

theorem upstreamEp_view : epView upstreamEp = upstream := by
  simp only [epView, addrView, upstreamEp, ip4, width]
  rfl

theorem wwwName_view : nameView wwwName = www := by
  have h : wwwName.wire.val.take wwwName.len.val =
      [3#u8, 119#u8, 119#u8, 119#u8, 2#u8, 101#u8, 120#u8, 0#u8] := by
    simp only [wwwName, Array.from_val]
    rfl
  rw [nameView, h]
  rfl

theorem route_view : routeView engineRoute = queryRoute := by
  simp only [routeView, engineRoute, clientEp_view, upstreamEp_view]
  rfl

theorem row_current : currentView row = wwwQuestion := by
  simp only [currentView, questionView, row, request, wwwName_view]
  rfl

theorem request_view : lookupView row.request = lookupReq := by
  simp only [row, request, lookupView, Array.repeat_val, questionView, wwwName_view, ednsView]
  simp [upstreamEp_view]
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
  unfold pendView
  simp only [request_view, row_current, hA, hR, hRound, hS]
  simp only [pendingSent, hround]
  rfl

theorem lookupSlots_ok : SlotsOk lookupSlots := ⟨by decide, by decide, by decide⟩

theorem lookupSlots_live : live lookupSlots = [row] := rfl

theorem config_agrees : Agrees config creditConfig := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [config], ?_, by simp [config], ?_⟩
  · simp [config, Array.repeat_val, clientEp_view]; rfl
  · simp [config, Array.repeat_val]; rfl

/-- The engine state: the queue holds the query naming slot 1, the RTT cache
one row, and slot 1 the sent lookup. -/
theorem witness : ∃ st : WEngine, Rel creditConfig st sent ∧ Reach sent ∧
    st.lookups = lookupSlots ∧ liveSlots lookupSlots = [1#u16] ∧ QueueProofs.Holds st.output [query] ∧
    live st.lookups = [row] ∧ row.sent_count.val = 1 ∧ (row.udp_sends.val.getD 0 0#u32).val = 1 ∧
    live st.rtts = [rttRow] ∧ sent.rtts = [rttView rttRow] := by
  obtain ⟨q0, -, h0⟩ := QueueProofs.new_spec Output 257#usize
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
      creditConfig.excludedPorts = [] := ⟨rfl, rfl, rfl⟩
  refine
    { agrees := config_agrees
      capL := by simp [hcfg]
      capC := by simp [hcfg]
      capQ := by simp [hcfg]
      capA := by simp [hcfg]
      capS := by simp
      ports := by simp [hcfg]
      clock := by simp [clockLimit]
      now := rfl
      zones := rfl
      asked := rfl
      nextHandle := rfl
      rttsOk := hok
      rtts := ?_
      idle := rfl
      draws := rfl
      lookupsOk := lookupSlots_ok
      lookups := ?_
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
    refine
      { servers := ?_
        attempts := by decide
        work := by decide
        roundCount := by decide
        roundIndex := by simp [row]
        roundNodup := by simp [row]
        sentIndex := ?_
        udpSends := ?_
        tcpSends := ?_ }
    · rw [request_view]; simp [DnsEngine.Satisfiable.lookupReq]
    · intro x hx
      simp [row, Array.from_val] at hx
      rw [hx, request_view]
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
keeps the relation, and the drain returns the query naming slot 1, whose
question `Dns::question` reads as the second lookup's, which is the spec's
drained query. -/
theorem witness_steps : ∃ st : WEngine, Rel creditConfig st sent ∧
    (∃ st', Dns.lose_connection st 5#u64 = ok st' ∧
      Rel creditConfig st' (DnsEngine.loseConnection sent 5)) ∧
    ∃ st' q s', Dns.step st .Drain = ok (some query, st') ∧ Dns.question st' 1#u16 = ok q ∧
      questionView q = wwwQuestion ∧
      DnsEngine.Transition creditConfig sent .drain (some queryOut) s' ∧
      Rel creditConfig st' s' ∧ Reach s' := by
  obtain ⟨st, h, hr, hsl, -, hq, -⟩ := witness
  refine ⟨st, h, closed_step h 5#u64, ?_⟩
  obtain ⟨o, st', s', run, -, -, hlk, -⟩ := drain_step h
  obtain ⟨q', hpop0, _⟩ := QueueProofs.pop_spec st.output [query] hq
  have hrun : Dns.step st .Drain = ok (some query, { st with output := q' }) := by
    simp [Dns.step, hpop0]
  rw [hrun] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨-, hst⟩ := run
  have hpop : Dns.step st .Drain = ok (some query, st') := by rw [hrun, hst]
  obtain ⟨-, q, s'', hquest, ht', hrel', hr'⟩ := drain_query h hr (r := engineRoute) (id := 4660#u16)
    (slot := 1#u16) (opt := none) hpop
  obtain ⟨q2, hq2, hqv⟩ := question_spec st' 1#u16
  rw [hquest] at hq2
  simp only [ok.injEq] at hq2
  subst hq2
  have hqw : questionView q = wwwQuestion := by
    rw [hqv, slotQuestion]
    have : st'.lookups.rows.val[(1#u16).val]? = some row := by
      rw [hlk, hsl]; simp [lookupSlots, Array.from_val]
    simp only [this]; exact row_current
  refine ⟨st', q, s'', hpop, hquest, hqw, ?_, hrel', hr'⟩
  rw [hqw, route_view] at ht'
  exact ht'

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.witness
#print axioms DnsEngineRust.Witness.witness_steps

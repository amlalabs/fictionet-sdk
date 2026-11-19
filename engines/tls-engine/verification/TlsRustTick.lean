import TlsRustControl
import TlsRustTickets

open Aeneas Aeneas.Std Result
open fictionet_engine_tls transport
open TlsRust.TicketProofs (CacheRep validAt expire_filters WakeDeadline wake_matches_cache)
open TlsEngine (Codec Config Crypto Endpoint Psk State Transition)

namespace TlsRust.Tick

/-- The engine domain for a clock update. At one millisecond per tick a
64-bit clock from zero covers about 584 million years. -/
def ClockFits (c : State) (elapsed : U64) : Prop := c.nowMs + elapsed.val < 2 ^ 64

def advanced (cfg : Config) (c : State) (elapsed : U64) : State :=
  let now := c.nowMs + elapsed.val
  { c with nowMs := now
           tickets := c.tickets.filter fun psk => decide (validAt cfg now psk) }

def Live (project : P → Psk) (rest : S → State → Prop) (cfg : Config)
    (rust : Session S P T) (spec : State) : Prop :=
  rest rust.state spec ∧ CacheRep project cfg rust.tickets spec.tickets

private theorem advance_spec (w : Codec) (k : Crypto) (cfg : Config) (before : Endpoint)
    (elapsed : U64) (domain : ClockFits before.connection elapsed) (capacity : before.output.length ≤ cfg.outputLimit) :
    Transition w k cfg before (.input (.tick elapsed.val)) .silent
      ⟨advanced cfg before.connection elapsed, before.output⟩ := by
  have step : TlsEngine.Step w k cfg before.connection (.tick elapsed.val) (advanced cfg before.connection elapsed) [] :=
    .tick _ _ domain
  have continues : ((advanced cfg before.connection elapsed).failed && !before.connection.failed) = false := by
    change (before.connection.failed && !before.connection.failed) = false
    cases before.connection.failed <;> rfl
  simpa [TlsEngine.queueAfter, continues] using
    (Transition.input _ _ before.output _ _ step
      (by simpa [TlsEngine.queueAfter, continues] using capacity))

variable {S P E : Type} {T N : Usize}

/-- The public clock call takes every in-domain tick and applies the exact
ordered ticket filter. An out-of-domain tick preserves the entire endpoint
and admits no spec transition. The other live state
components supply their own preservation law for advancing time and expiry. -/
theorem step (project : P → Psk) (rest : S → State → Prop) (proto : E → TlsEngine.Effect)
    (w : Codec) (k : Crypto) (cfg : Config) (before : Endpoint)
    (rust : Transport (Session S P T) E N) (elapsed : U64)
    (rep : TransportProofs.Represents (Live project rest cfg) proto cfg rust before)
    (clockRest : ∀ s c, rest s c → rest s (advanced cfg c elapsed)) :
    ∃ taken next, TransportSessionEN.tick rust elapsed = ok (taken, next) ∧
      if taken then ∃ after, Transition w k cfg before (.input (.tick elapsed.val)) .silent after ∧
        TransportProofs.Represents (Live project rest cfg) proto cfg next after
      else next = rust ∧ ∀ after, ¬ Transition w k cfg before (.input (.tick elapsed.val)) .silent after := by
  have time := rep.2.2.1.1
  have largest : U64.max = 2 ^ 64 - 1 := by rw [U64.max_eq]; decide
  by_cases domain : ClockFits before.connection elapsed
  · have fits : rust.now_ms.val + elapsed.val ≤ U64.max := by
      unfold ClockFits at domain
      omega
    have checked := U64.checked_add_bv_spec rust.now_ms elapsed
    cases clock : U64.checked_add rust.now_ms elapsed with
    | none => simp only [clock] at checked; omega
    | some now =>
      simp only [clock] at checked
      let after := advanced cfg before.connection elapsed
      have exactTime : after.nowMs = now.val := by
        change before.connection.nowMs + elapsed.val = now.val
        omega
      have advancedClock : before.connection.nowMs + elapsed.val = now.val := exactTime
      have move := advance_spec w k cfg before elapsed domain (Control.pending_bound rep)
      have expireLive (session : Session S P T) (active : Live project rest cfg session before.connection) :
          ∃ cache, tickets.Tickets.expire session.tickets now = ok cache ∧
            Live project rest cfg { session with tickets := cache } after := by
        obtain ⟨cache, expired, kept⟩ := TableProofs.ok_of_spec
          (expire_filters project cfg session.tickets before.connection.tickets active.2 now)
        refine ⟨cache, expired, clockRest _ _ active.1, ?_⟩
        simpa only [after, advanced, advancedClock] using kept
      cases status : rust.read with
      | Failed =>
        obtain ⟨next, target, ran, spec, related⟩ := TransportProofs.tick_erased_step
          (Live project rest cfg) proto w k cfg rust before rep status elapsed fits
        exact ⟨true, next, ran, target, spec, related⟩
      | Open session =>
        have active := rep.2.2.1.2
        simp only [status] at active
        obtain ⟨cache, expired, live⟩ := expireLive session active.2.2
        let next := { rust with now_ms := now, read := .Open { session with tickets := cache } }
        exact ⟨true, next, by simp [TransportSessionEN.tick, clock, status, expired, lift, next],
          ⟨after, before.output⟩, move, rep.1, rep.2.1,
          ⟨exactTime, active.1, active.2.1, live⟩, rep.2.2.2⟩
      | Closed session =>
        have active := rep.2.2.1.2
        simp only [status] at active
        obtain ⟨cache, expired, live⟩ := expireLive session active.2.2
        let next := { rust with now_ms := now, read := .Closed { session with tickets := cache } }
        exact ⟨true, next, by simp [TransportSessionEN.tick, clock, status, expired, lift, next],
          ⟨after, before.output⟩, move, rep.1, rep.2.1,
          ⟨exactTime, active.1, active.2.1, live⟩, rep.2.2.2⟩
  · have overflow : U64.max < rust.now_ms.val + elapsed.val := by
      unfold ClockFits at domain
      omega
    obtain ⟨ran, refuses⟩ := TransportProofs.tick_overflow_refused _ _ w k cfg rust before rep elapsed overflow
    exact ⟨false, rust, ran, rfl, refuses .silent⟩

/-- The translated endpoint wakes at the first representable invalidity
of any spec ticket. Erasing the live state also erases its wake. -/
theorem wake {project : P → Psk} {rest : S → State → Prop} {proto : E → TlsEngine.Effect}
    {cfg : Config} {spec : Endpoint} {rust : Transport (Session S P T) E N}
    (rep : TransportProofs.Represents (Live project rest cfg) proto cfg rust spec) :
    TransportSessionEN.Insts.Fictionet_coreWake.wake rust ⦃ deadline =>
      WakeDeadline cfg spec.connection.tickets deadline ⦄ := by
  have live := rep.2.2.1.2
  cases status : rust.read with
  | Failed =>
    simp only [status] at live
    have empty : spec.connection.tickets = [] := by rw [live]; rfl
    simp [TransportProofs.wake_erased rust status, empty, WakeDeadline]
  | Open session | Closed session =>
    all_goals
      simp only [status] at live
      simpa [TransportSessionEN.Insts.Fictionet_coreWake.wake, status] using wake_matches_cache live.2.2.2

section Witness

open TlsRust.TicketProofs (witnessTicket witnessLifetime witness_ticket_due insert_ticket_witness)
open TlsEngine.HandshakeExample (codec crypto config connected)

private abbrev WitnessTransport := Transport (Session Bool Unit 1#usize) Unit 16#usize

private def ticketed : State := { connected with tickets := [witnessTicket] }

/-- A populated cache wakes at its actual expiry. A translated in-domain
tick consumes the due timer, removes its ticket and clears the wake. -/
theorem tick_wake_witness :
    ∃ (empty full : tickets.Tickets Unit 1#usize) (start next : WitnessTransport) (target : Endpoint),
      tickets.Tickets.new Unit 1#usize = ok empty ∧
      tickets.Tickets.insert empty () witnessLifetime = ok (.Ok true, full) ∧
      Transport.new Unit 16#usize ⟨true, full⟩ 0#u64 = ok (some start) ∧
      TransportSessionEN.Insts.Fictionet_coreWake.wake start = ok (some 2#u64) ∧
      TransportSessionEN.tick start 2#u64 = ok (true, next) ∧
      Transition codec crypto config ⟨ticketed, []⟩ (.input (.tick 2)) .silent target ∧
      target.connection.tickets = [] ∧ TransportSessionEN.Insts.Fictionet_coreWake.wake next = ok none := by
  obtain ⟨empty, full, created, populated, cacheRep⟩ := insert_ticket_witness
  let session : Session Bool Unit 1#usize := ⟨true, full⟩
  let rest : Bool → State → Prop := fun marker state => marker = state.clientFinished
  let project : Unit → Psk := fun _ => witnessTicket
  let effect : Unit → TlsEngine.Effect := fun _ => .closeWrite
  obtain ⟨queue, queueCreated, noEffects⟩ := QueueProofs.new_spec (transport.Effect Unit) 16#usize
  let start : WitnessTransport := ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have built : Transport.new Unit 16#usize session 0#u64 = ok (some start) := by
    simp [Transport.new, SendCursor.new, start, queueCreated]
  let before : Endpoint := ⟨ticketed, []⟩
  have rep : TransportProofs.Represents (Live project rest config) effect config start before :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl, cacheRep⟩, [], noEffects, rfl, TransportProofs.cursor_starts _⟩
  have domain : ClockFits ticketed 2#u64 := by change 2 < 2 ^ 64; decide
  have expiredAtTwo : ¬ validAt config (2#u64).val witnessTicket := (witness_ticket_due 2#u64).mpr (by decide)
  have atTwo : TransportSessionEN.Insts.Fictionet_coreWake.wake start = ok (some 2#u64) := by
    obtain ⟨result, ran, agrees⟩ := TableProofs.ok_of_spec (wake rep)
    change WakeDeadline config [witnessTicket] result at agrees
    cases result with
    | none => exact (expiredAtTwo (agrees 2#u64 witnessTicket (by simp))).elim
    | some time =>
      obtain ⟨⟨psk, member, invalid⟩, earlier⟩ := agrees
      have same : psk = witnessTicket := by simpa using member
      subst psk
      have lower := (witness_ticket_due time).mp invalid
      have upper : time.val ≤ 2 := by
        by_contra! late
        exact expiredAtTwo (earlier 2#u64 late witnessTicket (by simp))
      have exactTime : time = 2#u64 := by apply UScalar.eq_of_val_eq; scalar_tac
      simpa only [exactTime] using ran
  have restAdvance : ∀ s c, rest s c → rest s (advanced config c 2#u64) := fun _ _ h => h
  obtain ⟨taken, next, executed, outcome⟩ := step project rest effect codec crypto config before start 2#u64 rep restAdvance
  cases taken
  case false =>
    exact (outcome.2 _ (advance_spec codec crypto config before 2#u64 domain (by decide))).elim
  case true =>
    obtain ⟨target, move, related⟩ := outcome
    have gone : target.connection.tickets = [] := by
      have expected : target = ⟨advanced config ticketed 2#u64, []⟩ := by
        have transition := move
        change Transition codec crypto config ⟨ticketed, []⟩ (.input (.tick 2)) .silent target at transition
        cases transition with
        | input _ _ _ _ _ advancedState _ => cases advancedState; rfl
      rw [expected]
      have empty : (advanced config ticketed 2#u64).tickets = [] := by
        change [witnessTicket].filter (fun psk => decide (validAt config (2#u64).val psk)) = []
        simpa using expiredAtTwo
      exact empty
    have noWake : TransportSessionEN.Insts.Fictionet_coreWake.wake next = ok none := by
      obtain ⟨result, ran, agrees⟩ := TableProofs.ok_of_spec (wake related)
      rw [gone] at agrees
      cases result with
      | none => exact ran
      | some _ => simp [WakeDeadline] at agrees
    exact ⟨empty, full, start, next, target, created, populated, built, atTwo, executed, move, gone, noWake⟩

end Witness

/-- A translated endpoint started at the last millisecond refuses a
one-millisecond advance, preserving every field of the endpoint. -/
theorem tick_limit_witness :
    let cfg := { TlsEngine.HandshakeExample.config with startTimeMs := 2 ^ 64 - 1 }
    let last := 18446744073709551615#u64
    cfg.Fits ∧ ∃ (cache : tickets.Tickets Unit 1#usize)
      (start : Transport (Session Unit Unit 1#usize) Unit 16#usize),
      tickets.Tickets.new Unit 1#usize = ok cache ∧
      Transport.new Unit 16#usize ⟨(), cache⟩ last = ok (some start) ∧
      TransportSessionEN.tick start 1#u64 = ok (false, start) ∧
      ∀ observation after, ¬ Transition TlsEngine.HandshakeExample.codec TlsEngine.HandshakeExample.crypto cfg
        (TlsEngine.initial cfg) (.input (.tick 1)) observation after := by
  dsimp only
  let cfg := { TlsEngine.HandshakeExample.config with startTimeMs := 2 ^ 64 - 1 }
  let last := 18446744073709551615#u64
  let live := fun (_ : Session Unit Unit 1#usize) (c : State) => c.tickets = []
  let effect := fun (_ : Unit) => TlsEngine.Effect.closeWrite
  obtain ⟨cache, _, created, _, _⟩ := TicketProofs.insert_ticket_witness
  obtain ⟨start, built, _, rep⟩ := TransportProofs.transport_starts (N := 16#usize)
    live effect cfg ⟨(), cache⟩ last rfl rfl (by decide) rfl
  have clock := rep.2.2.1.1
  change cfg.startTimeMs = start.now_ms.val at clock
  have overflow : U64.max < start.now_ms.val + (1#u64).val := by rw [← clock, U64.max_eq]; decide
  have refused := TransportProofs.tick_overflow_refused live effect TlsEngine.HandshakeExample.codec
    TlsEngine.HandshakeExample.crypto cfg start (TlsEngine.initial cfg) rep 1#u64 overflow
  have fit : cfg.Fits := ⟨by decide, TlsEngine.config_fits.earlySkip, TlsEngine.config_fits.earlyLimits⟩
  exact ⟨fit, cache, start, created, built, refused.1, refused.2⟩

#print axioms step
#print axioms wake
#print axioms tick_wake_witness
#print axioms tick_limit_witness

end TlsRust.Tick

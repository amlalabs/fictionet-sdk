import ModbusEngineSpec

/-! Capacity checks over the specification, not implementation proofs.
Server refusal follows APP 7 and TCP 4.4.2.2; admission follows TCP 4.1
and 4.3.2; client refusal follows TCP 4.4.1.2; retirement follows TCP
4.2.1.1-2. -/

namespace Spec.Capacity

open scoped Modbus

def Steps (c : Config) := Relation.ReflTransGen
  (fun s t : State => ∃ i o, Transition c s i o t)

private theorem retire_tcp (s : State) (p : Pending) :
    (retire s p).tcp.length ≤ s.tcp.length := List.length_filter_le _ _

private theorem fail_tcp (s : State) (p : Pending) (why : Failure) :
    (failPending s p why).tcp.length ≤ s.tcp.length := retire_tcp s p

private theorem accept_tcp (s : State) (p : Pending) (unit : Byte) (r : Response) :
    (acceptResponse s p unit r).tcp.length ≤ s.tcp.length := by
  unfold acceptResponse
  dsimp only
  repeat' first | exact retire_tcp s p | (split <;> try dsimp only)

private theorem expire_tcp (now : Nat) (s : State) (p : Pending) :
    (expireOne now s p).tcp.length ≤ s.tcp.length := by
  unfold expireOne
  split
  · split
    · split
      · exact fail_tcp s p _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem tick_tcp (s : State) (delta : Nat) :
    (tick s delta).tcp.length ≤ s.tcp.length := by
  unfold tick
  generalize s.pending = ps
  have fold : ∀ (ps : List Pending) (base : State),
      (ps.foldl (expireOne (s.now + delta)) base).tcp.length ≤ base.tcp.length := by
    intro ps
    induction ps with
    | nil => intro base; exact Nat.le_refl _
    | cons p ps ih => intro base; exact (ih _).trans (expire_tcp _ base p)
  exact fold ps _

/-- Every step preserves the configured TCP bound, including busy replies,
retry/continuation sends and internally scheduled responses [TCP 4.3.2]. -/
theorem tcp_step {c : Config} {s t : State} {i : Input} {o : Observation}
    (h : Transition c s i o t) (bound : s.tcp.length ≤ c.tcpLimit) :
    t.tcp.length ≤ c.tcpLimit := by
  cases h <;>
    (try simp only [submit, retryPending, refuse, finish,
      List.length_append, List.length_singleton])
  all_goals try unfold TcpRoom at *
  all_goals try omega
  case close => exact (List.length_filter_le _ _).trans bound
  case unusableClose => exact (List.length_filter_le _ _).trans bound
  case sendFailed => exact (fail_tcp _ _ _).trans bound
  case responseProtocol => exact (fail_tcp _ _ _).trans bound
  case badResponse => exact (fail_tcp _ _ _).trans bound
  case codecResponseError => exact (fail_tcp _ _ _).trans bound
  case response => exact (accept_tcp _ _ _ _).trans bound
  case tick => exact (tick_tcp _ _).trans bound
  case drainTcp =>
    cases hq : s.tcp with
    | nil => simp [drainTcp, hq]
    | cons out rest =>
      cases out with
      | request => simp_all [drainTcp]; omega
      | response slot => cases slot <;> simp_all [drainTcp] <;> omega

/-- The former finite-run TCP flood is impossible for every configuration
and every finite schedule, not just for a selected fixture [TCP 4.3.2]. -/
theorem tcp_bounded {c : Config} {data : DataModel} {s : State}
    (h : Steps c (initial data) s) : s.tcp.length ≤ c.tcpLimit := by
  induction h with
  | refl => simp [initial]
  | tail _ step ih => obtain ⟨_, _, hs⟩ := step; exact tcp_step hs ih

/-- A full output queue cannot consume a server ADU, including malformed,
serial-only and wrong-protocol input [TCP 4.1, 4.3.2]. -/
theorem full_not_enabled (c : Config) (s : State) (conn : Nat) (a : Envelope Indication)
    (full : c.tcpLimit ≤ s.tcp.length) : ¬Interface.Enabled c s (.indication conn a) := by
  rintro ⟨o, t, h⟩
  cases h <;> unfold TcpRoom at * <;> omega

/-- No closed connection records survive any finite schedule. The local
high-water summary prevents delayed events from addressing a reused handle
[TCP 4.2.1.1-2]. -/
theorem live_step {c : Config} {s t : State} {i : Input} {o : Observation}
    (h : Transition c s i o t) (live : ∀ x ∈ s.connections, x.isOpen = true) :
    ∀ x ∈ t.connections, x.isOpen = true := by
  cases h
  all_goals try exact live
  case close => intro x hx; exact live x (List.mem_filter.mp hx).1
  case unusableClose => intro x hx; exact live x (List.mem_filter.mp hx).1
  case opened =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact live x hx
    · rcases List.mem_singleton.mp hx with rfl
      rfl
  case tick delta =>
    unfold tick
    generalize s.pending = ps
    have fold : ∀ (ps : List Pending) (base : State),
        (∀ x ∈ base.connections, x.isOpen = true) →
        ∀ x ∈ (ps.foldl (expireOne (s.now + delta)) base).connections, x.isOpen = true := by
      intro ps
      induction ps with
      | nil => intro base hb; exact hb
      | cons p ps ih =>
        intro base hb
        apply ih
        unfold expireOne
        split
        · split
          · split <;> exact hb
          · exact hb
        · exact hb
    exact fold ps _ live
  case response =>
    unfold acceptResponse
    dsimp only
    repeat' first | exact live | (split <;> try dsimp only)
  case drainTcp =>
    cases hq : s.tcp with
    | nil => simpa [drainTcp, hq] using live
    | cons out rest =>
      cases out with
      | request => simpa [drainTcp, hq] using live
      | response slot => cases slot <;> simpa [drainTcp, hq] using live

theorem live_bounded_history {c : Config} {data : DataModel} {s : State}
    (h : Steps c (initial data) s) : ∀ x ∈ s.connections, x.isOpen = true := by
  induction h with
  | refl => simp [initial]
  | tail _ step ih => obtain ⟨_, _, hs⟩ := step; exact live_step hs ih

/-- With no open connections there are no retained connection rows at all,
which refutes the old history-growth conclusion [TCP 4.2.1.1-2]. -/
theorem no_closed_history {c : Config} {data : DataModel} {s : State}
    (h : Steps c (initial data) s) (closed : ∀ conn role, ¬Open s conn role) :
    s.connections = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  exact closed x.id x.role ⟨x, hx, rfl, rfl, live_bounded_history h x hx⟩

/-- Every blocked read consumes zero bytes and leaves both engine state
and receive buffer alone [TCP 4.1, 4.3.2]. -/
theorem read_full {σ : Type} {c : Config} {e : Interface.Engine σ} {role : Role}
    {conn : Nat} {s t : σ} {buf rest : Interface.RecvBuffer} {more : Bytes}
    (hr : e.Read c role conn s buf more t rest) (full : ¬TcpRoom c (e.view s)) :
    more = [] ∧ t = s ∧ rest = buf := by
  cases hr with
  | stopped => exact ⟨rfl, rfl, rfl⟩
  | blocked => exact ⟨rfl, rfl, rfl⟩
  | needMore _ _ _ _ room => exact False.elim (full room)
  | error _ _ _ _ _ _ room => exact False.elim (full room)

/-- Even a coalesced batch must stop between its ADUs when the first
uses the last output slot [TCP 3.1.2, 4.3.2]. -/
example {σ : Type} (c : Config) (e : Interface.Engine σ) (role : Role) (conn : Nat)
    (s : σ) (a b : Modbus.Adu) (rest : List Modbus.Adu)
    (full : ¬TcpRoom c (e.view (e.step s (e.inbound role conn s a)).2)) :
    ¬e.FeedRoom c role conn s (a :: b :: rest) := fun h => full h.2.1

/-- API busy refusal consumes a trusted demand without a transaction or
TCP allocation. The same rule covers a full output queue [TCP 4.4.1.2]. -/
example (c : Config) (s : State) (d conn : Nat) (tid : Fin 65536)
    (unit : Byte) (target : UnitTarget) (q : Request) (live : Open s conn .client)
    (full : c.clientLimit ≤ s.pending.length ∨ ¬TcpRoom c s) :
    Transition c s (.submit d conn tid unit target q) .none
      { s with confirmations := s.confirmations ++ [.negative d .noTransaction] } :=
  .full s d conn tid unit target q live full

example (c : Config) (s : State) (d conn : Nat) (tid : Fin 65536)
    (unit : Byte) (target : UnitTarget) (code : ReadDevIdCode) (live : Open s conn .client)
    (full : c.clientLimit ≤ s.pending.length ∨ ¬TcpRoom c s) :
    Transition c s (.startStream d conn tid unit target code) .none
      { s with confirmations := s.confirmations ++ [.negative d .noTransaction] } :=
  .streamFull s d conn tid unit target code live full

/-- Exhausted client capacity cannot grow either pending transactions or
TCP output, regardless of which local refusal applies [TCP 4.4.1.2]. -/
theorem client_full_no_allocation {c : Config} {s t : State} {o : Observation}
    {d conn : Nat} {tid : Fin 65536} {unit : Byte} {target : UnitTarget} {q : Request}
    (h : Transition c s (.submit d conn tid unit target q) o t)
    (full : c.clientLimit ≤ s.pending.length) :
    t.pending = s.pending ∧ t.tcp = s.tcp := by
  cases h <;> try exact ⟨rfl, rfl⟩
  omega

theorem stream_full_no_allocation {c : Config} {s t : State} {o : Observation}
    {d conn : Nat} {tid : Fin 65536} {unit : Byte} {target : UnitTarget} {code : ReadDevIdCode}
    (h : Transition c s (.startStream d conn tid unit target code) o t)
    (full : c.clientLimit ≤ s.pending.length) :
    t.pending = s.pending ∧ t.tcp = s.tcp := by
  cases h <;> try exact ⟨rfl, rfl⟩
  omega

def server (data : DataModel) : State :=
  { initial data with
    nextConnection := 1
    connections := [⟨0, 0, 502, 1025, .server, true⟩] }

theorem server_opened (c : Config) (data : DataModel) :
    Steps c (initial data) (server data) :=
  .single ⟨_, _, .opened _ 0 0 502 1025 .server (by simp [initial]) c.transport.listens.1⟩

private theorem server_live (data : DataModel) : Open (server data) 0 .server := by
  simp [Open, server, initial]

def fill (s : State) : Nat → State
  | 0 => s
  | n + 1 => refuse (fill s n) 0 0 255 7 1

private theorem fill_fields (s : State) (n : Nat) :
    (fill s n).connections = s.connections ∧ (fill s n).tcp = s.tcp ∧
      (fill s n).slots.length = s.slots.length + n := by
  induction n with
  | zero => simp [fill]
  | succ n ih => simp [fill, refuse, ih, Nat.add_assoc]

theorem fill_steps (c : Config) (data : DataModel) :
    ∀ n, n ≤ c.serverLimit → Steps c (server data) (fill (server data) n) := by
  intro n
  induction n with
  | zero => intro _; exact .refl
  | succ n ih =>
    intro hn
    apply (ih (by omega)).tail
    refine ⟨_, _, .serialOnly _ 0 0 255 7 ?_ (by simp) ?_ ?_⟩
    · simpa only [Open, (fill_fields _ n).1] using server_live data
    · simp only [(fill_fields _ n).2.2, server, initial, List.length_nil, Nat.zero_add]
      omega
    · unfold TcpRoom
      rw [(fill_fields _ n).2.1]
      exact c.tcpPositive

def busy : TcpOutput := responseOutput none 0 0 255 (.exception 135 6)

def flood (s : State) (n : Nat) : State :=
  { s with tcp := s.tcp ++ List.replicate n busy }

private theorem flood_zero (s : State) : flood s 0 = s := by cases s; simp [flood]

/-- The old forced step is still forced when admitted: full server slots
require exactly exception 06 with the original envelope [APP 7; TCP 4.4.2.2]. -/
theorem serial_full_forced (c : Config) (s t : State) (live : Open s 0 .server)
    (full : c.serverLimit ≤ s.slots.length) (o : Observation)
    (h : Transition c s (.indication 0 ⟨0, 0, 255, .serialOnly 7⟩) o t) :
    o = .none ∧ t = { s with tcp := s.tcp ++ [busy] } := by
  cases h with
  | wrongProtocol _ _ _ bad => exact False.elim (bad rfl)
  | closedIndication _ _ closed => exact False.elim (closed live)
  | busySerial => exact ⟨rfl, rfl⟩
  | serialOnly _ _ _ _ _ _ room => omega

/-- Filling the server then filling TCP is a legal finite run. Each full
server request is answered, and none allocates an extra slot [APP 7;
TCP 4.4.2.2]. -/
theorem flood_prefix (c : Config) (data : DataModel) :
    ∀ n, n ≤ c.tcpLimit →
      Steps c (initial data) (flood (fill (server data) c.serverLimit) n) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [flood_zero]
    exact (server_opened c data).trans (fill_steps c data _ (Nat.le_refl _))
  | succ n ih =>
    intro hn
    apply (ih (by omega)).tail
    refine ⟨.indication 0 ⟨0, 0, 255, .serialOnly 7⟩, .none, ?_⟩
    have step := Transition.busySerial (c := c)
      (flood (fill (server data) c.serverLimit) n) 0 0 255 7
      (by simpa only [Open, flood, (fill_fields _ _).1] using server_live data)
      (by simp) (by simp [(fill_fields _ _).2.2, flood, server, initial])
      (by simp only [TcpRoom, flood, List.length_append, List.length_replicate,
          (fill_fields _ _).2.1]; change 0 + n < c.tcpLimit; omega)
    simpa only [flood, busy, List.replicate_succ', List.append_assoc] using step

/-- Draining a full queue restores admission; the next busy reply uses
exactly the freed slot and retains the request's envelope [APP 7;
TCP 4.3.2, 4.4.2.2]. -/
theorem drain_resume (c : Config) (data : DataModel) :
    let s := flood (fill (server data) c.serverLimit) c.tcpLimit
    Steps c (initial data) (drainTcp s).2 ∧
      Interface.Enabled c (drainTcp s).2 (.indication 0 ⟨0, 0, 255, .serialOnly 7⟩) := by
  dsimp only
  obtain ⟨n, hn⟩ : ∃ n, c.tcpLimit = n + 1 :=
    ⟨c.tcpLimit - 1, by have := c.tcpPositive; omega⟩
  have drained : (drainTcp (flood (fill (server data) c.serverLimit) c.tcpLimit)).2 =
      flood (fill (server data) c.serverLimit) n := by
    simp [drainTcp, flood, (fill_fields _ _).2.1, server, initial, hn,
      List.replicate_succ, busy, responseOutput]
  constructor
  · exact (flood_prefix c data _ (Nat.le_refl _)).tail ⟨_, _, .drainTcp _⟩
  · rw [drained]
    refine ⟨_, _, .busySerial _ 0 0 255 7 ?_ (by simp) ?_ ?_⟩
    · simpa only [Open, flood, (fill_fields _ _).1] using server_live data
    · simp [flood, (fill_fields _ _).2.2, server, initial]
    · simp only [TcpRoom, flood, List.length_append, List.length_replicate,
        (fill_fields _ _).2.1]
      change 0 + n < c.tcpLimit
      omega

/-- The very next old flood step is rejected at admission. -/
example (c : Config) (data : DataModel) :
    ¬Interface.Enabled c (flood (fill (server data) c.serverLimit) c.tcpLimit)
      (.indication 0 ⟨0, 0, 255, .serialOnly 7⟩) := by
  apply full_not_enabled
  simp only [flood, List.length_append, List.length_replicate]
  omega

/-- This is the old unbounded claim with its queue bound set to the
configured capacity; the universal finite-run bound refutes it. -/
example (c : Config) (data : DataModel) :
    ¬∃ s, Steps c (initial data) s ∧ c.tcpLimit < s.tcp.length := by
  rintro ⟨s, hs, hlarge⟩
  have := tcp_bounded hs
  omega

/-- The old history fixture with even one closed record is unreachable. -/
example (c : Config) (data : DataModel) (x : Connection) (closed : x.isOpen = false) :
    ¬Steps c (initial data) { initial data with connections := [x] } := by
  intro hs
  have := live_bounded_history hs x (by simp)
  rw [closed] at this
  contradiction

/-- Opening then closing leaves no connection history, while the summary
prevents that local handle from being allocated again [TCP 4.2.1.1-2]. -/
example (c : Config) (data : DataModel) :
    Steps c (initial data) (close (server data) 0) ∧
      (close (server data) 0).connections = [] ∧
      ¬Interface.Enabled c (close (server data) 0) (.opened 0 0 502 1025 .server) := by
  refine ⟨(server_opened c data).tail ⟨_, _, .close _ _⟩, rfl, ?_⟩
  rintro ⟨o, t, h⟩
  cases h with
  | opened _ _ _ _ _ fresh => exact Nat.not_succ_le_zero _ fresh

/-- Arbitrarily many open/close cycles are still legal. Only the scalar
summary grows; every connection row is retired [TCP 4.2.1.1-2]. -/
theorem close_cycles (c : Config) (data : DataModel) :
    ∀ n, Steps c (initial data) { initial data with nextConnection := n } := by
  intro n
  induction n with
  | zero => exact .refl
  | succ n ih =>
    let openedState : State :=
      { initial data with
        nextConnection := n + 1
        connections := [⟨n, 0, 502, 1025, .server, true⟩] }
    have hop : Transition c { initial data with nextConnection := n }
        (.opened n 0 502 1025 .server) .none openedState :=
      .opened _ n 0 502 1025 .server (Nat.le_refl _) c.transport.listens.1
    have hc : close openedState n = { initial data with nextConnection := n + 1 } := by
      simp [close, openedState, initial]
    exact (ih.tail ⟨_, _, hop⟩).tail ⟨_, _, hc ▸ Transition.close openedState n⟩

#print axioms tcp_bounded
#print axioms live_bounded_history

end Spec.Capacity

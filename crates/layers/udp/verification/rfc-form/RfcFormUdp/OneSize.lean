import RfcFormUdp.SendQueues

/-! # Sockets of one size

When every socket has queues of `octets` octets and none is refitted, the sizes of the sockets say what one size for
the whole host says: a datagram is lost and a send is refused by `octets`, and a BIND finds no place when as many
ports are bound as there are sockets. This holds along the events of `RunStep`. The two calls that change the sockets,
`grow` and `refit`, are new with sockets of their own sizes: with one size for the host no such call was read. -/

set_option autoImplicit false

namespace Udp.Host

/-- `count` sockets, each of `octets` octets, one of them for every receive port. -/
structure OneSize (octets count : Nat) (q : Run) : Prop where
  size : q.sockets.OfSize octets
  count : q.sockets.length = count
  ports : q.host.ports.Nodup
  bound : ∀ p ∈ q.host.ports, ∃ s ∈ q.sockets, s.port = some p
  boots : ∀ p ∈ q.host.bootstrap, p ∈ q.host.ports

variable {Message : Type} {octets count : Nat} {q q' : Run}

theorem OneSize.start {facts : Facts} (size : facts.sockets.OfSize octets) :
    OneSize octets facts.sockets.length { host := { ports := [] }, sockets := facts.sockets } :=
  { size, count := rfl, ports := .nil, bound := (fun _ mem => by cases mem), boots := fun _ mem => by cases mem }

/-- Only a BIND and a close change the receive ports, and a permission goes to a receive port. -/
private theorem ports_stay {st st' : State} {e : Event Message} {r : Result Message} (step : Step st e r st')
    (no_bind : ∀ p, r ≠ .bind (.bound p)) (no_close : ∀ p, e ≠ .close p) :
    st'.ports = st.ports ∧ ∀ p ∈ st'.bootstrap, p ∈ st.bootstrap ∨ p ∈ st.ports := by
  have arrived (r : ArrivalResult) :
      (st.afterArrival r).ports = st.ports ∧ (st.afterArrival r).bootstrap = st.bootstrap := by
    cases r <;> exact ⟨rfl, rfl⟩
  cases e <;> cases r <;>
    first
    | grind [Step]
    | rename_i cap _; cases cap <;> grind [Step]
    | rename_i r; cases r <;> grind [Step]

/-- The sockets and the receive ports stay: so does what is said of them. -/
private theorem OneSize.of_ports (one : OneSize octets count q) (sockets : q'.sockets = q.sockets)
    (ports : q'.host.ports = q.host.ports)
    (boots : ∀ p ∈ q'.host.bootstrap, p ∈ q.host.bootstrap ∨ p ∈ q.host.ports) : OneSize octets count q' where
  size := sockets ▸ one.size
  count := sockets ▸ one.count
  ports := ports ▸ one.ports
  bound := by rw [ports, sockets]; exact one.bound
  boots p mem := ports ▸ (boots p mem).elim (one.boots p) id

theorem OneSize.step {e : Ev Message} (one : OneSize octets count q) (step : RunStep q e q') :
    OneSize octets count q' := by
  cases e with
  | step e r =>
    have at_ := runStep_step_iff.1 step
    by_cases closes : ∃ p, e = .close p
    · obtain ⟨p, rfl⟩ := closes
      cases r with
      | closed =>
        have host := at_.step
        have sockets := at_.sockets
        exact
          { size := sockets ▸ one.size.close p
            count := by rw [sockets]; exact (List.length_map ..).trans one.count
            ports := by rw [host]; exact one.ports.erase p
            bound := by
              rw [host, sockets]
              intro other mem
              obtain ⟨ne, mem⟩ := one.ports.mem_erase_iff.mp mem
              obtain ⟨s, there, is⟩ := one.bound other mem
              exact ⟨s, List.mem_map.mpr ⟨s, there, by simp [is, ne]⟩, is⟩
            boots := by
              rw [host]
              intro other mem
              obtain ⟨mem, ne⟩ := List.mem_filter.mp mem
              exact one.ports.mem_erase_iff.mpr ⟨by simpa using ne, one.boots other mem⟩ }
      | _ => cases at_.step
    · have stay := ports_stay at_.step at_.not_bound fun p is => closes ⟨p, is⟩
      refine one.of_ports (at_.sockets.trans ?_) stay.1 stay.2
      cases e <;> first | rfl | exact absurd ⟨_, rfl⟩ closes
  | bound h f d req places p slot =>
    have at_ := runStep_bound_iff.1 step
    obtain ⟨allowed, host⟩ := at_.step
    obtain ⟨s, there, unbound, -⟩ := at_.free
    exact
      { size := at_.sockets ▸ one.size.bind slot p
        count := by rw [at_.sockets]; exact (List.length_modify ..).trans one.count
        ports := by rw [host]; exact one.ports.cons allowed.2.2.1
        bound := by
          rw [host, at_.sockets]
          intro other mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨{ s with port := some other }, List.mem_of_getElem? (i := slot) (by
              simp [Sockets.bind, there]), rfl⟩
          · obtain ⟨old, held, is⟩ := one.bound other mem
            obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp held
            have ne : slot ≠ i := by rintro rfl; simp_all
            exact ⟨old, List.mem_of_getElem? (i := i) (by simp [Sockets.bind, ne, at_i]), is⟩
        boots := by rw [host]; exact fun other mem => List.mem_cons_of_mem _ (one.boots other mem) }
  | take =>
    have at_ := runStep_take_iff.1 step
    exact one.of_ports at_.sockets (by rw [at_.host]) (by rw [at_.host]; exact fun _ => .inl)
  | send =>
    have at_ := runStep_send_iff.1 step
    have stay := ports_stay at_.step nofun nofun
    exact one.of_ports at_.sockets stay.1 stay.2
  | failSend =>
    have at_ := runStep_failSend_iff.1 step
    have stay := ports_stay at_.step nofun nofun
    exact one.of_ports at_.sockets stay.1 stay.2
  | failEnded =>
    have at_ := runStep_failEnded_iff.1 step
    have stay := ports_stay at_.step nofun nofun
    exact one.of_ports at_.sockets stay.1 stay.2
  | takeError =>
    have at_ := runStep_takeError_iff.1 step
    exact one.of_ports at_.sockets (by rw [at_.host]) (by rw [at_.host]; exact fun _ => .inl)
  | deliverError =>
    have at_ := runStep_deliverError_iff.1 step
    have stay := ports_stay at_.step nofun nofun
    exact one.of_ports at_.sockets stay.1 stay.2
  | upperRefusal => exact (show q' = q from step) ▸ one

/-- An arrival is judged as with one receive buffer of `octets` octets for each port. -/
theorem OneSize.arrival_iff (one : OneSize octets count q) {ports : List ReceivePort}
    (held : ∀ p ∈ ports, p ∈ q.host.ports) (s : ReceiveSettings) (a : Arrival) (r : ArrivalResult) :
    ArrivalAllowed { q.host with ports } { s with receiveBuffer := q.sockets.receiveBuffer } a r ↔
      ArrivalAllowed { q.host with ports } { s with receiveBuffer := fun _ => some octets } a r := by
  refine exists_congr fun ctx => and_congr Iff.rfl ?_
  cases r with
  | lost p d =>
    refine and_congr_right fun _ => and_congr_right fun mem => and_congr_right fun _ => or_congr_right ?_
    simp only [ReceiveSettings.ExceedsBuffer, one.size.receiveBuffer (one.bound p (held p mem))]
  | _ => exact Iff.rfl

/-- So is a unicast taken while the host acquires its address. -/
theorem OneSize.acquired_iff (one : OneSize octets count q) (s : ReceiveSettings) (a : Arrival) (r : ArrivalResult) :
    AcquiredArrivalAllowed q.host { s with receiveBuffer := q.sockets.receiveBuffer } a r ↔
      AcquiredArrivalAllowed q.host { s with receiveBuffer := fun _ => some octets } a r :=
  and_congr_left fun _ => one.arrival_iff one.boots s a r

/-- A BIND has as many places as there are sockets. -/
theorem OneSize.places (one : OneSize octets count q) (memory : octets ≠ 0) : q.sockets.places = count :=
  (one.size.places memory).trans one.count

/-- A send is judged as with one queue of `octets` octets, as long as none waits. What waits is in the queue of one
socket, and that leaves the others their room. -/
theorem OneSize.send_iff (one : OneSize octets count q) (some_ : count ≠ 0) (holds : ∀ s ∈ q.sockets, s.datagrams ≠ 0)
    (idle : q.sending = []) (f : SendFacts) (req : SendRequest) (r : SendOutcome) :
    SendAllowed { f with sendQueues := some (q.sendQueues req) } req r ↔
      SendAllowed { f with sendQueues := some [{ datagrams := 1, octets }] } req r := by
  cases r with
  | sent => exact Iff.rfl
  | refused reason =>
    cases reason
    case bufferFull =>
      have alike : ∀ queue ∈ q.sendQueues req, queue.Full (queuedLen req) ↔ octets < queuedLen req := by
        intro queue among
        obtain ⟨_, s, at_, -, rfl⟩ := Run.mem_sendQueues.mp among
        have mem := List.mem_of_getElem? at_
        rw [SendQueue.full_iff_of_idle (by simp [idle]) (holds s mem), one.size s mem]
      obtain ⟨one_, among_⟩ := List.exists_mem_of_ne_nil _ (Run.sendQueues_ne_nil (req := req)
        (List.length_pos_iff.mp (one.count ▸ Nat.pos_of_ne_zero some_)))
      simp only [SendAllowed, RefusalAllowed, Option.some.injEq, exists_eq_left', List.forall_mem_singleton,
        SendQueue.full_iff_of_idle, ne_eq, one_ne_zero, not_false_eq_true]
      exact ⟨fun full => (alike _ among_).mp (full _ among_), fun short queue among => (alike _ among).mpr short⟩
    all_goals exact Iff.rfl

end Udp.Host

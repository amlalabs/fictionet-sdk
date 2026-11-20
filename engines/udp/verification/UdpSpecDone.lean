import ProtoBridge

/-! # UDP: the spec done checks

Spec-only facts about `UdpSpec` (the engine spec) and `Udp` (the protocol
spec); this file imports no translation. The translated Rust engine takes
every schedule of calls as a `UdpSpec.Run` (`UdpMachine.new_fixed_run`), so
each theorem here about runs holds of the Rust engine's runs.

1. Memory bound (`run_memory`, `run_sized`): from `Config.start`, for every
   list of actions, the binding table holds at most `socketCapacity`
   bindings, each binding's unread datagrams cost at most `receiveBuffer`
   and its unread reports number at most `reportCapacity`, bindings that are
   not bound hold nothing, and every diagnostic count is below 2^64. What a
   peer can make the engine hold is therefore at most
   `socketCapacity * (receiveBuffer / 8 + reportCapacity)` deliveries and one
   datagram named by a waiting Port Unreachable request, each no larger than
   the largest input IP handed up.
2. Refinement between specs (`run_refines_protocol`,
   `datagram_outcome_allowed`): every datagram the engine spec gives an
   application is a `Udp.Receive` acceptance of a datagram IP handed up,
   from a source neither UDP nor IP finds invalid (RFC 1122 4.1.3.6); every
   datagram it gives IP is a `Udp.Encodes` encoding; and every datagram from
   IP is accepted or discarded as `Udp.ReceiveRecommended` allows, an IPv6
   zero checksum logged under its own count, whatever views the host gives
   (`HostFed`).
3. Interface agreement, UDP's side (`ip_input_handled`, `command_handled`,
   `ip_output_shape`, `verdict_names_input`): every input IP or an
   application can give is taken by a transition when its slot is free, and
   otherwise stays with its giver; every output is one of the listed forms,
   with the facts the neighbor needs. Each datagram leaves exactly one
   verdict for IP. A send reaches IP only from an address the host has at
   that moment (`ToIp`): after a view that gives up an address, no datagram
   from it crosses to IP (RFC 2131 4.4.5).
4. No deadlock (`reachable_progress`, `refused_input_has_cause`): from every
   reachable state every action can be taken; three drains free the command
   and verdict slots; an input from IP is refused only while a verdict waits
   for IP or a binding's reports are full, and reading that binding frees
   them; reading a binding makes room for any datagram that fits
   `receiveBuffer` and for a report. No ICMP error is discarded for want of
   room (RFC 1122 4.1.3.3).
-/

namespace UdpSpec

/-! ## What no transition changes -/

theorem ipInput_fixed (s : State) (i : IpInput) :
    (ipInput s i).addresses = s.addresses ∧ (ipInput s i).ip = s.ip ∧
    (ipInput s i).bound = s.bound ∧ (ipInput s i).socketCapacity = s.socketCapacity ∧
    (ipInput s i).receiveBuffer = s.receiveBuffer ∧
    (ipInput s i).reportCapacity = s.reportCapacity ∧
    (ipInput s i).requireChecksum = s.requireChecksum ∧ (ipInput s i).pending = s.pending ∧
    (ipInput s i).answer = s.answer := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive, unreachable]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The settings are fixed. -/
theorem Transition.fixed {s s' : State} {a : Action} {o : Observation} (h : Transition s a o s') :
    s'.socketCapacity = s.socketCapacity ∧
    s'.receiveBuffer = s.receiveBuffer ∧ s'.reportCapacity = s.reportCapacity ∧
    s'.requireChecksum = s.requireChecksum := by
  cases h with
  | ipInput i =>
    obtain ⟨-, -, -, h3, h4, h5, h6, -, -⟩ := ipInput_fixed s i
    exact ⟨h3, h4, h5, h6⟩
  | drainUser b =>
    simp only [userOutput]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | drainIp =>
    simp only [ipOutput]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  | setHost v =>
    obtain ⟨-, -, -, -, h3, h4, h5, -, -, h6, -⟩ := setHost_keeps s v
    exact ⟨h3, h4, h5, h6⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

theorem Run.fixed {s s' : State} {acts : List Action} {obs : List Observation}
    (h : Run s acts obs s') :
    s'.socketCapacity = s.socketCapacity ∧
    s'.receiveBuffer = s.receiveBuffer ∧ s'.reportCapacity = s.reportCapacity ∧
    s'.requireChecksum = s.requireChecksum := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons t _ ih =>
    obtain ⟨a3, a4, a5, a6⟩ := t.fixed
    obtain ⟨b3, b4, b5, b6⟩ := ih
    exact ⟨b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-! ## The host's view

Only the host changes its addresses and IP's services, by a `setHost`
step. -/

/-- The host's view in a state. -/
def State.view (s : State) : HostView := ⟨s.addresses, s.ip⟩

/-- The host's view after an action: a new view replaces it; every other
action keeps it. -/
def Action.viewAfter (v : HostView) : Action → HostView
  | .setHost w => w
  | _ => v

theorem Transition.view {s s' : State} {a : Action} {o : Observation}
    (h : Transition s a o s') : s'.view = a.viewAfter s.view := by
  cases h with
  | ipInput i =>
    obtain ⟨h1, h2, -⟩ := ipInput_fixed s i
    simp [State.view, Action.viewAfter, h1, h2]
  | drainUser b =>
    simp only [userOutput]
    split <;> rfl
  | drainIp =>
    simp only [ipOutput]
    repeat' split
    all_goals rfl
  | setHost v =>
    obtain ⟨h1, h2, -⟩ := setHost_keeps s v
    simp [State.view, Action.viewAfter, h1, h2]
  | _ => rfl

/- IP's classification of invalid sources (RFC 1122 4.1.3.6, 3.2.1.3: the
cases only IP can recognize, `FromIp`), on a host with the given addresses. -/
variable (invalid : List Address → Address → Bool)

/-- What the host and IP promise along a list of actions, from a host with
view `v`: each datagram or ICMP error IP hands up is as the interface says
for the host's addresses at that time (`IpInput.FromIp`), IP's discard of
invalid sources included, and every new view the host gives is one the
engine may rely on (`IpBelow`). -/
def HostFed : HostView → List Action → Prop
  | _, [] => True
  | v, a :: rest => (∀ i, a = .ipStep (some i) → i.FromIp v.addresses (invalid v.addresses)) ∧
      (∀ w, a = .setHost w → IpBelow w.addresses w.services) ∧ HostFed (a.viewAfter v) rest

variable {invalid}

/-! ## 1. Memory bound -/

/-- A binding `lookup` finds is bound. -/
theorem lookup_mem {s : State} {a : Address} {p : Nat} {b : Binding}
    (h : lookup s a p = some b) : b ∈ s.bound := by
  unfold lookup at h
  split at h
  · next x hx =>
    cases h
    exact List.mem_of_find?_eq_some hx
  · exact List.mem_of_find?_eq_some h

/-- Everything the engine holds is within the settings: the binding table
within `socketCapacity`, each binding's unread datagrams within
`receiveBuffer` and its unread reports within `reportCapacity`, nothing for
an endpoint that is not bound, and every diagnostic count within 64 bits.
The answer, the request for IP and the datagram waiting for a Port
Unreachable request are one slot each (`State.answer`, `State.pending`,
`State.verdict`). -/
structure Bounded (s : State) : Prop where
  table : s.bound.length ≤ s.socketCapacity
  data : ∀ b, used s b ≤ s.receiveBuffer
  held : ∀ b, reports s b ≤ s.reportCapacity
  unbound : ∀ b, b ∉ s.bound → s.inbox b = []
  counts : ∀ r, s.drops r < 2 ^ 64

/-- A state with the same table, queues and settings is bounded too. -/
theorem Bounded.congr {s s' : State} (h : Bounded s) (hb : s'.bound = s.bound)
    (hc : s'.socketCapacity = s.socketCapacity) (hi : s'.inbox = s.inbox)
    (hr : s'.receiveBuffer = s.receiveBuffer) (hq : s'.reportCapacity = s.reportCapacity)
    (hd : ∀ r, s'.drops r < 2 ^ 64) : Bounded s' := by
  refine ⟨by rw [hb, hc]; exact h.table, fun b => ?_, fun b => ?_, fun b hn => ?_, hd⟩
  · have := h.data b
    unfold used at this ⊢
    rw [hi, hr]
    exact this
  · have := h.held b
    unfold reports at this ⊢
    rw [hi, hq]
    exact this
  · rw [hi]
    exact h.unbound b (by rw [← hb]; exact hn)

theorem Bounded.drop {s : State} (h : Bounded s) (r : DropReason) : Bounded (drop s r) :=
  h.congr rfl rfl rfl rfl rfl (fun x => by
    simp only [UdpSpec.drop]
    split
    · exact Nat.mod_lt _ (by decide)
    · exact h.counts x)

theorem used_enqueue_datagram (s : State) (k b : Binding) (r : Received) :
    used (enqueue s k (.datagram r)) b =
      if b = k then used s k + (r.payload.length + 8) else used s b := by
  by_cases hb : b = k
  · subst hb; simp [used, enqueue]
  · simp [used, enqueue, hb]

theorem reports_enqueue_datagram (s : State) (k b : Binding) (r : Received) :
    reports (enqueue s k (.datagram r)) b = reports s b := by
  by_cases hb : b = k
  · subst hb; simp [reports, enqueue]
  · simp [reports, enqueue, hb]

theorem used_enqueue_report (s : State) (k b : Binding) (e : IcmpReport) :
    used (enqueue s k (.icmpError e)) b = used s b := by
  by_cases hb : b = k
  · subst hb; simp [used, enqueue]
  · simp [used, enqueue, hb]

theorem reports_enqueue_report (s : State) (k b : Binding) (e : IcmpReport) :
    reports (enqueue s k (.icmpError e)) b = if b = k then reports s k + 1 else reports s b := by
  by_cases hb : b = k
  · subst hb; simp [reports, enqueue]
  · simp [reports, enqueue, hb]

theorem enqueue_unbound {s : State} (h : Bounded s) {k : Binding} (mem : k ∈ s.bound)
    (d : Delivery) (b : Binding) (hn : b ∉ (enqueue s k d).bound) : (enqueue s k d).inbox b = [] := by
  have hne : b ≠ k := fun e => hn (e ▸ mem)
  simp only [enqueue, hne, ite_false]
  exact h.unbound b hn

theorem Bounded.release {s : State} (h : Bounded s) : Bounded (release s) :=
  h.congr rfl rfl rfl rfl rfl h.counts

theorem Bounded.receive {s : State} (h : Bounded s) (p : Datagram) : Bounded (receive s p) := by
  unfold UdpSpec.receive
  split
  · exact (h.drop _).release
  · rename_i hd hv
    dsimp only
    split
    · rename_i k hk
      split
      · exact (h.drop _).release
      · rename_i room
        refine Bounded.release ?_
        refine ⟨h.table, fun b => ?_, fun b => ?_, enqueue_unbound h (lookup_mem hk) _, h.counts⟩
        · rw [used_enqueue_datagram]
          split
          · have : (enqueue s k (.datagram (received p hd))).receiveBuffer = s.receiveBuffer := rfl
            rw [this]
            omega
          · exact h.data b
        · rw [reports_enqueue_datagram]
          exact h.held b
    · unfold unreachable
      split
      · exact h.congr rfl rfl rfl rfl rfl h.counts
      · exact (h.drop _).release

/-- An ICMP error taken while there is room (`ipRoom`) keeps the bounds: the
binding it is for held fewer than `reportCapacity` reports. -/
theorem Bounded.receiveIcmp {s : State} (h : Bounded s) (e : IcmpError)
    (room : ipRoom s = true) : Bounded (receiveIcmp s e) := by
  unfold UdpSpec.receiveIcmp
  split
  · exact h.drop _
  · split
    · dsimp only
      split
      · rename_i k hk
        refine ⟨h.table, fun b => ?_, fun b => ?_, enqueue_unbound h (lookup_mem hk) _, h.counts⟩
        · rw [used_enqueue_report]
          exact h.data b
        · rw [reports_enqueue_report]
          split
          · show reports s k + 1 ≤ s.reportCapacity
            have := taken_input_has_room s room k (lookup_mem hk)
            omega
          · exact h.held b
      · exact h.drop _
    · exact h.drop _

theorem Bounded.unbind {s : State} (h : Bounded s) (b : Binding) : Bounded (unbind s b) := by
  refine ⟨Nat.le_trans (List.length_filter_le _ _) h.table, fun x => ?_, fun x => ?_,
    fun x hn => ?_, h.counts⟩
  · by_cases hx : x = b
    · simp [used, UdpSpec.unbind, hx]
    · have := h.data x
      simpa [used, UdpSpec.unbind, hx] using this
  · by_cases hx : x = b
    · simp [reports, UdpSpec.unbind, hx]
    · have := h.held x
      simpa [reports, UdpSpec.unbind, hx] using this
  · by_cases hx : x = b
    · simp [UdpSpec.unbind, hx]
    · have : x ∉ s.bound := fun mem => hn (by simp [UdpSpec.unbind, mem, hx])
      simpa [UdpSpec.unbind, hx] using h.unbound x this

theorem Bounded.bind {s : State} (h : Bounded s) (address : Option Address) (port : Word)
    (result : Except BindError Binding) (allowed : BindResult s address port result) :
    Bounded (bind s address port result) := by
  refine ⟨bind_keeps_capacity s address port result h.table allowed, h.data, h.held,
    fun b hn => ?_, h.counts⟩
  refine h.unbound b (fun mem => hn ?_)
  cases result with
  | error e => exact mem
  | ok k => simp [UdpSpec.bind, mem]

theorem Bounded.userOutput {s : State} (h : Bounded s) (b : Binding) :
    Bounded (userOutput s b).2 := by
  unfold UdpSpec.userOutput
  split
  · rename_i d rest hq
    refine ⟨h.table, fun x => ?_, fun x => ?_, fun x hn => ?_, h.counts⟩
    · by_cases hx : x = b
      · subst hx
        have := h.data x
        simp only [used, hq, List.map_cons, List.sum_cons] at this
        simp only [used, ite_true]
        omega
      · have := h.data x
        simpa [used, hx] using this
    · by_cases hx : x = b
      · subst hx
        have := h.held x
        simp only [reports, hq, List.map_cons, List.sum_cons] at this
        simp only [reports, ite_true]
        omega
      · have := h.held x
        simpa [reports, hx] using this
    · by_cases hx : x = b
      · subst hx
        have := h.unbound x hn
        rw [hq] at this
        cases this
      · simpa [hx] using h.unbound x hn
  · exact h

/-- Every transition keeps the bounds. -/
theorem Transition.bounded {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (h : Bounded s) : Bounded s' := by
  cases t with
  | ipEmpty => exact h
  | ipFull => exact h
  | ipInput i room =>
    cases i with
    | datagram p => exact h.receive p
    | icmp e => exact h.receiveIcmp e room
  | userEmpty => exact h
  | userFull => exact h
  | userBind address port result _ allowed => exact h.bind address port result allowed
  | userUnbind b => exact h.unbind b
  | userSend => exact h.congr rfl rfl rfl rfl rfl h.counts
  | userSource => exact h.congr rfl rfl rfl rfl rfl h.counts
  | userMaxSizes => exact h.congr rfl rfl rfl rfl rfl h.counts
  | userAdvise => exact h.congr rfl rfl rfl rfl rfl h.counts
  | drainUser b => exact h.userOutput b
  | drainAnswer => exact h.congr rfl rfl rfl rfl rfl h.counts
  | drainIp =>
    simp only [ipOutput]
    repeat' split
    all_goals exact h.congr rfl rfl rfl rfl rfl h.counts
  | setHost v =>
    obtain ⟨-, -, hb, hi, hc, hr, hq, -⟩ := setHost_keeps s v
    refine h.congr hb hc hi hr hq (fun r => ?_)
    unfold UdpSpec.setHost
    split
    · split
      · simp only [UdpSpec.drop]
        split
        · exact Nat.mod_lt _ (by decide)
        · exact h.counts r
      · exact h.counts r
    · exact h.counts r

theorem Run.bounded {s s' : State} {acts : List Action} {obs : List Observation}
    (run : Run s acts obs s') (h : Bounded s) : Bounded s' := by
  induction run with
  | nil => exact h
  | cons t _ ih => exact ih (t.bounded h)

/-- The start holds nothing. -/
theorem start_bounded (c : Config) (addresses : List Address) (ip : IpServices) :
    Bounded (c.start addresses ip) :=
  ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ => rfl,
    fun _ => Nat.two_pow_pos 64⟩

/-- A bounded binding holds at most `receiveBuffer / 8 + reportCapacity`
deliveries: a datagram costs at least its eight header octets (RFC 768
Fields), and every other delivery is a report. -/
theorem Bounded.inbox_length {s : State} (h : Bounded s) (b : Binding) :
    (s.inbox b).length ≤ s.receiveBuffer / 8 + s.reportCapacity := by
  have h1 := used_bounds_deliveries s b
  have h2 := h.data b
  have h3 := h.held b
  omega

theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (m : Nat) (h : ∀ x, f x ≤ m) :
    (l.map f).sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
    have := h a
    omega

/-- The deliveries held for the bound endpoints, table row by table row. -/
def deliveries (s : State) : Nat := (s.bound.map (fun b => (s.inbox b).length)).sum

/-- The budget octets of the datagrams held for the bound endpoints. -/
def heldOctets (s : State) : Nat := (s.bound.map (used s)).sum

theorem Bounded.deliveries_le {s : State} (h : Bounded s) :
    deliveries s ≤ s.socketCapacity * (s.receiveBuffer / 8 + s.reportCapacity) :=
  Nat.le_trans (sum_map_le _ _ _ h.inbox_length) (Nat.mul_le_mul_right _ h.table)

theorem Bounded.octets_le {s : State} (h : Bounded s) :
    heldOctets s ≤ s.socketCapacity * s.receiveBuffer :=
  Nat.le_trans (sum_map_le _ _ _ h.data) (Nat.mul_le_mul_right _ h.table)

/-- Memory bound. From the start, after any list of actions (any inputs from
IP, any commands, any drains), every piece of state is within the settings
the engine started with. -/
theorem run_memory (c : Config) (addresses : List Address) (ip : IpServices)
    {acts : List Action} {obs : List Observation} {t : State}
    (run : Run (c.start addresses ip) acts obs t) :
    t.bound.length ≤ c.socketCapacity ∧
    (∀ b, used t b ≤ c.receiveBuffer) ∧ (∀ b, reports t b ≤ c.reportCapacity) ∧
    (∀ b, (t.inbox b).length ≤ c.receiveBuffer / 8 + c.reportCapacity) ∧
    (∀ b, b ∉ t.bound → t.inbox b = []) ∧
    deliveries t ≤ c.socketCapacity * (c.receiveBuffer / 8 + c.reportCapacity) ∧
    heldOctets t ≤ c.socketCapacity * c.receiveBuffer ∧
    ∀ r, t.drops r < 2 ^ 64 := by
  have h := run.bounded (start_bounded c addresses ip)
  obtain ⟨hc, hb, hr, -⟩ := run.fixed
  have hc' : t.socketCapacity = c.socketCapacity := hc
  have hb' : t.receiveBuffer = c.receiveBuffer := hb
  have hr' : t.reportCapacity = c.reportCapacity := hr
  refine ⟨hc' ▸ h.table, fun b => hb' ▸ h.data b, fun b => hr' ▸ h.held b, fun b => ?_,
    h.unbound, ?_, ?_, h.counts⟩
  · have := h.inbox_length b
    rwa [hb', hr'] at this
  · have := h.deliveries_le
    rwa [hc', hb', hr'] at this
  · have := h.octets_le
    rwa [hc', hb'] at this

#print axioms run_memory

/-! ### The size of what is held

The counts above are in deliveries. A datagram's payload is charged to
`receiveBuffer`; its IP options and an ICMP report's quoted octets are not,
because RFC 1122 4.1.3.2 and 4.1.3.3 make UDP pass them up whole. Their size
is IP's: nothing the engine holds is larger than the input IP handed up. -/

/-- The octets of an input from IP. -/
def IpInput.octets : IpInput → Nat
  | .datagram p => p.bytes.length + p.options.length
  | .icmp e => e.options.length + e.originalHeader.length + e.quoted.length

/-- The octets of a delivery. -/
def Delivery.octets : Delivery → Nat
  | .datagram r => r.payload.length + r.options.length
  | .icmpError e =>
      e.error.options.length + e.error.originalHeader.length + e.error.quoted.length

/-- An action whose input from IP, if it has one, is at most `limit` octets. -/
def Action.Within (limit : Nat) : Action → Prop
  | .ipStep (some i) => i.octets ≤ limit
  | _ => True

/-- Every delivery held, and the datagram a waiting Port Unreachable request
names, is at most `limit` octets. -/
structure Sized (limit : Nat) (s : State) : Prop where
  inbox : ∀ b, ∀ d ∈ s.inbox b, d.octets ≤ limit
  verdict : ∀ p, s.verdict = some (.portUnreachable p) → p.bytes.length + p.options.length ≤ limit

theorem received_octets (p : Datagram) (h : Header) :
    (Delivery.datagram (received p h)).octets ≤ p.bytes.length + p.options.length := by
  simp only [Delivery.octets, received, List.length_drop, List.length_take]
  omega

theorem Sized.drop {limit : Nat} {s : State} (h : Sized limit s) (r : DropReason) :
    Sized limit (drop s r) := ⟨h.inbox, h.verdict⟩

theorem Sized.release {limit : Nat} {s : State} (h : Sized limit s) :
    Sized limit (release s) := ⟨h.inbox, fun q hq => by simp [UdpSpec.release] at hq⟩

theorem Sized.enqueue {limit : Nat} {s : State} (h : Sized limit s) (k : Binding) (d : Delivery)
    (hd : d.octets ≤ limit) : Sized limit (enqueue s k d) := by
  refine ⟨fun b x hx => ?_, h.verdict⟩
  by_cases hb : b = k
  · simp only [UdpSpec.enqueue, hb, ite_true, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h.inbox k x hx
    · exact hx ▸ hd
  · simp only [UdpSpec.enqueue, hb, ite_false] at hx
    exact h.inbox b x hx

theorem Sized.ipInput {limit : Nat} {s : State} (h : Sized limit s) (i : IpInput)
    (hi : i.octets ≤ limit) : Sized limit (ipInput s i) := by
  cases i with
  | datagram p =>
    simp only [UdpSpec.ipInput, receive]
    split
    · exact (h.drop _).release
    · rename_i hd hv
      split
      · split
        · exact (h.drop _).release
        · exact (h.enqueue _ _ (Nat.le_trans (received_octets p hd) hi)).release
      · unfold unreachable
        split
        · exact ⟨h.inbox, fun q hq => by cases hq; exact hi⟩
        · exact (h.drop _).release
  | icmp e =>
    simp only [UdpSpec.ipInput, receiveIcmp]
    split
    · exact h.drop _
    · split
      · split
        · exact h.enqueue _ _ hi
        · exact h.drop _
      · exact h.drop _

theorem Transition.sized {limit : Nat} {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (within : a.Within limit) (h : Sized limit s) : Sized limit s' := by
  cases t with
  | ipEmpty => exact h
  | ipFull => exact h
  | ipInput i => exact h.ipInput i within
  | userEmpty => exact h
  | userFull => exact h
  | userBind => exact ⟨h.inbox, h.verdict⟩
  | userUnbind b =>
    refine ⟨fun x d hd => ?_, h.verdict⟩
    by_cases hx : x = b
    · simp [unbind, hx] at hd
    · simp only [unbind, hx, ite_false] at hd
      exact h.inbox x d hd
  | userSend => exact ⟨h.inbox, h.verdict⟩
  | userSource => exact ⟨h.inbox, h.verdict⟩
  | userMaxSizes => exact ⟨h.inbox, h.verdict⟩
  | userAdvise => exact ⟨h.inbox, h.verdict⟩
  | drainUser b =>
    unfold userOutput
    split
    · rename_i d rest hq
      refine ⟨fun x y hy => ?_, h.verdict⟩
      by_cases hx : x = b
      · simp only [hx, ite_true] at hy
        exact h.inbox b y (by rw [hq]; exact List.mem_cons_of_mem _ hy)
      · simp only [hx, ite_false] at hy
        exact h.inbox x y hy
    · exact h
  | drainAnswer => exact ⟨h.inbox, h.verdict⟩
  | drainIp =>
    simp only [ipOutput]
    repeat' split
    all_goals first
      | exact h
      | exact ⟨h.inbox, h.verdict⟩
      | exact ⟨h.inbox, fun q hq => by cases hq⟩
  | setHost v =>
    obtain ⟨-, -, -, hi, -, -, -, -, -, -, -, hr, -⟩ := setHost_keeps s v
    exact ⟨hi ▸ h.inbox, hr ▸ h.verdict⟩

/-- Memory bound, sizes. From the start, if every input IP hands up is at
most `limit` octets, every delivery held and the datagram waiting for a Port
Unreachable report is at most `limit` octets. With `run_memory` this bounds
what a peer can make the engine hold by the settings and IP's largest
input. -/
theorem run_sized (limit : Nat) (c : Config) (addresses : List Address) (ip : IpServices) :
    ∀ {acts : List Action} {obs : List Observation} {t : State},
      Run (c.start addresses ip) acts obs t → (∀ a ∈ acts, a.Within limit) → Sized limit t := by
  have start : Sized limit (c.start addresses ip) :=
    ⟨fun _ _ hd => (by cases hd), fun _ hp => (by cases hp)⟩
  have go : ∀ {s t : State} {acts : List Action} {obs : List Observation},
      Run s acts obs t → Sized limit s → (∀ a ∈ acts, a.Within limit) → Sized limit t := by
    intro s t acts obs run
    induction run with
    | nil => exact fun h _ => h
    | cons step _ ih =>
      exact fun h within => ih (step.sized (within _ (List.mem_cons_self ..)) h)
        (fun a ha => within a (List.mem_cons_of_mem _ ha))
  intro acts obs t run within
  exact go run start within

#print axioms run_sized

/-! ## 2. Refinement: the engine spec does what the protocol spec allows -/

variable (invalid)

/-- `r` is the meaning the protocol spec gives a datagram IP handed up: an
acceptance `Udp.Receive` allows (RFC 768, RFC 8200 8.1, RFC 1122 4.1.3.4 to
4.1.3.6), on a host with these addresses and this receive setting. -/
def Carried (addresses : List Address) (refuse : Bool) (r : Received) : Prop :=
  ∃ p addrs, FromIp addresses (invalid addresses) p ∧
    UdpBridge.addrsOf p.source p.destination = some addrs ∧
    Udp.Receive (UdpBridge.recvCtx p refuse addrs addresses (invalid addresses)) (p.bytes.map toU)
      (.accept (UdpBridge.deliveredOf r addrs))

/-- The octets of `o` are an encoding `Udp.Encodes` allows, between its
source and destination (RFC 768, RFC 8200 8.1). -/
def Encoded (o : Outgoing) : Prop :=
  ∃ addrs off dg, UdpBridge.addrsOf o.source o.destination = some addrs ∧
    Udp.Encodes { addrs, checksumOff := off } dg (o.bytes.map toU)

/-- Every datagram waiting for an application, and the datagram waiting for
IP, are the protocol spec's: each waiting datagram is an acceptance for the
host's addresses when it arrived. -/
structure OnWire (refuse : Bool) (s : State) : Prop where
  inbox : ∀ b r, Delivery.datagram r ∈ s.inbox b → ∃ addresses, Carried invalid addresses refuse r
  pending : ∀ o, s.pending = some (.send o) → Encoded o

/-- What an observation shows is the protocol spec's: a datagram given to
an application is an allowed acceptance, a datagram given to IP an allowed
encoding. -/
def Observation.OnWire (refuse : Bool) : Observation → Prop
  | .delivery _ (some (.datagram r)) => ∃ addresses, Carried invalid addresses refuse r
  | .ip (some (.send o)) => Encoded o
  | _ => True

theorem ipOutput_inbox (s : State) : (ipOutput s).2.inbox = s.inbox := by
  simp only [ipOutput]
  repeat' split
  all_goals rfl

theorem ipOutput_addresses (s : State) : (ipOutput s).2.addresses = s.addresses := by
  simp only [ipOutput]
  repeat' split
  all_goals rfl

/-- A datagram IP is given was the one waiting. -/
theorem ipOutput_send (s : State) (o : Outgoing) (h : (ipOutput s).1 = some (.send o)) :
    s.pending = some (.send o) := by
  rcases hp : s.pending with _ | q <;> rcases hr : s.verdict with _ | v <;>
    cases ht : s.ipTurn <;> simp [ipOutput, hp, hr, ht] at h
  all_goals ((try cases q) <;> (try cases v) <;> simp_all [Request.output, Verdict.output])

variable {invalid}

/-- A verdict IP is given was the one waiting. -/
theorem ipOutput_verdict (s : State) (v : Verdict) (h : (ipOutput s).1 = some v.output) :
    s.verdict = some v := by
  rcases hp : s.pending with _ | q <;> rcases hr : s.verdict with _ | w <;>
    cases ht : s.ipTurn <;> simp [ipOutput, hp, hr, ht] at h
  all_goals ((try cases q) <;> (try cases v) <;> (try cases w) <;>
    simp_all [Request.output, Verdict.output])

theorem ipOutput_pending (s : State) :
    (ipOutput s).2.pending = none ∨ (ipOutput s).2.pending = s.pending := by
  rcases hp : s.pending with _ | q <;> rcases hr : s.verdict with _ | v <;>
    cases ht : s.ipTurn <;> simp [ipOutput, hp, hr, ht]

theorem ipOutput_keeps_verdict (s : State) :
    (ipOutput s).2.verdict = none ∨ (ipOutput s).2.verdict = s.verdict := by
  rcases hp : s.pending with _ | q <;> rcases hr : s.verdict with _ | v <;>
    cases ht : s.ipTurn <;> simp [ipOutput, hp, hr, ht]

/-- Every transition shows and keeps the protocol spec's datagrams, when
what IP hands up is as the interface says (`IpInput.FromIp`) and GET_SRCADDR
answers one of the host's addresses (`SourceSound`). -/
theorem Transition.onWire {refuse : Bool} {s s' : State} {a : Action}
    {o : Observation} (t : Transition s a o s') (sound : SourceSound s.ip s.addresses)
    (hreq : s.requireChecksum = refuse)
    (fromIp : ∀ i, a = .ipStep (some i) → i.FromIp s.addresses (invalid s.addresses))
    (h : OnWire invalid refuse s) :
    o.OnWire invalid refuse ∧ OnWire invalid refuse s' := by
  cases t with
  | ipEmpty => exact ⟨trivial, h⟩
  | ipFull => exact ⟨trivial, h⟩
  | ipInput i =>
    refine ⟨trivial, fun b r hr => ?_, fun o ho => ?_⟩
    · cases i with
      | datagram p =>
        have hf : FromIp s.addresses (invalid s.addresses) p := fromIp _ rfl
        have hr' : Delivery.datagram r ∈ (receive s p).inbox b := hr
        rcases receive_queues s p b with same | ⟨r', hacc, -, grown⟩
        · rw [same] at hr'
          exact h.inbox b r hr'
        · rw [grown, List.mem_append, List.mem_singleton] at hr'
          rcases hr' with old | new
          · exact h.inbox b r old
          · cases new
            rw [hreq] at hacc
            obtain ⟨addrs, ha, hrecv, -⟩ :=
              UdpBridge.accepts_allowed s.addresses (invalid s.addresses) refuse p _ hacc hf
            exact ⟨s.addresses, p, addrs, hf, ha, hrecv⟩
      | icmp e =>
        have hr' : Delivery.datagram r ∈ (receiveIcmp s e).inbox b := hr
        rcases receiveIcmp_queues s e b with same | ⟨rep, -, -, -, grown⟩
        · rw [same] at hr'
          exact h.inbox b r hr'
        · rw [grown, List.mem_append, List.mem_singleton] at hr'
          rcases hr' with old | new
          · exact h.inbox b r old
          · cases new
    · rw [(ipInput_fixed s i).2.2.2.2.2.2.2.1] at ho
      exact h.pending o ho
  | userEmpty => exact ⟨trivial, h⟩
  | userFull => exact ⟨trivial, h⟩
  | userBind => exact ⟨trivial, h.inbox, h.pending⟩
  | userUnbind b =>
    refine ⟨trivial, fun x r hr => ?_, h.pending⟩
    by_cases hx : x = b
    · simp [unbind, hx] at hr
    · simp only [unbind, hx, ite_false] at hr
      exact h.inbox x r hr
  | userSend c result _ allowed =>
    refine ⟨trivial, h.inbox, fun o ho => ?_⟩
    cases result with
    | error e => simp [send] at ho
    | ok x =>
      simp only [send, Option.some.injEq, Request.send.injEq] at ho
      subst ho
      obtain ⟨addrs, ha, henc⟩ := UdpBridge.send_encodes s sound c x allowed.symm
      exact ⟨addrs, _, _, ha, henc⟩
  | userSource => exact ⟨trivial, h.inbox, h.pending⟩
  | userMaxSizes => exact ⟨trivial, h.inbox, h.pending⟩
  | userAdvise a => exact ⟨trivial, h.inbox, fun o ho => by simp [advise] at ho⟩
  | drainUser b =>
    unfold userOutput
    split
    · rename_i d rest hq
      refine ⟨?_, fun x r hr => ?_, h.pending⟩
      · cases d with
        | datagram r =>
          show ∃ addresses, Carried invalid addresses refuse r
          exact h.inbox b r (by rw [hq]; exact List.mem_cons_self ..)
        | icmpError e => exact trivial
      · by_cases hx : x = b
        · simp only [hx, ite_true] at hr
          exact h.inbox b r (by rw [hq]; exact List.mem_cons_of_mem _ hr)
        · simp only [hx, ite_false] at hr
          exact h.inbox x r hr
    · exact ⟨trivial, h⟩
  | drainAnswer => exact ⟨trivial, h.inbox, h.pending⟩
  | drainIp =>
    refine ⟨?_, fun b r hr => h.inbox b r (by rw [← ipOutput_inbox s]; exact hr), fun o ho => ?_⟩
    · rcases hout : (ipOutput s).1 with _ | x
      · exact trivial
      · cases x with
        | send o => exact h.pending o (ipOutput_send s o hout)
        | advise a => exact trivial
        | portUnreachable p => exact trivial
        | release => exact trivial
    · rcases ipOutput_pending s with hn | hs
      · rw [hn] at ho
        cases ho
      · rw [hs] at ho
        exact h.pending o ho
  | setHost v =>
    obtain ⟨-, -, -, hi, -⟩ := setHost_keeps s v
    refine ⟨trivial, hi ▸ h.inbox, fun o ho => ?_⟩
    rw [setHost_pending] at ho
    rcases hp : s.pending with _ | r
    · rw [hp] at ho
      cases ho
    · rw [hp] at ho
      by_cases hw : r.withdrawn v = true
      · simp [hw] at ho
      · have hr : r = .send o := by simpa [hw] using ho
        subst hr
        exact h.pending o hp

theorem Run.onWire {refuse : Bool} {s t : State} {acts : List Action}
    {obs : List Observation} (run : Run s acts obs t) :
    SourceSound s.ip s.addresses → s.requireChecksum = refuse →
    HostFed invalid s.view acts → OnWire invalid refuse s →
    (∀ o ∈ obs, o.OnWire invalid refuse) ∧ OnWire invalid refuse t := by
  induction run with
  | nil => exact fun _ _ _ h => ⟨fun _ ho => (by cases ho), h⟩
  | @cons s₀ s₁ s₂ a o «as» os step _ ih =>
    intro hs hreq fed h
    obtain ⟨fromIp, views, fed'⟩ := fed
    obtain ⟨hobs, h'⟩ := step.onWire hs hreq fromIp h
    obtain ⟨-, -, -, f6⟩ := step.fixed
    have hv := step.view
    have hs' : SourceSound s₁.ip s₁.addresses := by
      cases a with
      | setHost w =>
        have e : s₁.view = w := hv
        have below := views w rfl
        rw [show s₁.ip = w.services from congrArg (·.services) e,
          show s₁.addresses = w.addresses from congrArg (·.addresses) e]
        exact below.sourceSound
      | _ =>
        have e : s₁.view = s₀.view := hv
        rw [show s₁.ip = s₀.ip from congrArg (·.services) e,
          show s₁.addresses = s₀.addresses from congrArg (·.addresses) e]
        exact hs
    obtain ⟨rest, final⟩ := ih hs' (f6.trans hreq) (by rw [hv]; exact fed') h'
    refine ⟨fun o ho => ?_, final⟩
    rcases List.mem_cons.mp ho with rfl | later
    · exact hobs
    · exact rest o later

/-- Check 2, runs. From the start, on a host whose IP layer is as the
interface says at every step, whatever views the host gives, every datagram
an application is given is a `Udp.Receive` acceptance of a datagram IP
handed up, and every datagram IP is given is a `Udp.Encodes` encoding. -/
theorem run_refines_protocol (c : Config) (addresses : List Address) (ip : IpServices)
    (below : IpBelow addresses ip) {acts : List Action} {obs : List Observation} {t : State}
    (run : Run (c.start addresses ip) acts obs t)
    (fed : HostFed invalid ⟨addresses, ip⟩ acts) :
    (∀ o ∈ obs, o.OnWire invalid c.requireChecksum) ∧ OnWire invalid c.requireChecksum t :=
  run.onWire below.sourceSound rfl fed
    ⟨fun _ _ hd => (by cases hd), fun _ hp => (by cases hp)⟩

/-! ### Runs on a fixed host view

The host may change its view (`setHost`). In a run where it never does,
every datagram an application is given is an acceptance for the host's
addresses from the start, not only for some addresses. -/

variable (invalid)

/-- Every datagram waiting for an application is an acceptance for
`addresses`, and the datagram waiting for IP is an allowed encoding. -/
structure OnWireAt (addresses : List Address) (refuse : Bool) (s : State) : Prop where
  inbox : ∀ b r, Delivery.datagram r ∈ s.inbox b → Carried invalid addresses refuse r
  pending : ∀ o, s.pending = some (.send o) → Encoded o

/-- What an observation shows is the protocol spec's for `addresses`: a
datagram given to an application is an allowed acceptance for those
addresses, a datagram given to IP an allowed encoding. -/
def Observation.OnWireAt (addresses : List Address) (refuse : Bool) : Observation → Prop
  | .delivery _ (some (.datagram r)) => Carried invalid addresses refuse r
  | .ip (some (.send o)) => Encoded o
  | _ => True

variable {invalid}

theorem OnWireAt.onWire {addresses : List Address} {refuse : Bool} {s : State}
    (h : OnWireAt invalid addresses refuse s) : OnWire invalid refuse s :=
  ⟨fun b r hr => ⟨addresses, h.inbox b r hr⟩, h.pending⟩

/-- Every transition from a state whose addresses are `addresses` shows and
keeps acceptances for `addresses`. -/
theorem Transition.onWireAt {addresses : List Address} {refuse : Bool} {s s' : State}
    {a : Action} {o : Observation} (t : Transition s a o s')
    (sound : SourceSound s.ip s.addresses) (hreq : s.requireChecksum = refuse)
    (here : s.addresses = addresses)
    (fromIp : ∀ i, a = .ipStep (some i) → i.FromIp s.addresses (invalid s.addresses))
    (h : OnWireAt invalid addresses refuse s) :
    o.OnWireAt invalid addresses refuse ∧ OnWireAt invalid addresses refuse s' := by
  obtain ⟨hobs, hnext⟩ := t.onWire sound hreq fromIp h.onWire
  cases t with
  | ipEmpty => exact ⟨trivial, h⟩
  | ipFull => exact ⟨trivial, h⟩
  | ipInput i =>
    refine ⟨trivial, fun b r hr => ?_, hnext.pending⟩
    cases i with
    | datagram p =>
      have hf : FromIp s.addresses (invalid s.addresses) p := fromIp _ rfl
      have hr' : Delivery.datagram r ∈ (receive s p).inbox b := hr
      rcases receive_queues s p b with same | ⟨r', hacc, -, grown⟩
      · rw [same] at hr'
        exact h.inbox b r hr'
      · rw [grown, List.mem_append, List.mem_singleton] at hr'
        rcases hr' with old | new
        · exact h.inbox b r old
        · cases new
          rw [hreq] at hacc
          obtain ⟨addrs, ha, hrecv, -⟩ :=
              UdpBridge.accepts_allowed s.addresses (invalid s.addresses) refuse p _ hacc hf
          rw [← here]
          exact ⟨p, addrs, hf, ha, hrecv⟩
    | icmp e =>
      have hr' : Delivery.datagram r ∈ (receiveIcmp s e).inbox b := hr
      rcases receiveIcmp_queues s e b with same | ⟨rep, -, -, -, grown⟩
      · rw [same] at hr'
        exact h.inbox b r hr'
      · rw [grown, List.mem_append, List.mem_singleton] at hr'
        rcases hr' with old | new
        · exact h.inbox b r old
        · cases new
  | userEmpty => exact ⟨trivial, h⟩
  | userFull => exact ⟨trivial, h⟩
  | userBind => exact ⟨trivial, h.inbox, hnext.pending⟩
  | userUnbind b =>
    refine ⟨trivial, fun x r hr => ?_, hnext.pending⟩
    by_cases hx : x = b
    · simp [unbind, hx] at hr
    · simp only [unbind, hx, ite_false] at hr
      exact h.inbox x r hr
  | userSend => exact ⟨trivial, h.inbox, hnext.pending⟩
  | userSource => exact ⟨trivial, h.inbox, hnext.pending⟩
  | userMaxSizes => exact ⟨trivial, h.inbox, hnext.pending⟩
  | userAdvise => exact ⟨trivial, h.inbox, hnext.pending⟩
  | drainUser b =>
    unfold userOutput
    split
    · rename_i d rest hq
      refine ⟨?_, fun x r hr => ?_, ?_⟩
      · cases d with
        | datagram r =>
          show Carried invalid addresses refuse r
          exact h.inbox b r (by rw [hq]; exact List.mem_cons_self ..)
        | icmpError e => exact trivial
      · by_cases hx : x = b
        · simp only [hx, ite_true] at hr
          exact h.inbox b r (by rw [hq]; exact List.mem_cons_of_mem _ hr)
        · simp only [hx, ite_false] at hr
          exact h.inbox x r hr
      · exact h.pending
    · exact ⟨trivial, h⟩
  | drainAnswer => exact ⟨trivial, h.inbox, hnext.pending⟩
  | drainIp =>
    refine ⟨?_, fun b r hr => h.inbox b r (by rw [← ipOutput_inbox s]; exact hr), hnext.pending⟩
    rcases hout : (ipOutput s).1 with _ | x
    · exact trivial
    · cases x with
      | send o => exact h.pending o (ipOutput_send s o hout)
      | advise a => exact trivial
      | portUnreachable p => exact trivial
      | release => exact trivial
  | setHost v =>
    obtain ⟨-, -, -, hi, -⟩ := setHost_keeps s v
    exact ⟨trivial, hi ▸ h.inbox, hnext.pending⟩

/-- A run in which every view the host gives keeps the addresses
`addresses` shows and keeps acceptances for `addresses`. -/
theorem Run.onWireAt {addresses : List Address} {refuse : Bool} {s t : State}
    {acts : List Action} {obs : List Observation} (run : Run s acts obs t) :
    s.addresses = addresses → SourceSound s.ip s.addresses → s.requireChecksum = refuse →
    HostFed invalid s.view acts → (∀ w, Action.setHost w ∈ acts → w.addresses = addresses) →
    OnWireAt invalid addresses refuse s →
    (∀ o ∈ obs, o.OnWireAt invalid addresses refuse) ∧ OnWireAt invalid addresses refuse t := by
  induction run with
  | nil => exact fun _ _ _ _ _ h => ⟨fun _ ho => (by cases ho), h⟩
  | @cons s₀ s₁ s₂ a o «as» os step _ ih =>
    intro here hs hreq fed fixed h
    obtain ⟨fromIp, views, fed'⟩ := fed
    obtain ⟨hobs, h'⟩ := step.onWireAt hs hreq here fromIp h
    obtain ⟨-, -, -, f6⟩ := step.fixed
    have hv := step.view
    have here' : s₁.addresses = addresses := by
      cases a with
      | setHost w =>
        have e : s₁.view = w := hv
        rw [show s₁.addresses = w.addresses from congrArg (·.addresses) e]
        exact fixed w List.mem_cons_self
      | _ =>
        have e : s₁.view = s₀.view := hv
        rw [show s₁.addresses = s₀.addresses from congrArg (·.addresses) e]
        exact here
    have hs' : SourceSound s₁.ip s₁.addresses := by
      cases a with
      | setHost w =>
        have e : s₁.view = w := hv
        have below := views w rfl
        rw [show s₁.ip = w.services from congrArg (·.services) e,
          show s₁.addresses = w.addresses from congrArg (·.addresses) e]
        exact below.sourceSound
      | _ =>
        have e : s₁.view = s₀.view := hv
        rw [show s₁.ip = s₀.ip from congrArg (·.services) e,
          show s₁.addresses = s₀.addresses from congrArg (·.addresses) e]
        exact hs
    obtain ⟨rest, final⟩ := ih here' hs' (f6.trans hreq) (by rw [hv]; exact fed')
      (fun w hw => fixed w (List.mem_cons_of_mem _ hw)) h'
    refine ⟨fun o ho => ?_, final⟩
    rcases List.mem_cons.mp ho with rfl | later
    · exact hobs
    · exact rest o later

/-- A list of actions in which the host never changes its view from `v`:
IP's inputs are as the interface says for `v`'s addresses, and every view
the host gives is `v`. Such a run is host-fed from `v`. -/
theorem hostFed_fixed (v : HostView) (below : IpBelow v.addresses v.services) :
    ∀ acts : List Action, (∀ i, Action.ipStep (some i) ∈ acts → i.FromIp v.addresses (invalid v.addresses)) →
      (∀ w, Action.setHost w ∈ acts → w = v) → HostFed invalid v acts
  | [], _, _ => trivial
  | a :: rest, fromIp, fixed => by
    have keep : a.viewAfter v = v := by
      cases a with
      | setHost w => exact fixed w List.mem_cons_self
      | _ => rfl
    refine ⟨fun i e => fromIp i (e ▸ List.mem_cons_self), fun w e => ?_, ?_⟩
    · rw [fixed w (e ▸ List.mem_cons_self)]
      exact below
    · rw [keep]
      exact hostFed_fixed v below rest (fun i hi => fromIp i (List.mem_cons_of_mem _ hi))
        (fun w hw => fixed w (List.mem_cons_of_mem _ hw))

/-- Check 2 on a fixed host. From the start, in a run where the host never
changes its view and IP's inputs are as the interface says for the host's
addresses, every datagram an application is given is a `Udp.Receive`
acceptance for exactly those addresses, and every datagram IP is given is a
`Udp.Encodes` encoding. -/
theorem run_refines_protocol_fixed (c : Config) (addresses : List Address) (ip : IpServices)
    (below : IpBelow addresses ip) {acts : List Action} {obs : List Observation} {t : State}
    (run : Run (c.start addresses ip) acts obs t)
    (fromIp : ∀ i, Action.ipStep (some i) ∈ acts → i.FromIp addresses (invalid addresses))
    (fixed : ∀ w, Action.setHost w ∈ acts → w = ⟨addresses, ip⟩) :
    (∀ o ∈ obs, o.OnWireAt invalid addresses c.requireChecksum) ∧
      OnWireAt invalid addresses c.requireChecksum t :=
  run.onWireAt rfl below.sourceSound rfl
    (hostFed_fixed ⟨addresses, ip⟩ below acts fromIp fixed)
    (fun w hw => by rw [fixed w hw])
    ⟨fun _ _ hd => (by cases hd), fun _ hp => (by cases hp)⟩

/-- Check 2, each input. A datagram from IP is discarded only for a reason
`Udp.Receive` allows, changing no queue and counted under the engine's
reason `d`, so that an IPv6 zero checksum is logged under its own count as
the RFCs recommend (`Udp.ReceiveRecommended`: RFC 8200 8.1, RFC 6936 section
4 items 8 and 9); or it is an allowed acceptance and at most the binding it
is for gets its meaning (the engine may still drop it for a full queue or
an absent port: RFC 1122 4.1.1 promises no delivery). The receive context's
source verdict is the whole of RFC 1122 4.1.3.6: UDP's test and IP's. -/
theorem datagram_outcome_allowed (addresses : List Address) (s : State) (p : Datagram)
    (family : sameFamily p.source p.destination = true)
    (hf : FromIp addresses (invalid addresses) p) :
    ∃ addrs, UdpBridge.addrsOf p.source p.destination = some addrs ∧
      ((∃ e d, validate s.requireChecksum p = .error d ∧
          Udp.ReceiveRecommended
            (UdpBridge.recvCtx p s.requireChecksum addrs addresses (invalid addresses))
            (p.bytes.map toU) (.reject e (UdpBridge.logged d) (UdpBridge.zeroLogged d)) ∧
          receive s p = release (drop s d)) ∨
       (∃ r, Accepts s.requireChecksum p r ∧
          Udp.ReceiveRecommended
            (UdpBridge.recvCtx p s.requireChecksum addrs addresses (invalid addresses))
            (p.bytes.map toU) (.accept (UdpBridge.deliveredOf r addrs)) ∧
          ∀ b, (receive s p).inbox b = s.inbox b ∨
            (receive s p).inbox b = s.inbox b ++ [.datagram r])) := by
  obtain ⟨addrs, ha, -⟩ := UdpBridge.addrsOf_some _ _ family
  refine ⟨addrs, ha, ?_⟩
  cases hv : validate s.requireChecksum p with
  | error e =>
    obtain ⟨re, hre⟩ := UdpBridge.validate_rejects s.requireChecksum p e hv addrs
      (addresses := addresses) (invalid := invalid addresses) ha
    exact Or.inl ⟨re, e, rfl, hre, by simp [receive, hv]⟩
  | ok h =>
    have hacc : Accepts s.requireChecksum p (received p h) := ⟨h, hv, rfl⟩
    obtain ⟨addrs', ha', hrecv⟩ :=
      UdpBridge.accepts_allowed addresses (invalid addresses) _ p _ hacc hf
    have same : addrs' = addrs := by
      rw [ha] at ha'
      exact (Option.some.inj ha').symm
    subst same
    refine Or.inr ⟨_, hacc, hrecv, fun b => ?_⟩
    rcases receive_queues s p b with same | ⟨r', ⟨h', hv', rfl⟩, -, grown⟩
    · exact Or.inl same
    · rw [hv] at hv'
      cases hv'
      exact Or.inr grown

#print axioms run_refines_protocol
#print axioms run_refines_protocol_fixed
#print axioms datagram_outcome_allowed

/-! ## 3. Interface agreement, UDP's side

Below is IP: it gives `IpInput`s and takes `IpOutput`s. Above are the
applications: they give `Command`s, take an `Answer` for each, and read
`Delivery`s from their bindings. Every case of every input type has a
transition, with no condition on the input; every output is one of the
forms below, with the facts the neighbor relies on. -/

/-- Every input from IP, of either kind and any content, is taken when no
verdict waits, and taking it is then the only thing the engine may do with
it. While a verdict waits the input stays with IP and nothing changes. -/
theorem ip_input_handled (s : State) (i : IpInput) :
    (∃ o s', Transition s (.ipStep (some i)) o s') ∧
    ∀ o s', Transition s (.ipStep (some i)) o s' →
      (ipRoom s = false → o = .stepped false ∧ s' = s) ∧
      (ipRoom s = true → o = .stepped true ∧ s' = ipInput s i) := by
  refine ⟨transition_total s _, fun o s' t => ?_⟩
  cases t with
  | ipFull _ busy => exact ⟨fun _ => ⟨rfl, rfl⟩, fun room => (by rw [busy] at room; cases room)⟩
  | ipInput _ room =>
    exact ⟨fun busy => (by rw [room] at busy; cases busy), fun _ => ⟨rfl, rfl⟩⟩

/-- The answer a command gets: its own kind, naming what the command named.
Unbinding has no answer. -/
def Answers : Command → Answer → Prop
  | .bind address port, .bound a p _ => a = address ∧ p = port
  | .send _, .sent _ => True
  | .sourceAddress remote tos, .source r t _ => r = remote ∧ t = tos
  | .maxSizes l remote tos, .maxSizes l' r t _ _ => l' = l ∧ r = remote ∧ t = tos
  | .advise a, .advised a' => a' = a
  | _, _ => False

/-- Every command, of every kind, is taken when the answer slot and the IP
slot are free, and then leaves the answer of its kind (unbinding leaves
none). When a slot is taken the command stays with its caller and nothing
changes. -/
theorem command_handled (s : State) (c : Command) :
    (∃ o s', Transition s (.userStep (some c)) o s') ∧
    ∀ o s', Transition s (.userStep (some c)) o s' →
      (userRoom s = false → o = .stepped false ∧ s' = s) ∧
      (userRoom s = true → o = .stepped true ∧
        ((∃ b, c = .unbind b ∧ s'.answer = none) ∨ ∃ x, s'.answer = some x ∧ Answers c x)) := by
  refine ⟨transition_total s _, fun o s' t => ?_⟩
  have none_of_room : userRoom s = true → s.answer = none := by
    intro room
    simp only [userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none] at room
    exact room.2
  cases t with
  | userFull _ busy => exact ⟨fun _ => ⟨rfl, rfl⟩, fun room => (by rw [busy] at room; cases room)⟩
  | userBind address port result room _ =>
    exact ⟨fun busy => (by rw [room] at busy; cases busy),
      fun _ => ⟨rfl, Or.inr ⟨_, rfl, rfl, rfl⟩⟩⟩
  | userUnbind b room =>
    exact ⟨fun busy => (by rw [room] at busy; cases busy),
      fun _ => ⟨rfl, Or.inl ⟨b, rfl, none_of_room room⟩⟩⟩
  | userSend c result room _ =>
    exact ⟨fun busy => (by rw [room] at busy; cases busy),
      fun _ => ⟨rfl, Or.inr ⟨_, rfl, trivial⟩⟩⟩
  | userSource remote tos room =>
    exact ⟨fun busy => (by rw [room] at busy; cases busy),
      fun _ => ⟨rfl, Or.inr ⟨_, rfl, rfl, rfl⟩⟩⟩
  | userMaxSizes l remote tos room =>
    exact ⟨fun busy => (by rw [room] at busy; cases busy),
      fun _ => ⟨rfl, Or.inr ⟨_, rfl, rfl, rfl, rfl⟩⟩⟩
  | userAdvise a room =>
    exact ⟨fun busy => (by rw [room] at busy; cases busy),
      fun _ => ⟨rfl, Or.inr ⟨_, rfl, rfl⟩⟩⟩

/-- What UDP gives IP, for IP to rely on.
* A datagram to send: from one of the host's addresses, of the
  destination's family (RFC 1122 4.1.3.6), eight header octets and the
  data, within the length field of its family with its options (RFC 791 3.1,
  RFC 8200 3).
* Delivery advice: as the application gave it.
* A Port Unreachable request: for a datagram IP handed up (`Seen`), which
  IP said may be answered and which was not to a broadcast or multicast
  address (RFC 1122 3.2.2). -/
def IpOutput.Sound (addresses : List Address) (Seen : Datagram → Prop) : IpOutput → Prop
  | .send o => o.source ∈ addresses ∧ sameFamily o.source o.destination = true ∧
      8 ≤ o.bytes.length ∧ o.bytes.length ≤ lengthLimit o.destination.isV4 o.options.length
  | .advise _ => True
  | .portUnreachable p => Seen p ∧ p.replyAllowed = true ∧ broadcastOrMulticast p = false
  | .release => True

/-- What waits for IP is what `IpOutput.Sound` says, for the host's
addresses now. -/
structure ForIp (Seen : Datagram → Prop) (s : State) : Prop where
  pending : ∀ o, s.pending = some (.send o) → IpOutput.Sound s.addresses Seen (.send o)
  verdict : ∀ p, s.verdict = some (.portUnreachable p) →
    IpOutput.Sound s.addresses Seen (.portUnreachable p)

theorem datagramFor_length (c : Send) (a : Address) :
    (datagramFor c a).length = c.payload.length + 8 := by
  simp [datagramFor, octets]

/-- A Port Unreachable request a datagram leaves is for that datagram, and
only when IP allowed a reply and the destination was not a broadcast or
multicast address. -/
theorem receive_port_unreachable (s : State) (p q : Datagram)
    (h : (receive s p).verdict = some (.portUnreachable q)) :
    q = p ∧ p.replyAllowed = true ∧ broadcastOrMulticast p = false := by
  unfold receive at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h <;> cases h
    · unfold unreachable at h
      split at h
      · rename_i cond
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
        exact ⟨rfl, cond.1.2, cond.2⟩
      · cases h

theorem Transition.forIp {Seen : Datagram → Prop} {s s' : State}
    {a : Action} {o : Observation} (t : Transition s a o s')
    (sound : SourceSound s.ip s.addresses)
    (seen : ∀ p, a = .ipStep (some (.datagram p)) → Seen p) (h : ForIp Seen s) :
    (∀ x, o = .ip (some x) → x.Sound s.addresses Seen) ∧ ForIp Seen s' := by
  cases t with
  | ipEmpty => exact ⟨fun _ e => (by cases e), h⟩
  | ipFull => exact ⟨fun _ e => (by cases e), h⟩
  | ipInput i =>
    have ha := (ipInput_fixed s i).1
    refine ⟨fun _ e => (by cases e), fun o ho => ?_, fun p hp => ?_⟩
    · rw [(ipInput_fixed s i).2.2.2.2.2.2.2.1] at ho
      rw [ha]
      exact h.pending o ho
    · cases i with
      | datagram q =>
        obtain ⟨rfl, allowed, single⟩ := receive_port_unreachable s q p hp
        exact ⟨seen _ rfl, allowed, single⟩
      | icmp e =>
        have hp' : (receiveIcmp s e).verdict = some (.portUnreachable p) := hp
        rw [receiveIcmp_verdict] at hp'
        rw [ha]
        exact h.verdict p hp'
  | userEmpty => exact ⟨fun _ e => (by cases e), h⟩
  | userFull => exact ⟨fun _ e => (by cases e), h⟩
  | userBind => exact ⟨fun _ e => (by cases e), h.pending, h.verdict⟩
  | userUnbind => exact ⟨fun _ e => (by cases e), h.pending, h.verdict⟩
  | userSend c result _ allowed =>
    refine ⟨fun _ e => (by cases e), fun o ho => ?_, h.verdict⟩
    cases result with
    | error e => simp [send] at ho
    | ok x =>
      simp only [send, Option.some.injEq, Request.send.injEq] at ho
      subst ho
      obtain ⟨mem, fam⟩ := send_source_local s c x sound allowed
      have fit := (sent_fits s c x allowed).1
      refine ⟨mem, fam, ?_, ?_⟩
      · show 8 ≤ (datagramFor c x).length
        rw [datagramFor_length]
        omega
      · show (datagramFor c x).length ≤ _
        rw [datagramFor_length]
        exact fit
  | userSource => exact ⟨fun _ e => (by cases e), h.pending, h.verdict⟩
  | userMaxSizes => exact ⟨fun _ e => (by cases e), h.pending, h.verdict⟩
  | userAdvise a => exact ⟨fun _ e => (by cases e), fun o ho => (by simp [advise] at ho), h.verdict⟩
  | drainUser b =>
    refine ⟨fun _ e => (by cases e), ?_⟩
    unfold userOutput
    split
    · exact ⟨h.pending, h.verdict⟩
    · exact h
  | drainAnswer => exact ⟨fun _ e => (by cases e), h.pending, h.verdict⟩
  | drainIp =>
    refine ⟨fun x e => ?_, fun o ho => ?_, fun p hp => ?_⟩
    · have hout : (ipOutput s).1 = some x := Observation.ip.inj e
      cases x with
      | send o => exact h.pending o (ipOutput_send s o hout)
      | advise a => exact trivial
      | portUnreachable p =>
        exact h.verdict p (ipOutput_verdict s (.portUnreachable p) hout)
      | release => exact trivial
    · rcases ipOutput_pending s with hn | hs
      · rw [hn] at ho
        cases ho
      · rw [hs] at ho
        rw [ipOutput_addresses]
        exact h.pending o ho
    · rcases ipOutput_keeps_verdict s with hn | hs
      · rw [hn] at hp
        cases hp
      · rw [hs] at hp
        rw [ipOutput_addresses]
        exact h.verdict p hp
  | setHost v =>
    obtain ⟨ha, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := setHost_keeps s v
    refine ⟨fun _ e => (by cases e), fun o ho => ?_, fun p hp => ?_⟩
    · rw [setHost_pending] at ho
      rcases hp : s.pending with _ | r
      · rw [hp] at ho
        cases ho
      · rw [hp] at ho
        by_cases hw : r.withdrawn v = true
        · simp [hw] at ho
        · have hr : r = .send o := by simpa [hw] using ho
          subst hr
          refine ⟨?_, (h.pending o hp).2⟩
          rw [ha]
          simpa [Request.withdrawn] using hw
    · rw [hr] at hp
      exact h.verdict p hp

/-- Everything a list of observations gives IP is sound for the host's
addresses at the time it is given, from a host with view `v`. -/
def ToIp (Seen : Datagram → Prop) : HostView → List Action → List Observation → Prop
  | v, a :: acts, o :: obs => (∀ x, o = .ip (some x) → x.Sound v.addresses Seen) ∧
      ToIp Seen (a.viewAfter v) acts obs
  | _, _, _ => True

/-- Check 3, to IP. From the start, whatever views the host gives,
everything UDP gives IP is as `IpOutput.Sound` says for the host's addresses
at that moment: a datagram to send is from one of the host's addresses then
and fits its length field, so a send from an address the host gave up
never reaches IP (RFC 2131 4.4.5), and a Port Unreachable request is for a
datagram IP handed up in this run and allowed an answer to. -/
theorem ip_output_shape (c : Config) (addresses : List Address) (ip : IpServices)
    (below : IpBelow addresses ip) :
    ∀ {acts : List Action} {obs : List Observation} {t : State},
      Run (c.start addresses ip) acts obs t → HostFed invalid ⟨addresses, ip⟩ acts →
      ToIp (fun p => Action.ipStep (some (.datagram p)) ∈ acts) ⟨addresses, ip⟩ acts obs := by
  have go : ∀ {s t : State} {acts : List Action} {obs : List Observation}
      (Seen : Datagram → Prop), Run s acts obs t →
      SourceSound s.ip s.addresses → HostFed invalid s.view acts →
      (∀ p, Action.ipStep (some (.datagram p)) ∈ acts → Seen p) → ForIp Seen s →
      ToIp Seen s.view acts obs := by
    intro s t acts obs Seen run
    induction run with
    | nil => exact fun _ _ _ _ => trivial
    | @cons s₀ s₁ s₂ a o «as» os step _ ih =>
      intro hs fed seen h
      obtain ⟨-, views, fed'⟩ := fed
      obtain ⟨hobs, h'⟩ := step.forIp hs
        (fun p e => seen p (e ▸ List.mem_cons_self ..)) h
      have hv := step.view
      have hs' : SourceSound s₁.ip s₁.addresses := by
        cases a with
        | setHost w =>
          have e : s₁.view = w := hv
          rw [show s₁.ip = w.services from congrArg (·.services) e,
            show s₁.addresses = w.addresses from congrArg (·.addresses) e]
          exact (views w rfl).sourceSound
        | _ =>
          have e : s₁.view = s₀.view := hv
          rw [show s₁.ip = s₀.ip from congrArg (·.services) e,
            show s₁.addresses = s₀.addresses from congrArg (·.addresses) e]
          exact hs
      refine ⟨hobs, ?_⟩
      rw [← hv]
      exact ih hs' (by rw [hv]; exact fed') (fun p hp => seen p (List.mem_cons_of_mem _ hp)) h'
  intro acts obs t run fed
  exact go _ run below.sourceSound fed (fun _ hp => hp)
    ⟨fun _ hp => (by cases hp), fun _ hp => (by cases hp)⟩

/-- Check 3, each datagram has its verdict. A datagram from IP followed by
two pulls of the output for IP shows its one verdict, a release or a Port
Unreachable request for that very datagram, and leaves none waiting. So IP
learns, right after each datagram it hands up, what UDP asks of it for that
datagram. -/
theorem verdict_names_input (s : State) (p : Datagram) :
    (ipOutput (ipOutput (receive s p)).2).2.verdict = none ∧
    ∃ v : Verdict, (v = .release ∨ v = .portUnreachable p) ∧
      ((ipOutput (receive s p)).1 = some v.output ∨
        (ipOutput (ipOutput (receive s p)).2).1 = some v.output) := by
  obtain ⟨v, hv, hvp⟩ : ∃ v, (receive s p).verdict = some v ∧
      (v = .release ∨ v = .portUnreachable p) := by
    rcases receive_verdict s p with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  refine ⟨?_, v, hvp, ?_⟩
  · rcases hp : (receive s p).pending with _ | x <;> cases ht : (receive s p).ipTurn <;>
      simp [ipOutput, hp, hv, ht]
  · rcases hp : (receive s p).pending with _ | x <;> cases ht : (receive s p).ipTurn <;>
      simp [ipOutput, hp, hv, ht]

#print axioms ip_input_handled
#print axioms command_handled
#print axioms ip_output_shape
#print axioms verdict_names_input

/-! ## 4. No deadlock -/

/-- Pulling the answer and pulling the output for IP twice empties the
answer slot and both IP slots: the next command, and the next input from
IP, are taken. -/
theorem drains_make_room (s : State) :
    ∃ obs t, Run s [.drainAnswer, .drainIp, .drainIp] obs t ∧ userRoom t = true ∧
      t.verdict = none ∧ t.inbox = s.inbox ∧ t.bound = s.bound := by
  refine ⟨_, _, .cons (.drainAnswer s) (.cons (.drainIp _) (.cons (.drainIp _) (.nil _))), ?_⟩
  simp only [answerOutput]
  generalize hs₀ : ({ s with answer := none } : State) = s₀
  have hans : s₀.answer = none := by rw [← hs₀]
  have hinb : s₀.inbox = s.inbox := by rw [← hs₀]
  have hbound : s₀.bound = s.bound := by rw [← hs₀]
  rcases hp : s₀.pending with _ | x <;> rcases hr : s₀.verdict with _ | r <;>
    cases ht : s₀.ipTurn <;>
    simp [ipOutput, userRoom, hp, hr, ht, hans, hinb, hbound]

/-- Reading everything a binding holds: one read per delivery, in arrival
order, leaves the binding empty and everything else of the receive path as
it was. -/
theorem drain_all (b : Binding) : ∀ (q : List Delivery) (s : State), s.inbox b = q →
    ∃ t, Run s (List.replicate q.length (.drainUser b))
        (q.map (fun d => Observation.delivery b (some d))) t ∧
      t.inbox b = [] ∧ t.bound = s.bound ∧ t.requireChecksum = s.requireChecksum ∧
      t.receiveBuffer = s.receiveBuffer ∧ t.reportCapacity = s.reportCapacity
  | [], s, hq => ⟨s, .nil s, hq, rfl, rfl, rfl, rfl⟩
  | d :: rest, s, hq => by
    have hu : userOutput s b =
        (some d, { s with inbox := fun x => if x = b then rest else s.inbox x }) := by
      simp [userOutput, hq]
    obtain ⟨t, hrun, h1, h2, h3, h4, h5⟩ := drain_all b rest
      { s with inbox := fun x => if x = b then rest else s.inbox x } (by simp)
    have step := Transition.drainUser s b
    rw [hu] at step
    exact ⟨t, .cons step hrun, h1, h2, h3, h4, h5⟩

/-- After a binding is read, a valid datagram for it that fits the receive
buffer at all is queued. -/
theorem read_then_datagram (s : State) (p : Datagram) (h : Header) (b : Binding)
    (valid : validate s.requireChecksum p = .ok h)
    (found : lookup s p.specificDestination h.dstPort = some b)
    (fits : (received p h).payload.length + 8 ≤ s.receiveBuffer) :
    ∃ t, Run s (List.replicate (s.inbox b).length (.drainUser b))
        ((s.inbox b).map (fun d => Observation.delivery b (some d))) t ∧
      receive t p = release (enqueue t b (.datagram (received p h))) := by
  obtain ⟨t, run, empty, hb, hc, hr, -⟩ := drain_all b (s.inbox b) s rfl
  refine ⟨t, run, bound_delivery t p h b (by rw [hc]; exact valid) ?_ ?_⟩
  · unfold lookup at found ⊢
    rw [hb]
    exact found
  · have : used t b = 0 := by simp [used, empty]
    rw [this, hr]
    omega

/-- After a binding is read, it holds no report, so with settings that allow
one report at all its reports are not full; and an ICMP error for it (not a
Source Quench) is queued. -/
theorem read_then_report (s : State) (e : IcmpError) (a b c d : Octet) (rest : List Octet)
    (k : Binding) (notQuench : sourceQuench e = false)
    (quoted : e.quoted = a :: b :: c :: d :: rest)
    (found : lookup s e.localAddress (word a b) = some k) (room : 0 < s.reportCapacity) :
    ∃ t, Run s (List.replicate (s.inbox k).length (.drainUser k))
        ((s.inbox k).map (fun x => Observation.delivery k (some x))) t ∧
      reports t k < t.reportCapacity ∧
      receiveIcmp t e = enqueue t k (.icmpError
        { error := e, localPort := word a b, remotePort := word c d }) := by
  obtain ⟨t, run, empty, hb, -, -, hq⟩ := drain_all k (s.inbox k) s rfl
  refine ⟨t, run, ?_, icmp_passed_up t e a b c d rest k notQuench quoted ?_⟩
  · have : reports t k = 0 := by simp [reports, empty]
    rw [this, hq]
    exact room
  · unfold lookup at found ⊢
    rw [hb]
    exact found

/-- No deadlock at the IP boundary: whenever an input from IP is refused, a
neighbor can free the room. Either a verdict waits, which IP takes
(`drainIp`), or a bound endpoint holds unread deliveries, which its
application reads (`drainUser`; `read_then_report`). -/
theorem refused_input_has_cause (s : State) (valid : 0 < s.reportCapacity)
    (refused : ipRoom s = false) :
    s.verdict.isSome = true ∨ ∃ b ∈ s.bound, s.inbox b ≠ [] := by
  cases verdict : s.verdict with
  | some v => exact Or.inl rfl
  | none =>
    right
    have full : reportsFull s = true := by simpa [ipRoom, verdict] using refused
    obtain ⟨b, bound, held⟩ := List.any_eq_true.mp full
    refine ⟨b, bound, fun empty => ?_⟩
    have : reports s b = 0 := by simp [reports, empty]
    have := of_decide_eq_true held
    omega

#print axioms refused_input_has_cause

/-- Check 4. From every state a run from the start reaches, with valid
settings:
* every action can be taken (the engine never refuses to step);
* pulling the answer and the output for IP twice frees the command and
  verdict slots, and then every command is consumed, and every input from
  IP is consumed unless some binding's reports are full;
* reading a binding makes room for any valid datagram for it that fits
  `receiveBuffer`, and leaves its reports not full, so an ICMP error report
  for it is queued (`refused_input_has_cause`: full reports are the only
  other cause of a refused input). -/
theorem reachable_progress (c : Config) (valid : c.Valid) (addresses : List Address)
    (ip : IpServices) {acts : List Action} {obs : List Observation} {t : State}
    (run : Run (c.start addresses ip) acts obs t) :
    (∀ a, ∃ o t', Transition t a o t') ∧
    (∃ obs' u, Run t [.drainAnswer, .drainIp, .drainIp] obs' u ∧
      (∀ i, (∃ o u', Transition u (.ipStep (some i)) o u') ∧
        (reportsFull u = false →
          ∀ o u', Transition u (.ipStep (some i)) o u' → o = .stepped true)) ∧
      ∀ cmd, (∃ o u', Transition u (.userStep (some cmd)) o u') ∧
        ∀ o u', Transition u (.userStep (some cmd)) o u' → o = .stepped true) ∧
    (∀ p h b, validate c.requireChecksum p = .ok h →
      lookup t p.specificDestination h.dstPort = some b →
      (received p h).payload.length + 8 ≤ c.receiveBuffer →
      ∃ u, Run t (List.replicate (t.inbox b).length (.drainUser b))
          ((t.inbox b).map (fun d => Observation.delivery b (some d))) u ∧
        receive u p = release (enqueue u b (.datagram (received p h)))) ∧
    (∀ e a b c' d rest k, sourceQuench e = false → e.quoted = a :: b :: c' :: d :: rest →
      lookup t e.localAddress (word a b) = some k →
      ∃ u, Run t (List.replicate (t.inbox k).length (.drainUser k))
          ((t.inbox k).map (fun x => Observation.delivery k (some x))) u ∧
        reports u k < u.reportCapacity ∧
        receiveIcmp u e = enqueue u k (.icmpError
          { error := e, localPort := word a b, remotePort := word c' d })) := by
  obtain ⟨-, hb, hq, hc⟩ := run.fixed
  have hb' : t.receiveBuffer = c.receiveBuffer := hb
  have hq' : t.reportCapacity = c.reportCapacity := hq
  have hc' : t.requireChecksum = c.requireChecksum := hc
  refine ⟨transition_total t, ?_,
    fun p h b ok found fits => ?_, fun e a b c' d rest k nq quoted found => ?_⟩
  · obtain ⟨obs', u, drained, room, free, -⟩ := drains_make_room t
    exact ⟨obs', u, drained, fun i => ⟨transition_total u _,
      fun notFull o u' step =>
        ((ip_input_handled u i).2 o u' step).2 (by simp [ipRoom, free, notFull]) |>.1⟩,
      fun cmd => ⟨transition_total u _,
      fun o u' step => ((command_handled u cmd).2 o u' step).2 room |>.1⟩⟩
  · exact read_then_datagram t p h b (by rw [hc']; exact ok) found (by rw [hb']; exact fits)
  · exact read_then_report t e a b c' d rest k nq quoted found (by rw [hq']; exact valid)

#print axioms reachable_progress

/-- Every execution of the three drains frees the command and verdict slots.
The result applies to an implementation's execution, not just an available
choice of spec transitions. -/
theorem Run.drains_room {s t : State} {obs : List Observation}
    (run : Run s [.drainAnswer, .drainIp, .drainIp] obs t) :
    userRoom t = true ∧ t.verdict = none := by
  cases run with
  | cons first rest =>
    cases first
    cases rest with
    | cons second rest =>
      cases second
      cases rest with
      | cons third rest =>
        cases third
        cases rest
        simp only [answerOutput]
        rcases hp : s.pending with _ | x <;> rcases hr : s.verdict with _ | r <;>
          cases ht : s.ipTurn <;> simp [ipOutput, userRoom]

#print axioms Run.drains_room

/-! ## 5. One verdict per datagram

IP keeps what it holds for each datagram it hands up until UDP's verdict on
it. Over every run from the start, the datagrams UDP took and the verdicts
it gave IP, with the one still waiting, pair up in order: each verdict is a
release or a Port Unreachable request for its own datagram, and every
datagram taken has exactly one. -/

/-- A verdict on datagram `p`: a release, or a Port Unreachable request for
`p` itself. -/
def VerdictFor (p : Datagram) (v : Verdict) : Prop := v = .release ∨ v = .portUnreachable p

/-- Datagrams and verdicts pair up in order, one verdict each. -/
def Matched : List Datagram → List Verdict → Prop
  | [], [] => True
  | p :: ps, v :: vs => VerdictFor p v ∧ Matched ps vs
  | _, _ => False

theorem Matched.append : ∀ {ps vs qs ws : List _}, Matched ps vs → Matched qs ws →
    Matched (ps ++ qs) (vs ++ ws)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hv, hm⟩, h => ⟨hv, Matched.append hm h⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

/-- The verdict an observation gives IP, if it gives one. -/
def Observation.verdictOut : Observation → Option Verdict
  | .ip (some (.portUnreachable p)) => some (.portUnreachable p)
  | .ip (some .release) => some .release
  | _ => none

/-- The datagram a step took from IP, if it took one. -/
def datagramIn : Action → Observation → Option Datagram
  | .ipStep (some (.datagram p)), .stepped true => some p
  | _, _ => none

/-- A pull of the output for IP either gives the waiting verdict and empties
the slot, or gives no verdict and leaves the slot as it was. -/
theorem ipOutput_verdictOut (s : State) :
    (∀ v, (Observation.ip (ipOutput s).1).verdictOut = some v →
      s.verdict = some v ∧ (ipOutput s).2.verdict = none) ∧
    ((Observation.ip (ipOutput s).1).verdictOut = none → (ipOutput s).2.verdict = s.verdict) := by
  rcases hp : s.pending with _ | (o | a) <;> rcases hr : s.verdict with _ | (p | _) <;>
    cases ht : s.ipTurn <;>
    simp [ipOutput, hp, hr, ht, Observation.verdictOut, Verdict.output, Request.output]

/-- Each step keeps the pairing: a datagram taken adds its verdict to the
slot, a pull moves the waiting verdict out, and nothing else touches it. -/
theorem Transition.matched {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') {ps : List Datagram} {vs : List Verdict}
    (h : Matched ps (vs ++ s.verdict.toList)) :
    Matched (ps ++ (datagramIn a o).toList)
      (vs ++ o.verdictOut.toList ++ s'.verdict.toList) := by
  cases t with
  | ipEmpty => simpa [datagramIn, Observation.verdictOut] using h
  | ipFull => simpa [datagramIn, Observation.verdictOut] using h
  | ipInput i room =>
    have free : s.verdict = none := by
      have both := room
      simp only [ipRoom, Bool.and_eq_true, Option.isNone_iff_eq_none] at both
      exact both.1
    rw [free] at h
    cases i with
    | datagram p =>
      have hv : ∃ v, (receive s p).verdict = some v ∧ VerdictFor p v := by
        rcases receive_verdict s p with e | e
        · exact ⟨_, e, Or.inl rfl⟩
        · exact ⟨_, e, Or.inr rfl⟩
      obtain ⟨v, hv, hvp⟩ := hv
      have : (UdpSpec.ipInput s (.datagram p)).verdict = some v := hv
      simp only [datagramIn, Option.toList_some, Observation.verdictOut, Option.toList_none,
        List.append_nil, this] at h ⊢
      exact Matched.append h ⟨hvp, trivial⟩
    | icmp e =>
      have : (UdpSpec.ipInput s (.icmp e)).verdict = none := by
        rw [show UdpSpec.ipInput s (.icmp e) = receiveIcmp s e from rfl, receiveIcmp_verdict, free]
      simpa [datagramIn, Observation.verdictOut, this] using h
  | drainIp =>
    obtain ⟨some_, none_⟩ := ipOutput_verdictOut s
    cases hout : (Observation.ip (ipOutput s).1).verdictOut with
    | none =>
      rw [none_ hout]
      simpa [datagramIn, hout] using h
    | some v =>
      obtain ⟨hs, hs'⟩ := some_ v hout
      rw [hs] at h
      simpa [datagramIn, hout, hs'] using h
  | drainUser b =>
    have : (userOutput s b).2.verdict = s.verdict := by
      unfold userOutput; split <;> rfl
    simpa [datagramIn, Observation.verdictOut, this] using h
  | setHost v =>
    have := (setHost_keeps s v).2.2.2.2.2.2.2.2.2.2.2.1
    simpa [datagramIn, Observation.verdictOut, this] using h
  | userEmpty => simpa [datagramIn, Observation.verdictOut] using h
  | userFull => simpa [datagramIn, Observation.verdictOut] using h
  | userBind => simpa [datagramIn, Observation.verdictOut, bind] using h
  | userUnbind => simpa [datagramIn, Observation.verdictOut, unbind] using h
  | userSend => simpa [datagramIn, Observation.verdictOut, send] using h
  | userSource => simpa [datagramIn, Observation.verdictOut, querySource] using h
  | userMaxSizes => simpa [datagramIn, Observation.verdictOut, queryMaxSizes] using h
  | userAdvise => simpa [datagramIn, Observation.verdictOut, advise] using h
  | drainAnswer => simpa [datagramIn, Observation.verdictOut, answerOutput] using h

theorem Run.matched {s t : State} {acts : List Action} {obs : List Observation}
    (run : Run s acts obs t) {ps : List Datagram} {vs : List Verdict}
    (h : Matched ps (vs ++ s.verdict.toList)) :
    Matched (ps ++ (List.zipWith datagramIn acts obs).filterMap id)
      (vs ++ obs.filterMap Observation.verdictOut ++ t.verdict.toList) := by
  induction run generalizing ps vs with
  | nil => simpa using h
  | cons step _ ih =>
    have := ih (step.matched h)
    simp only [List.zipWith_cons_cons, List.filterMap_cons, List.append_assoc] at this ⊢
    cases hd : datagramIn _ _ <;> cases hv : Observation.verdictOut _ <;>
      simp_all

/-- Check 3, one verdict per datagram. From the start, over every run, the
datagrams UDP took from IP and the verdicts it gave IP, followed by the one
still waiting, pair up in order: each datagram taken has exactly one
verdict, a release or a Port Unreachable request for that datagram. -/
theorem run_one_verdict_each (c : Config) (addresses : List Address) (ip : IpServices)
    {acts : List Action} {obs : List Observation} {t : State}
    (run : Run (c.start addresses ip) acts obs t) :
    Matched ((List.zipWith datagramIn acts obs).filterMap id)
      (obs.filterMap Observation.verdictOut ++ t.verdict.toList) := by
  have := run.matched (ps := []) (vs := []) (by simp [Config.start, initial, Matched])
  simpa using this

#print axioms Matched.append
#print axioms ipOutput_verdictOut
#print axioms Transition.matched
#print axioms Run.matched
#print axioms run_one_verdict_each

end UdpSpec

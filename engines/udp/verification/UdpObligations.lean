import UdpMachine
import UdpSpecDone
import UdpRank

/-! # The translated engine meets `UdpSpec.Obligations`

`rust N M` is the translated Rust engine `Udp<P, B, N, M>` presented as a
`UdpSpec.Engine`, and `rust_obligations` proves `UdpSpec.Obligations` for it,
for every table size `N` and every queue size `M` of at least one.

Each spec action is one call of the public Rust API on the translation
(`UdpMachine.run1`): `ipStep` and `userStep` are `SM::step` over a source
holding the one input (or none), `drainUser` is `read`, `drainAnswer` and
`drainIp` are the two `Source::next`s, and `setHost` is `set_ip` with the
host the view describes. The step's observation and next state
are what that call returned; nothing is computed from the spec.

The environment is fixed, not assumed:
* the caller's buffers are byte slices (`Buf`), read as they are;
* the engine's `Ip` value is the host itself, its addresses and IP services
  (`Host`, `ipI`), so its three calls answer what the spec's host answers.

What the implementation holds (`Obligations.hostsIp`, `takesIp`): a Rust
slice has at most `usize::MAX` octets and a size is a `usize`, so the engine
takes the actions whose octet strings are at most `Usize.max` long, on hosts
whose sizes are at most `Usize.max`. That covers `UdpSpec.ipOctets`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine UdpMachine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpClosed

/-! ## The spec's values as the engine's -/

def unoct (o : UdpSpec.Octet) : U8 := UScalar.ofNatCore o.val o.isLt

def unport (w : UdpSpec.Word) : U16 := UScalar.ofNatCore w.val w.isLt

@[simp] theorem octet_unoct (o : UdpSpec.Octet) : octet (unoct o) = o :=
  Fin.ext (by simp [octet, unoct])

@[simp] theorem port_unport (w : UdpSpec.Word) : port (unport w) = w :=
  Fin.ext (by simp [port, unport])

@[simp] theorem octet_comp_unoct : octet ∘ unoct = id := funext octet_unoct

@[simp] theorem port_comp_unport : port ∘ unport = id := funext port_unport

/-- The octets of a number written by `be` are the octets it was read from. -/
theorem octs_be : ∀ (k : Nat) (l : List UdpSpec.Octet), l.length = k → octs k (be l) = l
  | 0, l, h => by
    have : l = [] := List.length_eq_zero_iff.mp h
    subst this
    rfl
  | k + 1, l, h => by
    have hne : l ≠ [] := by
      intro e
      subst e
      simp at h
    obtain ⟨init, last, rfl⟩ : ∃ init last, l = init ++ [last] :=
      ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hi : init.length = k := by simpa using h
    have hl := last.isLt
    have h1 : (be init * 256 + last.val) / 256 = be init := by omega
    have h2 : oct (be init * 256 + last.val) = last := by
      apply Fin.ext
      simp only [oct]
      omega
    rw [be_append_one, octs, h1, h2, octs_be k init hi]

theorem be_lt (l : List UdpSpec.Octet) : be l < 256 ^ l.length := by
  have h := be_octs l.length (be l)
  rw [octs_be l.length l rfl] at h
  rw [h]
  exact Nat.mod_lt _ (by positivity)

def unaddr : UdpSpec.Address → Address
  | .v4 o _ => .V4 (UScalar.ofNatCore (be o % 2 ^ 32) (Nat.mod_lt _ (by decide)))
  | .v6 o _ => .V6 (UScalar.ofNatCore (be o % 2 ^ 128) (Nat.mod_lt _ (by decide)))

@[simp] theorem addr_unaddr (a : UdpSpec.Address) : addr (unaddr a) = a := by
  cases a with
  | v4 o h =>
    have hb := be_lt o
    rw [h] at hb
    simp only [unaddr, addr, UdpSpec.Address.v4.injEq, UScalar.ofNatCore_val_eq]
    rw [Nat.mod_eq_of_lt (by norm_num at hb ⊢; exact hb)]
    exact octs_be 4 o h
  | v6 o h =>
    have hb := be_lt o
    rw [h] at hb
    simp only [unaddr, addr, UdpSpec.Address.v6.injEq, UScalar.ofNatCore_val_eq]
    rw [Nat.mod_eq_of_lt (by norm_num at hb ⊢; exact hb)]
    exact octs_be 16 o h

@[simp] theorem addr_comp_unaddr : addr ∘ unaddr = id := funext addr_unaddr

def unbinding (b : UdpSpec.Binding) : Binding := ⟨b.address.map unaddr, unport b.port⟩

@[simp] theorem binding_unbinding (b : UdpSpec.Binding) : binding (unbinding b) = b := by
  cases b
  simp [binding, unbinding]

def unadvice (a : UdpSpec.Advice) : Advice :=
  ⟨a.positive, unaddr a.localAddress, unaddr a.remote, unoct a.tos⟩

@[simp] theorem advice_unadvice (a : UdpSpec.Advice) : advice (unadvice a) = a := by
  cases a
  simp [advice, unadvice]

/-! ## The caller's buffers: byte slices -/

/-- The caller's buffer type: a byte slice. -/
abbrev Buf := Slice U8

/-- What a buffer holds. -/
def bytesOf (b : Buf) : List UdpSpec.Octet := b.val.map octet

/-- `AsRef<[u8]>` for a byte slice gives the slice. -/
def asRef : core.convert.AsRef Buf (Slice U8) := { as_ref := fun b => ok b }

theorem asRef_law : AsRefLaw asRef bytesOf := fun b => ⟨b, rfl, rfl⟩

/-- An octet string as a buffer; the empty buffer when it is longer than a
slice can be. -/
def sliceOf (l : List UdpSpec.Octet) : Buf :=
  if h : l.length ≤ Usize.max then Slice.from (l.map unoct) (by simpa using h)
  else Slice.from [] (Nat.zero_le _)

theorem bytesOf_sliceOf (l : List UdpSpec.Octet) (h : l.length ≤ Usize.max) :
    bytesOf (sliceOf l) = l := by
  simp [bytesOf, sliceOf, h]

/-! ## The host: the engine's `Ip` value -/

/-- The host the engine runs on: its unicast addresses and IP's calls. -/
structure Host where
  addresses : List UdpSpec.Address
  services : UdpSpec.IpServices

/-- A size as a `usize`; zero when it is larger than one can be. -/
def usz (n : Nat) : Usize :=
  if h : n ≤ Usize.max then
    UScalar.ofNatCore n (by
      have := Usize.max_succ_eq_pow
      show n < 2 ^ System.Platform.numBits
      omega)
  else 0#usize

theorem usz_val (n : Nat) (h : n ≤ Usize.max) : (usz n).val = n := by
  simp [usz, h]

/-- The shared IP calls, answered by the host. UDP never asks about broadcasts. -/
def ipI : Ip Host where
  is_local h a := ok (decide (addr a ∈ h.addresses))
  source h r t := ok ((h.services.source (addr r) (octet t)).map unaddr)
  max_sizes h l r t :=
    ok (usz (h.services.maxSizes (addr l) (addr r) (octet t)).1,
      usz (h.services.maxSizes (addr l) (addr r) (octet t)).2)
  directed_broadcast _ _ := ok false

theorem ip_law (h : Host) (within : h.services.Within Usize.max) :
    IpLaw ipI h h.addresses h.services := by
  refine ⟨fun a => rfl, fun r t => ⟨_, rfl, by simp⟩, fun l r t => ⟨_, _, rfl, ?_⟩⟩
  obtain ⟨h1, h2⟩ := within (addr l) (addr r) (octet t)
  rw [usz_val _ h1, usz_val _ h2]

/-! ## Inputs -/

def unDatagram (p : UdpSpec.Datagram) : Datagram Buf :=
  { source := unaddr p.source, destination := unaddr p.destination,
    specific_destination := unaddr p.specificDestination, bytes := sliceOf p.bytes,
    options := sliceOf p.options, tos := unoct p.tos, reply_allowed := p.replyAllowed,
    directed_broadcast := p.directedBroadcast }

def unIcmp (e : UdpSpec.IcmpError) : IcmpError Buf :=
  { sender := unaddr e.sender, destination := unaddr e.destination,
    options := sliceOf e.options, kind := unoct e.type, code := unoct e.code,
    rest := Array.make 4#usize (e.rest.map unoct) (by simp [e.rest_four]),
    original_header := sliceOf e.originalHeader, local_address := unaddr e.localAddress,
    remote := unaddr e.remote, quoted := sliceOf e.quoted }

def unIpInput : UdpSpec.IpInput → IpInput Buf
  | .datagram p => .Datagram (unDatagram p)
  | .icmp e => .Icmp (unIcmp e)

def unSend (c : UdpSpec.Send) : Send Buf :=
  { binding := unbinding c.binding, source := c.source.map unaddr,
    destination := unaddr c.destination, destination_port := unport c.destinationPort,
    payload := sliceOf c.payload, options := sliceOf c.options, ttl := c.ttl.map unoct,
    tos := c.tos.map unoct, dont_fragment := c.dontFragment,
    checksum := c.checksum }

def unCommand : UdpSpec.Command → Command Buf
  | .bind a p => .Bind (a.map unaddr) (unport p)
  | .unbind b => .Unbind (unbinding b)
  | .send c => .Send (unSend c)
  | .sourceAddress r t => .SourceAddress (unaddr r) (unoct t)
  | .maxSizes l r t => .MaxSizes (unaddr l) (unaddr r) (unoct t)
  | .advise a => .Advise (unadvice a)

theorem ipInputOf_un (i : UdpSpec.IpInput)
    (h : UdpSpec.Action.Carries Usize.max (.ipStep (some i))) :
    UdpIpSteps.ipInputOf bytesOf (unIpInput i) = i := by
  cases i with
  | datagram p =>
    obtain ⟨h1, h2⟩ := h
    cases p
    simp [UdpIpSteps.ipInputOf, unIpInput, datagram, unDatagram, bytesOf_sliceOf _ h1,
      bytesOf_sliceOf _ h2]
  | icmp e =>
    obtain ⟨h1, h2, h3⟩ := h
    cases e
    simp [UdpIpSteps.ipInputOf, unIpInput, icmpError, unIcmp, bytesOf_sliceOf _ h1,
      bytesOf_sliceOf _ h2, bytesOf_sliceOf _ h3]

theorem commandOf_un (c : UdpSpec.Command)
    (h : UdpSpec.Action.Carries Usize.max (.userStep (some c))) :
    UdpCommands.commandOf bytesOf (unCommand c) = c := by
  cases c with
  | bind a p => simp [UdpCommands.commandOf, unCommand]
  | unbind b => simp [UdpCommands.commandOf, unCommand]
  | send c =>
    obtain ⟨h1, h2⟩ := h
    cases c
    simp [UdpCommands.commandOf, unCommand, sendOf, unSend, bytesOf_sliceOf _ h1,
      bytesOf_sliceOf _ h2]
  | sourceAddress r t => simp [UdpCommands.commandOf, unCommand]
  | maxSizes l r t => simp [UdpCommands.commandOf, unCommand]
  | advise a => simp [UdpCommands.commandOf, unCommand]

/-! ## One action, one call of the Rust API -/

/-- A source holding at most one input: `next` gives it and leaves none;
`front` shows it and `discard` leaves none, as `next` does. It has no octets
beside its input. -/
def once (T : Type) : fictionet_core.Source (Option T) T where
  next o := ok (o, none)
  ready _ := ok (Slice.from [] (Nat.zero_le _))
  skip o _ := ok o
  front o := ok o
  discard _ := ok none
  octets _ := ok (Slice.from [] (Nat.zero_le _), Slice.from [] (Nat.zero_le _))

theorem once_ordered :
    UdpIpSteps.Ordered (once (IpInput Buf)) (fun o => o.toList) (fun _ => True) := by
  intro i _
  refine ⟨none, trivial, ?_, ?_⟩ <;> cases i <;> rfl

/-- The time given to a step. The engine keeps no clock. -/
def now0 : fictionet_core.Time := (0#u64 : U64)

/-- The call of the Rust API an action is. -/
def callOf : UdpSpec.Action → Call Host Buf
  | .ipStep i => .ip
      { I := Option (IpInput Buf), src := once _, held := fun o => o.toList,
        valid := fun _ => True, ordered := once_ordered, start := i.map unIpInput,
        start_valid := trivial, now := now0 }
  | .userStep c => .user
      { J := Option (Command Buf), src := once _, start := c.map unCommand,
        input := c.map unCommand, after := none, next_eq := rfl, now := now0 }
  | .drainUser b => .read (unbinding b)
  | .drainAnswer => .answer
  | .drainIp => .out
  | .setHost v => .host ⟨v.addresses, v.services⟩ v

/-- A call takes exactly its action, read back as the spec's. (A step on no
input from IP takes none.) -/
theorem actionsOf_callOf (a : UdpSpec.Action) (h : a.Carries Usize.max)
    (some : a ≠ .ipStep none) : actionsOf bytesOf (callOf a) = [a] := by
  cases a with
  | ipStep i =>
    cases i with
    | none => exact absurd rfl some
    | some i =>
      simp [actionsOf, callOf, UdpIpSteps.actions, ipInputOf_un i h]
  | userStep c =>
    cases c with
    | none => rfl
    | some c => simp [actionsOf, callOf, commandOf_un c h]
  | drainUser b => simp [actionsOf, callOf]
  | drainAnswer => rfl
  | drainIp => rfl
  | setHost v => rfl

/-! ## The engine -/

variable {N M : Usize}

/-- The Rust `Config` for the spec's settings. -/
def configOf (c : UdpSpec.Config) : Config :=
  { receive_buffer := usz c.receiveBuffer, report_capacity := usz c.reportCapacity,
    ephemeral_low := unport c.ephemeralPorts.low, ephemeral_high := unport c.ephemeralPorts.high,
    report_unreachable := c.reportUnreachable, require_checksum := c.requireChecksum }

/-- The settings the engine's storage holds: the table has `N` rows, a
binding's queue has `M`, and the datagram budget is a `usize`. -/
def Admits (N M : Usize) (c : UdpSpec.Config) : Prop :=
  c.socketCapacity = N.val ∧ c.receiveBuffer / 8 + c.reportCapacity ≤ M.val ∧
    c.receiveBuffer ≤ Usize.max

/-- The seed of the stream `start` gives `Udp::new`. The spec's start takes
no entropy, and every seed starts the same spec state: the port key and
`next_ephemeral` are not part of it. -/
def seed : Array U8 32#usize := Array.repeat 32#usize 0#u8

open Classical in
/-- `Udp::new` on the host, for settings and a host the engine holds, with
the ChaCha20 stream of `seed`. -/
noncomputable def start (c : UdpSpec.Config) (addresses : List UdpSpec.Address)
    (ip : UdpSpec.IpServices) : Option (Udp Host Buf N M) :=
  if c.Valid ∧ Admits N M c ∧ ip.Within Usize.max then
    match (do
        let m ← fictionet_core.entropy.StreamChaCha20.new seed
        Udp.new N M ipI asRef (configOf c) ⟨addresses, ip⟩ m).match with
    | .ok (some s, _) => some s
    | _ => none
  else none

/-- One action: the call it is, run on the translated engine. The
observation and the next state are the call's. (A call that did not return
would leave the state as it was; `step_good` proves every call returns.) -/
def step (st : Udp Host Buf N M) (a : UdpSpec.Action) :
    UdpSpec.Observation × Udp Host Buf N M :=
  match (run1 bytesOf ipI asRef st (callOf a)).match with
  | .ok (s', os) => (os.headD (.stepped false), s')
  | _ => (.stepped false, st)

/-- The spec state an engine state is: the one canonical state `Rel`
relates it to, on the host the engine holds. -/
noncomputable def view (st : Udp Host Buf N M) : UdpSpec.State :=
  fixedView bytesOf st.ip.addresses st.ip.services st

/-- The translated Rust engine as the spec's `Engine`. -/
noncomputable def rust (N M : Usize) : UdpSpec.Engine (Udp Host Buf N M) where
  start := start
  step := step
  view := view
  admits := Admits N M
  hosts ip := ip.Within Usize.max
  takes a := a.Carries Usize.max

/-! ## The invariant -/

/-- The engine state is the spec state `a`, on its own host. -/
structure Good (st : Udp Host Buf N M) (a : UdpSpec.State) : Prop where
  rel : Rel bytesOf st a
  addresses : a.addresses = st.ip.addresses
  services : a.ip = st.ip.services
  ordered : UdpSpec.orderedBindings a.bound = a.bound
  within : st.ip.services.Within Usize.max

theorem Good.view {st : Udp Host Buf N M} {a : UdpSpec.State} (g : Good st a) :
    view st = a := by
  unfold UdpClosed.view
  rw [← g.addresses, ← g.services]
  exact fixedView_eq bytesOf st a g.rel g.ordered

theorem Good.law {st : Udp Host Buf N M} {a : UdpSpec.State} (g : Good st a) :
    IpLaw ipI st.ip a.addresses a.ip := by
  rw [g.addresses, g.services]
  exact ip_law st.ip g.within

/-- Every action the engine takes returns from its call, as a spec
transition from the state the engine is in, to the state it is in after. -/
theorem step_good {st : Udp Host Buf N M} {a : UdpSpec.State} (g : Good st a)
    (act : UdpSpec.Action) (taken : act.Carries Usize.max) :
    ∃ a', UdpSpec.Transition a act (step st act).1 a' ∧ Good (step st act).2 a' := by
  have lawful : (callOf act).Lawful ipI := by
    cases act with
    | setHost v => exact ip_law ⟨v.addresses, v.services⟩ taken
    | _ => trivial
  obtain ⟨s', os, a', hcall, hrel, hsip, hip, hrun⟩ :=
    run1_refines bytesOf ipI asRef asRef_law st a g.rel g.law (callOf act) lawful
  have hstep : step st act = (os.headD (.stepped false), s') := by
    simp [step, hcall]
  rw [hstep]
  have kept : ∀ x : UdpSpec.Action, (∀ v, x ≠ .setHost v) → (callOf x).ipAfter st.ip = st.ip := by
    intro x hx
    cases x with
    | setHost v => exact absurd rfl (hx v)
    | _ => rfl
  have good : ∀ a'', s'.ip = st.ip → a''.addresses = a.addresses → a''.ip = a.ip →
      UdpSpec.orderedBindings a''.bound = a''.bound → Rel bytesOf s' a'' → Good s' a'' :=
    fun a'' hs h1 h2 h3 h4 =>
      ⟨h4, by rw [h1, hs]; exact g.addresses, by rw [h2, hs]; exact g.services, h3,
        by rw [hs]; exact g.within⟩
  by_cases hnone : act = .ipStep none
  · subst hnone
    have empty : actionsOf bytesOf (callOf (.ipStep none)) = [] := rfl
    rw [empty] at hrun
    cases hrun
    exact ⟨a, .ipEmpty a, good a hsip rfl rfl g.ordered hrel⟩
  · rw [actionsOf_callOf act taken hnone] at hrun
    cases hrun with
    | cons t rest =>
      cases rest
      refine ⟨a', t, ?_⟩
      by_cases hh : ∃ v, act = .setHost v
      · obtain ⟨v, rfl⟩ := hh
        have hs : s'.ip = ⟨v.addresses, v.services⟩ := hsip
        have hv : a'.view = v := t.view
        exact ⟨hrel, by rw [hs]; exact congrArg (·.addresses) hv,
          by rw [hs]; exact congrArg (·.services) hv, t.ordered g.ordered, by rw [hs]; exact taken⟩
      · have keeps : ∀ v, act ≠ .setHost v := fun v e => hh ⟨v, e⟩
        obtain ⟨h1, h2⟩ := Transition.env t keeps
        exact good a' (hsip.trans (kept act keeps)) h1 h2 (t.ordered g.ordered) hrel

theorem range_ext (r r' : UdpSpec.PortRange) (low : r.low = r'.low) (high : r.high = r'.high) :
    r = r' := by
  cases r
  cases r'
  simp only at low high
  subst low high
  rfl

/-- `Udp::new` starts exactly on the settings and hosts the engine holds,
in the spec's start. -/
theorem start_good (c : UdpSpec.Config) (addresses : List UdpSpec.Address)
    (ip : UdpSpec.IpServices) (valid : c.Valid) (admits : Admits N M c)
    (within : ip.Within Usize.max) :
    ∃ st : Udp Host Buf N M, start c addresses ip = some st ∧
      Good st (c.start addresses ip) := by
  obtain ⟨table, queue, buffer⟩ := admits
  have hM : M.val ≤ Usize.max := by scalar_tac
  have hreports : c.reportCapacity ≤ Usize.max := by omega
  have ok : UdpInitial.Valid (configOf c) M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [configOf, unport] using c.ephemeralPorts.registered
    · simpa [configOf, unport] using c.ephemeralPorts.ordered
    · simpa [configOf, usz_val _ hreports, UdpSpec.Config.Valid] using valid
    · simpa [configOf, usz_val _ hreports, usz_val _ buffer] using queue
  obtain ⟨m, hm, hinv, hview⟩ := EntropyProofs.with_generator_spec _ _ _
    EntropyProofs.chacha20_computes seed
  have draws : UdpInitial.Draws m := by
    simp [UdpInitial.Draws, hview, EntropySpec.Stream.new, EntropySpec.keystreamLength]
  obtain ⟨s, m', hnew, hip, hrel⟩ := UdpInitial.new_refines (N := N) (M := M) bytesOf ipI asRef
    (configOf c) ⟨addresses, ip⟩ ⟨m, hinv⟩ addresses ip ok draws
  have hstart : c.start addresses ip =
      UdpSpec.initial addresses ip (configOf c).receive_buffer.val
        (configOf c).report_capacity.val
        ⟨port (configOf c).ephemeral_low, port (configOf c).ephemeral_high, ok.1, ok.2.1⟩
        (configOf c).report_unreachable (configOf c).require_checksum N.val := by
    have range : c.ephemeralPorts =
        ⟨port (configOf c).ephemeral_low, port (configOf c).ephemeral_high, ok.1, ok.2.1⟩ :=
      range_ext _ _ (by simp [configOf]) (by simp [configOf])
    unfold UdpSpec.Config.start
    rw [← range, ← table]
    simp [configOf, usz_val _ hreports, usz_val _ buffer]
  refine ⟨s, ?_, ?_⟩
  · simp [start, valid, Admits, table, queue, buffer, within, EntropyProofs.new_spec, hm, hnew]
  · rw [hstart]
    exact ⟨hrel, by rw [hip]; rfl, by rw [hip]; rfl, by simp [UdpSpec.initial, UdpSpec.orderedBindings],
      by rw [hip]; exact within⟩

theorem start_inv (c : UdpSpec.Config) (addresses : List UdpSpec.Address)
    (ip : UdpSpec.IpServices) (st : Udp Host Buf N M) (h : start c addresses ip = some st) :
    c.Valid ∧ Admits N M c ∧ ip.Within Usize.max ∧ Good st (c.start addresses ip) := by
  by_cases cond : c.Valid ∧ Admits N M c ∧ ip.Within Usize.max
  · obtain ⟨valid, admits, within⟩ := cond
    obtain ⟨st', hs, good⟩ := start_good (N := N) (M := M) c addresses ip valid admits within
    rw [hs] at h
    cases h
    exact ⟨valid, admits, within, good⟩
  · simp [start, cond] at h

/-- Every state the engine reaches is a spec state. -/
theorem reachable_good (st : Udp Host Buf N M) (h : (rust N M).Reachable st) :
    ∃ a, Good st a := by
  induction h with
  | @start c addresses ip st hs => exact ⟨_, (start_inv c addresses ip st hs).2.2.2⟩
  | step act taken _ ih =>
    obtain ⟨a, g⟩ := ih
    obtain ⟨a', -, g'⟩ := step_good g act taken
    exact ⟨a', g'⟩

theorem carries_mono {m n : Nat} (h : m ≤ n) (a : UdpSpec.Action) (ha : a.Carries m) :
    a.Carries n := by
  cases a with
  | ipStep i =>
    cases i with
    | none => exact trivial
    | some i =>
      cases i with
      | datagram p => exact ⟨ha.1.trans h, ha.2.trans h⟩
      | icmp e => exact ⟨ha.1.trans h, ha.2.1.trans h, ha.2.2.trans h⟩
  | userStep c =>
    cases c with
    | none => exact trivial
    | some c =>
      cases c with
      | send c => exact ⟨ha.1.trans h, ha.2.trans h⟩
      | bind => exact trivial
      | unbind => exact trivial
      | sourceAddress => exact trivial
      | maxSizes => exact trivial
      | advise => exact trivial
  | drainUser => exact trivial
  | drainAnswer => exact trivial
  | drainIp => exact trivial
  | setHost v => exact fun l r t => ⟨(ha l r t).1.trans h, (ha l r t).2.trans h⟩

theorem ipOctets_le : UdpSpec.ipOctets ≤ Usize.max := by
  have := Usize.cMax_bound_concrete.1
  unfold UdpSpec.ipOctets
  omega

/-- The translated Rust engine meets the engine spec's obligations: it
starts exactly on the valid settings its storage holds, in the spec's start,
and from every state it reaches each call of its API is a spec transition
showing what the call returned. `M` is at least one because a binding's
queue must hold one ICMP error report (`Config.Valid`). -/
theorem rust_obligations (N M : Usize) (room : 0 < M.val) :
    UdpSpec.Obligations (rust N M) where
  startValid c addresses ip st h :=
    ⟨(start_inv c addresses ip st h).1, (start_inv c addresses ip st h).2.1,
      (start_inv c addresses ip st h).2.2.1⟩
  startSome c addresses ip valid admits within := by
    obtain ⟨st, hs, -⟩ := start_good (N := N) (M := M) c addresses ip valid admits within
    show (start c addresses ip).isSome = true
    rw [hs]
    rfl
  admitsSome :=
    ⟨⟨0, 1, ⟨49152, 65535, by decide, by decide⟩, false, false, N.val⟩, Nat.one_pos, rfl,
      (by show 0 / 8 + 1 ≤ M.val; omega), Nat.zero_le _⟩
  admitsSmaller c c' admits _ table buffer reports := by
    obtain ⟨h1, h2, h3⟩ := admits
    have := Nat.div_le_div_right (c := 8) buffer
    exact ⟨table.trans h1, by omega, buffer.trans h3⟩
  hostsIp ip within l r t :=
    ⟨(within l r t).1.trans ipOctets_le, (within l r t).2.trans ipOctets_le⟩
  takesIp a carries := carries_mono ipOctets_le a carries
  start c addresses ip st h := (start_inv c addresses ip st h).2.2.2.view
  refines st act reachable taken := by
    obtain ⟨a, g⟩ := reachable_good st reachable
    obtain ⟨a', t, g'⟩ := step_good g act taken
    show UdpSpec.Transition (view st) act (step st act).1 (view (step st act).2)
    rw [g.view, g'.view]
    exact t

#print axioms rust_obligations

/-- Every list of actions the Rust engine takes from a start is a spec run
from `Config.start`, showing what the calls returned. -/
theorem rust_runs (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max) :
    UdpSpec.Run (c.start addresses ip) acts ((rust N M).run st acts).1
      ((rust N M).view ((rust N M).run st acts).2) :=
  (rust_obligations N M room).start_run hs acts taken

#print axioms rust_runs

/-! ## The spec done checks on the Rust engine

The run theorems of `UdpSpecDone.lean` are about spec runs. Every run of the
Rust engine is one (`rust_runs`), so they hold of what the Rust engine holds
and shows. -/

/-- Memory bound on the Rust engine: after any list of actions it takes
from a start, what it holds is within the settings it started with
(`UdpSpec.run_memory`). -/
theorem rust_memory (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max) :
    UdpSpec.Bounded ((rust N M).view ((rust N M).run st acts).2) ∧
    ((rust N M).view ((rust N M).run st acts).2).bound.length ≤ N.val ∧
    ∀ b, (((rust N M).view ((rust N M).run st acts).2).inbox b).length ≤ M.val := by
  have run := rust_runs N M room c addresses ip st hs acts taken
  obtain ⟨-, admits, -⟩ := (rust_obligations N M room).startValid c addresses ip st hs
  obtain ⟨table, queue, -⟩ := admits
  obtain ⟨h1, -, -, h4, -⟩ := UdpSpec.run_memory c addresses ip run
  exact ⟨run.bounded (UdpSpec.start_bounded c addresses ip), table ▸ h1,
    fun b => (h4 b).trans queue⟩

/-- Refinement to the protocol spec on the Rust engine: on a host whose IP
layer is as the interface says at every step, whatever views the host gives,
every datagram the Rust engine gives an application is a `Udp.Receive`
acceptance and every datagram it gives IP is a `Udp.Encodes` encoding
(`UdpSpec.run_refines_protocol`). -/
theorem rust_refines_protocol (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices)
    (below : UdpSpec.IpBelow addresses ip) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max)
    (invalid : List UdpSpec.Address → UdpSpec.Address → Bool)
    (fed : UdpSpec.HostFed invalid ⟨addresses, ip⟩ acts) :
    ∀ o ∈ ((rust N M).run st acts).1, o.OnWire invalid c.requireChecksum :=
  (UdpSpec.run_refines_protocol c addresses ip below
    (rust_runs N M room c addresses ip st hs acts taken) fed).1

#print axioms rust_memory
#print axioms rust_refines_protocol

/-- The size bound on deliveries and the waiting error report also applies
to translated runs. IP supplies the size bound, while UDP enforces the
configured number of retained inputs (`rust_memory`). -/
theorem rust_sized (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max) (limit : Nat)
    (within : ∀ a ∈ acts, a.Within limit) :
    UdpSpec.Sized limit ((rust N M).view ((rust N M).run st acts).2) :=
  UdpSpec.run_sized limit c addresses ip (rust_runs N M room c addresses ip st hs acts taken)
    within

/-- From every reachable translated state, after the actual three drain
calls, every command is consumed and gets its own kind of answer, and every
input from IP is consumed unless some binding holds `reportCapacity` unread
ICMP error reports (RFC 1122 4.1.3.3: UDP takes an error from IP only when it
can pass it up). Then that binding holds a delivery the application can read,
which frees the room (`UdpSpec.reachable_progress`,
`UdpSpec.refused_input_has_cause`). No assumption that slots are already
free is needed. -/
theorem rust_progress (N M : Usize) (room : 0 < M.val) (st : Udp Host Buf N M)
    (reachable : (rust N M).Reachable st) :
    let after := ((rust N M).run st [.drainAnswer, .drainIp, .drainIp]).2
    UdpSpec.userRoom ((rust N M).view after) = true ∧
      ((rust N M).view after).verdict = none ∧
      (∀ i, (UdpSpec.Action.ipStep (some i)).Carries Usize.max →
        UdpSpec.reportsFull ((rust N M).view after) = false →
        ((rust N M).step after (.ipStep (some i))).1 = .stepped true) ∧
      (UdpSpec.reportsFull ((rust N M).view after) = true →
        ∃ b ∈ ((rust N M).view after).bound, ((rust N M).view after).inbox b ≠ []) ∧
      ∀ cmd, (UdpSpec.Action.userStep (some cmd)).Carries Usize.max →
        ((rust N M).step after (.userStep (some cmd))).1 = .stepped true ∧
        ((∃ b, cmd = .unbind b ∧
            ((rust N M).view ((rust N M).step after (.userStep (some cmd))).2).answer = none) ∨
          ∃ x, ((rust N M).view ((rust N M).step after (.userStep (some cmd))).2).answer = some x ∧
            UdpSpec.Answers cmd x) := by
  have obligations := rust_obligations N M room
  have run := obligations.run_refines [.drainAnswer, .drainIp, .drainIp] st reachable
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> trivial)
  obtain ⟨free, verdict⟩ := run.drains_room
  have reach1 := UdpSpec.Engine.Reachable.step (e := rust N M)
    .drainAnswer (by trivial) reachable
  have reach2 := UdpSpec.Engine.Reachable.step (e := rust N M)
    .drainIp (by trivial) reach1
  have reach3 := UdpSpec.Engine.Reachable.step (e := rust N M)
    .drainIp (by trivial) reach2
  have positive : 0 < ((rust N M).view
      ((rust N M).run st [.drainAnswer, .drainIp, .drainIp]).2).reportCapacity := by
    obtain ⟨a, g⟩ := reachable_good _ reach3
    have e : view ((rust N M).run st [.drainAnswer, .drainIp, .drainIp]).2 = a := g.view
    show 0 < (view _).reportCapacity
    rw [e]
    exact g.rel.reportsPositive
  refine ⟨free, verdict, fun i taken notFull => ?_, fun full => ?_, fun cmd taken => ?_⟩
  · have ipFree : UdpSpec.ipRoom ((rust N M).view
        ((rust N M).run st [.drainAnswer, .drainIp, .drainIp]).2) = true := by
      simp [UdpSpec.ipRoom, verdict, notFull]
    exact ((UdpSpec.ip_input_handled _ i).2 _ _
      (obligations.refines _ _ reach3 taken)).2 ipFree |>.1
  · have refused : UdpSpec.ipRoom ((rust N M).view
        ((rust N M).run st [.drainAnswer, .drainIp, .drainIp]).2) = false := by
      simp [UdpSpec.ipRoom, full]
    rcases UdpSpec.refused_input_has_cause _ positive refused with held | held
    · rw [verdict] at held; cases held
    · exact held
  · exact ((UdpSpec.command_handled _ cmd).2 _ _
      (obligations.refines _ _ reach3 taken)).2 free

#print axioms rust_sized
#print axioms rust_progress

/-- UDP's guarantee to its lower neighbor on actual translated outputs.
Error requests name an input of this execution, retain IP's reply verdict,
and exclude group destinations; sends have sources the host has at the
moment IP takes them, so after a `set_ip` that withdraws an address no
datagram from it reaches IP (RFC 2131 4.4.5), and fit IP. The shared
boundary adapter must preserve these values and IP's original delivery
context. -/
theorem rust_ip_output_shape (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices)
    (below : UdpSpec.IpBelow addresses ip) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max)
    (invalid : List UdpSpec.Address → UdpSpec.Address → Bool)
    (fed : UdpSpec.HostFed invalid ⟨addresses, ip⟩ acts) :
    UdpSpec.ToIp (fun p => UdpSpec.Action.ipStep (some (.datagram p)) ∈ acts) ⟨addresses, ip⟩
      acts ((rust N M).run st acts).1 :=
  UdpSpec.ip_output_shape c addresses ip below
    (rust_runs N M room c addresses ip st hs acts taken) fed

#print axioms rust_ip_output_shape

/-- One verdict per datagram on actual translated calls: from a start, the
datagrams the Rust engine took from IP and the verdicts it gave IP, followed
by the one still waiting, pair up in order, each a release or a Port
Unreachable request for its own datagram (`UdpSpec.run_one_verdict_each`). -/
theorem rust_one_verdict_each (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max) :
    UdpSpec.Matched
      ((List.zipWith UdpSpec.datagramIn acts ((rust N M).run st acts).1).filterMap id)
      (((rust N M).run st acts).1.filterMap UdpSpec.Observation.verdictOut ++
        ((rust N M).view ((rust N M).run st acts).2).verdict.toList) :=
  UdpSpec.run_one_verdict_each c addresses ip (rust_runs N M room c addresses ip st hs acts taken)

#print axioms rust_one_verdict_each

/-- UDP's own rank on the Rust engine: over any list of actions from a
start, the items the Rust calls hand out (answers, outputs for IP and keyed
reads), plus what the engine still holds, are at most twice the commands
plus the IP inputs (`UdpSpec.run_outputs_le`). -/
theorem rust_outputs_le (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max) :
    (((rust N M).run st acts).1.map UdpSpec.Observation.handsOut).sum +
        UdpSpec.work ((rust N M).view ((rust N M).run st acts).2) ≤
      (acts.map UdpSpec.Action.calls).sum :=
  UdpSpec.run_outputs_le c addresses ip (rust_runs N M room c addresses ip st hs acts taken)

#print axioms rust_outputs_le

end UdpClosed

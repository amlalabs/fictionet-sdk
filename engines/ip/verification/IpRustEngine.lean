import IpRustFrame
import IpRustReroute
import IpRustPortUnreachable6

/-! # The translated engine as an `IpSpec.Interface.Engine`

`IpSpec.Interface.Engine` is a state type with a constructor, a step on spec
messages, three observers and a view. `engineOf` is that record for the
translated Rust engine. Nothing in it decides a protocol question: every
field runs the translated functions, and the spec is only read to say which
Rust call a spec message stands for.

**State.** A state is the Rust engine and the spec machine it is related to
(`Rel`). The machine is carried along, never read by a Rust call: after a
call the engine took, it is a machine the step theorem of that call gives
(`ghost`).

**Which Rust call a spec message is.** The spec names values by their octets
and numbers; the Rust takes buffers, machine integers and delivery handles.

* A message whose arguments the caller supplies (`packet4`, `packet6`,
  `linkFailure`, `tick`, `send`, `probe`, `setTtl`, `setHopLimit`,
  `maxSizes`, `probeSucceeded`, `sourceFor`, `redirect`, `advise`) goes
  through `lower`, the caller's way to hold the message's values as a Rust
  message. `lower` is any function that is faithful: what it returns reads
  back as the message it was given (`label`, `Faithful`). The closing theorem
  holds for every faithful `lower`, so it covers every Rust message that
  reads as a spec message, whatever buffers and ranges carry it.
* `releaseDelivery`, `portUnreachable4` and `portUnreachable6` name a
  delivery by its datagram; the Rust names it by handle. The step is the
  Rust call with a handle that names an outstanding delivery reading as the
  message's (`Reads`), and that the engine accepts. A handle the engine
  refuses leaves it as it was, so trying another is a run of real calls.
* `takeReceived`, `takeTransmitted` and `emitIcmp` are the three calls with
  no argument.

**Taken.** The step is taken when the Rust call returns that it took the
message (`taken`). A link failure is always taken: when `link_failure`
returns false the spec's own step is the one that changes nothing
(`link_failure_refines`).

**The domain** (owner decision 1): `supports`, `clock` and `takes` hold only
what the machine can hold. A configuration is one this engine was built
from, with tables whose row numbers fit a handle. A clock is below 2^64. A
message is one the caller can hold as a Rust message (`lower` gives one),
in a state inside the run limits (`Limits`: the delivery serial has not
reached its last value, and the Identification stream has the octets of
one more call). The two queue drains are taken in every state.

**The lowering the closing theorem is counted at** is `lowerAll`: for a spec
message that some Rust message reads as, one such Rust message. With it
`takes` says: inside the run limits, and some Rust message reads as this
spec message (`lowerAll_some`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Engine

variable {B : Type} (bytes : B → List U8)

/-! ## Rust messages as spec messages -/

/-- The spec message a Rust message reads as. The three messages that name
a delivery by handle read as a spec message only in a state (`Reads`), so
they have none here. -/
def label : engine.Message B → Option IpSpec.Message
  | .Packet4 b link => some (.packet4 (octets (bytes b)) (linkCast link))
  | .Packet6 b group => some (.packet6 (octets (bytes b)) group)
  | .LinkFailure f => some (.linkFailure (linkFailure f))
  | .Tick now => some (.tick now.val)
  | .Send r => some (.send (send bytes r))
  | .Probe r mtu => some (.probe (send bytes r) mtu.val)
  | .PortUnreachable4 _ _ => none
  | .PortUnreachable6 _ _ => none
  | .ReleaseDelivery _ => none
  | .Redirect sender destination tos gateway =>
      some (.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway))
  | .SetTtl v => some (.setTtl v.val)
  | .SetHopLimit v => some (.setHopLimit v.val)
  | .MaxSizes4 src dst tos => some (.maxSizes (a4 src) (a4 dst) tos.val false)
  | .MaxSizes6 src dst tos => some (.maxSizes (a16 src) (a16 dst) tos.val true)
  | .ProbeSucceeded src dst tos mtu =>
      some (.probeSucceeded (isV6 dst) (addr src) (addr dst) tos.val mtu.val)
  | .SourceFor4 remote tos => some (.sourceFor (a4 remote) tos.val false)
  | .SourceFor6 remote tos => some (.sourceFor (a16 remote) tos.val true)
  | .Advise positive loc remote tos =>
      some (.advise (isV6 remote) positive (addr loc) (addr remote) tos.val)

/-- A caller's lowering is faithful: the Rust message it gives for a spec
message reads back as that message. -/
def Faithful (lower : IpSpec.Message → Option (engine.Message B)) : Prop :=
  ∀ msg x, lower msg = some x → label bytes x = some msg

/-- The lowering of every spec message that some Rust message reads as: one
such Rust message. -/
noncomputable def lowerAll (msg : IpSpec.Message) : Option (engine.Message B) :=
  open Classical in
  if h : ∃ x, label bytes x = some msg then some (Classical.choose h) else none

theorem lowerAll_faithful : Faithful bytes (lowerAll bytes) := by
  intro msg x h
  unfold lowerAll at h
  split at h
  · rename_i e
    simp only [Option.some.injEq] at h
    rw [← h]
    exact Classical.choose_spec e
  · cases h

/-- `lowerAll` gives a Rust message exactly for the spec messages some Rust
message reads as. -/
theorem lowerAll_some (msg : IpSpec.Message) :
    (∃ x, lowerAll bytes msg = some x) ↔ ∃ x, label bytes x = some msg := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x, lowerAll_faithful bytes msg x h⟩
  · intro e
    refine ⟨Classical.choose e, ?_⟩
    unfold lowerAll
    split
    · rfl
    · rename_i h
      exact absurd e h

/-- Whether the engine took a message, from the flag `step` returns. A link
failure is always taken (`link_failure_refines`). -/
def taken : engine.Message B → Bool → Bool
  | .LinkFailure _, _ => true
  | _, r => r

/-- Handle `h` names an outstanding delivery that reads as `d`. -/
def Reads {Q S F H : Usize} (s : engine.Ip B Q S F H) (h : engine.Handle)
    (d : IpSpec.Delivery) : Prop :=
  ∃ row e, Names s h row ∧ s.delivered.items.val[row]? = some (some e) ∧ delivery bytes e = d

/-! ## The run limits -/

/-- The machine limits of a run (owner decision 1), as facts about the
state. `serial`: the delivery serial, a 64-bit count of deliveries handed
up, has not reached its last value. At a million deliveries a second that
is about 584,000 years. Past it `Ip::step` refuses a packet with the engine
as it was. `ids`: the Identification stream has the 32 octets one call can
draw (`ID_DRAWS` draws of 4) before the end of its keystream, 2^70 octets,
so 2^65 calls. Past it `fresh_id` and `fresh_id6` return `None`
(`fresh_id_past_end`, `fresh_id6_past_end`, `Stream::can_draw`) and the send
waits with the engine as it was. RFC 6864 and RFC 7739 put no bound on a
host's lifetime; both are machine limits.
`RunLimits.limits_of_run` shows every run of fewer than 2^64 - 1 calls from
`Ip::new` stays inside both. -/
structure Limits {Q S F H : Usize} (s : engine.Ip B Q S F H) : Prop where
  serial : s.next_serial.val + 1 < 2 ^ 64
  ids : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength

/-! ## One call, both sides -/

/-- The two sides of a call, with `t` whether the engine took it. Taken: the
spec admits the message to a state related to the engine's. Not taken: the
engine is as it was, and inside the limits `lim` the spec admits no step.
Either way the configuration and every handle are kept. `UpperStep` is this
with no limit. -/
def Within (lim : Prop) {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (msg : IpSpec.Message) (t : Bool) (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧ HandlesStep s s' ∧
    if t = true then
      ∃ m', IpSpec.Admitted (conf s.config Q S F H) m msg m' ∧ Rel bytes s' m'
    else s' = s ∧ (lim → ¬ ∃ m', IpSpec.Admitted (conf s.config Q S F H) m msg m')

variable {bytes}

theorem UpperStep.within {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine}
    {msg : IpSpec.Message} {r : Bool} (up : UpperStep bytes s m msg r s') (lim : Prop) :
    Within bytes lim s m msg r s' := by
  obtain ⟨cfg, hs, out⟩ := up
  refine ⟨cfg, hs, ?_⟩
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    exact ⟨out.1, fun _ => out.2⟩
  · simp only [↓reduceIte] at out ⊢
    exact out

theorem LowerStep.within {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine}
    {msg : IpSpec.Message} (low : LowerStep bytes s m msg s') (lim : Prop) :
    Within bytes lim s m msg true s' := by
  obtain ⟨cfg, hs, out⟩ := low
  exact ⟨cfg, hs, by simp only [↓reduceIte]; exact out⟩

/-- `Within` under a limit holds under any stronger one. -/
theorem Within.mono {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine}
    {msg : IpSpec.Message} {r : Bool} {lim lim' : Prop} (w : Within bytes lim s m msg r s')
    (le : lim' → lim) : Within bytes lim' s m msg r s' := by
  obtain ⟨cfg, hs, out⟩ := w
  refine ⟨cfg, hs, ?_⟩
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    exact ⟨out.1, fun l => out.2 (le l)⟩
  · simp only [↓reduceIte] at out ⊢
    exact out

variable (bytes)

/-- The spec machine after a call: one the spec admits the message to and
the engine's new state is related to, when there is one. The step theorem
of the call says there is one whenever the engine took the call. -/
noncomputable def ghost {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (msg : IpSpec.Message) (s' : engine.Ip B Q S F H) : IpSpec.Machine :=
  open Classical in
  if h : ∃ m', IpSpec.Admitted (conf s.config Q S F H) m msg m' ∧ Rel bytes s' m' then
    Classical.choose h
  else m

variable {bytes}

theorem ghost_spec {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine}
    {msg : IpSpec.Message}
    (h : ∃ m', IpSpec.Admitted (conf s.config Q S F H) m msg m' ∧ Rel bytes s' m') :
    IpSpec.Admitted (conf s.config Q S F H) m msg (ghost bytes s m msg s') ∧
      Rel bytes s' (ghost bytes s m msg s') := by
  unfold ghost
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · rename_i h'
    exact absurd h h'

variable (bytes)

/-! ## The engine -/

/-- The value a translated call returns, when it returns one. -/
noncomputable def ret {α : Type} (x : Result α) : Option α :=
  open Classical in
  if h : ∃ a, x = ok a then some (Classical.choose h) else none

theorem ret_ok {α : Type} (a : α) : ret (ok a) = some a := by
  unfold ret
  split
  · rename_i h
    exact congrArg some (Eq.mp ok.injEq (Classical.choose_spec h)).symm
  · rename_i h
    exact absurd ⟨a, rfl⟩ h

variable {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)

/-- The constructor at a spec clock: `Ip::new` at the 64-bit clock of that
value, paired with the spec's start state. -/
noncomputable def newAt (c : config.Config) (cfg : IpSpec.Config) (now : Nat) :
    Option (engine.Ip B Q S F H × IpSpec.Machine) :=
  open Classical in
  if h : cfg = conf c Q S F H ∧ ∃ t : U64, t.val = now then
    match ret (engine.Ip.new Q S F H inst c (Classical.choose h.2)) with
    | some (some s) => some (s, IpSpec.Interface.start cfg now)
    | _ => none
  else none

/-- One step on a message the caller supplies: `step` on the Rust message
`lower` gives for it, taken when the engine took it. -/
noncomputable def stepLowered (lower : IpSpec.Message → Option (engine.Message B))
    (st : engine.Ip B Q S F H × IpSpec.Machine) (msg : IpSpec.Message) :
    Option (engine.Ip B Q S F H × IpSpec.Machine) :=
  match lower msg with
  | none => none
  | some x =>
      match ret (engine.Ip.step inst st.1 x) with
      | some (r, s') =>
          if taken x r = true then some (s', ghost bytes st.1 st.2 msg s') else none
      | _ => none

/-- One step on a spec message: the Rust call the message stands for, and
the spec machine that call's step theorem gives. -/
noncomputable def stepOn (lower : IpSpec.Message → Option (engine.Message B))
    (st : engine.Ip B Q S F H × IpSpec.Machine) (msg : IpSpec.Message) :
    Option (engine.Ip B Q S F H × IpSpec.Machine) :=
  open Classical in
  match msg with
  | .takeReceived =>
      match ret (engine.Ip.take_received inst st.1) with
      | some (some _, s') => some (s', ghost bytes st.1 st.2 msg s')
      | _ => none
  | .takeTransmitted =>
      match ret (engine.Ip.take_transmitted inst st.1) with
      | some (some _, s') => some (s', ghost bytes st.1 st.2 msg s')
      | _ => none
  | .emitIcmp =>
      match ret (send.Ip.emit_icmp inst st.1) with
      | some (true, s') => some (s', ghost bytes st.1 st.2 msg s')
      | _ => none
  | .releaseDelivery d =>
      if h : ∃ q : engine.Handle × engine.Ip B Q S F H, Reads bytes st.1 q.1 d ∧
          engine.Ip.step inst st.1 (.ReleaseDelivery q.1) = ok (true, q.2) then
        some ((Classical.choose h).2, ghost bytes st.1 st.2 msg (Classical.choose h).2)
      else none
  | .portUnreachable4 p link =>
      if h : ∃ q : engine.Handle × types.LinkCast × engine.Ip B Q S F H,
          (IpSpec.WellFormed4 p ∧ IpSpec.Addressed4 (conf st.1.config Q S F H) p link) ∧
          linkCast q.2.1 = link ∧
          (∃ d, Reads bytes st.1 q.1 d ∧ d.invoking = IpSpec.datagram4 p) ∧
          engine.Ip.step inst st.1 (.PortUnreachable4 q.1 q.2.1) = ok (true, q.2.2) then
        some ((Classical.choose h).2.2, ghost bytes st.1 st.2 msg (Classical.choose h).2.2)
      else none
  | .portUnreachable6 p group =>
      if h : ∃ q : engine.Handle × engine.Ip B Q S F H,
          (IpSpec.WellFormed6 p ∧ IpSpec.Addressed6 (conf st.1.config Q S F H) p) ∧
          (∃ d, Reads bytes st.1 q.1 d ∧ d.invoking = p.take (40 + IpSpec.payloadLength6 p)) ∧
          engine.Ip.step inst st.1 (.PortUnreachable6 q.1 group) = ok (true, q.2) then
        some ((Classical.choose h).2, ghost bytes st.1 st.2 msg (Classical.choose h).2)
      else none
  | msg => stepLowered bytes inst lower st msg

/-- The messages a state can be handed. The drains carry nothing from the
caller. The other calls need the state inside the run limits, and a message
the caller supplies needs a Rust message that holds its values. -/
def takesOn (lower : IpSpec.Message → Option (engine.Message B))
    (st : engine.Ip B Q S F H × IpSpec.Machine) : IpSpec.Message → Prop
  | .takeReceived => True
  | .takeTransmitted => True
  | .emitIcmp => Limits st.1
  | .releaseDelivery _ => Limits st.1
  | .portUnreachable4 _ _ => Limits st.1
  | .portUnreachable6 _ _ => Limits st.1
  | msg => Limits st.1 ∧ ∃ x, lower msg = some x

/-- The translated engine, built from the Rust configuration `c`, as the
spec's `Engine`. `codec` and `security` are the two components the IP engine
does not contain: the Rust neither calls a codec on its receive path nor
runs an IPsec service (it hands `Output::Ipsec` up). -/
noncomputable def engineOf (c : config.Config)
    (lower : IpSpec.Message → Option (engine.Message B))
    (codec : FictionetSpec.Ip.Interface.Codec) (security : IpSpec.Interface.Security) :
    IpSpec.Interface.Engine (engine.Ip B Q S F H × IpSpec.Machine) where
  supports cfg := cfg = conf c Q S F H ∧ Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow
  clock now := now < 2 ^ 64
  takes := takesOn lower
  new := newAt inst c
  step := stepOn bytes inst lower
  peekReceived st :=
    match ret (engine.Ip.take_received inst st.1) with
    | some (some o, _) => some (output bytes o)
    | _ => none
  peekTransmitted st :=
    match ret (engine.Ip.take_transmitted inst st.1) with
    | some (some f, _) => some (frame bytes f)
    | _ => none
  pendingIcmp st :=
    open Classical in
    if h : ∃ xs, DequeProofs.Holds st.1.icmp xs then
      (Classical.choose h).head?.map (outgoing bytes)
    else none
  view st := st.2
  codec := codec
  security := security

/-! ## The step theorems the closing theorem takes -/

/-- The step theorem of a Rust message `x` that reads as `msg`: from every
related state whose spec machine is `Kept`, `step` returns, and its result
is the two sides of `msg` inside the run limits. -/
def Refines (x : engine.Message B) (msg : IpSpec.Message) : Prop :=
  ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
    IpSpec.Kept (conf s.config Q S F H) m →
    ∃ r s', engine.Ip.step inst s x = ok (r, s') ∧
      Within bytes (Limits s) s m msg (taken x r) s'

/-- One step theorem for each of the spec's 19 messages, over every Rust
value that reads as it. `obligations_of_steps` needs nothing else of the
Rust. -/
structure Steps : Prop where
  packet4 : ∀ (b : B) (link : types.LinkCast),
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Packet4 b link)
      (.packet4 (octets (bytes b)) (linkCast link))
  packet6 : ∀ (b : B) (group : Bool),
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Packet6 b group)
      (.packet6 (octets (bytes b)) group)
  linkFailure : ∀ f : engine.LinkFailure,
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.LinkFailure f)
      (.linkFailure (linkFailure f))
  tick : ∀ now : U64,
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Tick now) (.tick now.val)
  send : ∀ r : engine.Send B,
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Send r) (.send (send bytes r))
  probe : ∀ (r : engine.Send B) (mtu : U32),
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Probe r mtu)
      (.probe (IpRust.send bytes r) mtu.val)
  redirect : ∀ (sender destination : fictionet_core.net.header.Address) (tos : Option U8) (gateway : fictionet_core.net.header.Address),
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H)
      (.Redirect sender destination tos gateway)
      (.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway))
  setTtl : ∀ v : U32,
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.SetTtl v) (.setTtl v.val)
  setHopLimit : ∀ v : U32,
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.SetHopLimit v) (.setHopLimit v.val)
  maxSizes : (∀ (src dst : U32) (tos : U8),
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.MaxSizes4 src dst tos)
        (.maxSizes (a4 src) (a4 dst) tos.val false)) ∧
    ∀ (src dst : U128) (tos : U8),
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.MaxSizes6 src dst tos)
        (.maxSizes (a16 src) (a16 dst) tos.val true)
  probeSucceeded : ∀ (src dst : fictionet_core.net.header.Address) (tos : U8) (mtu : U32),
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.ProbeSucceeded src dst tos mtu)
      (.probeSucceeded (isV6 dst) (addr src) (addr dst) tos.val mtu.val)
  sourceFor : (∀ (remote : U32) (tos : U8),
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.SourceFor4 remote tos)
        (.sourceFor (a4 remote) tos.val false)) ∧
    ∀ (remote : U128) (tos : U8),
      Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.SourceFor6 remote tos)
        (.sourceFor (a16 remote) tos.val true)
  advise : ∀ (positive : Bool) (loc remote : fictionet_core.net.header.Address) (tos : U8),
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Advise positive loc remote tos)
      (.advise (isV6 remote) positive (addr loc) (addr remote) tos.val)
  /-- The statement of `release_refines`. -/
  releaseDelivery : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
    ∀ handle : engine.Handle,
    ∃ r s', engine.Ip.step inst s (.ReleaseDelivery handle) = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        ∃ k row e, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
          Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
          m.delivered[k]? = some (delivery bytes e) ∧
          IpSpec.Admitted (conf s.config Q S F H) m (.releaseDelivery (delivery bytes e))
            (m.forgetDelivery k) ∧
          Rel bytes s' (m.forgetDelivery k) ∧ ∀ row', ¬ Names s' handle row'
      else s' = s ∧ ∀ row, ¬ Names s handle row
  /-- The statement of `port_unreachable4_refines`. -/
  portUnreachable4 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
    ∀ (handle : engine.Handle) (link : types.LinkCast),
    ∃ r s', engine.Ip.step inst s (.PortUnreachable4 handle link) = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        ∃ k row e t, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
          Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
          m.delivered[k]? = some (delivery bytes e) ∧
          IpSpec.PortVia4 (conf s.config Q S F H) m k (delivery bytes e).invoking
            (linkCast link) t ∧
          IpSpec.Admitted (conf s.config Q S F H) m
            (.portUnreachable4 (delivery bytes e).invoking (linkCast link)) t ∧
          Rel bytes s' t ∧ ∀ row', ¬ Names s' handle row'
      else s' = s ∧
        ((∀ row, ¬ Names s handle row) ∨
          ∃ k row e, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
            Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
            m.delivered[k]? = some (delivery bytes e) ∧
            ¬ ∃ p t, IpSpec.PortVia4 (conf s.config Q S F H) m k p (linkCast link) t ∧
              t.Fits (conf s.config Q S F H))
  /-- The statement of `port_unreachable6_refines`, with `Kept` in place of
  its premise `whole`. -/
  portUnreachable6 : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
    IpSpec.Kept (conf s.config Q S F H) m →
    ∀ (handle : engine.Handle) (group : Bool),
    ∃ r s', engine.Ip.step inst s (.PortUnreachable6 handle group) = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        ∃ k row e t, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
          Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
          m.delivered[k]? = some (delivery bytes e) ∧
          IpSpec.PortVia6 (conf s.config Q S F H) m k (delivery bytes e).invoking t ∧
          IpSpec.Admitted (conf s.config Q S F H) m
            (.portUnreachable6 (delivery bytes e).invoking group) t ∧
          Rel bytes s' t ∧ ∀ row', ¬ Names s' handle row'
      else s' = s ∧
        ((∀ row, ¬ Names s handle row) ∨
          ∃ k row e, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
            Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
            m.delivered[k]? = some (delivery bytes e) ∧
            ¬ ∃ p t, IpSpec.PortVia6 (conf s.config Q S F H) m k p t ∧
              t.Fits (conf s.config Q S F H))
  /-- The statement of `take_received_refines`. -/
  takeReceived : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
    ∃ r s', engine.Ip.take_received inst s = ok (r, s') ∧
      UpperStep bytes s m .takeReceived r.isSome s' ∧
      ∀ o, r = some o → m.received.head? = some (output bytes o) ∧ HandleFresh bytes s o
  /-- The statement of `take_transmitted_refines`. -/
  takeTransmitted : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
    ∃ r s', engine.Ip.take_transmitted inst s = ok (r, s') ∧
      UpperStep bytes s m .takeTransmitted r.isSome s' ∧
      ∀ f, r = some f → m.transmitted.head? = some (frame bytes f)
  emitIcmp : ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
    IpSpec.Kept (conf s.config Q S F H) m →
    ∃ r s', fictionet_engine_ip.send.Ip.emit_icmp inst s = ok (r, s') ∧
      Within bytes (Limits s) s m .emitIcmp r s'

/-- A Rust message that reads as a spec message has its step theorem. -/
theorem Steps.labelled (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    (x : engine.Message B) (msg : IpSpec.Message) (reads : label bytes x = some msg) :
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) x msg := by
  cases x <;> simp only [label, Option.some.injEq, reduceCtorEq] at reads <;> subst reads
  · exact steps.packet4 _ _
  · exact steps.packet6 _ _
  · exact steps.linkFailure _
  · exact steps.tick _
  · exact steps.send _
  · exact steps.probe _ _
  · exact steps.redirect _ _ _ _
  · exact steps.setTtl _
  · exact steps.setHopLimit _
  · exact steps.maxSizes.1 _ _ _
  · exact steps.maxSizes.2 _ _ _
  · exact steps.probeSucceeded _ _ _ _
  · exact steps.sourceFor.1 _ _
  · exact steps.sourceFor.2 _ _
  · exact steps.advise _ _ _ _

end Engine

end IpRust

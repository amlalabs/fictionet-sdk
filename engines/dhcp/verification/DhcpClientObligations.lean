import DhcpClientClose
import DhcpClientCounters
import DhcpClientAdapter
import DhcpClientConfiguration
import DhcpClientIdentified
import DhcpClientFits
import DhcpEngineSpec.Satisfiable

/-! # The top theorem: `Interface.ClientObligations` for the translated client

`rustClient OFFERS OUT enc c` is the translated client as an
`Interface.Client` for the spec configuration `c`, with the payload a byte
slice (`B := Slice U8`):

* the state is the Rust client that `Client.new` makes for a Rust
  configuration that is `c` (`none` when there is none);
* `view` is the spec state the client stands for (`Related`; unique by
  `related_unique`, so named by choice);
* `step` runs the translated `Client.step` on a Rust action that stands for
  the spec action (`act`), with the entropy source made from the spec's
  (`specEntropy`), and maps the observation back (`obs`, `none` for
  `Refused`): `rustStep`. A refusal is `none`, which the Interface's step
  type carries. `step_taken`, `step_refused` and `refused_iff` say exactly
  when a step is taken and when it is refused, and that a refusal is the
  translated `Client.step` answering `Refused` with the client unchanged;
* `receive` is the adapter over the translated `Received::new`;
* `send` is the spec adapter's `clientSend` over the encoder `enc`;
* `supports` (owner decision 1): `OUT` leaves room for six more outputs in a
  `usize`, and a Rust configuration is `c` with `c` `Supported`;
* `admits` (owner decision 1): the machine domain `SpecWithin` (the clock
  after the action, the entropy index and the try count within `LIMIT`)
  and the action's data fits (`ClientAction.Fits`). `convert`: every
  admitted action has a Rust action standing for it. The engine itself
  refuses outside `SpecWithin` (`step_outside`).

`rust_laws`: every field of `Interface.ClientLaws c (rustClient OFFERS OUT
enc c)` (all of `ClientObligations` but `supportsRealistic`), for every
`c`, `OFFERS` and `OUT`, with the send fields resting on an encoder that
meets `Dhcp.Interface.CodecObligations` (decision 9: the Rust encoder is the
encoder lane's; until it exists the encoder is a parameter).
`engine enc c` is `rustClient` with the capacities of `c` (`Client<B,
OFFERS, OUT>` instantiated with `c.offerCapacity` and `c.outputCapacity`).
`client_obligations`: `rust_laws` for `engine enc c`, and
`supportsRealistic` through `configures_of_fits`: every sound
configuration that fits a machine is a Rust configuration.
`new_supports`: every configuration `Client::new` accepts is one
`rustClient` supports. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

open Examples (sliceRef sliceClone readSlice slice_bytes slice_faithful vec)
open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition)

/-! ## Conversions -/

/-- The value of a translated call that returns, by choice. -/
noncomputable def valueOf {α : Type} (x : Result α) : Option α :=
  open Classical in if h : ∃ v, x = ok v then some h.choose else none

theorem valueOf_ok {α : Type} {x : Result α} {v : α} (h : x = ok v) : valueOf x = some v := by
  have he : ∃ v, x = ok v := ⟨v, h⟩
  unfold valueOf
  rw [dite_eq_left_of_eq_true (eq_true he)]
  have hc : (ok he.choose : Result α) = ok v := he.choose_spec.symm.trans h
  simp only [ok.injEq] at hc
  rw [hc]

/-- The translated probe result for a spec one. -/
def rustProbe : DhcpEngineSpec.ProbeResult → ProbeResult
  | .clear => .Clear
  | .inUse => .InUse

theorem probeResult_rustProbe (x : DhcpEngineSpec.ProbeResult) : probeResult (rustProbe x) = x := by
  cases x <;> rfl

/-- A payload the protocol decodes fits a byte slice. -/
theorem fits_usize {n : Nat} (h : n ≤ 65507) : n ≤ Usize.max := by
  have : 65507 ≤ Usize.max := by
    rcases System.Platform.numBits_eq with hb | hb <;> simp [Usize.max, Usize.numBits, hb]
  omega

/-- The engine message of a deliverable payload's reading is the message
of the received message the translated `Received::new` makes from it. -/
theorem received_of_deliverable {b : Dhcp.Bytes} {w : Dhcp.Message} {m : DhcpEngineSpec.Message}
    (hd : DhcpEngineSpec.Interface.Deliverable b w)
    (hw : DhcpEngineSpec.Interface.ofWire w = some m) :
    ∃ rm : Received (Slice U8), Decoded id rm ∧ readSlice rm = m := by
  have hd0 := hd
  obtain ⟨rd, hrd, hmsg, -⟩ := hd
  have hlen : b.length ≤ Usize.max := fits_usize (decode_length hrd).2
  obtain ⟨ret, -, hm⟩ := received_new_spec (inst := sliceRef) (bytes := id) (fun _ => rfl)
    (sliceOf b hlen)
  cases ret with
  | none => exact absurd (by simpa [wire_sliceOf] using hd0) (hm w)
  | some rm =>
    obtain ⟨-, hdec, hdel⟩ := hm
    replace hdel : DhcpEngineSpec.Interface.Deliverable b (wireOf id rm) := by
      simpa [wire_sliceOf] using hdel
    obtain ⟨rd', hrd', hmsg', -⟩ := hdel
    rw [hrd] at hrd'
    cases hrd'
    have hww : wireOf id rm = w := hmsg'.symm.trans hmsg
    have hm' := msgOf_wire hdec
    rw [hww, hw] at hm'
    exact ⟨rm, hdec, (Option.some.inj hm').symm⟩

section Client

variable {OFFERS OUT : Usize} {c : DhcpEngineSpec.ClientConfig}

/-- A lease that fits (`Interface.LeaseFits`) is the spec lease of a Rust
lease of the client: `configure` builds its configuration from the
message, and its times are 64-bit values. -/
theorem lease_of_fits {s : Client (Slice U8) OFFERS OUT} {a : ClientState}
    (h : Related readSlice c s a) {l : DhcpEngineSpec.Lease}
    (hf : DhcpEngineSpec.Interface.LeaseFits c l) :
    ∃ rl : Lease (Slice U8), leaseOf readSlice s rl = l := by
  obtain ⟨⟨b, w, m, ad, hd, hw, hcfg⟩, ho, h1, h2, he⟩ := hf
  obtain ⟨rm, hdec, hm⟩ := received_of_deliverable hd hw
  obtain ⟨idx, -, hreads⟩ := reads_build (bytes := id) s h.fixed rm hdec
  obtain ⟨k, -, -, -, hk⟩ := configure_spec (inst := sliceRef) (cl := sliceClone) slice_bytes
    slice_faithful { s with index := idx } h.fixed rm hdec hreads (u32Of ad)
  refine ⟨{
    configuration := k
    server := u32Of l.server
    origin := u64Of l.origin
    t1 := l.t1.map u64Of
    t2 := l.t2.map u64Of
    expires := l.expires.map u64Of }, ?_⟩
  have hfb : s.fallback.val.map parameter = c.fallback := h.fixed.fallback.symm
  have hm2 : msgOf id rm = m := hm
  rw [w32_u32Of, hm2, ← hcfg] at hk
  simp only [leaseOf, lease, hfb, hk, w32_u32Of, u64Of_val ho, map_u64Of h1, map_u64Of h2,
    map_u64Of he]

/-- Every spec action in the domain is the spec action of a Rust action
of the client, with a received message decoded from its payload. -/
theorem convert {s : Client (Slice U8) OFFERS OUT} {a : ClientState}
    (h : Related readSlice c s a) (x : ClientAction) (hw : SpecWithin a x) (hf : x.Fits c) :
    ∃ y : Action (Slice U8), act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m) := by
  cases x with
  | tick n =>
    have hn : n < 2 ^ 64 := by simp only [SpecWithin, DhcpEngineSpec.Interface.tickOf, limit] at hw; omega
    exact ⟨.Tick (u64Of n), by simp only [act, u64Of_val hn], fun _ h => by cases h⟩
  | receive m =>
    obtain ⟨b, w, hd, hw'⟩ := hf
    obtain ⟨rm, hdec, hm⟩ := received_of_deliverable hd hw'
    exact ⟨.Receive rm, by simp only [act, hm], fun m' h => by cases h; exact hdec⟩
  | probe ad res =>
    exact ⟨.Probe (u32Of ad) (rustProbe res), by simp only [act, w32_u32Of, probeResult_rustProbe],
      fun _ h => by cases h⟩
  | command k =>
    cases k with
    | boot saved =>
      cases saved with
      | none => exact ⟨.Command (.Boot none), rfl, fun _ h => by cases h⟩
      | some l =>
        obtain ⟨rl, hl⟩ := lease_of_fits h hf
        exact ⟨.Command (.Boot (some rl)), by simp only [act, command, Option.map_some, hl],
          fun _ h => by cases h⟩
    | networkChanged => exact ⟨.Command .NetworkChanged, rfl, fun _ h => by cases h⟩
    | inform ad =>
      exact ⟨.Command (.Inform (u32Of ad)), by simp only [act, command, w32_u32Of],
        fun _ h => by cases h⟩
    | renewEarly => exact ⟨.Command .RenewEarly, rfl, fun _ h => by cases h⟩
    | release => exact ⟨.Command .Release, rfl, fun _ h => by cases h⟩
  | drain => exact ⟨.Drain, rfl, fun _ h => by cases h⟩

/-- The machine domain of a Rust action is that of the spec action it
stands for. -/
theorem within_of_act {s : Client (Slice U8) OFFERS OUT} {a : ClientState} {y : Action (Slice U8)}
    {x : ClientAction} (hy : act readSlice s y = x) (hw : SpecWithin a x) : ClientWithin a y := by
  subst hy
  cases y <;> simpa only [ClientWithin, SpecWithin, act, DhcpEngineSpec.Interface.tickOf,
    Nat.add_zero] using hw

end Client

/-! ## The implementation -/

section Impl

variable (OFFERS OUT : Usize)

/-- The configurations the translated client takes (decision 1). -/
def Supports (c : DhcpEngineSpec.ClientConfig) : Prop :=
  ∃ cfg, Configures OFFERS OUT cfg c ∧ Supported c

open Classical in
/-- The client `new` makes for a Rust configuration that is `c`. -/
noncomputable def startOf (c : DhcpEngineSpec.ClientConfig) : Option (Client (Slice U8) OFFERS OUT) :=
  if h : ∃ cfg s, Configures OFFERS OUT cfg c ∧
      Client.new OFFERS OUT sliceRef sliceClone cfg = ok (some s) then
    some h.choose_spec.choose
  else none

open Classical in
/-- The spec state a client stands for. -/
noncomputable def viewOf (c : DhcpEngineSpec.ClientConfig) : Option (Client (Slice U8) OFFERS OUT) → ClientState
  | some s => if h : ∃ a, Related readSlice c s a then h.choose else {}
  | none => {}

open Classical in
/-- A Rust action of `s` that stands for the spec action `x` (`act`), with
a received message decoded from its payload, by choice; `none` when there
is none. The engine itself decides what to take: whether the data of `x`
fits (`ClientAction.Fits`) is the Interface's `admits`, not a test here. -/
noncomputable def rustAction (s : Client (Slice U8) OFFERS OUT) (x : ClientAction) :
    Option (Action (Slice U8)) :=
  if h : ∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m) then
    some h.choose
  else none

/-- One step: the translated `step` on the Rust action for `x`, with the
entropy source made from the spec's. The observation is `none` exactly
when the step is refused: no Rust action stands for `x`, or the engine
answers `Refused` (a failing call is ruled out by `step_spec`). -/
noncomputable def rustStep (r : DhcpEngineSpec.Entropy) :
    Option (Client (Slice U8) OFFERS OUT) → ClientAction →
      Option ClientObservation × Option (Client (Slice U8) OFFERS OUT)
  | none, _ => (none, none)
  | some s, x =>
    match rustAction OFFERS OUT s x with
    | none => (none, some s)
    | some y =>
      match valueOf (Client.step sliceRef sliceClone (specEntropy r) s () y) with
      | some (o, s') => (obs readSlice s o, some s')
      | none => (none, some s)

/-- The translated client as an `Interface.Client` for `c`. -/
noncomputable def rustClient (enc : Dhcp.Interface.Encoder) (c : DhcpEngineSpec.ClientConfig) :
    DhcpEngineSpec.Interface.Client (Option (Client (Slice U8) OFFERS OUT)) where
  start := startOf OFFERS OUT c
  step := rustStep OFFERS OUT
  view := viewOf OFFERS OUT c
  receive := receive
  send := DhcpEngineSpec.Satisfiable.clientSend enc
  supports := Supports OFFERS OUT
  admits := fun a x => SpecWithin a x ∧ x.Fits c

end Impl

/-- The translated client with the capacities of `c`: `Client<B, OFFERS,
OUT>` with `OFFERS = c.offerCapacity` and `OUT = c.outputCapacity`. -/
noncomputable def engine (enc : Dhcp.Interface.Encoder) (c : DhcpEngineSpec.ClientConfig) :
    DhcpEngineSpec.Interface.Client
      (Option (Client (Slice U8) (usizeOf c.offerCapacity) (usizeOf c.outputCapacity))) :=
  rustClient (usizeOf c.offerCapacity) (usizeOf c.outputCapacity) enc c

/-! ## The proof -/

section Proof

variable {OFFERS OUT : Usize} {c : DhcpEngineSpec.ClientConfig}

theorem viewOf_related {s : Client (Slice U8) OFFERS OUT} {a : ClientState}
    (h : Related readSlice c s a) : viewOf OFFERS OUT c (some s) = a := by
  have he : ∃ a, Related readSlice c s a := ⟨a, h⟩
  simp only [viewOf]
  rw [dite_eq_left_of_eq_true (eq_true he)]
  exact related_unique he.choose_spec h

/-- The machine domain of a Rust action is exactly that of the spec action
it stands for. -/
theorem within_act_iff {s : Client (Slice U8) OFFERS OUT} {a : ClientState}
    {y : Action (Slice U8)} : ClientWithin a y ↔ SpecWithin a (act readSlice s y) := by
  cases y <;> simp only [ClientWithin, SpecWithin, act, DhcpEngineSpec.Interface.tickOf,
    Nat.add_zero]

/-- What `rustAction` gives: a Rust action standing for the spec action,
with a received message decoded from its payload. -/
theorem rustAction_some {s : Client (Slice U8) OFFERS OUT} {x : ClientAction}
    {y : Action (Slice U8)} (h : rustAction OFFERS OUT s x = some y) :
    act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m) := by
  unfold rustAction at h
  split at h
  · next he =>
    simp only [Option.some.injEq] at h
    subst h
    exact he.choose_spec
  · cases h

/-- When a Rust action stands for the spec action, `rustAction` gives one. -/
theorem rustAction_exists {s : Client (Slice U8) OFFERS OUT} {x : ClientAction}
    (h : ∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m)) :
    rustAction OFFERS OUT s x = some h.choose := by
  simp only [rustAction]
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- When no Rust action stands for the spec action, `rustAction` gives
none. -/
theorem rustAction_none {s : Client (Slice U8) OFFERS OUT} {x : ClientAction}
    (h : ¬ ∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m)) :
    rustAction OFFERS OUT s x = none := by
  simp only [rustAction, h, ↓reduceDIte]

/-- From a reached client, an action in the domain that a Rust action
stands for, and that has a spec transition, is taken: the step is a spec
transition to the view of the new client, which is reached again. -/
theorem step_taken {r : DhcpEngineSpec.Entropy}
    {s : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached readSlice c r s a acts os) {x : ClientAction}
    (hw : SpecWithin a x)
    (hy : ∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m))
    (hen : ∃ o t, ClientTransition c r a x o t) :
    ∃ ob s', rustStep OFFERS OUT r (some s) x = (some ob, some s') ∧
      ClientTransition c r a x ob (viewOf OFFERS OUT c (some s')) ∧
      Reached readSlice c r s' (viewOf OFFERS OUT c (some s')) (acts ++ [x]) (os ++ [ob]) := by
  have hra := rustAction_exists (OFFERS := OFFERS) (OUT := OUT) hy
  obtain ⟨hyx, hyd⟩ := hy.choose_spec
  have hyw := within_of_act hyx hw
  obtain ⟨o, s', hs, -, -, hres⟩ := step_spec (inst := sliceRef) (cl := sliceClone)
    slice_bytes slice_faithful (specEntropy_rel r) hr.related hr.inv hr.settled hy.choose
    hyd
  rw [hyx] at hres
  rcases hres with ⟨ob, a', hob, ht, h', hi', hs'⟩ | ⟨-, -, hn | hn⟩
  · have hv := viewOf_related (OFFERS := OFFERS) h'
    refine ⟨ob, s', ?_, hv ▸ ht.spec, hv ▸ ⟨.append hr.run ht.spec, h', hi', hs'⟩⟩
    simp only [rustStep, hra, valueOf_ok hs, hob]
  · exact absurd hyw hn
  · obtain ⟨o', t, ht⟩ := hen
    exact absurd ht (hn o' t)

/-- An action in the domain whose data fits has a Rust action standing for
it, so it is taken when it has a spec transition. -/
theorem step_taken_fits {r : DhcpEngineSpec.Entropy}
    {s : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached readSlice c r s a acts os) {x : ClientAction}
    (hw : SpecWithin a x) (hf : x.Fits c) (hen : ∃ o t, ClientTransition c r a x o t) :
    ∃ ob s', rustStep OFFERS OUT r (some s) x = (some ob, some s') ∧
      ClientTransition c r a x ob (viewOf OFFERS OUT c (some s')) ∧
      Reached readSlice c r s' (viewOf OFFERS OUT c (some s')) (acts ++ [x]) (os ++ [ob]) :=
  step_taken hr hw (convert hr.related x hw hf) hen

/-- Every step the translated client takes from a reached client, after
any action, is the transition the Rust takes (`ClientTransitionFirst`): a
choice of offer in any of its pumps is the first acceptable collected
offer. -/
theorem step_first {r : DhcpEngineSpec.Entropy}
    {s s' : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached readSlice c r s a acts os) {x : ClientAction}
    {ob : ClientObservation} (he : rustStep OFFERS OUT r (some s) x = (some ob, some s')) :
    ClientTransitionFirst c r a x ob (viewOf OFFERS OUT c (some s')) := by
  cases hra : rustAction OFFERS OUT s x with
  | none => simp [rustStep, hra] at he
  | some y =>
    obtain ⟨hy, hyd⟩ := rustAction_some hra
    obtain ⟨o, s'', hs, -, -, hres⟩ := step_spec (inst := sliceRef) (cl := sliceClone)
      slice_bytes slice_faithful (specEntropy_rel r) hr.related hr.inv hr.settled y hyd
    simp only [rustStep, hra, valueOf_ok hs, Prod.mk.injEq, Option.some.injEq] at he
    obtain ⟨hob, rfl⟩ := he
    rcases hres with ⟨ob', a', hob', ht, h', -, -⟩ | ⟨rfl, -, -⟩
    · rw [hob'] at hob
      cases hob
      rw [viewOf_related h', ← hy]
      exact ht
    · simp [obs] at hob

/-- A step outside the domain, with no Rust action standing for it, or
with no spec transition, is refused: no observation, and the client is
unchanged. When a Rust action stands for it, the translated `Client.step`
itself answers `Refused` and leaves the client unchanged. -/
theorem step_refused {r : DhcpEngineSpec.Entropy}
    {s : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached readSlice c r s a acts os) {x : ClientAction}
    (hn : ¬ SpecWithin a x ∨
      (¬ ∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m)) ∨
      ∀ o t, ¬ ClientTransition c r a x o t) :
    rustStep OFFERS OUT r (some s) x = (none, some s) ∧
      ∀ y, rustAction OFFERS OUT s x = some y →
        Client.step sliceRef sliceClone (specEntropy r) s () y = ok (.Refused, s) := by
  cases hra : rustAction OFFERS OUT s x with
  | none => exact ⟨by simp only [rustStep, hra], fun _ h => by cases h⟩
  | some y =>
    obtain ⟨hy, hyd⟩ := rustAction_some hra
    have hcall : Client.step sliceRef sliceClone (specEntropy r) s () y = ok (.Refused, s) := by
      by_cases hw : ClientWithin a y
      · obtain ⟨o, s', hs, -, -, hres⟩ := step_spec (inst := sliceRef) (cl := sliceClone)
          slice_bytes slice_faithful (specEntropy_rel r) hr.related hr.inv hr.settled y hyd
        rw [hy] at hres
        rcases hres with ⟨ob, a', -, ht, -⟩ | ⟨rfl, rfl, -⟩
        · exfalso
          rcases hn with hn | hn | hn
          · exact hn (hy ▸ within_act_iff.mp hw)
          · exact hn ⟨y, hy, hyd⟩
          · exact hn _ _ ht.spec
        · exact hs
      · exact step_outside (inst := sliceRef) (cl := sliceClone) (einst := specEntropy r)
          (e := ()) hr.related y hw
    refine ⟨?_, fun y' h' => ?_⟩
    · simp only [rustStep, hra, valueOf_ok hcall, obs]
    · simp only [Option.some.injEq] at h'
      exact h' ▸ hcall

/-- Two-sided: from a reached client, a step is refused (no observation)
exactly when the action is outside the domain, no Rust action stands for
it, or it has no spec transition. A refused step leaves the client
unchanged, and when a Rust action stands for the spec action the
translated `Client.step` answers `Refused`. -/
theorem refused_iff {r : DhcpEngineSpec.Entropy}
    {s : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached readSlice c r s a acts os) (x : ClientAction) :
    ((rustStep OFFERS OUT r (some s) x).1 = none ↔
      ¬ (SpecWithin a x ∧
        (∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m)) ∧
        ∃ o t, ClientTransition c r a x o t)) ∧
    ((rustStep OFFERS OUT r (some s) x).1 = none →
      (rustStep OFFERS OUT r (some s) x).2 = some s ∧
      ∀ y, rustAction OFFERS OUT s x = some y →
        Client.step sliceRef sliceClone (specEntropy r) s () y = ok (.Refused, s)) := by
  by_cases hd : SpecWithin a x ∧
      (∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m)) ∧
      ∃ o t, ClientTransition c r a x o t
  · obtain ⟨ob, s', he, -⟩ := step_taken hr hd.1 hd.2.1 hd.2.2
    simp only [he, reduceCtorEq, false_iff, not_not, IsEmpty.forall_iff, and_true]
    exact hd
  · have hn : ¬ SpecWithin a x ∨
        (¬ ∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m)) ∨
        ∀ o t, ¬ ClientTransition c r a x o t := by
      by_contra hc
      simp only [not_or, not_not, not_forall] at hc
      obtain ⟨h1, h2, o, t, ht⟩ := hc
      exact hd ⟨h1, h2, o, t, ht⟩
    obtain ⟨he, hcall⟩ := step_refused hr hn
    rw [he]
    exact ⟨iff_of_true rfl hd, fun _ => ⟨rfl, hcall⟩⟩

/-- The converse at the Rust call: when the Rust action for `x` is
`Refused`, the client is unchanged and the action is outside the machine
domain or has no spec transition. -/
theorem rust_refused {r : DhcpEngineSpec.Entropy}
    {s s' : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached readSlice c r s a acts os) {x : ClientAction}
    {y : Action (Slice U8)} (hra : rustAction OFFERS OUT s x = some y)
    (hs : Client.step sliceRef sliceClone (specEntropy r) s () y = ok (.Refused, s')) :
    s' = s ∧ (¬ ClientWithin a y ∨ ∀ o t, ¬ ClientTransition c r a x o t) := by
  obtain ⟨hy, hyd⟩ := rustAction_some hra
  obtain ⟨o, s'', hs', -, -, hres⟩ := step_spec (inst := sliceRef) (cl := sliceClone)
    slice_bytes slice_faithful (specEntropy_rel r) hr.related hr.inv hr.settled y hyd
  rw [hs] at hs'
  simp only [ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  rw [hy] at hres
  rcases hres with ⟨ob, -, hob, -⟩ | ⟨-, hss, hn⟩
  · simp only [obs, reduceCtorEq] at hob
  · exact ⟨hss, hn⟩

/-- The start of `rustClient` under a configuration it supports is the
client `new` makes, reached with the empty run for every entropy
source. -/
theorem start_reached (enc : Dhcp.Interface.Encoder) (hs : Supports OFFERS OUT c) :
    ∃ s, (rustClient OFFERS OUT enc c).start = some s ∧ ∀ r, Reached readSlice c r s {} [] [] := by
  obtain ⟨cfg, hc, hsup⟩ := hs
  obtain ⟨ret, hn, hm⟩ := new_inv_configured (msg := readSlice) OFFERS OUT sliceRef sliceClone
    cfg hc
  cases ret with
  | none => exact absurd hsup hm
  | some s0 =>
    have he : ∃ cfg s, Configures OFFERS OUT cfg c ∧
        Client.new OFFERS OUT sliceRef sliceClone cfg = ok (some s) := ⟨cfg, s0, hc, hn⟩
    obtain ⟨hc', hn'⟩ := he.choose_spec.choose_spec
    obtain ⟨ret', hn'', hm'⟩ := new_inv_configured (msg := readSlice) OFFERS OUT sliceRef
      sliceClone he.choose hc'
    rw [hn'] at hn''
    simp only [ok.injEq] at hn''
    subst hn''
    obtain ⟨h0, hi0, hsup0⟩ := hm'
    refine ⟨he.choose_spec.choose, ?_, fun r => ⟨.nil hsup0.1, h0, hi0, settled_start c⟩⟩
    show startOf OFFERS OUT c = _
    unfold startOf
    rw [dite_eq_left_of_eq_true (eq_true he)]

/-- Every reachable state of `rustClient` is a reached client whose view
is the spec state it stands for. -/
theorem reachable_reached (enc : Dhcp.Interface.Encoder) (hs : Supports OFFERS OUT c)
    {r : DhcpEngineSpec.Entropy} {st : Option (Client (Slice U8) OFFERS OUT)}
    (h : (rustClient OFFERS OUT enc c).Reachable c r st) :
    ∃ s acts os, st = some s ∧ Reached readSlice c r s (viewOf OFFERS OUT c (some s)) acts os := by
  induction h with
  | start =>
    obtain ⟨s, hst, hr⟩ := start_reached enc hs
    refine ⟨s, [], [], hst, ?_⟩
    rw [viewOf_related (hr r).related]
    exact hr r
  | step _ hadm hen ih =>
    obtain ⟨s, acts, os, rfl, hr⟩ := ih
    obtain ⟨ob, s', he, -, hr'⟩ := step_taken_fits hr hadm.1 hadm.2 hen
    refine ⟨s', _, _, ?_, hr'⟩
    change (rustStep OFFERS OUT _ (some s) _).2 = _
    rw [he]
  | refused _ _ hdis ih =>
    obtain ⟨s, acts, os, rfl, hr⟩ := ih
    have hn : ∀ o t, ¬ ClientTransition c r (viewOf OFFERS OUT c (some s)) _ o t :=
      fun o t ht => hdis ⟨o, t, ht⟩
    obtain ⟨he, -⟩ := step_refused hr (Or.inr (Or.inr hn))
    refine ⟨s, acts, os, ?_, hr⟩
    change (rustStep OFFERS OUT _ (some s) _).2 = _
    rw [he]

theorem rust_start (enc : Dhcp.Interface.Encoder) :
    (rustClient OFFERS OUT enc c).view (rustClient OFFERS OUT enc c).start = {} := by
  show viewOf OFFERS OUT c (startOf OFFERS OUT c) = {}
  unfold startOf
  split
  · next he =>
    obtain ⟨hc', hn'⟩ := he.choose_spec.choose_spec
    obtain ⟨ret', hn'', hm'⟩ := new_inv_configured (msg := readSlice) OFFERS OUT sliceRef
      sliceClone he.choose hc'
    rw [hn'] at hn''
    simp only [ok.injEq] at hn''
    subst hn''
    exact viewOf_related hm'.1
  · rfl

/-- The step obligation: an admitted, enabled action is taken, with an
observation and an allowed transition. -/
theorem rust_step (enc : Dhcp.Interface.Encoder) (hs : Supports OFFERS OUT c)
    (r : DhcpEngineSpec.Entropy) (st : Option (Client (Slice U8) OFFERS OUT)) (x : ClientAction)
    (hreach : (rustClient OFFERS OUT enc c).Reachable c r st)
    (hadm : (rustClient OFFERS OUT enc c).admits ((rustClient OFFERS OUT enc c).view st) x)
    (hen : ∃ o t, ClientTransition c r ((rustClient OFFERS OUT enc c).view st) x o t) :
    ∃ o, ((rustClient OFFERS OUT enc c).step r st x).1 = some o ∧
      ClientTransition c r ((rustClient OFFERS OUT enc c).view st) x o
        ((rustClient OFFERS OUT enc c).view ((rustClient OFFERS OUT enc c).step r st x).2) := by
  obtain ⟨s, acts, os, rfl, hr⟩ := reachable_reached enc hs hreach
  obtain ⟨ob, s', he, ht, -⟩ := step_taken_fits hr hadm.1 hadm.2 hen
  refine ⟨ob, ?_, ?_⟩
  · change (rustStep OFFERS OUT r (some s) x).1 = _
    rw [he]
  · change ClientTransition c r (viewOf OFFERS OUT c (some s)) x ob
      (viewOf OFFERS OUT c (rustStep OFFERS OUT r (some s) x).2)
    rw [he]
    exact ht

/-- The refusal obligation: an admitted action with no spec transition is
refused (no observation), and the client is unchanged. -/
theorem rust_refuse (enc : Dhcp.Interface.Encoder) (hs : Supports OFFERS OUT c)
    (r : DhcpEngineSpec.Entropy) (st : Option (Client (Slice U8) OFFERS OUT)) (x : ClientAction)
    (hreach : (rustClient OFFERS OUT enc c).Reachable c r st)
    (hadm : (rustClient OFFERS OUT enc c).admits ((rustClient OFFERS OUT enc c).view st) x)
    (hn : ¬ ∃ o t, ClientTransition c r ((rustClient OFFERS OUT enc c).view st) x o t) :
    ((rustClient OFFERS OUT enc c).step r st x).1 = none ∧
      (rustClient OFFERS OUT enc c).view ((rustClient OFFERS OUT enc c).step r st x).2 =
        (rustClient OFFERS OUT enc c).view st := by
  obtain ⟨s, acts, os, rfl, hr⟩ := reachable_reached enc hs hreach
  have hn' : ∀ o t, ¬ ClientTransition c r (viewOf OFFERS OUT c (some s)) x o t :=
    fun o t ht => hn ⟨o, t, ht⟩
  obtain ⟨he, -⟩ := step_refused hr (Or.inr (Or.inr hn'))
  change (rustStep OFFERS OUT r (some s) x).1 = none ∧
    viewOf OFFERS OUT c (rustStep OFFERS OUT r (some s) x).2 = viewOf OFFERS OUT c (some s)
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Every sound configuration that fits a machine is supported by the
client with its capacities. -/
theorem engine_supports {c : DhcpEngineSpec.ClientConfig} (hs : c.Sound) (hf : c.Fits) :
    Supports (usizeOf c.offerCapacity) (usizeOf c.outputCapacity) c :=
  ⟨configOf c, configures_of_fits hs hf, supported_of_fits hs hf⟩

end Proof

/-- The laws, at any capacities: the translated client `Client<B, OFFERS,
OUT>` meets every obligation of `Interface.ClientObligations c` but
`supportsRealistic`, for every spec configuration `c` and every `OFFERS`
and `OUT`, with an encoder that meets `Dhcp.Interface.CodecObligations`
for the send fields. Its `step` and `refuse` hold whenever the capacities
are those of `c` (`Supports`), on any target. -/
theorem rust_laws {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) (OFFERS OUT : Usize)
    (c : DhcpEngineSpec.ClientConfig) :
    DhcpEngineSpec.Interface.ClientLaws c (rustClient OFFERS OUT enc c) where
  start := rust_start enc
  step := fun _ hs r st x hreach hadm hen => rust_step enc hs r st x hreach hadm hen
  refuse := fun _ hs r st x hreach hadm hn => rust_refuse enc hs r st x hreach hadm hn
  admitsRealistic := fun _ _ _ _ x hrun hreal hfit => ⟨realistic_within hrun x hreal, hfit⟩
  receiveSound := receive_sound
  receiveConforming := by
    intro b w m hc hw
    obtain ⟨rd, hrd, -, -⟩ := id hc
    exact receive_conforming b w m (fits_usize (decode_length hrd).2) hc hw
  sendSound := fun _ _ h => DhcpEngineSpec.Satisfiable.clientSend_sound hcodec h
  sendComplete := fun _ h => DhcpEngineSpec.Satisfiable.clientSend_complete hcodec h

/-- The top theorem: the translated client with the capacities of `c`
(`engine enc c`) meets every obligation of `Interface.ClientObligations
c`, for every spec configuration `c`: the laws (`rust_laws`), and every
sound configuration that fits a machine is supported (`engine_supports`). -/
theorem client_obligations {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) (c : DhcpEngineSpec.ClientConfig) :
    DhcpEngineSpec.Interface.ClientObligations c (engine enc c) :=
  { rust_laws hcodec (usizeOf c.offerCapacity) (usizeOf c.outputCapacity) c with
    supportsRealistic := engine_supports }

/-- Every configuration `Client::new` accepts is a spec configuration
that `rustClient` supports. -/
theorem new_supports (OFFERS OUT : Usize) (enc : Dhcp.Interface.Encoder) (cfg : ClientConfig)
    {s : Client (Slice U8) OFFERS OUT}
    (hn : Client.new OFFERS OUT sliceRef sliceClone cfg = ok (some s)) :
    ∃ c, Configures OFFERS OUT cfg c ∧ (rustClient OFFERS OUT enc c).supports c := by
  obtain ⟨ret, hr, hm⟩ := client_start OFFERS OUT sliceRef sliceClone readSlice cfg
  rw [hn] at hr
  simp only [ok.injEq] at hr
  subst hr
  obtain ⟨c, hc, hsup, -⟩ := hm
  exact ⟨c, hc, cfg, hc, hsup⟩

/-! ## Non-vacuity: the spec's example configuration is supported -/

namespace Examples

/-- `Satisfiable.exampleClient` as a Rust configuration: an Ethernet
client with the RFC defaults, no stored settings, accepting the first
offer at once. -/
def exampleConfig : fictionet_engine_dhcp.ClientConfig where
  htype := 1#u8
  hw_addr := vec [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by scalar_tac)
  client_id := none
  prl := none
  vendor_class := none
  requested_ip := none
  requested_lease := none
  known_server := none
  maximum_size := 576#u16
  can_receive_unconfigured_unicast := false
  defaults := vec [] (by scalar_tac)
  host := HostContext.mk true true true true 7200#u32
  recognized_vendors := vec [] (by scalar_tac)
  acceptable_servers := none
  required_offer_parameters := vec [] (by scalar_tac)
  minimum_offer_lease := .Seconds 0#u32
  collect_milliseconds := 0#u64
  request_attempts := 4#u64
  reboot_fallback := false
  transaction_identifiers := .Random
  retransmission_identifiers := .Reuse

theorem example_configures :
    Configures 64#usize 64#usize exampleConfig DhcpEngineSpec.Satisfiable.exampleClient where
  defaults := rfl
  host := ⟨rfl, rfl, rfl, rfl, rfl⟩
  htype := rfl
  hwAddr := rfl
  clientId := rfl
  prl := rfl
  vendorClass := rfl
  requestedIp := rfl
  requestedLease := rfl
  knownServer := rfl
  maximumSize := rfl
  unicast := rfl
  recognizedVendors := rfl
  acceptableServers := rfl
  requiredOfferParameters := rfl
  minimumOfferLease := rfl
  collectMilliseconds := rfl
  requestAttempts := rfl
  rebootFallback := rfl
  transactionIdentifiers := rfl
  retransmissionIdentifiers := rfl
  initialRetry := rfl
  retry := rfl
  offerCapacity := rfl
  outputCapacity := rfl

/-- The spec's example configuration fits a machine. -/
theorem example_fits : DhcpEngineSpec.Satisfiable.exampleClient.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp [DhcpEngineSpec.Satisfiable.exampleClient, DhcpEngineSpec.Interface.ListFits,
      DhcpEngineSpec.Interface.DurationFits]

/-- The spec's example configuration, with its default capacities of 64
offers and 64 outputs, is one the translated client supports, both
directly and through `supportsRealistic`. -/
theorem example_supported (enc : Dhcp.Interface.Encoder) :
    (rustClient 64#usize 64#usize enc DhcpEngineSpec.Satisfiable.exampleClient).supports
      DhcpEngineSpec.Satisfiable.exampleClient ∧
    (engine enc DhcpEngineSpec.Satisfiable.exampleClient).supports
      DhcpEngineSpec.Satisfiable.exampleClient :=
  ⟨⟨exampleConfig, example_configures,
    ⟨DhcpEngineSpec.Satisfiable.exampleClient_sound, by decide,
      by simp [DhcpEngineSpec.Satisfiable.exampleClient]; scalar_tac⟩⟩,
    engine_supports DhcpEngineSpec.Satisfiable.exampleClient_sound example_fits⟩

end Examples

end DhcpClient

#print axioms DhcpClient.rust_laws
#print axioms DhcpClient.client_obligations
#print axioms DhcpClient.step_first
#print axioms DhcpClient.step_refused
#print axioms DhcpClient.refused_iff
#print axioms DhcpClient.rust_refused
#print axioms DhcpClient.new_supports
#print axioms DhcpClient.Examples.example_supported

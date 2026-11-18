import DhcpClientClose
import DhcpClientCounters
import DhcpClientAdapter
import DhcpClientConfiguration
import DhcpClientIdentified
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
  (`specEntropy`), and maps the observation back (`obs`);
* `receive` is the adapter over the translated `Received::new`;
* `send` is the spec adapter's `clientSend` over the encoder `enc`;
* `supports` (owner decision 1): `OUT` leaves room for six more outputs in a
  `usize`, and a Rust configuration is `c` with `c` `Supported`;
* `admits` (owner decision 1): the machine domain `SpecWithin` (the clock
  after the action, the entropy index and the try count within `LIMIT`)
  and the action's data fits (`ClientAction.Fits`).

`client_obligations`: every field of `Interface.ClientObligations c`, for
every `c`, with the send fields resting on an encoder that meets
`Dhcp.Interface.CodecObligations` (decision 9: the Rust encoder is the
encoder lane's; until it exists the encoder is a parameter).

Non-vacuity: `example_supported` (the spec's example configuration,
`Satisfiable.exampleClient`, is supported, with its default capacities)
and `admitsRealistic` (every action of a realistic run is admitted). -/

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

/-- A spec IPv4 address as a translated `u32`. -/
def u32Of (x : UInt32) : U32 := UScalar.ofNat x.toNat (by
  have := x.toNat_lt; simp only [UScalar.cMax, UScalar.rMax, U32.rMax]; omega)

theorem w32_u32Of (x : UInt32) : w32 (u32Of x) = x := by
  simp [w32, u32Of, UScalar.ofNat]

/-- A natural number as a translated `u64`, modulo 2^64. -/
def u64Of (n : Nat) : U64 := UScalar.ofNat (n % 2 ^ 64) (by
  have : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  simp only [UScalar.cMax, UScalar.rMax, U64.rMax]; omega)

theorem u64Of_val {n : Nat} (h : n < 2 ^ 64) : (u64Of n).val = n := by
  simp [u64Of, UScalar.ofNat]
  simpa using h

theorem map_u64Of {o : Option Nat} (h : ∀ t ∈ o, t < 2 ^ 64) : (o.map u64Of).map (·.val) = o := by
  cases o with
  | none => rfl
  | some t => simp [u64Of_val (h t rfl)]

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
  OUT.val + 6 ≤ Usize.max ∧ ∃ cfg, Configures OFFERS OUT cfg c ∧ Supported c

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
/-- A Rust action of `s` that stands for the spec action `x`, by choice. -/
noncomputable def rustAction (s : Client (Slice U8) OFFERS OUT) (x : ClientAction) :
    Option (Action (Slice U8)) :=
  if h : ∃ y, act readSlice s y = x ∧ (∀ m, y = .Receive m → Decoded id m) then some h.choose
  else none

/-- One step: the translated `step` on the Rust action for `x`, with the
entropy source made from the spec's. -/
noncomputable def stepOf (r : DhcpEngineSpec.Entropy) :
    Option (Client (Slice U8) OFFERS OUT) → ClientAction →
      ClientObservation × Option (Client (Slice U8) OFFERS OUT)
  | none, _ => (.consumed, none)
  | some s, x =>
    match rustAction OFFERS OUT s x with
    | none => (.consumed, some s)
    | some y =>
      match valueOf (Client.step sliceRef sliceClone (specEntropy r) s () y) with
      | some (o, s') => ((obs readSlice s o).getD .consumed, some s')
      | none => (.consumed, some s)

/-- The translated client as an `Interface.Client` for `c`. -/
noncomputable def rustClient (enc : Dhcp.Interface.Encoder) (c : DhcpEngineSpec.ClientConfig) :
    DhcpEngineSpec.Interface.Client (Option (Client (Slice U8) OFFERS OUT)) where
  start := startOf OFFERS OUT c
  step := stepOf OFFERS OUT
  view := viewOf OFFERS OUT c
  receive := receive
  send := DhcpEngineSpec.Satisfiable.clientSend enc
  supports := Supports OFFERS OUT
  admits := fun a x => SpecWithin a x ∧ x.Fits c

end Impl

/-! ## The proof -/

section Proof

variable {OFFERS OUT : Usize} {c : DhcpEngineSpec.ClientConfig}

theorem viewOf_related {s : Client (Slice U8) OFFERS OUT} {a : ClientState}
    (h : Related readSlice c s a) : viewOf OFFERS OUT c (some s) = a := by
  have he : ∃ a, Related readSlice c s a := ⟨a, h⟩
  simp only [viewOf]
  rw [dite_eq_left_of_eq_true (eq_true he)]
  exact related_unique he.choose_spec h

/-- From a reached client, an enabled action in the domain is taken: the
step is a spec transition to the view of the new client, which is
reached again. -/
theorem step_taken (hOUT : OUT.val + 6 ≤ Usize.max) {r : DhcpEngineSpec.Entropy}
    {s : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached readSlice c r s a acts os) {x : ClientAction}
    (hw : SpecWithin a x) (hf : x.Fits c) (hen : ∃ o t, ClientTransition c r a x o t) :
    ∃ ob s', stepOf OFFERS OUT r (some s) x = (ob, some s') ∧
      ClientTransition c r a x ob (viewOf OFFERS OUT c (some s')) ∧
      Reached readSlice c r s' (viewOf OFFERS OUT c (some s')) (acts ++ [x]) (os ++ [ob]) := by
  have hex := convert hr.related x hw hf
  have hra : rustAction OFFERS OUT s x = some hex.choose := by
    simp only [rustAction]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hy, hyd⟩ := hex.choose_spec
  have hyw := within_of_act hy hw
  obtain ⟨o, s', hs, -, -, hres⟩ := step_spec (inst := sliceRef) (cl := sliceClone)
    slice_bytes slice_faithful (specEntropy_rel r) hOUT hr.related hr.inv hr.settled hex.choose hyd
  rw [hy] at hres
  rcases hres with ⟨ob, a', hob, ht, h', hi', hs'⟩ | ⟨-, -, hn | hn⟩
  · have hv := viewOf_related (OFFERS := OFFERS) h'
    refine ⟨ob, s', ?_, hv ▸ ht, hv ▸ ⟨.append hr.run ht, h', hi', hs'⟩⟩
    simp only [stepOf, hra, valueOf_ok hs, hob, Option.getD_some]
  · exact absurd hyw hn
  · obtain ⟨o', t, ht⟩ := hen
    exact absurd ht (hn o' t)

/-- Every reachable state of `rustClient` is a reached client whose view
is the spec state it stands for. -/
theorem reachable_reached (enc : Dhcp.Interface.Encoder) (hs : Supports OFFERS OUT c)
    {r : DhcpEngineSpec.Entropy} {st : Option (Client (Slice U8) OFFERS OUT)}
    (h : (rustClient OFFERS OUT enc c).Reachable c r st) :
    ∃ s acts os, st = some s ∧ Reached readSlice c r s (viewOf OFFERS OUT c (some s)) acts os := by
  induction h with
  | start =>
    obtain ⟨-, cfg, hc, hsup⟩ := hs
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
      refine ⟨he.choose_spec.choose, [], [], ?_, ?_⟩
      · show startOf OFFERS OUT c = _
        unfold startOf
        rw [dite_eq_left_of_eq_true (eq_true he)]
      · rw [viewOf_related h0]
        exact ⟨.nil hsup0.1, h0, hi0, settled_start c⟩
  | step _ hadm hen ih =>
    obtain ⟨s, acts, os, rfl, hr⟩ := ih
    obtain ⟨ob, s', he, -, hr'⟩ := step_taken hs.1 hr hadm.1 hadm.2 hen
    refine ⟨s', _, _, ?_, hr'⟩
    change (stepOf OFFERS OUT _ (some s) _).2 = _
    rw [he]

/-- The top theorem: the translated client meets every obligation of
`Interface.ClientObligations c`, for every spec configuration `c`, with
an encoder that meets `Dhcp.Interface.CodecObligations` for the send
fields. -/
theorem client_obligations {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) (c : DhcpEngineSpec.ClientConfig) :
    DhcpEngineSpec.Interface.ClientObligations c (rustClient OFFERS OUT enc c) where
  start := by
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
  step := by
    intro _ hs r st x hreach hadm hen
    obtain ⟨s, acts, os, rfl, hr⟩ := reachable_reached enc hs hreach
    obtain ⟨ob, s', he, ht, -⟩ := step_taken hs.1 hr hadm.1 hadm.2 hen
    change ClientTransition c r (viewOf OFFERS OUT c (some s)) x
      (stepOf OFFERS OUT r (some s) x).1 (viewOf OFFERS OUT c (stepOf OFFERS OUT r (some s) x).2)
    rw [he]
    exact ht
  admitsRealistic := fun _ _ _ _ x hrun hreal hfit => ⟨realistic_within hrun x hreal, hfit⟩
  receiveSound := receive_sound
  receiveConforming := by
    intro b w m hc hw
    obtain ⟨rd, hrd, -, -⟩ := id hc
    exact receive_conforming b w m (fits_usize (decode_length hrd).2) hc hw
  sendSound := fun _ _ h => DhcpEngineSpec.Satisfiable.clientSend_sound hcodec h
  sendComplete := fun _ h => DhcpEngineSpec.Satisfiable.clientSend_complete hcodec h

end Proof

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

/-- The spec's example configuration, with its default capacities of 64
offers and 64 outputs, is one the translated client supports. -/
theorem example_supported (enc : Dhcp.Interface.Encoder) :
    (rustClient 64#usize 64#usize enc DhcpEngineSpec.Satisfiable.exampleClient).supports
      DhcpEngineSpec.Satisfiable.exampleClient :=
  ⟨by scalar_tac, exampleConfig, example_configures,
    ⟨DhcpEngineSpec.Satisfiable.exampleClient_sound, by decide,
      by simp [DhcpEngineSpec.Satisfiable.exampleClient]; scalar_tac⟩⟩

end Examples

end DhcpClient

#print axioms DhcpClient.client_obligations
#print axioms DhcpClient.Examples.example_supported

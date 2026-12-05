module

public import NetworkRefinement
public import WireProofs.Step.Create
public import WireProofs.Step.View
public import WireProofs.Step.Deliver
public import WireProofs.Step.Wake
public import WireProofs.Step.Take

@[expose] public section

/-! # The translated network meets the spec

`translated` is the spec's `Implementation` made of the Aeneas translation of
`network/src/lib.rs`: `create` asks the translated `Size::of` for the memory
the configuration needs, builds the configuration over it with the
translated setup calls and hands it to `Network::new`; a step picks the port
with the translated `at` and calls the translated `step`; a pull picks the
port and calls the network's translated `Source::next`. The adapter only
converts between the spec's values and the translation's.

`step_spec` is the theorem of the translated `step`, composed of the theorems
of the functions it calls. `sim` is the simulation: a machine stands for a
model state (`NetModel.Inv`), and its configuration is the value the setup
calls built, over the memory `Size::of` names. `translated_refines` is every
obligation of `NetworkSpec.RequiredRefinement`, with no hypothesis. The
theorems after it state what follows for every execution of the translated
network.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetSetup NetModel
open fictionet_codec.machine

namespace NetRefines

/-! ## The translated `step` -/

/-- Moving the clock keeps the machine standing for the model. -/
theorem inv_advance {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State} (inv : Inv c m s)
    (now t : Time) (ht : tval t = max s.now (tval now)) :
    Inv c { m with now := t } (NetworkSpec.advance s (tval now)) :=
  ⟨inv.config, inv.lanes_len, inv.lane_len, inv.firsts, ht, inv.taken, inv.delivered, inv.drops,
    inv.held, fun t ht =>
      ⟨(inv.lanes t ht).heap, (inv.lanes t ht).rows, (inv.lanes t ht).count, (inv.lanes t ht).first⟩⟩

/-- The translated `step` refines the spec's `step` at the machine's current
port: the machine it leaves stands for the model's next state, and it answers
with whether the port has a link, the model's wake, the packets the model
refuses, and the model's notes after the ones given. The configuration and
the current port are unchanged. -/
theorem step_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State) (inv : Inv c m s)
    (r : NetReach.Reach c s) (now : Time) (inputs : List Packet)
    (notes : List (fictionet_network.Dropped Packet)) :
    fictionet_network.Network.step mem listSource collect m now inputs notes ⦃ x =>
      Inv c x.2.1 (NetworkSpec.step s (tval now) m.«at».val (inputs.map bytesOf)).1 ∧
      x.1.1 = (NetworkSpec.step s (tval now) m.«at».val (inputs.map bytesOf)).2.accepted ∧
      x.1.2.map (·.val) = (NetworkSpec.step s (tval now) m.«at».val (inputs.map bytesOf)).2.wake ∧
      x.2.2.1.map bytesOf =
        (NetworkSpec.step s (tval now) m.«at».val (inputs.map bytesOf)).2.refused ∧
      (∃ ds, x.2.2.2 = notes ++ ds ∧ ds.map noteOf =
        (NetworkSpec.step s (tval now) m.«at».val (inputs.map bytesOf)).2.drops.map shown) ∧
      x.2.1.config = m.config ∧ x.2.1.«at» = m.«at» ⦄ := by
  have cfg : s.config = c := (NetReach.good r).config
  unfold fictionet_network.Network.step
  dsimp only
  obtain ⟨t, ht, htv⟩ : ∃ t : Time,
      (if m.now < now then ok now else ok m.now : Result Time) = ok t ∧
        tval t = max s.now (tval now) := by
    rw [← inv.now]
    split
    · refine ⟨now, rfl, ?_⟩
      have : tval m.now < tval now := by unfold tval; scalar_tac
      omega
    · refine ⟨m.now, rfl, ?_⟩
      have : ¬ tval m.now < tval now := by unfold tval; scalar_tac
      omega
  rw [ht, bind_ok]
  have inv1 := inv_advance inv now t htv
  have r1 := NetReach.advance r (tval now)
  step with attached_spec m.config c inv.config m.«at» as ⟨b, hb⟩
  subst hb
  by_cases att : m.«at».val < c.links.length
  · simp only [att, decide_true, ↓reduceIte]
    apply WP.spec_bind (NetTake.take_spec c _ _ inv1 r1 inputs notes att)
    rintro ⟨m2, rest, notes2⟩ ⟨inv2, r2, hrest, ⟨ds, hn, hd⟩, hc, ha⟩
    dsimp only at inv2 r2 hrest hn hd hc ha ⊢
    step with NetWake.wake_spec c m2 _ inv2 r2 as ⟨w, hw⟩
    rw [NetworkSpec.step_valid (by rw [cfg]; exact att)]
    exact ⟨inv2, rfl, hw, hrest, ⟨ds, hn, hd⟩, hc, ha⟩
  · simp only [att, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    step with NetWake.wake_spec c _ _ inv1 r1 as ⟨w, hw⟩
    rw [NetworkSpec.step_invalid (by rw [cfg]; exact att)]
    exact ⟨inv1, rfl, hw, rfl, [], by simp, rfl⟩

/-! ## The adapter -/

/-- A port as a machine word. A port too large for one has no link, and
becomes the largest machine word, which has no link either (`port_sat`). -/
def usizeSat (n : Nat) : Usize :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then UScalar.ofNatCore n h
  else UScalar.ofNatCore (2 ^ UScalarTy.Usize.numBits - 1)
    (by have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega)

/-- What the translated `step` returns: whether the port has a link and the
wake, the packets it did not take, and the notes of those it dropped. -/
abbrev StepResult := (Bool × Option U128) × List Packet × List (fictionet_network.Dropped Packet)

/-- A step's answer as the spec shows it. -/
def stepResult (r : StepResult) : NetworkSpec.VisibleStep :=
  ⟨r.1.1, r.2.2.map noteOf, r.2.1.map bytesOf, r.1.2.map (·.val)⟩

/-- The port picked with the translated `at`, then the translated `step`,
with the packets as a list and no notes yet. -/
def stepCall (m : Net) (now : Time) (port : Nat) (packets : List Packet) :
    Result (Net × StepResult) := do
  let (m1, _) ← fictionet_network.Network.impl.at mem m (usizeSat port)
  let (out, m2, rest, notes) ← fictionet_network.Network.step mem listSource collect m1 now packets []
  ok (m2, (out, rest, notes))

/-- A step. A time past 64 bits is not a world time and gets no answer. -/
def stepAt (m : Net) (now : Nat) (port : Nat) (packets : List Packet) :
    Option (Net × StepResult) :=
  match NetCreate.scalarOf .U64 now with
  | none => none
  | some t => NetCreate.toOption (stepCall m t port packets)

/-- The port picked with the translated `at`, then the network's translated
`Source::next`. -/
def nextCall (m : Net) (port : Nat) :
    Result (Net × Option (fictionet_network.Delivery Packet)) := do
  let (m1, _) ← fictionet_network.Network.impl.at mem m (usizeSat port)
  let (o, m2) ← (fictionet_network.Network.Insts.Fictionet_codecMachineSourceDelivery mem).next m1
  ok (m2, o)

/-- A pull. -/
def nextAt (m : Net) (port : Nat) :
    Option (Net × Option (fictionet_network.Delivery Packet)) :=
  NetCreate.toOption (nextCall m port)

/-- The translated network as the spec's implementation. -/
def translated : NetworkSpec.Implementation where
  Machine := Net
  PacketBytes := Packet
  StepResult := StepResult
  NextResult := Option (fictionet_network.Delivery Packet)
  create := NetCreate.create
  step := stepAt
  next := nextAt
  view := NetView.view
  bytes := bytesOf
  stepResult := stepResult
  nextResult o := o.map deliveryOf

/-! ## What the adapter's calls do -/

/-- The machine set to another port stands for the same model state. -/
theorem inv_at {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (port : Usize) : Inv c { m with «at» := port } s :=
  ⟨inv.config, inv.lanes_len, inv.lane_len, inv.firsts, inv.now, inv.taken, inv.delivered,
    inv.drops, inv.held, inv.lanes⟩

/-- A port as a machine word is that port, or neither has a link: the links
are counted by a machine word. -/
theorem port_sat {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (port : Nat) :
    (usizeSat port).val = port ∨
      (¬ port < c.links.length ∧ ¬ (usizeSat port).val < c.links.length) := by
  have fits : c.links.length ≤ Usize.max := by
    rw [← inv.lanes_len]
    exact m.lanes.property
  have h1 := Usize.max_def
  have h2 : Usize.numBits = UScalarTy.Usize.numBits := Usize.numBits_def
  rw [h2] at h1
  have pos := Nat.two_pow_pos UScalarTy.Usize.numBits
  by_cases h : port < 2 ^ UScalarTy.Usize.numBits
  · left
    simp only [usizeSat, h, ↓reduceDIte]
    rfl
  · right
    have e : (usizeSat port).val = 2 ^ UScalarTy.Usize.numBits - 1 := by
      simp only [usizeSat, h, ↓reduceDIte]
      rfl
    rw [e]
    omega

/-- A step at a port as a machine word is the spec's step at that port. -/
theorem step_sat {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (r : NetReach.Reach c s) (now port : Nat)
    (packets : List NetworkSpec.Bytes) :
    NetworkSpec.step s now (usizeSat port).val packets = NetworkSpec.step s now port packets := by
  have cfg : s.config = c := (NetReach.good r).config
  rcases port_sat inv port with e | ⟨h1, h2⟩
  · rw [e]
  · rw [NetworkSpec.step_invalid (by rw [cfg]; exact h2),
      NetworkSpec.step_invalid (by rw [cfg]; exact h1)]

/-- A pull at a port as a machine word is the spec's pull at that port. -/
theorem next_sat {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (r : NetReach.Reach c s) (port : Nat) :
    NetworkSpec.next s (usizeSat port).val = NetworkSpec.next s port := by
  have cfg : s.config = c := (NetReach.good r).config
  rcases port_sat inv port with e | ⟨h1, h2⟩
  · rw [e]
  · rw [next_unattached s _ (by rw [cfg]; exact h2), next_unattached s _ (by rw [cfg]; exact h1)]

/-- The adapter's step call answers, with the spec's step at that time and
port. -/
theorem stepCall_spec (c : NetworkSpec.Config) (m : Net)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) (now : Time) (port : Nat)
    (packets : List Packet) :
    stepCall m now port packets ⦃ x =>
      Inv c x.1 (NetworkSpec.step s (tval now) port (packets.map bytesOf)).1 ∧
      x.1.config = m.config ∧
      stepResult x.2 = (NetworkSpec.step s (tval now) port (packets.map bytesOf)).2.erase ⦄ := by
  unfold stepCall
  apply WP.spec_bind (NetBasics.at_spec m (usizeSat port))
  rintro ⟨m1, back⟩ ⟨hm1, _⟩
  dsimp only at hm1 ⊢
  subst hm1
  apply WP.spec_bind (step_spec c _ s (inv_at inv (usizeSat port)) r now packets [])
  rintro ⟨out, m2, rest, notes⟩ ⟨inv2, hacc, hwake, hrest, ⟨ds, hn, hd⟩, hc, _⟩
  dsimp only at inv2 hacc hwake hrest hn hd hc ⊢
  rw [step_sat inv r] at inv2 hacc hwake hrest hd
  apply (spec_ok _).2
  refine ⟨inv2, hc, ?_⟩
  rw [List.nil_append] at hn
  subst hn
  simp only [stepResult, NetworkSpec.StepOutput.erase, NetworkSpec.VisibleStep.mk.injEq]
  exact ⟨hacc, hd, hrest, hwake⟩

/-- The adapter's pull call answers, with the spec's pull at that port. -/
theorem nextCall_spec (c : NetworkSpec.Config) (m : Net)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) (port : Nat) :
    nextCall m port ⦃ x =>
      Inv c x.1 (NetworkSpec.next s port).1 ∧ x.1.config = m.config ∧
      x.2.map deliveryOf = (NetworkSpec.next s port).2.map NetworkSpec.Delivery.erase ⦄ := by
  unfold nextCall
  apply WP.spec_bind (NetBasics.at_spec m (usizeSat port))
  rintro ⟨m1, back⟩ ⟨hm1, _⟩
  dsimp only at hm1 ⊢
  subst hm1
  apply WP.spec_bind (NetDeliver.next_spec c _ s (inv_at inv (usizeSat port)) r)
  rintro ⟨o, m2⟩ ⟨inv2, ho, hc, _⟩
  dsimp only at inv2 ho hc ⊢
  rw [next_sat inv r] at inv2 ho
  exact (spec_ok _).2 ⟨inv2, hc, ho⟩

/-- A step at a 64-bit time answers, with the spec's step. -/
theorem stepAt_spec (c : NetworkSpec.Config) (m : Net)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) (now port : Nat)
    (packets : List Packet) (timely : now < NetworkSpec.Limit) :
    ∃ x, stepAt m now port packets = some x ∧
      Inv c x.1 (NetworkSpec.step s now port (packets.map bytesOf)).1 ∧
      x.1.config = m.config ∧
      stepResult x.2 = (NetworkSpec.step s now port (packets.map bytesOf)).2.erase := by
  obtain ⟨t, ht, htv⟩ := NetCreate.scalarOf_fits (ty := .U64) (n := now)
    (by simpa [NetworkSpec.Limit] using timely)
  have e : tval t = now := htv
  obtain ⟨x, hx, hp⟩ := NetCreate.toOption_spec (stepCall_spec c m s inv r t port packets)
  rw [e] at hp
  refine ⟨x, ?_, hp⟩
  simp only [stepAt, ht]
  exact hx

/-- A step at a time past 64 bits gets no answer. -/
theorem stepAt_late (m : Net) (now port : Nat) (packets : List Packet)
    (late : ¬ now < NetworkSpec.Limit) : stepAt m now port packets = none := by
  have h : ¬ now < 2 ^ UScalarTy.U64.numBits := by simpa [NetworkSpec.Limit] using late
  simp only [stepAt, NetCreate.scalarOf, h, ↓reduceDIte]

/-- A pull answers, with the spec's pull. -/
theorem nextAt_spec (c : NetworkSpec.Config) (m : Net)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) (port : Nat) :
    ∃ x, nextAt m port = some x ∧
      Inv c x.1 (NetworkSpec.next s port).1 ∧ x.1.config = m.config ∧
      x.2.map deliveryOf = (NetworkSpec.next s port).2.map NetworkSpec.Delivery.erase :=
  NetCreate.toOption_spec (nextCall_spec c m s inv r port)

/-- Every byte string this platform can index is a packet. -/
theorem bytes_cover_indexable (bytes : NetworkSpec.Bytes) (fits : bytes.length ≤ Usize.max) :
    ∃ packet : Packet, bytesOf packet = bytes := by
  refine ⟨Slice.from (bytes.map (fun u => (⟨u.toBitVec⟩ : U8)))
    (by rw [List.length_map]; exact fits), ?_⟩
  simp only [bytesOf, Slice.from_val, NetHeader.specBytes, List.map_map]
  conv_rhs => rw [← List.map_id bytes]
  apply List.map_congr_left
  intro u _
  rfl

/-- The portable packet floor required by the spec. -/
theorem bytes_cover (bytes : NetworkSpec.Bytes) (short : bytes.length < 2 ^ 32) :
    ∃ packet : Packet, bytesOf packet = bytes := by
  apply bytes_cover_indexable bytes
  have room : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-! ## The simulation -/

/-- The translated network follows the model. A machine stands for a model
state, and its configuration, lookup trees included, is the value the setup
calls built from the spec's configuration over the memory `Size::of` names. -/
def sim : NetworkSpec.Simulation translated where
  Inv c m s := NetModel.Inv c m s ∧ NetCreate.build c = ok m.config ∧ NetCreate.Sized m.config c
  bytes_cover := bytes_cover
  creation := fun c valid small => NetCreate.creates c valid (NetCreate.small_room c small)
  created := fun c m valid made => NetCreate.created c valid m made
  represents := fun c m model _ reach inv => NetView.view_represents c m model inv.1 reach
  step_answers := by
    intro c m model now source packets valid reach inv timely
    obtain ⟨x, hx, _⟩ := stepAt_spec c m model inv.1 reach now source packets timely
    exact ⟨x, hx⟩
  step_follows := by
    intro c m model now source packets after output valid reach inv stepped
    change stepAt m now source packets = some (after, output) at stepped
    by_cases timely : now < NetworkSpec.Limit
    · obtain ⟨x, hx, hinv, hc, hout⟩ :=
        stepAt_spec c m model inv.1 reach now source packets timely
      rw [stepped] at hx
      cases hx
      exact ⟨⟨hinv, by rw [hc]; exact inv.2.1, by rw [hc]; exact inv.2.2⟩, hout⟩
    · rw [stepAt_late m now source packets timely] at stepped
      cases stepped
  next_answers := by
    intro c m model port _ reach inv
    obtain ⟨x, hx, _⟩ := nextAt_spec c m model inv.1 reach port
    exact ⟨x, hx⟩
  next_follows := by
    intro c m model port after output _ reach inv pulled
    change nextAt m port = some (after, output) at pulled
    obtain ⟨x, hx, hinv, hc, hout⟩ := nextAt_spec c m model inv.1 reach port
    rw [pulled] at hx
    cases hx
    exact ⟨⟨hinv, by rw [hc]; exact inv.2.1, by rw [hc]; exact inv.2.2⟩, hout⟩

/-! ## The results -/

/-- `Network::new`, handed a configuration the setup calls built and the
network's own memory for it, gives a machine that shows the spec's initial
state. -/
theorem new_represents (cfg : NetSetup.Config) (c : NetworkSpec.Config) (built : CInv cfg c)
    (memory : Tables) (hlanes : memory.lanes.val.length = c.links.length)
    (hrows : ∀ t (ht : t < memory.lanes.val.length),
      (memory.lanes.val[t]).rows.val.length = roomOf c t)
    (horder : memory.order.val.length = c.links.length)
    (hplaces : memory.places.val.length = c.links.length)
    (htimes : memory.times.val.length = c.links.length) :
    fictionet_network.Network.new mem cfg memory ⦃ r => ∃ m, r = some m ∧
      NetworkSpec.Represents translated m (NetworkSpec.initial c) ⦄ := by
  apply WP.spec_mono (NetCreate.new_inv cfg c built memory hlanes hrows horder hplaces htimes)
  rintro r ⟨m, rfl, inv, _⟩
  exact ⟨m, rfl, NetView.view_represents c m (NetworkSpec.initial c) inv ⟨[], NetworkSpec.Run.empty⟩⟩

/-- The translated network meets every obligation of the spec. -/
theorem translated_refines : NetworkSpec.RequiredRefinement translated :=
  NetworkSpec.RequiredRefinement.of_simulation sim

/-- Every execution of the translated network has a run of the model behind
it, with the same calls and answers and standing for the machine, in which
every packet pulled was taken by an earlier step. -/
theorem provenance : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    ∃ modelHistory model, NetworkSpec.Run c (NetworkSpec.initial c) modelHistory model ∧
      modelHistory.map NetworkSpec.Entry.erase = history ∧
      NetworkSpec.Represents translated m model ∧ NetworkSpec.Provenance modelHistory :=
  translated_refines.provenance

/-- The sending port in a translated delivery is the port of the earlier
accepted occurrence, even if the bytes claim a different network source. -/
theorem delivery_origin {c m history} (valid : c.Valid)
    (exec : NetworkSpec.Execution translated c m history) {i port : Nat}
    {delivery : NetworkSpec.VisibleDelivery}
    (delivered : history[i]? = some ⟨.next port, .pulled (some delivery)⟩) :
    ∃ (j now index : Nat) (packets : List NetworkSpec.Bytes) (output : NetworkSpec.VisibleStep),
      j < i ∧ history[j]? = some ⟨.step now delivery.source packets, .stepped output⟩ ∧
      output.accepted = true ∧ index + output.refused.length < packets.length ∧
      packets[index]? = some delivery.bytes := by
  obtain ⟨mh, _, run, erased, _, _⟩ := provenance c m history valid exec
  rw [← erased] at delivered ⊢
  obtain ⟨j, now, index, packets, output, earlier, sent, accepted, within, bytes, _⟩ :=
    NetworkSpec.visible_provenance run delivered
  exact ⟨j, now, index, packets, output, earlier, sent, accepted, within, bytes⟩

/-- Whatever an execution pulls at a port, the configured routes send there:
its bytes have a destination, and the routes give that port for it. -/
theorem contained : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    NetworkSpec.VisibleContained c history :=
  translated_refines.containment

/-- After any execution the machine shows the configuration it was created
with, and the run of the model behind it kept that configuration before and
after every call. -/
theorem routes_fixed : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    (NetView.view m).config.Same c ∧
    ∃ modelHistory model, NetworkSpec.Run c (NetworkSpec.initial c) modelHistory model ∧
      modelHistory.map NetworkSpec.Entry.erase = history ∧
      NetworkSpec.Represents translated m model ∧ NetworkSpec.RoutesFixed c modelHistory model :=
  translated_refines.routes_fixed

/-- After any execution every packet taken is counted once: delivered,
dropped, or held. -/
theorem counted : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    (NetView.view m).taken =
      (NetView.view m).delivered + (NetView.view m).drops.total + (NetView.view m).held.length :=
  translated_refines.counted

/-- When no bytes are routed to a gateway port, no execution pulls a packet
at a gateway port. -/
theorem no_gateway : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    NetworkSpec.NoGatewayRoute c → NetworkSpec.VisibleNoGatewayDelivery c history :=
  translated_refines.no_gateway

/-- When no configured route's port is a gateway, nothing is ever pulled at a
gateway port, whatever bytes are sent. A world with no gateway port is the
case where the premise holds with nothing to check, and what leaves such a
world rests on the untranslated edge attaching only to gateway ports. -/
theorem no_gateway_routes : ∀ c m history, c.Valid →
    NetworkSpec.Execution translated c m history → (∀ r ∈ c.routes, r.port ∉ c.gateways) →
    ∀ e ∈ history, ∀ bytes port, port ∈ c.gateways →
      e.action = .next port → e.output ≠ .pulled (some bytes) :=
  fun c m history valid exec none =>
    no_gateway c m history valid exec (NetworkSpec.no_route_to_gateway none)

/-- After any execution the machine's configuration, lookup trees included,
is the value the setup calls built from the spec's configuration: no packet
changes what the machine routes with. -/
theorem config_fixed : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    NetCreate.build c = ok m.config := by
  intro c m history valid exec
  obtain ⟨_, _, _, _, inv⟩ := sim.lift c m history valid exec
  exact inv.2.1

/-- The machine's memory is fixed by its configuration: after any execution
it is exactly the memory `Size::of` and the configuration's links name. A
lane per link with a row for each packet the link holds, a row per link in
each part of `firsts`, and the configuration's rows: a link and a gateway
flag per port, a row per route, and the lookup nodes of each family. -/
theorem memory_bound : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    m.lanes.val.length = c.links.length ∧
    (∀ t (ht : t < m.lanes.val.length), (m.lanes.val[t]).rows.val.length = roomOf c t) ∧
    m.firsts.order.val.length = c.links.length ∧ m.firsts.rows.val.length = c.links.length ∧
    m.firsts.times.val.length = c.links.length ∧
    m.config.links.val.length = c.links.length ∧ m.config.gateways.val.length = c.links.length ∧
    m.config.routing.routes.val.length = c.routes.length ∧
    m.config.routing.v4.val.length = 1 + 32 * routesOf false c.routes ∧
    m.config.routing.v6.val.length = 1 + 128 * routesOf true c.routes := by
  intro c m history valid exec
  obtain ⟨_, _, _, _, inv, _, sized⟩ := sim.lift c m history valid exec
  exact ⟨inv.lanes_len, inv.lane_len, inv.firsts.links.cap, inv.firsts.links.rows_len,
    inv.firsts.links.times_len, sized.links, sized.gateways, sized.routes, sized.v4, sized.v6⟩

/-- The public `held()` is the number of packets in links, and every packet
taken is delivered, dropped or held: after any execution, taken = delivered
+ dropped + held on the machine's own counters. -/
theorem held_counted : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    m.held.val = (NetView.view m).held.length ∧
      m.taken.val = m.delivered.val + (countsOf m.drops).total + m.held.val := by
  intro c m history valid exec
  obtain ⟨modelHistory, model, run, _, inv⟩ := sim.lift c m history valid exec
  have reach : NetReach.Reach c model := ⟨modelHistory, run⟩
  have counted := (NetReach.good reach).counted
  have shown := (NetView.view_represents c m model inv.1 reach).2.2.1.length_eq
  rw [List.length_map] at shown
  unfold NetworkSpec.Accounted at counted
  rw [← inv.1.taken, ← inv.1.delivered, ← inv.1.drops, ← inv.1.held] at counted
  exact ⟨by rw [inv.1.held, shown], counted⟩

/-- Held packet payloads are bounded too: every row contains a whole packet
of at most 65,575 bytes, as required by the outer IP length fields. -/
theorem held_bytes_bound : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    ∀ row ∈ (NetView.view m).held, row.1.length ≤ 65575 := by
  intro c m history valid exec row member
  obtain ⟨model, mh, run, _, rep⟩ := translated_refines.trace_lift c m history valid exec
  obtain ⟨h, held, rfl⟩ := List.mem_map.1 (rep.2.2.1.mem_iff.mp member)
  obtain ⟨address, read, _⟩ := (NetworkSpec.run_good run).routed h held
  exact NetworkSpec.destination_length read

/-- After any execution the machine shows the configuration it was created
with, and its clock is the latest time a step was called with. -/
theorem trusted_fixed : ∀ c m history, c.Valid → NetworkSpec.Execution translated c m history →
    (NetView.view m).config.Same c ∧
      (NetView.view m).now = (NetworkSpec.times history).foldl max 0 :=
  NetworkSpec.trusted_fixed translated_refines

/-- The hosts cannot move the trusted state. Two executions of one
configuration hold the very same configuration value, lookup trees
included, whatever packets were sent in either, from whatever ports, and
whatever was pulled. Stepped at the same times, their clocks agree
too. -/
theorem untrusted_cannot_move_trusted : ∀ c m1 history1 m2 history2, c.Valid →
    NetworkSpec.Execution translated c m1 history1 →
    NetworkSpec.Execution translated c m2 history2 →
    m1.config = m2.config ∧
      (NetworkSpec.times history1 = NetworkSpec.times history2 → tval m1.now = tval m2.now) := by
  intro c m1 history1 m2 history2 valid e1 e2
  have b1 := config_fixed c m1 history1 valid e1
  have b2 := config_fixed c m2 history2 valid e2
  rw [b1] at b2
  exact ⟨by simpa using b2, fun same =>
    (NetworkSpec.untrusted_cannot_move_trusted translated_refines c m1 history1 m2 history2
      valid e1 e2 same).2⟩

/-- The obligations are about real executions: on a configuration every
32-bit machine can index, the translated network makes every run of the
model whose step times are 64-bit and whose packets are shorter than `2 ^ 32`
bytes. Some execution shows exactly the run's observations and ends in a
machine that stands for the run's last state. -/
theorem realizes (c : NetworkSpec.Config) (valid : c.Valid) (small : c.Small) :
    ∀ history last, NetworkSpec.Run c (NetworkSpec.initial c) history last →
      NetworkSpec.Askable history →
      ∃ m, NetworkSpec.Execution translated c m (history.map NetworkSpec.Entry.erase) ∧
        NetworkSpec.Represents translated m last :=
  NetworkSpec.realizes translated_refines c valid small

/-- The translated network really delivers to a configured gateway in the
example world. Thus its no-gateway result needs its routing premise. -/
theorem gateway_reachable :
    ∃ m, NetworkSpec.Execution translated NetworkSpec.exampleConfig m
      (NetworkSpec.gatewayHistory.map NetworkSpec.Entry.erase) ∧
      ¬ NetworkSpec.VisibleNoGatewayDelivery NetworkSpec.exampleConfig
        (NetworkSpec.gatewayHistory.map NetworkSpec.Entry.erase) := by
  obtain ⟨m, exec, _⟩ := realizes NetworkSpec.exampleConfig NetworkSpec.example_config_valid
    NetworkSpec.example_config_small _ _ NetworkSpec.gateway_reachable.1 NetworkSpec.gateway_askable
  refine ⟨m, exec, ?_⟩
  intro none
  exact none
    ⟨.next 2, .pulled (some ⟨0, 0, NetworkSpec.outbound⟩)⟩
    (by simp [NetworkSpec.gatewayHistory, NetworkSpec.Entry.erase, NetworkSpec.Observation.erase, NetworkSpec.Delivery.erase])
    ⟨0, 0, NetworkSpec.outbound⟩ 2 (by decide) rfl rfl

/-- An infinite actual execution sends a packet, delivers it at its gateway,
and keeps polling every port with its clock at the deadline. Its model is fair. -/
theorem fair_gateway_execution :
    ∃ states : Nat → translated.Machine, ∃ calls : Nat → NetworkSpec.Call translated,
      ∃ outputs : Nat → NetworkSpec.VisibleObservation,
      translated.create NetworkSpec.exampleConfig = some (states 0) ∧
      (∀ n, NetworkSpec.invoke translated (states n) (calls n) =
        some (states (n + 1), outputs n)) ∧
      NetworkSpec.Fair (NetworkSpec.trail NetworkSpec.exampleConfig (fun n => (calls n).action))
        (fun n => (calls n).action) ∧
      outputs 2 = .pulled (some ⟨0, 0, NetworkSpec.outbound⟩) ∧
      (∀ n, (NetView.view (states n)).now ≤ 5) := by
  classical
  obtain ⟨packet, bytes⟩ := bytes_cover NetworkSpec.outbound (by decide)
  let calls : Nat → NetworkSpec.Call translated := fun n =>
    if n = 0 then .step 0 0 [packet]
    else if n = 1 then .step 5 0 []
    else .next (n % 3)
  have actions : (fun n => (calls n).action) = NetworkSpec.gatewayCalls := by
    funext n
    by_cases h0 : n = 0
    · simp [calls, h0, NetworkSpec.Call.action, NetworkSpec.gatewayCalls, translated, bytes]
    by_cases h1 : n = 1
    · simp [calls, h1, NetworkSpec.Call.action, NetworkSpec.gatewayCalls]
    · simp [calls, h0, h1, NetworkSpec.Call.action, NetworkSpec.gatewayCalls]
  have timely : ∀ n, (calls n).Timely := by
    intro n
    by_cases h0 : n = 0
    · subst n; simp [calls, NetworkSpec.Call.Timely, NetworkSpec.Limit]
    by_cases h1 : n = 1
    · subst n; simp [calls, NetworkSpec.Call.Timely, NetworkSpec.Limit]
    · simp [calls, h0, h1, NetworkSpec.Call.Timely]
  obtain ⟨s0, made⟩ := translated_refines.creation NetworkSpec.exampleConfig
    NetworkSpec.example_config_valid NetworkSpec.example_config_small
  obtain ⟨states, outputs, start, invoked, rep, shown⟩ := sim.realizes_calls
    NetworkSpec.exampleConfig NetworkSpec.example_config_valid s0 made calls timely
  have models : ∀ n, NetworkSpec.trail NetworkSpec.exampleConfig (fun n => (calls n).action) n =
      NetworkSpec.gatewayStates n := by
    intro n
    rw [actions, NetworkSpec.gateway_states_trail]
  refine ⟨states, calls, outputs, by rw [start]; exact made, invoked, ?_, ?_, ?_⟩
  · rw [actions]
    rw [← funext NetworkSpec.gateway_states_trail]
    exact NetworkSpec.gateway_fair
  · have answer := shown 2
    rw [models, congrFun actions 2] at answer
    have expected :
        (NetworkSpec.evaluate (NetworkSpec.gatewayStates 2) (NetworkSpec.gatewayCalls 2)).2.erase =
          .pulled (some ⟨0, 0, NetworkSpec.outbound⟩) := by decide
    rw [expected] at answer
    exact answer.symm
  · intro n
    change (translated.view (states n)).now ≤ 5
    rw [(rep n).2.1, models]
    unfold NetworkSpec.gatewayStates
    split <;> try decide
    split <;> try decide
    split <;> decide

#print axioms step_spec
#print axioms bytes_cover_indexable
#print axioms new_represents
#print axioms translated_refines
#print axioms delivery_origin
#print axioms config_fixed
#print axioms memory_bound
#print axioms held_counted
#print axioms held_bytes_bound
#print axioms untrusted_cannot_move_trusted
#print axioms realizes
#print axioms gateway_reachable
#print axioms fair_gateway_execution

end NetRefines

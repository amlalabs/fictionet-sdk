import UdpLayer
import UdpMachine
import Stack

/-! # The translated UDP engine is the UDP machine

`udp_refines`: the translated `Udp` as core's two-way machine (`udpLayer`,
the nine instances of `engines/udp/src/layer.rs`) refines the UDP machine
(`UdpSpec.machine`, over the engine's items), under `RelOver`: the engine
state is the spec state (`Rel`) and the engine's view of IP answers as the
spec state's addresses and IP calls (`IpLaw`). `udp_starts`: `Udp::new`
starts every valid configuration related to the machine's start and refuses
exactly the others.

The environment is stated, not assumed to be anything in particular: the
caller's buffers mean `bytes` (`AsRefLaw`), and the host's `Ip` values
answer as `view` says (`IpLaw`). Every theorem holds for every such
environment. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpLayerRefines

variable {P B : Type} {N M : Usize}

/-! ## The machine over the engine's items -/

/-- What goes up, as the spec's. -/
def upOf (bytes : B → List UdpSpec.Octet) : layer.HostUp B → UdpSpec.Up
  | .Answer x => .answer (answerOf x)
  | .Delivery b d => .delivery (binding b) (delivery bytes d)

/-- The translated engine as core's two-way machine. -/
def udpLayer (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (N M : Usize) :
    Machines.Layer (Udp P B N M) (IpInput B) (layer.HostUp B) (Command B) (IpOutput B) where
  below := Udp.Insts.Fictionet_coreSMUpIpInput N M ipI asRef
  above := Udp.Insts.Fictionet_coreSMDownCommand N M ipI asRef
  up := Udp.Insts.Fictionet_coreSourceUpHostUp N M ipI asRef
  down := Udp.Insts.Fictionet_coreSourceDownIpOutput N M ipI asRef
  roomBelow := Udp.Insts.Fictionet_coreRoomUpIpInput N M ipI asRef
  roomAbove := Udp.Insts.Fictionet_coreRoomDownCommand N M ipI asRef
  holdsUp := Udp.Insts.Fictionet_coreHoldsUpHostUp N M ipI asRef
  holdsDown := Udp.Insts.Fictionet_coreHoldsDownIpOutput N M ipI asRef
  wake := Udp.Insts.Fictionet_coreWake N M ipI asRef

/-- The UDP machine started with settings `c` on a host with `addresses` and
IP calls `ip`, over the engine's items. -/
def machine (bytes : B → List UdpSpec.Octet) (c : UdpSpec.Config) (addresses : List UdpSpec.Address)
    (ip : UdpSpec.IpServices) :=
  (UdpSpec.machine c addresses ip).over (UdpIpSteps.ipInputOf bytes) (upOf bytes)
    (UdpCommands.commandOf bytes) (ipOutput bytes)

/-- The machine's states: the spec's, with the trace of the engine's items. -/
abbrev Over (B : Type) :=
  UdpSpec.Shell × Machines.Trace (IpInput B) (layer.HostUp B) (Command B) (IpOutput B)

/-- The engine state is the spec state, and the engine's view of IP answers
as the spec state's addresses and IP calls. -/
def RelOver (bytes : B → List UdpSpec.Octet) (ipI : Ip P) (s : Udp P B N M) (a : Over B) : Prop :=
  Rel bytes s a.1.state ∧ IpLaw ipI s.ip a.1.state.addresses a.1.state.ip

theorem machine_laws (bytes : B → List UdpSpec.Octet) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) (valid : c.Valid) :
    (machine bytes c addresses ip).Laws :=
  Machines.Spec.over_laws (UdpSpec.machine_laws c addresses ip valid) _ _ _ _

theorem machine_progress (bytes : B → List UdpSpec.Octet) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    (machine bytes c addresses ip).Progress :=
  Machines.Spec.over_progress (UdpSpec.machine_progress c addresses ip) _ _ _ _

/-! ## What the spec's steps keep -/

/-- Inputs from IP taken one after another, each while no verdict waits. -/
def Roomy : UdpSpec.State → List UdpSpec.IpInput → Prop
  | _, [] => True
  | a, y :: ys => UdpSpec.ipRoom a = true ∧ Roomy (UdpSpec.ipInput a y) ys

theorem ipInput_env (a : UdpSpec.State) (x : UdpSpec.IpInput) (room : UdpSpec.ipRoom a = true) :
    (UdpSpec.ipInput a x).addresses = a.addresses ∧ (UdpSpec.ipInput a x).ip = a.ip :=
  UdpMachine.Transition.env (UdpSpec.Transition.ipInput a x room) (fun _ e => by cases e)

theorem foldl_env (a : UdpSpec.State) (xs : List UdpSpec.IpInput) (roomy : Roomy a xs) :
    (xs.foldl UdpSpec.ipInput a).addresses = a.addresses ∧
      (xs.foldl UdpSpec.ipInput a).ip = a.ip := by
  induction xs generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (UdpSpec.ipInput a x) roomy.2
    obtain ⟨h3, h4⟩ := ipInput_env a x roomy.1
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem ipOutput_env (a : UdpSpec.State) :
    (UdpSpec.ipOutput a).2.addresses = a.addresses ∧ (UdpSpec.ipOutput a).2.ip = a.ip := by
  unfold UdpSpec.ipOutput
  cases a.pending <;> cases a.verdict <;> cases a.ipTurn <;> exact ⟨rfl, rfl⟩

/-- Taking inputs from below, each one the engine's `ipInput`, each while no
verdict waits. -/
theorem takes_below (now : U64) :
    ∀ (ys : List UdpSpec.IpInput) (m : UdpSpec.Shell) (did : Bool), did = !ys.isEmpty →
      Roomy m.state ys →
      Machines.Spec.Takes UdpSpec.takeInput (fun _ i => UdpSpec.Action.ipStep (some i))
        (fun m _ => UdpSpec.ipRoom m.state = true) UdpSpec.tick now m ys did
        ⟨ys.foldl UdpSpec.ipInput m.state, { m.trace with below := m.trace.below ++ ys }⟩
  | [], m, _, rfl, _ => .done ⟨rfl, by cases m; simp⟩
  | y :: ys, m, _, rfl, ⟨room, rest⟩ => by
    have more := takes_below now ys
      ⟨UdpSpec.ipInput m.state y, UdpSpec.Action.record m.trace (.ipStep (some y))⟩ _ rfl rest
    simp only [UdpSpec.Action.record, List.append_assoc, List.singleton_append] at more
    exact .take room ⟨UdpSpec.Transition.ipInput _ _ room, rfl⟩ more

/-! ## Reads: wake, rooms and what is held -/

theorem wake_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.WakeRefines (udpLayer ipI asRef N M).wake (machine bytes c addresses ip).wake
      (RelOver bytes ipI) :=
  fun _ _ _ => rfl

theorem room_below_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.RoomRefines (udpLayer ipI asRef N M).roomBelow (machine bytes c addresses ip).roomBelow
      (RelOver bytes ipI) := by
  refine Machines.RoomRefines.of_room (room := fun a => UdpSpec.ipRoom a.1.state = true)
    (fun _ _ => rfl) ?_
  intro s a h
  refine ⟨UdpSpec.ipRoom a.1.state, ?_, Iff.rfl⟩
  show Udp.Insts.Fictionet_coreRoomUpIpInput.room ipI asRef s = _
  unfold Udp.Insts.Fictionet_coreRoomUpIpInput.room
  rw [ip_room_spec, UdpIpSteps.ip_room_rel bytes s a.1.state h.1]

theorem room_above_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.RoomRefines (udpLayer ipI asRef N M).roomAbove (machine bytes c addresses ip).roomAbove
      (RelOver bytes ipI) := by
  refine Machines.RoomRefines.of_room (room := fun a => UdpSpec.userRoom a.1.state = true)
    (fun _ _ => rfl) ?_
  intro s a h
  refine ⟨UdpSpec.userRoom a.1.state, ?_, Iff.rfl⟩
  show Udp.Insts.Fictionet_coreRoomDownCommand.room ipI asRef s = _
  unfold Udp.Insts.Fictionet_coreRoomDownCommand.room
  exact UdpCommands.user_room_refines bytes ipI asRef s a.1.state h.1

theorem holds_down_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.HoldsRefines (udpLayer ipI asRef N M).holdsDown (machine bytes c addresses ip).down
      (RelOver bytes ipI) := by
  intro s a h
  obtain ⟨hp, hr, -⟩ := h.1.ip
  show ∃ r, Udp.Insts.Fictionet_coreHoldsDownIpOutput.holds ipI asRef s = ok r ∧ _
  unfold Udp.Insts.Fictionet_coreHoldsDownIpOutput.holds
  simp only [machine, Machines.Spec.over, UdpSpec.machine, Machines.Spec.ofTransitions,
    UdpSpec.downOut, ← hp, ← hr]
  cases s.verdict <;> cases s.pending <;> simp [core.option.Option.is_some]

/-! ## Down: requests for IP -/

theorem down_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.SourceRefines (udpLayer ipI asRef N M).down (machine bytes c addresses ip).down
      (RelOver bytes ipI) where
  next := by
    intro s a h
    obtain ⟨o, s', hs, ho, hrel, hsip⟩ := UdpOutputs.ip_refines bytes ipI asRef s a.1.state h.1
    obtain ⟨e1, e2⟩ := ipOutput_env a.1.state
    refine ⟨o, s', (⟨(UdpSpec.ipOutput a.1.state).2,
        { a.1.trace with down := a.1.trace.down ++ (o.map (ipOutput bytes)).toList }⟩,
      { a.2 with down := a.2.down ++ o.toList }), hs, ⟨⟨ho, rfl⟩, rfl⟩, hrel, ?_⟩
    show IpLaw ipI s'.ip (UdpSpec.ipOutput a.1.state).2.addresses (UdpSpec.ipOutput a.1.state).2.ip
    rw [hsip, e1, e2]
    exact h.2
  ready s a h := Machines.ready_default rfl rfl s a h

/-! ## Up: answers and deliveries -/

/-- Row `j`'s queue holds a delivery. -/
def Busy (s : Udp P B N M) (j : Nat) : Prop :=
  ∃ (hj : j < s.inboxes.val.length) (xs : List (Delivery B)),
    QueueProofs.Holds (s.inboxes.val[j]) xs ∧ xs ≠ []

/-- Every queue of a related state holds a list. -/
theorem rows_hold {bytes : B → List UdpSpec.Octet} {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (j : Nat) (hj : j < s.inboxes.val.length) :
    ∃ xs, QueueProofs.Holds (s.inboxes.val[j]) xs := by
  have hr : j < s.bindings.table.rows.val.length := by rw [← inboxes_length]; exact hj
  have ok := h.row j hr
  cases e : s.bindings.table.rows.val[j] with
  | none => rw [e] at ok; exact ⟨[], ok⟩
  | some kv =>
    rcases kv with ⟨k, v⟩
    rw [e] at ok
    obtain ⟨xs, hq, -⟩ := ok
    exact ⟨xs, hq⟩

/-- The search from row `at`: a row it gives holds a delivery, and when it
gives none, no row from `at` on holds one. -/
theorem first_from_loop_spec (s : Udp P B N M)
    (hold : ∀ j (hj : j < s.inboxes.val.length), ∃ xs, QueueProofs.Holds (s.inboxes.val[j]) xs) :
    ∀ (n : Nat) (pos : Usize), N.val - pos.val = n →
      ∃ r, layer.Udp.first_from_loop s pos = ok r ∧
        (∀ j, r = some j → Busy s j.val) ∧
        (r = none → ∀ j, pos.val ≤ j → j < N.val → ¬ Busy s j) := by
  have hlen : s.inboxes.val.length = N.val := s.inboxes.property
  intro n
  induction n with
  | zero =>
    intro pos hn
    have hge : ¬ pos < N := by scalar_tac
    refine ⟨none, by rw [layer.Udp.first_from_loop]; simp [hge], by simp, fun _ j hj hjN => ?_⟩
    omega
  | succ n ih =>
    intro pos hn
    have hlt : pos < N := by scalar_tac
    have hl : pos.val < s.inboxes.val.length := by rw [hlen]; omega
    obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (Array.index_usize_spec s.inboxes pos hl)
    obtain ⟨xs, hxs⟩ := hold pos.val hl
    have hempty := QueueProofs.is_empty_spec q xs (by rw [hqv]; exact hxs)
    by_cases e : xs = []
    · subst e
      obtain ⟨pos1, hpos1, hpos1v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by scalar_tac))
      have hpos1v' : pos1.val = pos.val + 1 := by rw [hpos1v]; simp
      obtain ⟨r, hr, hsome, hnone⟩ := ih pos1 (by omega)
      refine ⟨r, ?_, hsome, fun e j hj hjN => ?_⟩
      · rw [layer.Udp.first_from_loop]
        simp [hlt, hq, hempty, hpos1, hr]
      · by_cases ej : j = pos.val
        · subst ej
          rintro ⟨hj', ys, hys, ne⟩
          exact ne (QueueProofs.holds_unique _ _ _ hys hxs)
        · exact hnone e j (by omega) hjN
    · refine ⟨some pos, ?_, fun j ej => ?_, fun e => by cases e⟩
      · rw [layer.Udp.first_from_loop]
        simp [hlt, hq, hempty, e]
      · cases ej
        exact ⟨hl, xs, hxs, e⟩

/-- The upward search: a row it gives holds a delivery, and when it gives
none, no row holds one. -/
theorem waiting_spec (s : Udp P B N M)
    (hold : ∀ j (hj : j < s.inboxes.val.length), ∃ xs, QueueProofs.Holds (s.inboxes.val[j]) xs) :
    ∃ r, layer.Udp.waiting s = ok r ∧ (∀ j, r = some j → Busy s j.val) ∧
      (r = none → ∀ j, j < N.val → ¬ Busy s j) := by
  obtain ⟨r₁, h₁, some₁, -⟩ := first_from_loop_spec s hold _ s.next_row rfl
  unfold layer.Udp.waiting layer.Udp.first_from
  cases r₁ with
  | some j =>
    exact ⟨some j, by simp [h₁], some₁, fun e => by cases e⟩
  | none =>
    obtain ⟨r₂, h₂, some₂, none₂⟩ := first_from_loop_spec s hold _ 0#usize rfl
    exact ⟨r₂, by simp [h₁, h₂], some₂, fun e j hj => none₂ e j (by simp) hj⟩

/-- A row holding a delivery is a bound endpoint's, and that endpoint has an
unread delivery. -/
theorem busy_bound {bytes : B → List UdpSpec.Octet} {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) {j : Nat} (busy : Busy s j) :
    ∃ (hj : j < s.bindings.table.rows.val.length) (k : Binding) (v : Counts),
      s.bindings.table.rows.val[j] = some (k, v) ∧ binding k ∈ a.bound ∧
        a.inbox (binding k) ≠ [] := by
  obtain ⟨hj, xs, hxs, ne⟩ := busy
  have hr : j < s.bindings.table.rows.val.length := by rw [← inboxes_length]; exact hj
  have ok := h.row j hr
  refine ⟨hr, ?_⟩
  cases e : s.bindings.table.rows.val[j] with
  | none =>
    rw [e] at ok
    exact absurd (QueueProofs.holds_unique _ _ _ hxs ok) ne
  | some kv =>
    rcases kv with ⟨k, v⟩
    rw [e] at ok
    obtain ⟨ys, hys, hm, -⟩ := ok
    have exs := QueueProofs.holds_unique _ _ _ hxs hys
    subst exs
    refine ⟨k, v, rfl, (h.bound.1 k).mp ⟨j, hr, by rw [e]; rfl⟩, ?_⟩
    rw [← hm]
    cases xs with
    | nil => exact absurd rfl ne
    | cons x rest => simp

/-- When no row holds a delivery, no bound endpoint has one. -/
theorem idle_empty {bytes : B → List UdpSpec.Octet} {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (idle : ∀ j, j < N.val → ¬ Busy s j) :
    ∀ b ∈ a.bound, a.inbox b = [] := by
  intro b hb
  obtain ⟨k, rfl⟩ := h.bound.2.2 b hb
  obtain ⟨i, hi, hk⟩ := (h.bound.1 k).mpr hb
  have ok := h.row i hi
  cases e : s.bindings.table.rows.val[i] with
  | none => rw [e] at hk; cases hk
  | some kv =>
    rcases kv with ⟨k', v⟩
    rw [e] at hk ok
    simp only [TableProofs.keyOf, Option.some.injEq] at hk
    subst hk
    obtain ⟨xs, hxs, hm, -⟩ := ok
    have hi' : i < s.inboxes.val.length := by rw [inboxes_length]; exact hi
    have hiN : i < N.val := by rw [← s.inboxes.property]; exact hi'
    cases xs with
    | nil => rw [← hm]; rfl
    | cons x rest => exact absurd ⟨hi', _, hxs, by simp⟩ (idle i hiN)

theorem holds_up_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.HoldsRefines (udpLayer ipI asRef N M).holdsUp (machine bytes c addresses ip).up
      (RelOver bytes ipI) := by
  intro s a h
  have ha : s.answer.map answerOf = a.1.state.answer := h.1.answer
  obtain ⟨r, hr, some_, none_⟩ := waiting_spec s (rows_hold h.1)
  have busy : r.isSome = true ↔ ∃ b ∈ a.1.state.bound, a.1.state.inbox b ≠ [] := by
    cases r with
    | some j =>
      obtain ⟨-, k, v, -, mem, ne⟩ := busy_bound h.1 (some_ j rfl)
      exact ⟨fun _ => ⟨_, mem, ne⟩, fun _ => rfl⟩
    | none =>
      have empty := idle_empty h.1 (none_ rfl)
      refine ⟨fun e => (by simp at e), ?_⟩
      rintro ⟨b, mem, ne⟩
      exact absurd (empty b mem) ne
  refine ⟨s.answer.isSome || r.isSome, ?_, ?_⟩
  · show Udp.Insts.Fictionet_coreHoldsUpHostUp.holds ipI asRef s = _
    unfold Udp.Insts.Fictionet_coreHoldsUpHostUp.holds
    cases s.answer <;> simp [core.option.Option.is_some, hr]
  · show _ ↔ UdpSpec.upHolds a.1.state
    unfold UdpSpec.upHolds
    rw [← ha, ← busy]
    cases s.answer <;> simp

/-- Where the upward search starts is not part of the spec state. -/
theorem rel_next_row {bytes : B → List UdpSpec.Octet} {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (x : Usize) : Rel bytes { s with next_row := x } a := by
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, hans, hip, hd, hrc, hrw, hpos, hfu⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, hans, hip, hd, hrc, hrw, hpos, hfu⟩

/-- A related state with no answer waiting is its own `answerOutput`. -/
theorem answerOutput_none {a : UdpSpec.State} (h : a.answer = none) :
    (UdpSpec.answerOutput a).2 = a := by
  cases a
  simp only [UdpSpec.answerOutput] at h ⊢
  rw [h]

theorem up_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.SourceRefines (udpLayer ipI asRef N M).up (machine bytes c addresses ip).up
      (RelOver bytes ipI) where
  next := by
    intro s a h
    obtain ⟨o, s₁, hs₁, ho, hrel₁, hip₁⟩ := UdpOutputs.answer_refines bytes ipI asRef s a.1.state h.1
    have e₁ := answer_next_spec ipI asRef s
    rw [hs₁] at e₁
    simp only [ok.injEq, Prod.mk.injEq] at e₁
    obtain ⟨rfl, rfl⟩ := e₁
    cases hx : s.answer with
    | some x =>
      have held : a.1.state.answer = some (answerOf x) := by rw [← h.1.answer, hx]; rfl
      have hnext : Udp.Insts.Fictionet_coreSourceUpHostUp.next ipI asRef s =
          ok (some (.Answer x), { s with answer := none }) := by
        unfold Udp.Insts.Fictionet_coreSourceUpHostUp.next
        simp [hs₁, hx]
      exact ⟨_, _, (⟨(UdpSpec.answerOutput a.1.state).2,
          { a.1.trace with up := a.1.trace.up ++ [.answer (answerOf x)] }⟩,
        { a.2 with up := a.2.up ++ [.Answer x] }), hnext,
        ⟨UdpSpec.upGive.answer held, rfl⟩, hrel₁, h.2⟩
    | none =>
      have none_ : a.1.state.answer = none := by rw [← h.1.answer, hx]; rfl
      have same : { s with answer := none } = s := by
        cases s
        simp only at hx
        simp [hx]
      rw [answerOutput_none none_, same] at hrel₁
      rw [same, hx] at hs₁
      obtain ⟨r, hr, some_, idle_⟩ := waiting_spec s (rows_hold hrel₁)
      cases r with
      | none =>
        have hnext : Udp.Insts.Fictionet_coreSourceUpHostUp.next ipI asRef s = ok (none, s) := by
          unfold Udp.Insts.Fictionet_coreSourceUpHostUp.next
          simp [hs₁, hr]
        have empty := idle_empty hrel₁ (idle_ rfl)
        refine ⟨none, s, a, hnext, ⟨UdpSpec.upGive.none ?_, by simp⟩, hrel₁, h.2⟩
        rintro (e | ⟨b, mem, ne⟩)
        · simp [none_] at e
        · exact ne (empty b mem)
      | some j =>
        obtain ⟨hj, k, v, hrow, mem, ne⟩ := busy_bound hrel₁ (some_ j rfl)
        have hb : Endpoints.binding s.bindings j = ok (some k) := by
          rw [EndpointsProofs.binding_spec, List.getElem?_eq_getElem hj, hrow]
          rfl
        obtain ⟨o₂, s₂, hs₂, ho₂, hrel₂, hip₂⟩ :=
          take_refines bytes ipI asRef s a.1.state hrel₁ j k v hj hrow
        obtain ⟨d, rest, hd⟩ : ∃ d rest, a.1.state.inbox (binding k) = d :: rest := by
          cases e : a.1.state.inbox (binding k) with
          | nil => exact absurd e ne
          | cons d rest => exact ⟨d, rest, rfl⟩
        have hout : (UdpSpec.userOutput a.1.state (binding k)).1 = some d := by
          simp [UdpSpec.userOutput, hd]
        cases o₂ with
        | none => rw [hout] at ho₂; cases ho₂
        | some x =>
          simp only [Option.map_some, hout, Option.some.injEq] at ho₂
          subst ho₂
          have hjN : j.val < N.val := by
            have := s.bindings.table.rows.property; omega
          obtain ⟨j1, hj1, -⟩ := Library.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize)
            (by scalar_tac))
          have hnext : Udp.Insts.Fictionet_coreSourceUpHostUp.next ipI asRef s =
              ok (some (.Delivery k x), { s₂ with next_row := j1 }) := by
            unfold Udp.Insts.Fictionet_coreSourceUpHostUp.next
            simp [hs₁, hr, hb, hs₂, hj1]
          have e : (UdpSpec.userOutput a.1.state (binding k)).2.addresses = a.1.state.addresses ∧
              (UdpSpec.userOutput a.1.state (binding k)).2.ip = a.1.state.ip := by
            simp [UdpSpec.userOutput, hd]
          refine ⟨_, _, (⟨(UdpSpec.userOutput a.1.state (binding k)).2,
              { a.1.trace with up := a.1.trace.up ++ [.delivery (binding k) (delivery bytes x)] }⟩,
            { a.2 with up := a.2.up ++ [.Delivery k x] }), hnext,
            ⟨UdpSpec.upGive.delivery mem hout, rfl⟩, rel_next_row hrel₂ j1, ?_⟩
          show IpLaw ipI s₂.ip (UdpSpec.userOutput a.1.state (binding k)).2.addresses
            (UdpSpec.userOutput a.1.state (binding k)).2.ip
          rw [hip₂, e.1, e.2]
          exact h.2
  ready s a h := Machines.ready_default rfl rfl s a h

/-! ## From below: IP's inputs -/

/-- The loop of inputs from IP: while no verdict waits it takes the input
the source gives, as the spec's `ipInput`; it stops when the source gives
none or a verdict waits. -/
theorem below_loop_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    {I Bo : Type} (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B)))
    (O : Machines.Outlet Bo (IpInput B)) (Rs : I → Bo → Prop)
    (hs : Machines.SourceRefines src O Rs) :
    ∀ (b : Bo) (i : I) (s : Udp P B N M) (a : UdpSpec.State) (took : Bool),
      Rel bytes s a → Rs i b →
      ∃ s' i' took' xs b', Udp.Insts.Fictionet_coreSMUpIpInput.step_loop ipI asRef src s i took =
          ok (s', i', took') ∧
        Machines.Gives O.give b xs b' ∧ Rs i' b' ∧
        Rel bytes s' ((xs.map (UdpIpSteps.ipInputOf bytes)).foldl UdpSpec.ipInput a) ∧
        Roomy a (xs.map (UdpIpSteps.ipInputOf bytes)) ∧
        s'.ip = s.ip ∧ took' = (took || !xs.isEmpty) ∧
        (UdpSpec.ipRoom a = true → O.holds b → xs ≠ []) := by
  intro b
  induction ((InvImage.wf O.measure O.rank.wf).apply b) with
  | intro b _ ih =>
  intro i s a took rel rs
  cases hroom : (s.verdict.isNone && decide (s.full = 0#usize)) with
  | false =>
    have busy : UdpSpec.ipRoom a = false := by
      rw [← UdpIpSteps.ip_room_rel bytes s a rel, hroom]
    refine ⟨s, i, took, [], b, ?_, .nil b, rs, rel, trivial, rfl, by simp,
      fun r => absurd r (by simp [busy])⟩
    rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, hroom]
    simp
  | true =>
  have room : UdpSpec.ipRoom a = true := by
    rw [← UdpIpSteps.ip_room_rel bytes s a rel, hroom]
  obtain ⟨o, i1, b1, hnext, give, rs1⟩ := hs.next i b rs
  cases o with
  | none =>
    have nh := O.none_same give
    refine ⟨s, i1, took, [], b1, ?_, .none give (.nil b1), rs1, rel, trivial, rfl, by simp,
      fun _ h => absurd h nh.1⟩
    rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, hroom]
    simp [hnext]
  | some x =>
    obtain ⟨s1, hs1, rel1, hip1⟩ := UdpIpSteps.ip_input_refines bytes ipI asRef hasRef s a rel
      (UdpIpSteps.reports_room a room) x
    obtain ⟨s', i', took', xs, b', hl, gives, rs', rel', roomy, hip', htook, -⟩ :=
      ih b1 (O.some_lt give) i1 s1 _ true rel1 rs1
    refine ⟨s', i', took', x :: xs, b', ?_, .some give gives, rs', by simpa using rel',
      ⟨room, roomy⟩, hip'.trans hip1, by simp [htook], fun _ _ => by simp⟩
    rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, hroom]
    simp [hnext, hs1, hl]

theorem below_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (c : UdpSpec.Config) (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.StepRefines (udpLayer ipI asRef N M).below (machine bytes c addresses ip).takeBelow
      (machine bytes c addresses ip).roomBelow (machine bytes c addresses ip).wake
      (machine bytes c addresses ip).Inv (RelOver bytes ipI) := by
  intro I Bo src O Rs hs now s a i b rel _ rs
  obtain ⟨s', i', took', xs, b', hl, gives, rs', rel', roomy, hip', htook, holds⟩ :=
    below_loop_spec bytes ipI asRef hasRef src O Rs hs b i s a.1.state false rel.1 rs
  simp only [Bool.false_or] at htook
  have env := foldl_env a.1.state (xs.map (UdpIpSteps.ipInputOf bytes)) roomy
  let a' : Over B :=
    (⟨(xs.map (UdpIpSteps.ipInputOf bytes)).foldl UdpSpec.ipInput a.1.state,
        { a.1.trace with below := a.1.trace.below ++ xs.map (UdpIpSteps.ipInputOf bytes) }⟩,
      { a.2 with below := a.2.below ++ xs })
  have rel'' : RelOver bytes ipI s' a' := ⟨rel', by
    show IpLaw ipI s'.ip _ _
    rw [hip', env.1, env.2]
    exact rel.2⟩
  have step : Udp.Insts.Fictionet_coreSMUpIpInput.step ipI asRef src s now i =
      ok ((if took' then some now else none), s', i') := by
    unfold Udp.Insts.Fictionet_coreSMUpIpInput.step
    simp only [hl, bind_ok]
    cases took' <;> rfl
  cases xs with
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true] at htook
    subst htook
    refine ⟨none, s', i', [], a', b', step, gives, rs', ⟨?_, rfl⟩, rel'', fun fit =>
      (hs.fits_room rs fit).elim fun _ r => holds r fit.1,
      fun _ => rfl⟩
    exact takes_below now [] a.1 _ (by simp) roomy
  | cons x rest =>
    simp only [List.isEmpty_cons, Bool.not_false] at htook
    subst htook
    refine ⟨some now, s', i', x :: rest, a', b', step, gives, rs', ⟨?_, rfl⟩, rel'',
      fun fit => (hs.fits_room rs fit).elim fun _ r => holds r fit.1, fun ne => absurd rfl ne⟩
    exact takes_below now ((x :: rest).map (UdpIpSteps.ipInputOf bytes)) a.1 _ (by simp) roomy

/-! ## From above: commands -/

theorem above_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (c : UdpSpec.Config) (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.StepRefines (udpLayer ipI asRef N M).above (machine bytes c addresses ip).takeAbove
      (machine bytes c addresses ip).roomAbove (machine bytes c addresses ip).wake
      (machine bytes c addresses ip).Inv (RelOver bytes ipI) := by
  intro I Bo src O Rs hs now s a i b rel _ rs
  have hroom := UdpCommands.user_room_refines bytes ipI asRef s a.1.state rel.1
  have quiet : ∀ did, did = false → (machine bytes c addresses ip).takeAbove a now [] did a := by
    rintro _ rfl
    exact ⟨.done ⟨rfl, rfl⟩, by simp⟩
  cases room : UdpSpec.userRoom a.1.state with
  | false =>
    have hstep : Udp.Insts.Fictionet_coreSMDownCommand.step ipI asRef src s now i =
        ok (none, s, i) := by
      unfold Udp.Insts.Fictionet_coreSMDownCommand.step
      simp [hroom, room]
    refine ⟨none, s, i, [], a, b, hstep, .nil b, rs, quiet _ (by simp), rel, ?_, fun _ => rfl⟩
    intro fit
    obtain ⟨_, r⟩ := hs.fits_room rs fit
    have r' : UdpSpec.userRoom a.1.state = true := r
    rw [room] at r'
    cases r'
  | true =>
    obtain ⟨o, i1, b1, hnext, give, rs1⟩ := hs.next i b rs
    cases o with
    | none =>
      have nh := O.none_same give
      have hstep : Udp.Insts.Fictionet_coreSMDownCommand.step ipI asRef src s now i =
          ok (none, s, i1) := by
        unfold Udp.Insts.Fictionet_coreSMDownCommand.step
        simp [hroom, room, hnext]
      refine ⟨none, s, i1, [], a, b1, hstep, .none give (.nil b1), rs1, quiet _ (by simp), rel,
        fun fit => absurd fit.1 nh.1, fun _ => rfl⟩
    | some x =>
      obtain ⟨s', a₁, hs', rel₁, step, hip⟩ :=
        UdpSend.command_refines bytes ipI asRef hasRef s a.1.state rel.1 rel.2 x room
      obtain ⟨e1, e2⟩ := UdpMachine.Transition.env step (fun _ e => by cases e)
      have hstep : Udp.Insts.Fictionet_coreSMDownCommand.step ipI asRef src s now i =
          ok (some now, s', i1) := by
        unfold Udp.Insts.Fictionet_coreSMDownCommand.step
        simp [hroom, room, hnext, hs']
      have takes : ∀ did, did = true →
          Machines.Spec.Takes UdpSpec.takeInput (fun _ x => UdpSpec.Action.userStep (some x))
            (fun m _ => UdpSpec.userRoom m.state = true) UdpSpec.tick now a.1
            [UdpCommands.commandOf bytes x] did
            ⟨a₁, UdpSpec.Action.record a.1.trace
              (.userStep (some (UdpCommands.commandOf bytes x)))⟩ := by
        rintro _ rfl
        exact .take room ⟨step, rfl⟩ (.done ⟨rfl, rfl⟩)
      refine ⟨some now, s', i1, [x], (⟨a₁, UdpSpec.Action.record a.1.trace
          (.userStep (some (UdpCommands.commandOf bytes x)))⟩, { a.2 with above := a.2.above ++ [x] }),
        b1, hstep, .some give (.nil b1), rs1, ⟨takes _ (by simp), rfl⟩, ⟨rel₁, ?_⟩,
        fun _ => by simp, fun ne => absurd rfl ne⟩
      show IpLaw ipI s'.ip a₁.addresses a₁.ip
      rw [hip, e1, e2]
      exact rel.2

/-! ## The engine refines the machine -/

/-- The translated UDP engine refines the UDP machine, on every host and with
every caller's buffers, under `RelOver`. -/
theorem udp_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (c : UdpSpec.Config) (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Machines.Refines (udpLayer ipI asRef N M) (machine bytes c addresses ip) (RelOver bytes ipI) where
  below := below_spec bytes ipI asRef hasRef c addresses ip
  above := above_spec bytes ipI asRef hasRef c addresses ip
  up := up_spec bytes ipI asRef c addresses ip
  down := down_spec bytes ipI asRef c addresses ip
  roomBelow := room_below_spec bytes ipI asRef c addresses ip
  roomAbove := room_above_spec bytes ipI asRef c addresses ip
  holdsUp := holds_up_spec bytes ipI asRef c addresses ip
  holdsDown := holds_down_spec bytes ipI asRef c addresses ip
  wake := wake_spec bytes ipI asRef c addresses ip

/-! ## The start -/

open Classical in
/-- The spec's settings for a Rust configuration `new` accepts, with `N`
endpoint rows. -/
noncomputable def specConfig (N M : Usize) (c : Config) : UdpSpec.Config :=
  if hc : UdpInitial.Valid c M then
    { receiveBuffer := c.receive_buffer.val, reportCapacity := c.report_capacity.val,
      ephemeralPorts := ⟨port c.ephemeral_low, port c.ephemeral_high, hc.1, hc.2.1⟩,
      reportUnreachable := c.report_unreachable, requireChecksum := c.require_checksum,
      socketCapacity := N.val }
  else
    { receiveBuffer := 0, reportCapacity := 0,
      ephemeralPorts := ⟨⟨1024, by decide⟩, ⟨1024, by decide⟩, by decide, by decide⟩,
      reportUnreachable := false, requireChecksum := false, socketCapacity := N.val }

/-- A tower's configuration of UDP: the Rust `Config`, the host's `Ip` value,
and the stream `new` draws its port key from. -/
abbrev UdpCfg (P : Type) := Config × P × UdpInitial.Stream

/-- `Udp::new` on a configuration; the stream it leaves is the caller's. -/
def udpNew (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (N M : Usize)
    (cfg : UdpCfg P) : Result (Option (Udp P B N M)) := do
  let (o, _) ← Udp.new N M ipI asRef cfg.1 cfg.2.1 cfg.2.2.val
  ok o

/-- The configurations `Udp::new` accepts: valid settings, and a stream with
the 36 bytes `new` draws. -/
def udpValid (M : Usize) (cfg : UdpCfg P) : Prop :=
  UdpInitial.Valid cfg.1 M ∧ UdpInitial.Draws cfg.2.2.val

/-- `Udp::new` starts every valid configuration, on a host whose `Ip` value
answers as `view` says, related to the machine's start, and refuses exactly
the others. -/
theorem udp_starts (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8))
    (view : P → List UdpSpec.Address × UdpSpec.IpServices)
    (law : ∀ p, IpLaw ipI p (view p).1 (view p).2) :
    Machines.Starts (udpNew (B := B) ipI asRef N M)
      (fun cfg => machine bytes (specConfig N M cfg.1) (view cfg.2.1).1 (view cfg.2.1).2)
      (RelOver bytes ipI) (udpValid M) := by
  rintro ⟨c, p, m⟩
  obtain ⟨o, m', ho, hv, -⟩ := UdpInitial.new_spec (N := N) (M := M) (B := B) ipI asRef c p m
  refine ⟨o, by simp [udpNew, ho], ?_⟩
  cases o with
  | none => exact fun valid => by simpa using hv.mpr valid
  | some s =>
    have hc : UdpInitial.Valid c M ∧ UdpInitial.Draws m.val := hv.mp rfl
    obtain ⟨s', m'', hs', hip, rel⟩ :=
      UdpInitial.new_refines (N := N) (M := M) bytes ipI asRef c p m (view p).1 (view p).2 hc.1
        hc.2
    rw [ho] at hs'
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at hs'
    obtain ⟨rfl, -⟩ := hs'
    refine ⟨(⟨(specConfig N M c).start (view p).1 (view p).2, ⟨[], [], [], []⟩⟩, ⟨[], [], [], []⟩),
      ⟨⟨rfl, rfl⟩, rfl⟩, ?_, ?_⟩
    · simp only [specConfig, hc.1, ↓reduceDIte, UdpSpec.Config.start]
      exact rel
    · show IpLaw ipI s.ip _ _
      simp only [specConfig, hc.1, ↓reduceDIte, UdpSpec.Config.start, UdpSpec.initial, hip]
      exact law p

/-! ## The machine as a tower takes it

A tower's configuration of UDP is the Rust `Config`, the host's `Ip` value
and a stream (`UdpCfg P`); `view` says what each `Ip` value answers. -/

/-- The machine for a configuration. -/
noncomputable def udpSpec (bytes : B → List UdpSpec.Octet)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) (N M : Usize) (cfg : UdpCfg P) :=
  machine bytes (specConfig N M cfg.1) (view cfg.2.1).1 (view cfg.2.1).2

theorem udp_starts_cfg (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8))
    (view : P → List UdpSpec.Address × UdpSpec.IpServices)
    (law : ∀ p, IpLaw ipI p (view p).1 (view p).2) :
    Machines.Starts (udpNew ipI asRef N M) (udpSpec bytes view N M) (RelOver bytes ipI)
      (udpValid M) :=
  udp_starts bytes ipI asRef view law

theorem udp_refines_cfg (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) :
    ∀ cfg, udpValid M cfg →
      Machines.Refines (udpLayer ipI asRef N M) (udpSpec bytes view N M cfg) (RelOver bytes ipI) :=
  fun _ _ => udp_refines bytes ipI asRef hasRef _ _ _

theorem udp_laws_cfg (bytes : B → List UdpSpec.Octet)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) :
    ∀ cfg, udpValid M cfg → (udpSpec bytes view N M cfg).Laws :=
  fun _ valid => machine_laws bytes _ _ _ (by
    simp only [specConfig, valid.1, ↓reduceDIte, UdpSpec.Config.Valid]
    exact valid.1.2.2.1)

theorem udp_progress_cfg (bytes : B → List UdpSpec.Octet)
    (view : P → List UdpSpec.Address × UdpSpec.IpServices) :
    ∀ cfg, udpValid M cfg → (udpSpec bytes view N M cfg).Progress :=
  fun _ _ => machine_progress bytes _ _ _

#print axioms udp_refines
#print axioms udp_starts
#print axioms machine_laws
#print axioms machine_progress
#print axioms udp_starts_cfg
#print axioms udp_refines_cfg
#print axioms udp_laws_cfg
#print axioms udp_progress_cfg

end UdpLayerRefines

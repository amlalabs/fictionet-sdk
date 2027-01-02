import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.V6.Reasm.V6HeldData

/-! # A reassembly that ends in a fragment of another

A packet put together from fragments that is a fragment itself goes on in the reassembly of its own datagram, and so on
until one is delivered, dropped or waits. This file: `Completes6`, `WithHeld`, `Turns6`, `Settles6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

/-- The finished reassembly `r` of `k` makes the packet `full`, `group` when it came for a group (RFC 8200 4.5). -/
def Completes6 (k : Key) (r : Reassembly) (full : List UInt8) (group : Bool) : Prop :=
  ∃ n z body code, (∃ s d i, k = .v6 s d i) ∧ r.abandoned = false ∧ ¬ r.TooLong ∧ Finished r n z ∧
    Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧ full = rebuildEcn6 z body code ∧
    group = z.linkGroup

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {cfg : HostConfig} {ch : Choices} {k : Key} {r : Reassembly} {full : List UInt8} {group : Bool}
  {q q' qx qy qy' : Whole.State} {t : Nat} {c : Config} {i i' : Whole.Ids4}

/-- `qx` is `qy` with the finished reassembly `r` of `k` still in it, held. -/
structure WithHeld (k : Key) (r : Reassembly) (qx qy : Whole.State) : Prop where
  state_eq : qx = { qy with reasm := qx.reasm, held := some k }
  mem : (k, r) ∈ qx.reasm
  rest : qx.reasm.filter (fun e => decide (e.1 ≠ k)) = qy.reasm
  none_held : qy.held = none

/-- Without that reassembly `qx` is `qy`. -/
theorem WithHeld.released (h : WithHeld k r qx qy) :
    { qx with reasm := qx.reasm.filter (fun e => decide (e.1 ≠ k)),
              held := if qx.held = some k then none else qx.held } = qy := by
  obtain ⟨same, -, rest, held⟩ := h
  rw [rest, same]
  cases qy; dsimp only at held; subst held; simp

/-- The packet made is kept as a fragment. -/
theorem Completes6.kept (done : Completes6 k r full group) (h : WithHeld k r qx qy) {position field : Nat}
    (step : Whole.Step cfg ch qy (.frag6 t full group position field) q') :
    Whole.Step cfg ch qx (.completeReasmFrag6 t k full group position field) q' := by
  obtain ⟨n, z, body, code, key, live, short, finished, bytes, ecn, made, cast⟩ := done
  exact ⟨r, n, z, body, code, h.mem, key, live, short, finished, bytes, ecn, made, cast, by rw [h.released]; exact step⟩

/-- The packet made is a fragment that is dropped. -/
theorem Completes6.dropped (done : Completes6 k r full group) (h : WithHeld k r qx qy)
    (silent : Recv6 cfg full group .none) (no_echo : ¬ ∃ position, Accepted6 cfg full 58 position)
    (why : ∀ position, Frag6Input cfg full position → FragDrop6 cfg ch qy full position) :
    Whole.Step cfg ch qx (.completeReasm6 k full group .none) qy := by
  obtain ⟨n, z, body, code, key, live, short, finished, bytes, ecn, made, cast⟩ := done
  exact ⟨r, n, z, body, code, h.mem, key, live, short, finished, bytes, ecn, made, cast, silent, no_echo,
    fun position input => by rw [h.rest, h.state_eq]; exact why position input,
    h.released.symm⟩

/-- The table without another reassembly still has this one. -/
theorem without_other {table others : List (Key × Reassembly)} (member : (k, r) ∈ table)
    (rest : table.filter (fun e => decide (e.1 ≠ k)) = others) {k' : Key} (apart : k' ≠ k) :
    (k, r) ∈ table.filter (fun e => decide (e.1 ≠ k')) ∧
      (table.filter (fun e => decide (e.1 ≠ k'))).filter (fun e => decide (e.1 ≠ k)) =
        others.filter (fun e => decide (e.1 ≠ k')) := by
  refine ⟨List.mem_filter.mpr ⟨member, by simpa using Ne.symm apart⟩, ?_⟩
  rw [← rest, List.filter_filter, List.filter_filter]
  exact congrArg (fun f => table.filter f) (funext fun e => Bool.and_comm _ _)

/-- Another reassembly past its deadline ends in `qx` as it does in `qy`. -/
theorem WithHeld.expiry {grows : Prop} (h : WithHeld k r qx qy) {e : Whole.Ev} (expiry : IpLayerExpire.ExpiryAt e t)
    (step : Whole.LossyStep grows cfg ch qy e qy') : ∃ qx', Whole.LossyStep grows cfg ch qx e qx' ∧ WithHeld k r qx' qy' ∧
      qx'.reasm.length ≤ qx.reasm.length ∧ qx'.slots = qx.slots := by
  obtain ⟨table, same⟩ : ∃ table, qx = { qy with reasm := table, held := some k } := ⟨_, h.state_eq⟩
  obtain ⟨-, mem, rest, none_⟩ := h
  subst same
  dsimp only at mem rest
  have inside : ∀ {k' r'}, (k', r') ∈ qy.reasm → (k', r') ∈ table ∧ k' ≠ k := fun m => by
    rw [← rest, List.mem_filter] at m
    exact ⟨m.1, of_decide_eq_true m.2⟩
  obtain ⟨k', ⟨owe, rfl⟩ | ⟨owe, rfl⟩ | ⟨no, rfl⟩⟩ := expiry
  · obtain ⟨r', m, key, late, open_, owes, rfl⟩ := step.kept
    obtain ⟨m, apart⟩ := inside m
    refine ⟨_, .inl ⟨r', m, key, late, open_, owes, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, List.length_filter_le _ _, rfl⟩
    · simp [Ne.symm apart]
    · exact (without_other mem rest apart).1
    · exact (without_other mem rest apart).2
    · simp [none_]
  · obtain ⟨r', m, key, late, open_, owes, rfl⟩ := step.kept
    obtain ⟨m, apart⟩ := inside m
    refine ⟨_, .inl ⟨r', m, key, late, open_, owes, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, List.length_filter_le _ _, by cases owe <;> rfl⟩
    · cases owe <;> simp [Whole.State.owe, Ne.symm apart]
    · exact (without_other mem rest apart).1
    · exact (without_other mem rest apart).2
    · simp [none_]
  · obtain ⟨grown, behind, ⟨r', z, m, due⟩, rfl⟩ := step.loses
    obtain ⟨m, apart⟩ := inside m
    refine ⟨_, .inr ⟨_, _, rfl, grown, behind, ⟨r', z, m, due⟩, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, List.length_filter_le _ _, rfl⟩
    · simp [Ne.symm apart]
    · exact (without_other mem rest apart).1
    · exact (without_other mem rest apart).2
    · simp [none_]

/-- An event does the same to the counters of IPv4 Identifications in both. -/
theorem WithHeld.ids (h : WithHeld k r qx qy) {qx' : Whole.State} (h' : WithHeld k r qx' qy') {e : Whole.Ev}
    (step : IpLayerId4.IdsStep c qy i e qy' i') : IpLayerId4.IdsStep c qx i e qx' i' := by
  rw [h.state_eq, h'.state_eq]
  exact step

/-- So does every one that a run ends. -/
theorem WithHeld.expiries (h : WithHeld k r qx qy) {pre : List Whole.Ev}
    (run : IpLayerId4.IdsRun mem cfg c qy i pre qy' i') (expiries : ∀ e ∈ pre, IpLayerExpire.ExpiryAt e t) :
    ∃ qx', IpLayerId4.IdsRun mem cfg c qx i pre qx' i' ∧ WithHeld k r qx' qy' := by
  unfold IpLayerId4.IdsRun at run
  generalize last : (qy', i') = p at run
  induction run generalizing qy' i' with
  | nil start => cases last.trans start; exact ⟨qx, .nil, h⟩
  | snoc _ step ih =>
    subst last
    obtain ⟨mid, ran, held⟩ := ih (fun e inside => expiries e (List.mem_append_left _ inside)) rfl
    obtain ⟨qx', moved, held', -⟩ := held.expiry (expiries _ (List.mem_append_right _ List.mem_cons_self)) step.1
    exact ⟨qx', ran.snoc moved (held.ids held' step.2), held'⟩

/-- The events `es` at `t` from `q` to `q'`: each packet put together is a fragment of the next reassembly, after the
expiry of those past their deadline. They take the counters of IPv4 Identifications from `i` to `i'`. -/
structure Turns6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) (c : Config) (t : Nat) (q : Whole.State) (i : Whole.Ids4) (es : List Whole.Ev)
    (q' : Whole.State) (i' : Whole.Ids4) : Prop where
  ids : IpLayerId4.IdsRun mem cfg c q i es q' i'
  events : ∀ e ∈ es, IpLayerExpire.ExpiryAt e t ∨
    ∃ k full group position field, e = .completeReasmFrag6 t k full group position field

/-- No such event. -/
theorem Turns6.nil : Turns6 mem cfg c t q i [] q i := ⟨.nil, fun _ inside => by cases inside⟩

/-- One turn ahead of others: the expiry, then the packet kept as a fragment. -/
theorem Turns6.cons {pre es : List Whole.Ev} {qp q1 : Whole.State} {ip i1 : Whole.Ids4}
    {position field : Nat} (expired : IpLayerId4.IdsRun mem cfg c q i pre qp ip)
    (expiries : ∀ e ∈ pre, IpLayerExpire.ExpiryAt e t)
    (kept : Whole.Step cfg ipChoices qp (.completeReasmFrag6 t k full group position field) q1) (idle : ip.Idle i1)
    (rest : Turns6 mem cfg c t q1 i1 es q' i') :
    Turns6 mem cfg c t q i (pre ++ [.completeReasmFrag6 t k full group position field] ++ es) q' i' where
  ids := IpLayerExpire.runs_append (expired.snoc (.inl kept) (.silent rfl idle)) rest.ids
  events := fun e inside => by
    rcases List.mem_append.mp inside with inside | inside
    · rcases List.mem_append.mp inside with inside | inside
      · exact .inl (expiries e inside)
      · exact .inr ⟨_, _, _, _, _, List.mem_singleton.mp inside⟩
    · exact rest.events e inside

/-- They take nothing from another layer, give it nothing, and happen at `t`. -/
theorem Turns6.quiet {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {es : List Whole.Ev}
    (turns : Turns6 mem cfg c t q i es q' i') : ∀ e ∈ es, IpLayerExpire.QuietAt c e4 e6 g4 g6 e t := fun e inside => by
  rcases turns.events e inside with expiry | ⟨k, full, group, position, field, rfl⟩
  · exact expiry.quiet c e4 e6 g4 g6
  · exact { below := rfl, above := rfl, up := rfl, down := rfl, time := rfl }

/-- What becomes of the fragment that `q1` has taken, with `s'` and the answer `a`: after the turns its reassembly
takes, it waits, its packet is held for delivery, or the reassembly ends in silence. The turns take the counters of IPv4
Identifications from `i` to those of `s'`. -/
def Settles6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (tableOk : List (Key × Reassembly) → Prop) (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop)
    (q q1 : Whole.State) (i : Whole.Ids4)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ∃ es qn, Turns6 mem (hostOf c e4 e6 g4 g6) c t q1 i es qn (IpLayerId4.hostIds s'.host) ∧
    ((a = .Done ∧ IpInv mem c e4 e6 g4 g6 s' qn ∧ tableOk qn.reasm ∧ qn.sent4 = q.sent4) ∨
     (a = .Done ∧ ∃ ag qa ev q2, AgedRun6 c e4 e6 g4 g6 t qn ag qa ev ∧
       SilentStep6 mem c e4 e6 g4 g6 t s' q tableOk qa ev q2) ∨
     (a = .Held ∧ heldOk s' qn ∧ qn.sent4 = q.sent4))

variable {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {tableOk before after : List (Key × Reassembly) → Prop}
  {heldOk heldBefore heldAfter : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop} {q1 q0 : Whole.State}
  {a : fictionet_core.layer.Arrival
    (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    fictionet_interface_packets.Taken}
  {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The fragment waits. -/
theorem Settles6.waits (inv : IpInv mem c e4 e6 g4 g6 s' q1) (table : tableOk q1.reasm) (sent : q1.sent4 = q.sent4) :
    Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q q1 (IpLayerId4.hostIds s'.host) .Done s' :=
  ⟨[], q1, .nil, .inl ⟨rfl, inv, table, sent⟩⟩

/-- Its reassembly ends in silence. -/
theorem Settles6.silent (ends : ∃ ag qa ev q2, AgedRun6 c e4 e6 g4 g6 t q1 ag qa ev ∧
    SilentStep6 mem c e4 e6 g4 g6 t s' q tableOk qa ev q2) :
    Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q q1 (IpLayerId4.hostIds s'.host) .Done s' :=
  ⟨[], q1, .nil, .inr (.inl ⟨rfl, ends⟩)⟩

/-- Its packet is held for delivery. -/
theorem Settles6.held (held : heldOk s' q1) (sent : q1.sent4 = q.sent4) :
    Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q q1 (IpLayerId4.hostIds s'.host) .Held s' :=
  ⟨[], q1, .nil, .inr (.inr ⟨rfl, held, sent⟩)⟩

/-- Other facts about the table and the held packet do not change the events. -/
theorem Settles6.map (table : ∀ qr, before qr → after qr) (held : ∀ s q, heldBefore s q → heldAfter s q)
    (h : Settles6 mem c e4 e6 g4 g6 t before heldBefore q q1 i a s') :
    Settles6 mem c e4 e6 g4 g6 t after heldAfter q q1 i a s' := by
  obtain ⟨es, qn, turns, ⟨done, inv, ok, sent⟩ | ⟨done, ag, qa, ev, q2, aged, silent⟩ | ⟨held_, ok, sent⟩⟩ := h
  · exact ⟨es, qn, turns, .inl ⟨done, inv, table _ ok, sent⟩⟩
  · exact ⟨es, qn, turns, .inr (.inl ⟨done, ag, qa, ev, q2, aged, { silent with table := table _ silent.table }⟩)⟩
  · exact ⟨es, qn, turns, .inr (.inr ⟨held_, held _ _ ok, sent⟩)⟩

/-- The fragment waits, its reassembly ends, or its packet is held. -/
theorem Settles6.answers (h : Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q q1 i a s') : a = .Done ∨ a = .Held := by
  obtain ⟨_, _, _, ⟨done, _⟩ | ⟨done, _⟩ | ⟨held, _⟩⟩ := h
  · exact .inl done
  · exact .inl done
  · exact .inr held

/-- The same since a state with the same records of sent datagrams. -/
theorem Settles6.since (h : Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q0 q1 i a s') (sent : q0.sent4 = q.sent4) :
    Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q q1 i a s' := by
  obtain ⟨es, qn, turns, ⟨done, inv, ok, same⟩ | ⟨done, ag, qa, ev, q2, aged, silent⟩ | ⟨held, ok, same⟩⟩ := h
  · exact ⟨es, qn, turns, .inl ⟨done, inv, ok, same.trans sent⟩⟩
  · exact ⟨es, qn, turns, .inr (.inl ⟨done, ag, qa, ev, q2, aged, { silent with sent4_eq := silent.sent4_eq.trans sent }⟩)⟩
  · exact ⟨es, qn, turns, .inr (.inr ⟨held, ok, same.trans sent⟩)⟩

/-- A packet put together that is kept as a fragment settles as that fragment does. -/
theorem Completes6.settles (done : Completes6 k r full group) (h : WithHeld k r qx qy) {pre : List Whole.Ev}
    {i0 i1 : Whole.Ids4} (expired : IpLayerId4.IdsRun mem (hostOf c e4 e6 g4 g6) c qy i pre q0 i0)
    (expiries : ∀ e ∈ pre, IpLayerExpire.ExpiryAt e t) {position field : Nat}
    (kept : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 (.frag6 t full group position field) q1)
    (idle : i0.Idle i1) (sent : q0.sent4 = q.sent4)
    (rest : Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q0 q1 i1 a s') :
    Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q qx i a s' := by
  obtain ⟨qp, ran, still⟩ := h.expiries expired expiries
  obtain ⟨es, qn, turns, ends⟩ := rest.since sent
  exact ⟨_, qn, .cons ran expiries (done.kept still kept) idle turns, ends⟩

/-- One that is a fragment to drop ends its reassembly in silence, after the expiry before it. -/
theorem Completes6.settles_dropped (done : Completes6 k r full group) (h : WithHeld k r qx qy) {pre : List Whole.Ev}
    (expired : IpLayerId4.IdsRun mem (hostOf c e4 e6 g4 g6) c qy i pre q0 (IpLayerId4.hostIds s'.host))
    (expiries : ∀ e ∈ pre, IpLayerExpire.ExpiryAt e t) (silent : Recv6 (hostOf c e4 e6 g4 g6) full group .none)
    (no_echo : ¬ ∃ position, Accepted6 (hostOf c e4 e6 g4 g6) full 58 position)
    (why : ∀ position, Frag6Input (hostOf c e4 e6 g4 g6) full position →
      FragDrop6 (hostOf c e4 e6 g4 g6) ipChoices q0 full position)
    (sent : q0.sent4 = q.sent4) (inv : IpInv mem c e4 e6 g4 g6 s' q0) (ok : tableOk q0.reasm) :
    Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q qx i .Done s' := by
  obtain ⟨qp, ran, still⟩ := h.expiries expired expiries
  exact ⟨pre, qp, ⟨ran, fun e inside => .inl (expiries e inside)⟩, .inr (.inl ⟨rfl, [], qp, _, q0, AgedRun6.nil,
    { step := .inl (done.dropped still silent no_echo why), below := rfl, above := rfl, up := rfl, down := rfl, time := .inl rfl,
      inv := inv, table := ok, sent4_eq := sent }⟩)⟩

end IpLayerV6

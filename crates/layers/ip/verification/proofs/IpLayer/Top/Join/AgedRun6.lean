import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Join.RoomMade
import IpLayer.Lemmas.Age
import IpLayer.Lemmas.Expire

/-! # The silent events between a last fragment and the end of its reassembly

This file: `SilentRun6`, `SilentRun6.age`, `SilentRun6.drops`, `AgedRun6`, `AgedRun6.nil`, `SilentRun6.with_room`,
`SilentRun6.reasm_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerFrontFitting IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

/-- The silent events `ag` at `t` from `q1` to `qa` logged ahead of a completion that owes an Echo
Reply at `t` (none for any other): the learned estimates age, and a full ring of owed messages
drops those at its head that no longer fit their path. There is no other event, and only the
estimates and the owed messages change. -/
structure SilentRun6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (t : Nat) (q1 : Whole.State) (ag : List Whole.Ev) (qa : Whole.State) : Prop where
  runs : Machines.Rfc.Runs (· = q1) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ag qa
  silent : ∀ e ∈ ag,
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
    ((∃ keep4 keep6, e = .age t keep4 keep6) ∨ ((∃ f, e = .outTooBig t f) ∧ q1.ring ≤ q1.messages))
  state_eq : qa = { q1 with owed := qa.owed, pmtu4 := qa.pmtu4, paths := { q1.paths with paths := qa.paths.paths }, aged := qa.aged }

/-- The silent events `ag` ahead of the event `ev` that ends the reassembly: over the estimates of `qa`,
the messages owed in `q1` make room at `t`, and `qa` owes the rest (`RoomMade`). A reply refused for a
full ring means that the head of that rest fits its path. -/
structure AgedRun6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (t : Nat) (q1 : Whole.State) (ag : List Whole.Ev) (qa : Whole.State) (ev : Whole.Ev) : Prop
    extends SilentRun6 c e4 e6 g4 g6 t q1 ag qa where
  room : ∃ drops, RoomMade (hostOf c e4 e6 g4 g6) t c.path_mtu_expiry_ms.2 { qa with owed := q1.owed } drops qa.owed
    (RingRefuses (hostOf c e4 e6 g4 g6) qa ev)

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {t : Nat} {q1 qa : Whole.State} {ag : List Whole.Ev} {ev : Whole.Ev}

/-- No such event. -/
theorem SilentRun6.nil : SilentRun6 c e4 e6 g4 g6 t q1 [] q1 :=
  { runs := .nil rfl, silent := fun _ h => (by cases h), state_eq := rfl }

/-- **The estimates age to the host's clock** before the reassembly `k` ends. The host `r` and the state without that
reassembly, among the `left`, still correspond. -/
theorem SilentRun6.age {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {left : List (Key × FictionetSpec.Ip.Host.Reassembly)}
    (inv : IpInv mem c e4 e6 g4 g6 { s with reasm := r } { q with reasm := left }) (clock : t = s.host.now.val)
    (k : Key) :
    ∃ ag estimates4 estimates6,
      SilentRun6 c e4 e6 g4 g6 t { q with held := some k } ag { q with
        pmtu4 := estimates4, paths := { q.paths with paths := estimates6 }, aged := t, held := some k } ∧
      IpInv mem c e4 e6 g4 g6 { s with reasm := r } { q with
        pmtu4 := estimates4, paths := { q.paths with paths := estimates6 }, aged := t, reasm := left } := by
  obtain ⟨_, after, aged⟩ := IpLayerAge.ip_age inv t (clock ▸ inv.agedLe) clock.le
  obtain ⟨keep4, keep6, rfl⟩ := aged.is_age
  obtain ⟨dropped4, dropped6, same⟩ := aged.step
  have step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } (.age t keep4 keep6)
      { q with
        pmtu4 := after.pmtu4, paths := { q.paths with paths := after.paths.paths }, aged := t, held := some k } :=
    ⟨dropped4, dropped6, by rw [same]⟩
  refine ⟨[.age t keep4 keep6], after.pmtu4, after.paths.paths, {
    runs := .snoc (SilentRun6.nil (t := t)).runs step
    silent := fun _ inside => by cases List.mem_singleton.mp inside; exact ⟨rfl, rfl, rfl, rfl, rfl, .inl ⟨_, _, rfl⟩⟩
    state_eq := rfl }, ?_⟩
  exact aged.state_eq ▸ aged.inv

/-- The run keeps the counters of IPv4 Identifications. -/
theorem SilentRun6.ids {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {i : Whole.Ids4} (run : SilentRun6 c e4 e6 g4 g6 t q1 ag qa) :
    IpLayerId4.IdsRun mem (hostOf c e4 e6 g4 g6) c q1 i ag qa i :=
  .silent run.runs (fun e inside => by
    rcases (run.silent e inside).2.2.2.2.2 with ⟨_, _, rfl⟩ | ⟨⟨_, rfl⟩, -⟩ <;> rfl) (.refl _) fun _ => rfl

/-- The run goes on with the drops that make room in the full ring. -/
theorem SilentRun6.drops {now : Nat} {expiry : U64} {gone rest : List StackBoundary.Frame} {unanswered : Prop}
    (run : SilentRun6 c e4 e6 g4 g6 t q1 ag qa)
    (room : RoomMade (hostOf c e4 e6 g4 g6) now expiry qa gone rest unanswered)
    (full : gone ≠ [] → q1.ring ≤ q1.messages) :
    SilentRun6 c e4 e6 g4 g6 t q1 (ag ++ gone.map (Whole.Ev.outTooBig t)) { qa with owed := rest } where
  runs := IpLayerExpire.runs_append run.runs (room.run t)
  silent := fun e inside => by
    rcases List.mem_append.mp inside with old | new
    · exact run.silent e old
    · obtain ⟨f, member, rfl⟩ := List.mem_map.mp new
      exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨⟨f, rfl⟩, full (List.ne_nil_of_mem member)⟩⟩
  state_eq := congrArg (fun q : Whole.State => { q with owed := rest }) run.state_eq

/-- No such event ahead of one the ring does not refuse. -/
theorem AgedRun6.nil (kept : ¬ RingRefuses (hostOf c e4 e6 g4 g6) q1 ev := by exact fun no => no) :
    AgedRun6 c e4 e6 g4 g6 t q1 [] q1 ev :=
  { SilentRun6.nil with room := ⟨[], RoomMade.nil kept⟩ }

/-- The silent events to `qa`, which owes the same messages as `q1`, then the drops that make room there. -/
theorem SilentRun6.with_room {drops rest : List StackBoundary.Frame} {unanswered : Prop}
    (run : SilentRun6 c e4 e6 g4 g6 t q1 ag qa)
    (room : RoomMade (hostOf c e4 e6 g4 g6) t c.path_mtu_expiry_ms.2 qa drops rest unanswered)
    (same : RingRefuses (hostOf c e4 e6 g4 g6) { qa with owed := rest } ev → unanswered)
    (owed : qa.owed = q1.owed := by rfl) :
    AgedRun6 c e4 e6 g4 g6 t q1 (ag ++ drops.map (Whole.Ev.outTooBig t)) { qa with owed := rest } ev :=
  { run.drops room fun some_ => by
      have ring : qa.ring = q1.ring := (congrArg Whole.State.ring run.state_eq :)
      have messages : qa.messages = q1.messages := by unfold Whole.State.messages; rw [owed]
      rw [← ring, ← messages]
      exact room.full some_ with
    room := ⟨drops, room.frame same (owed := owed.symm)⟩ }

/-- The run keeps every reassembly. -/
theorem SilentRun6.reasm_eq (h : SilentRun6 c e4 e6 g4 g6 t q1 ag qa) : qa.reasm = q1.reasm := by
  rw [h.state_eq]

end IpLayerV6

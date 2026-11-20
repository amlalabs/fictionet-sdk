import IpRustCalls
import IpRustRunLimits
import IpMachine
import IpSpecDone
import Stack

/-! # The translated IP layer refines the IP machine

`ipLayer` is the translated `IpLayer` (`src/layer.rs`) as core's two-way
machine (`Machines.Layer`): its two steps, its two outputs, its two rooms,
what it holds and its wake. `ipMachine` is `IpSpec.machine` over the items
the Rust holds (`Machines.Spec.over`). `ip_refines` is core's
`Machines.Refines` for the pair and `ip_starts` is core's `Machines.Starts`,
both in the one shape every engine uses.

`ip_refines` is over `Steps`: the step theorem of each of the engine's 19
messages. It needs nothing else of the engine, and `BufferLaws` for the
copy the layer keeps of a request.

Three things the reader should know.

* **Handles.** A `ReleaseDelivery` or `PortUnreachable` request names its
  delivery by handle. `ip_refines` says a taken one is an admitted spec step
  for some delivery (`IpSpec.Ask.Reads`). That it is the delivery the handle
  names is `checked_of_steps` and `CallRun.emptied` (`IpRustCalls.lean`,
  `IpRustView.lean`), on the engine's own calls.
* **The wake.** The layer asks for a step at every value of the clock: its
  wake is the clock's next value (`IpSpec.wake`). The exact wake, the
  engine's next deadline, replaces it when `Ip::deadline` is proved.
* **Requests that wait for good.** A request the engine refuses is held and
  offered again. The engine spec has requests it admits no step for in any
  later state (a send or probe whose results never fit the budget, a Port
  Unreachable whose link metadata does not fit its delivery, negative advice
  against a full table of failed gateways, and the others `layer.rs` lists).
  One of those holds the layer's upper side for good. `ip_refines` is true
  with them: a held request is one the spec admits no step for.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip fictionet_core
open Machines

namespace IpRust

section Layer

variable {B Draft : Type} (bytes : B → List U8) {Q S F H : Usize} (inst : buffer.Buffer B Draft)

/-! ## The items -/

/-- A link input as the spec's. -/
def linkInput : layer.Link B → IpSpec.Interface.LinkInput
  | .Packet4 b link => .ipv4 (octets (bytes b)) (linkCast link)
  | .Packet6 b group => .ipv6 (octets (bytes b)) group
  | .Failure f => .failure (linkFailure f)

/-- A request as the spec's. A request that names a delivery by handle
keeps only what the spec can read without the engine's state. -/
def ask : layer.Request B → IpSpec.Ask
  | .Send r => .named (.send (send bytes r))
  | .Probe r mtu => .named (.probe (send bytes r) mtu.val)
  | .PortUnreachable4 _ link => .unreachable4 (linkCast link)
  | .PortUnreachable6 _ group => .unreachable6 group
  | .ReleaseDelivery _ => .release
  | .Redirect sender destination tos gateway =>
      .named (.redirect (isV6 destination) (addr sender) (addr destination) (tos.map (·.val))
        (addr gateway))
  | .SetTtl v => .named (.setTtl v.val)
  | .SetHopLimit v => .named (.setHopLimit v.val)
  | .MaxSizes4 src dst tos => .named (.maxSizes (a4 src) (a4 dst) tos.val false)
  | .MaxSizes6 src dst tos => .named (.maxSizes (a16 src) (a16 dst) tos.val true)
  | .ProbeSucceeded src dst tos mtu =>
      .named (.probeSucceeded (isV6 dst) (addr src) (addr dst) tos.val mtu.val)
  | .SourceFor4 remote tos => .named (.sourceFor (a4 remote) tos.val false)
  | .SourceFor6 remote tos => .named (.sourceFor (a16 remote) tos.val true)
  | .Advise positive loc remote tos =>
      .named (.advise (isV6 remote) positive (addr loc) (addr remote) tos.val)

/-! ## The machine, the layer and the relation -/

/-- The IP machine for the Rust configuration `c`, started at `now`, over
the items the Rust holds. -/
def ipMachine (c : config.Config) (now : U64) :
    Spec (IpSpec.Shell × Trace (layer.Link B) (engine.Output B) (layer.Request B)
      (engine.Frame B)) (layer.Link B) (engine.Output B) (layer.Request B) (engine.Frame B) :=
  (IpSpec.machine (conf c Q S F H) now.val).over (linkInput bytes) (output bytes) (ask bytes)
    (frame bytes)

/-- The translated layer as core's two-way machine. -/
def ipLayer : Layer (layer.IpLayer B Q S F H) (layer.Link B) (engine.Output B)
    (layer.Request B) (engine.Frame B) where
  below := layer.IpLayer.Insts.Fictionet_coreSMUpLink Q S F H inst
  above := layer.IpLayer.Insts.Fictionet_coreSMDownRequest Q S F H inst
  up := layer.IpLayer.Insts.Fictionet_coreSourceUpOutput Q S F H inst
  down := layer.IpLayer.Insts.Fictionet_coreSourceDownFrame Q S F H inst
  roomBelow := layer.IpLayer.Insts.Fictionet_coreRoomUpLink Q S F H inst
  roomAbove := layer.IpLayer.Insts.Fictionet_coreRoomDownRequest Q S F H inst
  holdsUp := layer.IpLayer.Insts.Fictionet_coreHoldsUpOutput Q S F H inst
  holdsDown := layer.IpLayer.Insts.Fictionet_coreHoldsDownFrame Q S F H inst
  wake := layer.IpLayer.Insts.Fictionet_coreWake Q S F H inst

/-- The layer is the shell `a`: the shell's configuration is the engine's,
the engine is related to the shell's spec machine by the frozen `Rel`, the
shell is inside the run limits exactly when the engine is (`Limits`), and
the held request reads as the shell's. -/
def RelShell (s : layer.IpLayer B Q S F H) (a : IpSpec.Shell) : Prop :=
  a.cfg = conf s.ip.config Q S F H ∧ Rel bytes s.ip a.machine ∧
    (a.inside = true ↔ Limits s.ip) ∧ a.held = s.held.map (ask bytes)

/-- The relation over `ipMachine`'s states (the shell and the trace of the
Rust items). -/
def RelOver (s : layer.IpLayer B Q S F H)
    (a : IpSpec.Shell × Trace (layer.Link B) (engine.Output B) (layer.Request B)
      (engine.Frame B)) : Prop :=
  RelShell bytes s a.1

open Classical

theorem RelShell.with_trace {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (tr : Trace IpSpec.Interface.LinkInput IpSpec.Output
      IpSpec.Ask IpSpec.Frame) : RelShell bytes s { a with trace := tr } := rel

theorem within_shell {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    {msg : IpSpec.Message} {r : Bool} {ip : engine.Ip B Q S F H}
    (rel : RelShell bytes s a) (within : Within bytes (Limits s.ip) s.ip a.machine msg r ip) :
    (r = true → ∃ a', a.Took msg a' ∧ RelShell bytes { s with ip := ip } a') ∧
    (r = false → ip = s.ip ∧ a.Refuses msg) := by
  obtain ⟨cfg, _, out⟩ := within
  constructor
  · intro yes
    simp only [yes, ↓reduceIte] at out
    obtain ⟨m', adm, related⟩ := out
    let a' := { a with machine := m', inside := decide (Limits ip) }
    refine ⟨a', ⟨?_, rfl, rfl, rfl⟩, ?_⟩
    · rw [rel.1]
      exact adm
    · exact ⟨rel.1.trans (congrArg (fun c => conf c Q S F H) cfg.symm), related,
        decide_eq_true_iff, rel.2.2.2⟩
  · intro no
    simp only [no, Bool.false_eq_true, ↓reduceIte] at out
    refine ⟨out.1, fun inside => ?_⟩
    rw [rel.1]
    exact out.2 (rel.2.2.1.mp inside)

theorem link_message (x : layer.Link B) :
    ∃ m, layer.Link.message x = ok m ∧ label bytes m = some (linkInput bytes x).message := by
  cases x <;> exact ⟨_, rfl, rfl⟩

theorem link_spec (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (sound : a.Sound) (x : layer.Link B) :
    ∃ m r ip a', layer.Link.message x = ok m ∧ engine.Ip.step inst s.ip m = ok (r, ip) ∧
      IpSpec.OfferedBelow a (linkInput bytes x) a' ∧
      RelShell bytes { s with ip := ip } a' ∧ a'.Sound := by
  obtain ⟨m, message, labelled⟩ := link_message bytes x
  obtain ⟨r, ip, run, within⟩ := Steps.labelled bytes inst steps m _ labelled s.ip a.machine
    rel.2.1 (by rw [← rel.1]; exact sound.kept)
  have shell := within_shell bytes rel within
  cases yes : taken m r with
  | true =>
    obtain ⟨a', took, related⟩ := shell.1 yes
    exact ⟨m, r, ip, a', message, run, .taken took, related, took.sound sound⟩
  | false =>
    obtain ⟨same, refuses⟩ := shell.2 yes
    subst ip
    exact ⟨m, r, s.ip, a, message, run, .refused refuses, rel, sound⟩

theorem copy_send_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (r : engine.Send B) :
    ∃ r', layer.copy_send inst.corecloneCloneInst r = ok r' ∧ send bytes r' = send bytes r := by
  obtain ⟨options, eo, vo, _⟩ := held_clone bytes laws r.options
  obtain ⟨payload, ep, vp, _⟩ := held_clone bytes laws r.payload
  refine ⟨{ r with options := options, payload := payload }, ?_, ?_⟩
  · simp [layer.copy_send, eo, ep]
  · simp only [send, vo, vp]

theorem request_copy_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (x : layer.Request B) :
    ∃ again, layer.Request.copy inst.corecloneCloneInst x = ok again ∧
      ask bytes again = ask bytes x := by
  cases x with
  | Send r =>
    obtain ⟨r', run, same⟩ := copy_send_spec bytes inst laws r
    exact ⟨.Send r', by simp [layer.Request.copy, run], by simp [ask, same]⟩
  | Probe r mtu =>
    obtain ⟨r', run, same⟩ := copy_send_spec bytes inst laws r
    exact ⟨.Probe r' mtu, by simp [layer.Request.copy, run], by simp [ask, same]⟩
  | _ => exact ⟨_, rfl, rfl⟩

theorem bind_returns {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : Aeneas.Std.bind x f = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem bind_returns_iff {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    Aeneas.Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · exact bind_returns
  · rintro ⟨a, rfl, h⟩
    simpa only [bind_ok] using h

theorem request_message (x : layer.Request B) :
    ∃ m, layer.Request.message x = ok m ∧ (∀ r, taken m r = r) ∧
      (∀ (s : engine.Ip B Q S F H) msg, ReadsAs bytes s m msg → (ask bytes x).Reads msg) ∧
      (∀ msg, ask bytes x = .named msg → label bytes m = some msg) := by
  cases x <;> refine ⟨_, rfl, ?_, ?_, ?_⟩
  all_goals simp [taken, ReadsAs, IpSpec.Ask.Reads, ask, label]
  all_goals aesop

theorem request_engine_spec (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (sound : a.Sound) (x : layer.Request B) :
    ∃ m r ip, layer.Request.message x = ok m ∧ engine.Ip.step inst s.ip m = ok (r, ip) ∧
      (r = true → ∃ msg a', (ask bytes x).Reads msg ∧ a.Took msg a' ∧
        RelShell bytes { s with ip := ip } a') ∧
      (r = false → ip = s.ip ∧ ∀ msg, ask bytes x = .named msg → a.Refuses msg) := by
  obtain ⟨m, message, taken_eq, reads, labelled⟩ := request_message bytes (Q := Q) (S := S)
    (F := F) (H := H) x
  obtain ⟨⟨returned, msg⟩, ⟨ip, m'⟩, checked, _⟩ := checked_of_steps bytes steps rel.2.1
    (by rw [← rel.1]; exact sound.kept) (.step m)
  have runs := checked.runs
  change (do let pair ← engine.Ip.step inst s.ip m; ok (Returned.flag pair.1, pair.2)) =
    ok (returned, ip) at runs
  obtain ⟨⟨r, ip'⟩, run, eq⟩ := bind_returns runs
  simp only [ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  refine ⟨m, r, ip', message, run, ?_, ?_⟩
  · intro yes
    cases msg with
    | none =>
      have no : taken m r = false := checked.took
      rw [taken_eq, yes] at no
      cases no
    | some msg =>
      have adm : IpSpec.Admitted (conf s.ip.config Q S F H) a.machine msg m' := checked.spec
      let a' : IpSpec.Shell := { a with machine := m', inside := decide (Limits ip') }
      refine ⟨msg, a', reads s.ip msg checked.took.2, ⟨?_, rfl, rfl, rfl⟩, ?_⟩
      · rw [rel.1]; exact adm
      · exact ⟨by rw [checked.config]; exact rel.1, checked.after,
          decide_eq_true_iff, rel.2.2.2⟩
  · intro no
    have same : ip' = s.ip := by
      cases msg with
      | none => exact congrArg Prod.fst checked.spec
      | some msg =>
        have yes : taken m r = true := checked.took.1
        rw [taken_eq, no] at yes
        cases yes
    refine ⟨same, fun msg named => ?_⟩
    obtain ⟨r₂, ip₂, run₂, within⟩ := Steps.labelled bytes inst steps m msg (labelled msg named)
      s.ip a.machine rel.2.1 (by rw [← rel.1]; exact sound.kept)
    rw [run] at run₂
    simp only [ok.injEq, Prod.mk.injEq] at run₂
    obtain ⟨rfl, rfl⟩ := run₂
    exact ((within_shell bytes rel within).2 (by rw [taken_eq]; exact no)).2

theorem stale_spec {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (x : layer.Request B) :
    ∃ b, layer.IpLayer.stale inst s x = ok b ∧
      (b = true → ∀ msg, ask bytes x ≠ .named msg) := by
  cases x with
  | PortUnreachable4 handle link =>
    obtain ⟨row, run, _⟩ := delivered_at_spec bytes inst s.ip a.machine rel.2.1 handle
    exact ⟨decide (row = types.END), by simp [layer.IpLayer.stale, run], by simp [ask]⟩
  | PortUnreachable6 handle group =>
    obtain ⟨row, run, _⟩ := delivered_at_spec bytes inst s.ip a.machine rel.2.1 handle
    exact ⟨decide (row = types.END), by simp [layer.IpLayer.stale, run], by simp [ask]⟩
  | ReleaseDelivery handle =>
    obtain ⟨row, run, _⟩ := delivered_at_spec bytes inst s.ip a.machine rel.2.1 handle
    exact ⟨decide (row = types.END), by simp [layer.IpLayer.stale, run], by simp [ask]⟩
  | _ => exact ⟨false, rfl, by simp⟩

theorem offer_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (sound : a.Sound) (x : layer.Request B) :
    ∃ s' a', layer.IpLayer.offer inst s x = ok s' ∧
      IpSpec.OfferedAbove a (ask bytes x) a' ∧ RelShell bytes s' a' ∧ a'.Sound := by
  obtain ⟨again, copy, same⟩ := request_copy_spec bytes inst laws x
  obtain ⟨m, r, ip, message, run, yes, no⟩ := request_engine_spec bytes inst steps rel sound x
  cases r with
  | true =>
    obtain ⟨msg, a', reads, took, related⟩ := yes rfl
    exact ⟨{ s with ip := ip }, a', by simp [layer.IpLayer.offer, copy, message, run],
      .taken reads took, related, took.sound sound⟩
  | false =>
    obtain ⟨sameIp, refuses⟩ := no rfl
    subst ip
    obtain ⟨b, stale, handle⟩ := stale_spec bytes inst rel again
    cases b with
    | true =>
      exact ⟨s, a, by simp [layer.IpLayer.offer, copy, message, run, stale],
        .dropped (by rw [← same]; exact handle rfl), rel, sound⟩
    | false =>
      refine ⟨{ s with held := some again }, { a with held := some (ask bytes x) },
        by simp [layer.IpLayer.offer, copy, message, run, stale], .held refuses, ?_,
        ⟨sound.valid, sound.good, sound.kept⟩⟩
      exact ⟨rel.1, rel.2.1, rel.2.2.1, by simp [same]⟩

theorem wake_at_spec {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) :
    layer.IpLayer.wake_at inst s = ok (IpSpec.wake a) := by
  by_cases last : s.ip.now = core.num.U64.MAX
  · have nv : s.ip.now.val = 2 ^ 64 - 1 := by rw [last]; rfl
    have noNext : ¬ a.machine.now + 1 < 2 ^ 64 := by rw [rel.2.1.now, nv]; omega
    simp only [layer.IpLayer.wake_at, engine.Ip.impl.now, bind_ok, last, ↓reduceIte,
      IpSpec.wake, noNext]
  · have ne : s.ip.now.val ≠ core.num.U64.MAX.val :=
      fun e => last (UScalar.eq_of_val_eq e)
    have maxv : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
    have bound : s.ip.now.val < 2 ^ 64 := by scalar_tac
    have nextBound : s.ip.now.val + 1 < 2 ^ 64 := by rw [maxv] at ne; omega
    obtain ⟨next, addRun, nextVal⟩ := TableProofs.ok_of_spec
      (UScalar.add_spec (x := s.ip.now) (y := 1#u64) (by scalar_tac))
    have shellBound : a.machine.now + 1 < 2 ^ 64 := by rw [rel.2.1.now]; exact nextBound
    obtain ⟨t, wakeEq, timeVal⟩ := IpSpec.wake_val shellBound
    have same : next = t := by
      apply UScalar.eq_of_val_eq
      simp at nextVal
      rw [rel.2.1.now] at timeVal
      omega
    simp [layer.IpLayer.wake_at, engine.Ip.impl.now, last, addRun, wakeEq, same]

theorem advance_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (sound : a.Sound) (now : U64) :
    ∃ did s' a', layer.IpLayer.advance inst s now = ok (did, s') ∧
      RelShell bytes s' a' ∧ a'.Sound ∧ IpSpec.Clock a now.val a' ∧
      (did = true ↔ a.machine.now < now.val) := by
  by_cases later : a.machine.now < now.val
  · have rustLater : s.ip.now < now := (UScalar.lt_equiv _ _).mpr (by
      rw [← rel.2.1.now]; exact later)
    obtain ⟨r, t, run, cfg, handles, out⟩ := tick_refines bytes laws s.ip a.machine rel.2.1 now
    have accepted : r = true := by
      cases r with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out
        exact False.elim (out.2 (IpSpec.tick_admitted
          (conf s.ip.config Q S F H) a.machine now.val (Nat.le_of_lt later) rel.2.1.fits))
      | true => rfl
    simp only [accepted, ↓reduceIte] at out
    obtain ⟨m', admitted, related⟩ := out
    let a' : IpSpec.Shell := { a with machine := m', inside := decide (Limits t) }
    have took : a.Took (.tick now.val) a' := by
      refine ⟨?_, rfl, rfl, rfl⟩
      rw [rel.1]
      exact admitted
    refine ⟨true, { s with ip := t }, a', ?_, ?_, took.sound sound,
      ⟨fun _ => took, fun h => False.elim (h later)⟩, by simp [later]⟩
    · simp only [layer.IpLayer.advance, engine.Ip.impl.now, bind_ok, rustLater, ↓reduceIte,
        step_tick, run, uncurry]
    · exact ⟨by rw [cfg]; exact rel.1, related, decide_eq_true_iff, rel.2.2.2⟩
  · have rustNotLater : ¬ s.ip.now < now := by
      intro h
      apply later
      rw [rel.2.1.now]
      exact (UScalar.lt_equiv _ _).mp h
    refine ⟨false, s, a, ?_, rel, sound,
      ⟨fun h => False.elim (later h), fun _ => rfl⟩, by simp [later]⟩
    simp only [layer.IpLayer.advance, engine.Ip.impl.now, bind_ok, rustNotLater, ↓reduceIte]

theorem new_serial (c : config.Config) (now : U64) (s : engine.Ip B Q S F H)
    (run : engine.Ip.new Q S F H inst c now = ok (some s)) : s.next_serial = 0#u64 := by
  unfold engine.Ip.new at run
  repeat' first
    | split at run
    | (rw [bind_returns_iff] at run; obtain ⟨_, _, run⟩ := run)
  all_goals simp at run
  all_goals cases run; rfl

theorem retry_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (sound : a.Sound) :
    ∃ s' a', layer.IpLayer.retry inst s = ok s' ∧ IpSpec.Retried a a' ∧
      RelShell bytes s' a' ∧ a'.Sound := by
  cases held : s.held with
  | none =>
    have empty : a.held = none := by rw [rel.2.2.2, held]; rfl
    exact ⟨s, a, by simp [layer.IpLayer.retry, core.option.Option.take, held]; cases s; simp_all,
      by simp [IpSpec.Retried, empty], rel, sound⟩
  | some x =>
    have waiting : a.held = some (ask bytes x) := by rw [rel.2.2.2, held]; rfl
    have related : RelShell bytes { s with held := none } { a with held := none } :=
      ⟨rel.1, rel.2.1, rel.2.2.1, rfl⟩
    obtain ⟨s', a', run, offered, rel', sound'⟩ := offer_spec bytes inst laws steps related
      ⟨sound.valid, sound.good, sound.kept⟩ x
    exact ⟨s', a', by simpa [layer.IpLayer.retry, core.option.Option.take, held] using run,
      by simpa [IpSpec.Retried, waiting] using offered, rel', sound'⟩

theorem encode_waiting_spec (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    (s : layer.IpLayer B Q S F H) (a : IpSpec.Shell)
    (rel : RelShell bytes s a) (sound : a.Sound) :
    ∃ s' a', layer.IpLayer.encode_waiting inst s = ok s' ∧
      RelShell bytes s' a' ∧ IpSpec.Drained a a' ∧ a'.Sound := by
  suffices ∀ n : Nat, ∀ (s : layer.IpLayer B Q S F H) (a : IpSpec.Shell),
      a.machine.icmpTransmitted.length = n → RelShell bytes s a → a.Sound →
      ∃ s' a', layer.IpLayer.encode_waiting_loop inst s true = ok s' ∧
        RelShell bytes s' a' ∧ IpSpec.Drained a a' ∧ a'.Sound by
    exact this _ s a rfl rel sound
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s a size rel sound
    obtain ⟨r, ip', run, within⟩ := steps.emitIcmp s.ip a.machine rel.2.1
      (by rw [← rel.1]; exact sound.kept)
    obtain ⟨taken, refused⟩ := within_shell bytes rel within
    cases r with
    | false =>
      obtain ⟨same, idle⟩ := refused rfl
      subst ip'
      refine ⟨s, a, ?_, rel, .stop idle, sound⟩
      unfold layer.IpLayer.encode_waiting_loop
      simp only [↓reduceIte, run, bind_ok, uncurry]
      unfold layer.IpLayer.encode_waiting_loop
      rfl
    | true =>
      obtain ⟨a1, took, rel1⟩ := taken rfl
      have shorter : a1.machine.icmpTransmitted.length < n := by
        rw [← size]
        exact IpSpec.Admitted.icmp_shorter took.admitted
      obtain ⟨s', a', run', rel', drained, sound'⟩ :=
        ih a1.machine.icmpTransmitted.length shorter { s with ip := ip' } a1 rfl
          rel1 (took.sound sound)
      refine ⟨s', a', ?_, rel', .emit took drained, sound'⟩
      unfold layer.IpLayer.encode_waiting_loop
      simpa only [↓reduceIte, run, bind_ok, uncurry] using run'

theorem finish_step_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {s : layer.IpLayer B Q S F H} {a : IpSpec.Shell}
    (rel : RelShell bytes s a) (sound : a.Sound) (did : Bool) (now : U64) :
    ∃ w s' a', layer.IpLayer.finish_step inst s did now = ok (w, s') ∧
      RelShell bytes s' a' ∧ a'.Sound ∧
      (did = true → ∃ a1, IpSpec.Retried a a1 ∧ IpSpec.Drained a1 a') ∧
      (did = false → a' = a) ∧ (did = true → w = some now) ∧
      (did = false → w = IpSpec.wake a') := by
  cases did with
  | false =>
    exact ⟨IpSpec.wake a, s, a,
      by simp [layer.IpLayer.finish_step, wake_at_spec bytes inst rel], rel, sound,
      by simp, by simp, by simp, by simp⟩
  | true =>
    obtain ⟨s1, a1, retryRun, retry, rel1, sound1⟩ := retry_spec bytes inst laws steps rel sound
    obtain ⟨s2, a2, drainRun, rel2, drain, sound2⟩ :=
      encode_waiting_spec bytes inst steps s1 a1 rel1 sound1
    exact ⟨some now, s2, a2,
      by simp [layer.IpLayer.finish_step, retryRun, drainRun], rel2, sound2,
      fun _ => ⟨a1, retry, drain⟩, by simp, by simp, by simp⟩

theorem step_of_parts {X : Type}
    {offered : IpSpec.Shell → X → IpSpec.Shell → Prop} {room : IpSpec.Shell → Prop}
    {a a1 a2 a' : IpSpec.Shell} {now : U64} {xs : List X} {moved did : Bool}
    (clockFlag : moved = true ↔ a.machine.now < now.val)
    (inputFlag : did = true ↔ moved = true ∨ xs ≠ [])
    (clock : IpSpec.Clock a now.val a1) (offers : IpSpec.Offers offered room a1 xs a2)
    (active : did = true → ∃ a3, IpSpec.Retried a2 a3 ∧ IpSpec.Drained a3 a')
    (quiet : did = false → a' = a2) : IpSpec.Step offered room a now xs did a' := by
  have flag : did = true ↔ a.machine.now < now.val ∨ xs ≠ [] := by
    rw [inputFlag, clockFlag]
  refine ⟨flag, ?_, ?_⟩
  · intro yes
    obtain ⟨a3, retry, drain⟩ := active yes
    exact ⟨a1, a2, a3, clock, offers, retry, drain⟩
  · intro no
    have neither : ¬ (a.machine.now < now.val ∨ xs ≠ []) := by
      intro work
      have yes := flag.mpr work
      rw [no] at yes
      cases yes
    have empty : xs = [] := Classical.not_not.mp (fun ne => neither (.inr ne))
    have sameClock := clock.2 (fun later => neither (.inl later))
    have sameOffers : a2 = a1 := by
      subst xs
      cases offers
      rfl
    exact (quiet no).trans (sameOffers.trans sameClock)

theorem step_answer {X : Type}
    {offered : IpSpec.Shell → X → IpSpec.Shell → Prop} {room : IpSpec.Shell → Prop}
    {a a' : IpSpec.Shell} {now : U64} {xs : List X} {did : Bool} {w : Option U64}
    (step : IpSpec.Step offered room a now xs did a')
    (active : did = true → w = some now) (quiet : did = false → w = IpSpec.wake a') :
    decide (w = some now) = did ∧ (w ≠ some now → w = IpSpec.wake a') := by
  cases did with
  | true =>
    have answer := active rfl
    exact ⟨by simp [answer], fun ne => False.elim (ne answer)⟩
  | false =>
    have later : ¬ a'.machine.now < now.val := by
      rw [step.quiet.2]
      intro lt
      have yes := step.1.mpr (.inl lt)
      cases yes
    have ne : w ≠ some now := by
      rw [quiet rfl]
      intro eq
      have due : Due (IpSpec.wake a') now := by rw [eq]; exact le_rfl
      exact later ((IpSpec.due_wake a' now).mp due)
    exact ⟨by simp [ne], fun _ => quiet rfl⟩

theorem below_loop_spec (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {I Bs : Type} (src : Source I (layer.Link B)) (O : Outlet Bs (layer.Link B))
    (Rs : I → Bs → Prop) (hs : SourceRefines src O Rs) :
    ∀ (b : Bs) (i : I) (s : layer.IpLayer B Q S F H) (a : IpSpec.Shell) (did : Bool),
    RelShell bytes s a → a.Sound → Rs i b →
    ∃ s' i' b' did' xs a',
      layer.IpLayer.Insts.Fictionet_coreSMUpLink.step_loop inst src s i did true =
        ok (s', i', did') ∧ Gives O.give b xs b' ∧ Rs i' b' ∧
      IpSpec.Offers IpSpec.OfferedBelow (fun _ => True) a (xs.map (linkInput bytes)) a' ∧
      RelShell bytes s' a' ∧ a'.Sound ∧
      (did' = true ↔ did = true ∨ xs ≠ []) ∧ (O.holds b → xs ≠ []) := by
  intro b
  induction ((InvImage.wf O.measure O.rank.wf).apply b) with
  | intro b _ ih =>
    intro i s a did rel sound hi
    obtain ⟨o, i₁, b₁, next, give, hi₁⟩ := hs.next i b hi
    cases o with
    | none =>
      refine ⟨s, i₁, b₁, did, [], a, ?_, .none give (.nil _), hi₁,
        .nil a, rel, sound, by simp, fun holds => False.elim ((O.none_same give).1 holds)⟩
      unfold layer.IpLayer.Insts.Fictionet_coreSMUpLink.step_loop
      simp only [↓reduceIte, next, bind_ok, uncurry]
      unfold layer.IpLayer.Insts.Fictionet_coreSMUpLink.step_loop
      simp only [Bool.false_eq_true, ↓reduceIte]
    | some x =>
      obtain ⟨m, r, ip, a₁, message, run, offered, rel₁, sound₁⟩ :=
        link_spec bytes inst steps rel sound x
      obtain ⟨s', i', b', did', xs, a', loopRun, gives, hi', offers, rel', sound', busy, _⟩ :=
        ih b₁ (O.some_lt give) i₁ { s with ip := ip } a₁ true rel₁ sound₁ hi₁
      refine ⟨s', i', b', did', x :: xs, a', ?_, .some give gives, hi',
        .cons trivial offered offers, rel', sound', ?_, by simp⟩
      · unfold layer.IpLayer.Insts.Fictionet_coreSMUpLink.step_loop
        simp only [↓reduceIte, next, bind_ok, uncurry, message, run]
        exact loopRun
      · have yes : did' = true := busy.mpr (Or.inl rfl)
        simp [yes]

theorem received_after {cfg : IpSpec.Config} {m m' : IpSpec.Machine} {o : IpSpec.Output}
    (adm : IpSpec.Admitted cfg m .takeReceived m') (head : m.received.head? = some o) :
    ∃ rest, m.received = o :: rest ∧ m' = { m with received := rest } := by
  have action := adm.upper (by simp [IpSpec.Message.lower])
  cases action with
  | receive o' rest queue =>
    have same : o' = o := by simpa [queue] using head
    subst o'
    exact ⟨rest, queue, rfl⟩

theorem above_loop_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {I Bs : Type} (src : Source I (layer.Request B)) (O : Outlet Bs (layer.Request B))
    (Rs : I → Bs → Prop) (hs : SourceRefines src O Rs) :
    ∀ (b : Bs) (i : I) (s : layer.IpLayer B Q S F H) (a : IpSpec.Shell) (did going : Bool),
    RelShell bytes s a → a.Sound → Rs i b → (going = true → s.held = none) →
    ∃ s' : layer.IpLayer B Q S F H, ∃ i' b' did' xs a',
      layer.IpLayer.Insts.Fictionet_coreSMDownRequest.step_loop inst src s.ip s.held i did going =
        ok (s'.ip, s'.held, i', did') ∧ Gives O.give b xs b' ∧ Rs i' b' ∧
      IpSpec.Offers IpSpec.OfferedAbove (fun a => a.held = none) a (xs.map (ask bytes)) a' ∧
      RelShell bytes s' a' ∧ a'.Sound ∧ (did' = true ↔ did = true ∨ xs ≠ []) ∧
      (going = true → O.holds b → xs ≠ []) := by
  intro b
  induction ((InvImage.wf O.measure O.rank.wf).apply b) with
  | intro b _ ih =>
    intro i s a did going rel sound hi space
    cases going with
    | false =>
      refine ⟨s, i, b, did, [], a, ?_, .nil _, hi, .nil a, rel, sound, by simp, by simp⟩
      unfold layer.IpLayer.Insts.Fictionet_coreSMDownRequest.step_loop
      simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      have empty : s.held = none := space rfl
      have room : a.held = none := by rw [rel.2.2.2, empty]; rfl
      obtain ⟨o, i₁, b₁, next, give, hi₁⟩ := hs.next i b hi
      cases o with
      | none =>
        refine ⟨s, i₁, b₁, did, [], a, ?_, .none give (.nil _), hi₁,
          .nil a, rel, sound, by simp, fun _ holds => False.elim ((O.none_same give).1 holds)⟩
        unfold layer.IpLayer.Insts.Fictionet_coreSMDownRequest.step_loop
        simp only [↓reduceIte, next, bind_ok, uncurry]
        unfold layer.IpLayer.Insts.Fictionet_coreSMDownRequest.step_loop
        simp only [Bool.false_eq_true, ↓reduceIte]
      | some x =>
        obtain ⟨s₁, a₁, offer, offered, rel₁, sound₁⟩ :=
          offer_spec bytes inst laws steps rel sound x
        have nextSpace : core.option.Option.is_none s₁.held = true → s₁.held = none := by
          intro yes
          cases held : s₁.held with
          | none => rfl
          | some x => simp [held, core.option.Option.is_none] at yes
        obtain ⟨s', i', b', did', xs, a', loopRun, gives, hi', offers, rel', sound', busy, _⟩ :=
          ih b₁ (O.some_lt give) i₁ s₁ a₁ true (core.option.Option.is_none s₁.held)
            rel₁ sound₁ hi₁ nextSpace
        refine ⟨s', i', b', did', x :: xs, a', ?_, .some give gives, hi',
          .cons room offered offers, rel', sound', ?_, by simp⟩
        · unfold layer.IpLayer.Insts.Fictionet_coreSMDownRequest.step_loop
          simp only [↓reduceIte, next, bind_ok, uncurry, offer]
          exact loopRun
        · have yes : did' = true := busy.mpr (Or.inl rfl)
          simp [yes]

theorem transmitted_after {cfg : IpSpec.Config} {m m' : IpSpec.Machine} {o : IpSpec.Frame}
    (adm : IpSpec.Admitted cfg m .takeTransmitted m') (head : m.transmitted.head? = some o) :
    ∃ rest, m.transmitted = o :: rest ∧ m' = { m with transmitted := rest } := by
  have action := adm.upper (by simp [IpSpec.Message.lower])
  cases action with
  | transmitted o' rest queue =>
    have same : o' = o := by simpa [queue] using head
    subst o'
    exact ⟨rest, queue, rfl⟩

theorem up_source_spec (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    (c : config.Config) (now : U64) :
    SourceRefines (ipLayer (Q := Q) (S := S) (F := F) (H := H) inst).up
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c now).up (RelOver bytes) := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a rel
  change RelShell bytes s a.1 at rel
  obtain ⟨r, ip, run, ⟨cfg, _, out⟩, head⟩ := steps.takeReceived s.ip a.1.machine rel.2.1
  cases r with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨same, refuses⟩ := out
    subst ip
    have empty : a.1.machine.received = [] := by
      cases queue : a.1.machine.received with
      | nil => rfl
      | cons o rest =>
        exact False.elim (refuses ⟨_, IpSpec.takeReceived_admitted
          (conf s.ip.config Q S F H) a.1.machine o rest queue rel.2.1.fits⟩)
    refine ⟨none, s, a, ?_, ?_, rel⟩
    · change layer.IpLayer.Insts.Fictionet_coreSourceUpOutput.next inst s = _
      simp [layer.IpLayer.Insts.Fictionet_coreSourceUpOutput.next, run]
    · exact ⟨⟨empty, rfl⟩, by simp⟩
  | some o =>
    simp only [Option.isSome_some, ↓reduceIte] at out
    obtain ⟨m', adm, related⟩ := out
    obtain ⟨rest, queue, after⟩ := received_after adm (head o rfl).1
    let shell : IpSpec.Shell :=
      { a.1 with
        machine := m'
        inside := decide (Limits ip)
        trace := { a.1.trace with up := a.1.trace.up ++ [output bytes o] } }
    let trace := { a.2 with up := a.2.up ++ [o] }
    refine ⟨some o, { s with ip := ip }, (shell, trace), ?_, ?_, ?_⟩
    · change layer.IpLayer.Insts.Fictionet_coreSourceUpOutput.next inst s = _
      simp [layer.IpLayer.Insts.Fictionet_coreSourceUpOutput.next, run]
    · exact ⟨⟨rest, queue, after, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨rel.1.trans (congrArg (fun c => conf c Q S F H) cfg.symm), related,
        decide_eq_true_iff, rel.2.2.2⟩

theorem down_source_spec (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    (c : config.Config) (now : U64) :
    SourceRefines (ipLayer (Q := Q) (S := S) (F := F) (H := H) inst).down
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c now).down (RelOver bytes) := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a rel
  change RelShell bytes s a.1 at rel
  obtain ⟨r, ip, run, ⟨cfg, _, out⟩, head⟩ := steps.takeTransmitted s.ip a.1.machine rel.2.1
  cases r with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨same, refuses⟩ := out
    subst ip
    have empty : a.1.machine.transmitted = [] := by
      cases queue : a.1.machine.transmitted with
      | nil => rfl
      | cons o rest =>
        exact False.elim (refuses ⟨_, IpSpec.takeTransmitted_admitted
          (conf s.ip.config Q S F H) a.1.machine o rest queue rel.2.1.fits⟩)
    refine ⟨none, s, a, ?_, ?_, rel⟩
    · change layer.IpLayer.Insts.Fictionet_coreSourceDownFrame.next inst s = _
      simp [layer.IpLayer.Insts.Fictionet_coreSourceDownFrame.next, run]
    · exact ⟨⟨empty, rfl⟩, by simp⟩
  | some o =>
    simp only [Option.isSome_some, ↓reduceIte] at out
    obtain ⟨m', adm, related⟩ := out
    obtain ⟨rest, queue, after⟩ := transmitted_after adm (head o rfl)
    let shell : IpSpec.Shell :=
      { a.1 with
        machine := m'
        inside := decide (Limits ip)
        trace := { a.1.trace with down := a.1.trace.down ++ [frame bytes o] } }
    let trace := { a.2 with down := a.2.down ++ [o] }
    refine ⟨some o, { s with ip := ip }, (shell, trace), ?_, ?_, ?_⟩
    · change layer.IpLayer.Insts.Fictionet_coreSourceDownFrame.next inst s = _
      simp [layer.IpLayer.Insts.Fictionet_coreSourceDownFrame.next, run]
    · exact ⟨⟨rest, queue, after, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨rel.1.trans (congrArg (fun c => conf c Q S F H) cfg.symm), related,
        decide_eq_true_iff, rel.2.2.2⟩

theorem below_step_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    (c : config.Config) (start : U64) :
    StepRefines (ipLayer (Q := Q) (S := S) (F := F) (H := H) inst).below
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).takeBelow
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).roomBelow
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).wake
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).Inv (RelOver bytes) := by
  intro I Bs src O Rs hs now s a i b rel inv rs
  obtain ⟨moved, s1, a1, advance, rel1, sound1, clock, clockFlag⟩ :=
    advance_spec bytes inst laws rel inv.1 now
  obtain ⟨s2, i', b', did, xs, a2, loopRun, gives, rs', offers, rel2, sound2, busy, progress⟩ :=
    below_loop_spec bytes inst steps src O Rs hs b i s1 a1 moved rel1 sound1 rs
  obtain ⟨w, s3, a3, finish, rel3, _, active, quiet, yes, no⟩ :=
    finish_step_spec bytes inst laws steps rel2 sound2 did now
  have step : IpSpec.Step IpSpec.OfferedBelow (fun _ => True) a.1 now
      (xs.map (linkInput bytes)) did a3 :=
    step_of_parts clockFlag (by simpa using busy) clock offers active quiet
  obtain ⟨answer, wake⟩ := step_answer step yes no
  let shell := { a3 with trace := { a.1.trace with below := a.1.trace.below ++ xs.map (linkInput bytes) } }
  let a' := (shell, { a.2 with below := a.2.below ++ xs })
  refine ⟨w, s3, i', xs, a', b', ?_, gives, rs', ?_, ?_, fun _ => progress, wake⟩
  · change layer.IpLayer.Insts.Fictionet_coreSMUpLink.step inst src s now i = _
    simp [layer.IpLayer.Insts.Fictionet_coreSMUpLink.step, advance, loopRun, finish]
  · exact ⟨⟨a3, by rw [answer]; exact step, rfl⟩, rfl⟩
  · exact RelShell.with_trace bytes rel3 _

theorem above_step_spec {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    (c : config.Config) (start : U64) :
    StepRefines (ipLayer (Q := Q) (S := S) (F := F) (H := H) inst).above
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).takeAbove
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).roomAbove
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).wake
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c start).Inv (RelOver bytes) := by
  intro I Bs src O Rs hs now s a i b rel inv rs
  obtain ⟨moved, s1, a1, advance, rel1, sound1, clock, clockFlag⟩ :=
    advance_spec bytes inst laws rel inv.1 now
  have space : core.option.Option.is_none s1.held = true → s1.held = none := by
    cases s1.held <;> simp [core.option.Option.is_none]
  obtain ⟨s2, i', b', did, xs, a2, loopRun, gives, rs', offers, rel2, sound2, busy, progress⟩ :=
    above_loop_spec bytes inst laws steps src O Rs hs b i s1 a1 moved
      (core.option.Option.is_none s1.held) rel1 sound1 rs space
  obtain ⟨w, s3, a3, finish, rel3, _, active, quiet, yes, no⟩ :=
    finish_step_spec bytes inst laws steps rel2 sound2 did now
  have step : IpSpec.Step IpSpec.OfferedAbove (fun a => a.held = none) a.1 now
      (xs.map (ask bytes)) did a3 :=
    step_of_parts clockFlag (by simpa using busy) clock offers active quiet
  obtain ⟨answer, wake⟩ := step_answer step yes no
  let shell := { a3 with trace := { a.1.trace with above := a.1.trace.above ++ xs.map (ask bytes) } }
  let a' := (shell, { a.2 with above := a.2.above ++ xs })
  refine ⟨w, s3, i', xs, a', b', ?_, gives, rs', ?_, ?_, ?_, wake⟩
  · change layer.IpLayer.Insts.Fictionet_coreSMDownRequest.step inst src s now i = _
    simp only [layer.IpLayer.Insts.Fictionet_coreSMDownRequest.step, advance, bind_ok, uncurry,
      loopRun, finish]
  · exact ⟨⟨a3, by rw [answer]; exact step, rfl⟩, rfl⟩
  · exact RelShell.with_trace bytes rel3 _
  · intro room holds
    apply progress _ holds
    have empty : a1.held = none := (clock.keeps.2.1).trans room
    have rustEmpty : s1.held = none := by
      rw [rel1.2.2.2] at empty
      exact Option.map_eq_none_iff.mp empty
    simp [rustEmpty, core.option.Option.is_none]

/-! ## The house theorems -/

/-- The translated layer refines the IP machine, in core's one shape, given
the step theorem of each of the engine's 19 messages (`Steps`) and the
buffer laws. A taken request that names a delivery by handle is an admitted
step for some delivery; `checked_of_steps` says it is the one the handle
names. The layer asks for a step at every value of the clock. A request the
engine refuses for good holds the upper side for good. -/
theorem ip_refines {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H)) (c : config.Config)
    (now : U64) :
    Machines.Refines (ipLayer (Q := Q) (S := S) (F := F) (H := H) inst)
      (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c now)
      (RelOver bytes) := by
  refine ⟨below_step_spec bytes inst laws steps c now, above_step_spec bytes inst laws steps c now,
    up_source_spec bytes inst steps c now, down_source_spec bytes inst steps c now, ?_, ?_, ?_, ?_, ?_⟩
  · intro s a _
    exact ⟨true, rfl, by simp [ipMachine, Spec.over, IpSpec.machine]⟩
  · intro s a rel
    refine ⟨core.option.Option.is_none s.held, rfl, ?_⟩
    change core.option.Option.is_none s.held = true ↔ a.1.held = none
    rw [rel.2.2.2]
    cases s.held <;> simp [core.option.Option.is_none]
  · intro s a rel
    obtain ⟨xs, held, queue, _⟩ := rel.2.1.received
    refine ⟨decide (s.ip.received.len ≠ 0#usize), ?_, ?_⟩
    · change engine.Ip.holds_received inst s.ip = _
      simp only [engine.Ip.holds_received, fictionet_core.queue.Queue.is_empty, bind_ok]
      congr 1
    · change decide (s.ip.received.len ≠ 0#usize) = true ↔ a.1.machine.received ≠ []
      rw [decide_eq_true_iff, queue]
      simp only [ne_eq, List.map_eq_nil_iff]
      have len := Upper.len bytes held
      constructor
      · intro h empty
        apply h
        apply UScalar.eq_of_val_eq
        simp [empty] at len
        exact len
      · intro h zero
        apply h
        have : xs.length = 0 := by rw [zero] at len; exact len.symm
        exact List.length_eq_zero_iff.mp this
  · intro s a rel
    obtain ⟨xs, held, queue, _⟩ := rel.2.1.transmitted
    refine ⟨decide (s.ip.transmitted.len ≠ 0#usize), ?_, ?_⟩
    · change engine.Ip.holds_transmitted inst s.ip = _
      simp only [engine.Ip.holds_transmitted, fictionet_core.queue.Queue.is_empty, bind_ok]
      congr 1
    · change decide (s.ip.transmitted.len ≠ 0#usize) = true ↔ a.1.machine.transmitted ≠ []
      rw [decide_eq_true_iff, queue]
      simp only [ne_eq, List.map_eq_nil_iff]
      have len := held.1
      constructor
      · intro h empty
        apply h
        apply UScalar.eq_of_val_eq
        simp [empty] at len
        exact len
      · intro h zero
        apply h
        have : xs.length = 0 := by rw [zero] at len; exact len.symm
        exact List.length_eq_zero_iff.mp this
  · intro s a rel
    exact wake_at_spec bytes inst rel

/-- The translated constructor starts the IP machine, in core's one shape:
`IpLayer::new` returns for every configuration and clock; a layer it makes
is related to an initial state of the machine for that configuration and
clock; and it refuses only a configuration that is not valid, tables with
more rows than a handle can name, or the clock's last value. -/
theorem ip_starts :
    Machines.Starts (fun cfg : config.Config × U64 => layer.IpLayer.new Q S F H inst cfg.1 cfg.2)
      (fun cfg => ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) cfg.1 cfg.2)
      (RelOver bytes)
      (fun cfg => (conf cfg.1 Q S F H).Valid ∧
        (Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow) ∧ cfg.2.val + 1 < 2 ^ 64) := by
  intro ⟨c, now⟩
  by_cases last : now = core.num.U64.MAX
  · refine ⟨none, by simp [layer.IpLayer.new, last], ?_⟩
    rintro ⟨_, _, clock⟩
    rw [last] at clock
    have maxv : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
    rw [maxv] at clock
    omega
  · obtain ⟨r, run, out⟩ := new_starts bytes inst Q S F H c now
    cases r with
    | none =>
      refine ⟨none, by simp [layer.IpLayer.new, last, run], ?_⟩
      intro h
      exact out ⟨h.1, h.2.1⟩
    | some s =>
      obtain ⟨cfg, initial, rel⟩ := out
      have clock : now.val + 1 < 2 ^ 64 := by
        have ne : now.val ≠ core.num.U64.MAX.val := fun e => last (UScalar.eq_of_val_eq e)
        have bound : now.val < 2 ^ 64 := by scalar_tac
        have maxv : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
        rw [maxv] at ne
        omega
      have serial := new_serial inst c now s run
      have lim : Limits s := ⟨by rw [serial]; decide,
        RunLimits.ids_room_of_run inst c now s s run [] rfl
          (by simp only [List.length_nil, EntropySpec.keystreamLength]; omega)⟩
      refine ⟨some ⟨s, none⟩, by simp [layer.IpLayer.new, last, run], ?_⟩
      refine ⟨(⟨conf c Q S F H, IpSpec.Interface.start (conf c Q S F H) now.val,
          true, none, ⟨[], [], [], []⟩⟩, ⟨[], [], [], []⟩), ?_, ?_⟩
      · exact ⟨⟨rfl, initial.1, rfl, clock, rfl, rfl, rfl⟩, rfl⟩
      · exact ⟨by rw [cfg], rel, ⟨fun _ => lim, fun _ => rfl⟩, rfl⟩

/-! ## The spec-done checks, from the house theorems

Check 1 (memory bound) is `ip_memory`: in every state the layer reaches from
a start, by any steps from below and above and any pulls, the engine's
storage is within its budget and is the storage of a spec machine that fits
the budget and every table's rows. Check 2 (the engine spec refines the
protocol spec) is carried by `IpSpec.run_admitted` (`IpMachineRuns.lean`):
every run of the machine is a run of `Admitted` steps, which is what each
protocol contract is proved over. Check 3 (interface agreement) is the four
item maps of `ipMachine`: `linkInput`, `output`, `ask` and `frame` read the
Rust items as the `StackBoundary` records. Check 4 (no deadlock) is
`ip_progress` with `ip_refines`: every step returns, a step with room and
an input offered takes one, a step that did nothing changed nothing, and no
room has a cause. -/

/-- The machine over the Rust's items has the laws of every spec: its
trace records what it took and gave, and every state a run reaches has the
invariant. -/
theorem ip_laws (c : config.Config) (now : U64) :
    (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c now).Laws := by
  unfold ipMachine
  exact Spec.over_laws (IpSpec.machine_laws _ _) _ _ _ _

/-- Check 4, no deadlock, for the machine over the Rust's items
(`IpSpec.machine_progress`). -/
theorem ip_progress (c : config.Config) (now : U64) :
    (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c now).Progress := by
  unfold ipMachine
  exact Spec.over_progress (IpSpec.machine_progress _ _) _ _ _ _

/-- Check 1, the memory bound, on the Rust state. In every state the layer
reaches from a start (`Machines.Reach`: steps from below and from above on
any sources, pulls and skips of both outputs), the engine's storage count is
within the configured budget, and it is the storage of a spec machine the
engine is related to, which fits the budget and every table's rows. -/
theorem ip_memory {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H)) (c : config.Config)
    (now : U64) {s s' : layer.IpLayer B Q S F H}
    {a : IpSpec.Shell × Trace (layer.Link B) (engine.Output B) (layer.Request B)
      (engine.Frame B)}
    (init : (ipMachine bytes (Q := Q) (S := S) (F := F) (H := H) c now).init a)
    (rel : RelOver bytes s a)
    (reach : Reach (ipLayer (Q := Q) (S := S) (F := F) (H := H) inst) s s') :
    s'.ip.storage.val ≤ s'.ip.config.state_budget.val ∧
      ∃ m, Rel bytes s'.ip m ∧ m.Fits (conf s'.ip.config Q S F H) ∧
        m.storage = s'.ip.storage.val := by
  have L := ip_laws bytes (Q := Q) (S := S) (F := F) (H := H) c now
  obtain ⟨a', r', -⟩ :=
    (ip_refines bytes inst laws steps c now).reach L rel (L.inv_init init) reach
  exact ⟨Rel.room bytes r'.2.1, a'.1.machine, r'.2.1, r'.2.1.fits, r'.2.1.storage⟩

end Layer

end IpRust

#print axioms IpRust.ip_refines
#print axioms IpRust.ip_starts
#print axioms IpRust.ip_laws
#print axioms IpRust.ip_progress
#print axioms IpRust.ip_memory

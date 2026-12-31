import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakesPull
import FictionetLayerTcp.Groups.Tcp_settle
import TcpLayer.Top.Calls.RefitAnyMtu
import TcpLayer.Top.Join.SettleWith
import FictionetLayerTcp.Groups.stream_Tcp_close_at
import FictionetLayerTcp.Groups.stream_Tcp_abort_at
import FictionetLayerTcp.Groups.stream_Tcp_write_send_at

/-! # What the TCP host does without reading its device MTU

A host call other than an active open gives the same answer at any device MTU, and
leaves that MTU as it was. So does settling a row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : memory.Memory TM B G C O}

/-- `run` gives the same at any device MTU and keeps the one it finds. -/
def IgnoresMtu {α : Type} (run : Tcp TM B G C O → Result (α × Tcp TM B G C O)) : Prop :=
  ∀ (host : Tcp TM B G C O) (mtu : U32),
    run { host with device_mtu := mtu } =
      (do let (a, next) ← run host; ok (a, { next with device_mtu := mtu }))

theorem IgnoresMtu.keeps {α : Type} {run : Tcp TM B G C O → Result (α × Tcp TM B G C O)} (ignores : IgnoresMtu run)
    {host next : Tcp TM B G C O} {a : α} (ran : run host = ok (a, next)) : next.device_mtu = host.device_mtu := by
  have again := ignores host host.device_mtu
  rw [show ({ host with device_mtu := host.device_mtu } : Tcp TM B G C O) = host from rfl, ran, Std.bind_ok,
    uncurry_apply_pair] at again
  have same := (Library.ok_pair_inj again).2
  rw [same]

theorem IgnoresMtu.at {α : Type} {run : Tcp TM B G C O → Result (α × Tcp TM B G C O)} (ignores : IgnoresMtu run)
    {host next : Tcp TM B G C O} {a : α} (ran : run host = ok (a, next)) (mtu : U32) :
    run { host with device_mtu := mtu } = ok (a, { next with device_mtu := mtu }) := by
  rw [ignores host mtu, ran, Std.bind_ok, uncurry_apply_pair]

private theorem bind_after {α β γ : Type} {x : Result α} {k : α → Result β} {after : β → Result γ} {k' : α → Result γ}
    (each : ∀ a, k' a = (do let b ← k a; after b)) : (do let a ← x; k' a) = (do let b ← (do let a ← x; k a); after b) := by
  rw [Std.bind_assoc]
  exact congrArg _ (funext each)

private theorem bind_pair_after {α δ β γ : Type} {x : Result (α × δ)} {k : α × δ → Result β} {after : β → Result γ}
    {k' : α × δ → Result γ} (each : ∀ a d, k' (a, d) = (do let b ← k (a, d); after b)) :
    (do let a ← x; k' a) = (do let b ← (do let a ← x; k a); after b) :=
  bind_after fun (a, d) => each a d

/-- Follows both runs through the same native text. -/
local macro "same_text" : tactic =>
  `(tactic| repeat' first
    | rfl
    | (refine bind_pair_after fun _ _ => ?_)
    | (refine bind_after fun _ => ?_)
    | simp only [Std.bind_ok, Std.uncurry_apply_pair]
    | split)

private theorem host_close_ignores (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    IgnoresMtu fun host => Tcp.host_close mem host now nm := by
  intro host mtu
  unfold Tcp.host_close
  same_text

private theorem host_abort_ignores (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    IgnoresMtu fun host => Tcp.host_abort mem host now nm := by
  intro host mtu
  unfold Tcp.host_abort
  same_text

private theorem host_set_ignores (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (setting) :
    IgnoresMtu fun host => Tcp.host_set mem host now nm setting := by
  intro host mtu
  unfold Tcp.host_set
  same_text

private theorem host_receive_ignores (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize) :
    IgnoresMtu fun host => Tcp.host_receive mem host now nm count := by
  intro host mtu
  unfold Tcp.host_receive
  same_text

private theorem host_send_ignores (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize) (u : Bool) :
    IgnoresMtu fun host => Tcp.host_send mem host now nm count u := by
  intro host mtu
  unfold Tcp.host_send
  same_text

private theorem named_mut_at (host : Tcp TM B G C O) (mtu : U32) (nm : fictionet_interface_streams.tcp.TcpName) :
    stream.Tcp.named_mut mem { host with device_mtu := mtu } nm =
      (do let (row, back) ← stream.Tcp.named_mut mem host nm; ok (row, fun o => { back o with device_mtu := mtu })) := by
  unfold stream.Tcp.named_mut
  same_text

private theorem host_release_ignores (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    IgnoresMtu fun host => Tcp.host_release mem host now nm := by
  intro host mtu
  unfold Tcp.host_release
  dsimp only
  rw [named_mut_at, Std.bind_assoc]
  same_text

private theorem bind_same {α β : Type} {x : Result α} {k k' : α → Result β} (each : ∀ a, k a = k' a) :
    (do let a ← x; k a) = (do let a ← x; k' a) := congrArg _ (funext each)

private theorem bind_pair_same {α δ β : Type} {x : Result (α × δ)} {k k' : α × δ → Result β}
    (each : ∀ a d, k (a, d) = k' (a, d)) : (do let a ← x; k a) = (do let a ← x; k' a) :=
  bind_same fun (a, d) => each a d

private theorem queue_owed_at (host : Tcp TM B G C O) (mtu : U32) (item) :
    (do let (_, next) ← Tcp.queue_owed mem { host with device_mtu := mtu } item; ok next) =
      (do let next ← (do let (_, next) ← Tcp.queue_owed mem host item; ok next)
          ok { next with device_mtu := mtu }) := by
  have ignores : IgnoresMtu fun host => Tcp.queue_owed mem host item := by
    intro host mtu
    unfold Tcp.queue_owed
    same_text
  have again := ignores host mtu
  dsimp only at again
  rw [again]
  refine (Std.bind_assoc _ _ _).trans (Eq.trans ?_ (Std.bind_assoc _ _ _).symm)
  refine bind_pair_same fun _ _ => ?_
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

private theorem flush_row_reset_at (host : Tcp TM B G C O) (mtu : U32) (at_ : Usize) :
    Tcp.flush_row_reset mem { host with device_mtu := mtu } at_ =
      (do let next ← Tcp.flush_row_reset mem host at_; ok { next with device_mtu := mtu }) := by
  unfold Tcp.flush_row_reset
  repeat' first
    | (refine Eq.trans ?_ (queue_owed_at _ _ _); rfl)
    | (refine bind_pair_after fun _ _ => ?_)
    | (refine bind_after fun _ => ?_)
    | simp only [Std.bind_ok, Std.uncurry_apply_pair]
    | split

private theorem flush_resets_first_at (host : Tcp TM B G C O) (mtu : U32) (at_ : Usize) (ends : conn.Ends) :
    Tcp.flush_resets_first mem { host with device_mtu := mtu } at_ ends =
      (do let next ← Tcp.flush_resets_first mem host at_ ends; ok { next with device_mtu := mtu }) :=
  TcpEffect.flush_resets_first_map (f := ({ · with device_mtu := mtu })) (fun _ => rfl) (flush_row_reset_at · mtu)

private theorem row_reusable_at (host : Tcp TM B G C O) (mtu : U32) (at_ : Usize) :
    Tcp.row_reusable mem { host with device_mtu := mtu } at_ = Tcp.row_reusable mem host at_ := rfl

/-- The same, where the text flushes the reset a row owes. -/
local macro "same_text_flushed" : tactic =>
  `(tactic| repeat' first
    | rfl
    | simp only [Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc, flush_row_reset_at, row_reusable_at]
    | (refine bind_pair_same fun _ _ => ?_)
    | (refine bind_same fun _ => ?_)
    | split)

private theorem host_open_passive_ignores (at_ : Usize) (port : U16) (bound) :
    IgnoresMtu fun host => Tcp.host_open_passive mem host at_ port bound := by
  intro host mtu
  unfold Tcp.host_open_passive
  dsimp only
  same_text_flushed

private theorem step_clock_ignores (now : U64) : IgnoresMtu fun host => Tcp.step_clock mem host now := by
  intro host mtu
  unfold Tcp.step_clock
  same_text

theorem tcp_settle_ignores_mtu (at_ : Usize) : IgnoresMtu fun host => Tcp.settle mem host at_ := by
  intro host mtu
  unfold Tcp.settle
  dsimp only
  same_text_flushed

theorem IgnoresMtu.andThen {α β : Type} {first : Tcp TM B G C O → Result (α × Tcp TM B G C O)}
    {then_ : α → Tcp TM B G C O → Result (β × Tcp TM B G C O)} (one : IgnoresMtu first)
    (two : ∀ a, IgnoresMtu (then_ a)) :
    IgnoresMtu (fun host => do let (a, next) ← first host; then_ a next) := by
  intro host mtu
  dsimp only
  rw [one, Std.bind_assoc]
  refine bind_pair_after fun a next => ?_
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  exact two a next mtu

theorem tcp_settleWith_ignores_mtu {memoryOf : TcpProtoSpec.HostCalls.RowPlaces → Option (memory.RowMemory B G)}
    (at_ : Usize) (sizes : Option TcpProtoSpec.HostCalls.RowPlaces) :
    IgnoresMtu fun host => TcpLayerTopJoin.settleWith mem memoryOf host at_ sizes := by
  cases sizes with
  | none => exact tcp_settle_ignores_mtu at_
  | some sizes =>
    cases brought : memoryOf sizes with
    | none => simpa only [TcpLayerTopJoin.settleWith, brought] using tcp_settle_ignores_mtu at_
    | some replacement =>
      simp only [TcpLayerTopJoin.settleWith, brought]
      intro host mtu
      exact TcpTop.refit_any_mtu (tcp_settle_ignores_mtu at_ · mtu)

/-- Every host call but an active open. -/
theorem tcp_host_call_ignores_mtu (now : U64) (call : fictionet_interface_streams.tcp.TcpHostCall)
    (passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote) :
    IgnoresMtu fun host => Tcp.host_call mem host now call := by
  intro host mtu
  cases call with
  | OpenActive row here port there remote => exact absurd rfl (passive row here port there remote)
  | OpenPassive at_ port bound =>
    exact (step_clock_ignores now).andThen (fun _ => host_open_passive_ignores at_ port bound) host mtu
  | SendWritten nm count urgent =>
    exact (step_clock_ignores now).andThen (fun now => host_send_ignores now nm count urgent) host mtu
  | ReceiveRead nm count =>
    exact (step_clock_ignores now).andThen (fun now => host_receive_ignores now nm count) host mtu
  | Close nm => exact (step_clock_ignores now).andThen (fun now => host_close_ignores now nm) host mtu
  | Release nm => exact (step_clock_ignores now).andThen (fun now => host_release_ignores now nm) host mtu
  | Abort nm => exact (step_clock_ignores now).andThen (fun now => host_abort_ignores now nm) host mtu
  | Status nm =>
    refine (step_clock_ignores now).andThen (then_ := fun _ next => do
      let answer ← Tcp.host_status mem next nm; ok (answer, next)) (fun _ host mtu => ?_) host mtu
    dsimp only
    unfold Tcp.host_status
    same_text
  | Set nm setting => exact (step_clock_ignores now).andThen (fun now => host_set_ignores now nm setting) host mtu

private theorem flush_keeps_mtu {host next : Tcp TM B G C O} {at_ : Usize} {ends : conn.Ends}
    (run : Tcp.flush_resets_first mem host at_ ends = ok next) : next.device_mtu = host.device_mtu := by
  have kept := flush_resets_first_at (mem := mem) host host.device_mtu at_ ends
  change Tcp.flush_resets_first mem host at_ ends = _ at kept
  rw [run, Std.bind_ok] at kept
  have same : next = { next with device_mtu := host.device_mtu } := Library.ok_inj kept
  have field := congrArg (fun row : Tcp TM B G C O => row.device_mtu) same
  exact field

private def ResultKeepsMtu {α : Type} (mtu : U32) (run : Result (α × Tcp TM B G C O)) : Prop :=
  ∀ {answer next}, run = ok (answer, next) → next.device_mtu = mtu

private theorem ResultKeepsMtu.ok {α : Type} {mtu : U32} {answer : α} {next : Tcp TM B G C O}
    (kept : next.device_mtu = mtu) : ResultKeepsMtu mtu (.ok (answer, next)) := by
  intro _ _ ran
  cases Library.ok_inj ran
  exact kept

private theorem ResultKeepsMtu.bind {α β : Type} {mtu : U32} {first : Result α}
    {rest : α → Result (β × Tcp TM B G C O)}
    (kept : ∀ a, first = .ok a → ResultKeepsMtu mtu (rest a)) :
    ResultKeepsMtu mtu (first >>= rest) := by
  intro _ _ ran
  obtain ⟨a, took, ran⟩ := Library.bind_ok_inv ran
  exact kept a took ran

private theorem host_open_active_keeps_mtu {host : Tcp TM B G C O} (now : U64) (at_ : Usize)
    (here there) (read : U32) :
    ResultKeepsMtu host.device_mtu (Tcp.host_open_active mem host now at_ here there read) := by
  obtain ⟨_, _⟩ := here
  obtain ⟨_, _⟩ := there
  rw [TcpEffect.Tcp.host_open_active_eq]
  repeat' first
    | exact ResultKeepsMtu.ok rfl
    | simp only [Std.uncurry_apply_pair]
    | (apply ResultKeepsMtu.bind
       intro _ flushed
       have kept := flush_keeps_mtu flushed
       rw [← kept])
    | (apply ResultKeepsMtu.bind
       intro value _
       try (guard_hyp value :~ _ × _; rcases value with ⟨_, _⟩))
    | split

/-- An active open reads the device MTU and leaves it as it was. -/
theorem tcp_host_call_keeps_mtu {host next : Tcp TM B G C O} {now : U64}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (ran : Tcp.host_call mem host now call = ok (answer, next)) : next.device_mtu = host.device_mtu := by
  by_cases passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote
  · exact (tcp_host_call_ignores_mtu now call passive).keeps ran
  · push Not at passive
    obtain ⟨row, here, port, there, remote, rfl⟩ := passive
    rw [TcpEffect.Tcp.host_call_eq] at ran
    obtain ⟨⟨clock, middle⟩, stepped, ran⟩ := Library.bind_ok_inv ran
    dsimp only at ran
    exact (host_open_active_keeps_mtu (mem := mem) (host := middle) clock row (here, port) (there, remote)
      host.device_mtu ran).trans ((step_clock_ignores now).keeps stepped)

theorem tcp_close_at_ignores_mtu (now : U64) (at_ : Usize) : IgnoresMtu fun host => stream.Tcp.close_at mem host now at_ := by
  intro host mtu
  unfold stream.Tcp.close_at
  refine (step_clock_ignores now).andThen (fun now host mtu => ?_) host mtu
  same_text

theorem tcp_abort_at_ignores_mtu (now : U64) (at_ : Usize) : IgnoresMtu fun host => stream.Tcp.abort_at mem host now at_ := by
  intro host mtu
  unfold stream.Tcp.abort_at
  refine (step_clock_ignores now).andThen (fun now host mtu => ?_) host mtu
  same_text

theorem tcp_pull_ignores_mtu (now : U64) : IgnoresMtu fun host =>
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem host now := by
  have report : IgnoresMtu fun host => Tcp.pull_report mem host := by
    intro host mtu
    dsimp only
    rw [TcpEffect.Tcp.pull_report_eq, TcpEffect.Tcp.pull_report_eq]
    refine bind_after fun _ => bind_after fun (_, _, _) => ?_
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have at_ : IgnoresMtu fun host => Tcp.pull_report_at mem host now := by
    intro host mtu
    dsimp only
    rw [TcpEffect.Tcp.pull_report_at_eq, TcpEffect.Tcp.pull_report_at_eq]
    exact (step_clock_ignores now).andThen (fun _ => report) host mtu
  have after : IgnoresMtu fun host =>
      if host.reports_owed then Tcp.pull_report_at mem host now else ok (.Nothing, host) := by
    intro host mtu
    dsimp only
    by_cases owed : host.reports_owed = true
    · rw [ite_eq_left owed, ite_eq_left owed]
      exact at_ host mtu
    · rw [ite_eq_right owed, ite_eq_right owed]
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
  intro host mtu
  dsimp only
  rw [TcpEffect.Tcp.takes_pull_eq, TcpEffect.Tcp.takes_pull_eq]
  simp only [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, Std.bind_ok, Std.uncurry_apply_pair]
  by_cases put : (host.deferred_mask != 0#u8) = true
  · rw [ite_eq_left put, ite_eq_left put, Std.bind_ok, Std.bind_ok]
    exact after { host with clock := TcpLayerStepClock.effNow host now } mtu
  · rw [ite_eq_right put, ite_eq_right put, Std.bind_ok, Std.bind_ok]
    exact after host mtu

#print axioms tcp_host_call_ignores_mtu
#print axioms tcp_pull_ignores_mtu

end StackGlue.Poll

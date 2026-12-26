import StackProofs.Acceptance.Program
import StackProofs.Effect.CountedUserTimeout
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Glue.PollTcpTableRanSettings
import TcpLayer.Top.Calls.HostAnswers

/-! # `RunsWith` after `give_changed`

Each `TcpSockets::give` call runs `Tcp::host_call (.Set nm setting)`, which answers either
`Taken` or `Refused ConnectionDoesNotExist` (`TcpTop.host_call_set_answer`). Both answers are
recorded by `settingNow`. So `give_changed` from `old` to `new` updates every field of `RunsWith`
from `old` to `new`, whether `old` is the prior options (`set_options`) or `Settings.OPENED` on a
freshly opened connection (`finish_open`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName TcpSetting)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A later setting of the same kind counts. -/
theorem settingNow_append {A : Type} (a b : List UserCall) (nm : TcpName) (kind : TcpSetting → Option A) (start : A) :
    settingNow (a ++ b) nm kind start = settingNow b nm kind (settingNow a nm kind start) := by
  simp only [settingNow, List.filterMap_append, List.getLast?_append]
  cases (List.getLast? (List.filterMap _ b)) <;> rfl

/-- No `Set` call (taken or refused for want of a connection) on `nm` appears in `calls`. -/
def NoSetOn (nm : TcpName) (calls : List UserCall) : Prop :=
  ∀ c ∈ calls, ∀ s, c ≠ .set nm s ∧ c ≠ .refused (.Set nm s) .ConnectionDoesNotExist

/-- With no `Set` on `nm`, every setting of it is the one it started with. -/
theorem NoSetOn.settingNow {nm : TcpName} {calls : List UserCall} (none_ : NoSetOn nm calls) {A : Type}
    (kind : TcpSetting → Option A) (start : A) : settingNow calls nm kind start = start := by
  rw [StackAccept.settingNow, List.filterMap_eq_nil_iff.mpr]
  · rfl
  · intro c mem
    have := none_ c mem
    split <;> simp_all

/-- The calls `calls` give the connection `nm` the settings `settings`, in order. -/
def Gives (nm : TcpName) (calls : List UserCall) (settings : List TcpSetting) : Prop :=
  List.Forall₂ (fun c s => c = .set nm s ∨ c = .refused (.Set nm s) .ConnectionDoesNotExist) calls settings

theorem Gives.append {nm : TcpName} {one two : List UserCall} {first then_ : List TcpSetting}
    (gives : Gives nm one first) (more : Gives nm two then_) : Gives nm (one ++ two) (first ++ then_) :=
  List.rel_append gives more

theorem Gives.settingNow {nm : TcpName} {calls : List UserCall} {settings : List TcpSetting} (gives : Gives nm calls settings)
    {A : Type} (kind : TcpSetting → Option A) (start : A) :
    settingNow calls nm kind start = ((settings.filterMap kind).getLast?).getD start := by
  rw [StackAccept.settingNow]
  congr 2
  induction gives with
  | nil => rfl
  | cons set _ ih => rcases set with rfl | rfl <;> simp [List.filterMap_cons, ih]

theorem Gives.of_mem {nm : TcpName} {calls : List UserCall} {settings : List TcpSetting}
    (gives : Gives nm calls settings) {c : UserCall} (mem : c ∈ calls) :
    ∃ s, c = .set nm s ∨ c = .refused (.Set nm s) .ConnectionDoesNotExist := by
  induction gives with
  | nil => cases mem
  | cons set _ ih => exact (List.mem_cons.mp mem).elim (fun is => ⟨_, is ▸ set⟩) ih

/-- The connection `nm` runs with the settings `s` after `calls`. -/
structure RunsAs (calls : List UserCall) (nm : TcpName) (s : sockets.tcp.Settings) : Prop where
  ackDelay : settingNow calls nm (fun | .AckDelayMs v => some v.val | _ => none) 0 = s.ack_delay_ms.val
  timestamps : settingNow calls nm (fun | .Timestamps b => some b | _ => none) false = s.timestamps
  nagle : settingNow calls nm (fun | .Nagle b => some b | _ => none) true = s.nagle
  hopLimit : settingNow calls nm hopLimitOf none = s.hop_limit
  tos : settingNow calls nm (fun | .Tos v => some v | _ => none) 0#u8 = s.tos
  cubic : settingNow calls nm (fun | .Cubic b => some b | _ => none) false =
    (match s.algorithm with | .Cubic => true | .Reno => false)
  userTimeout : settingNow calls nm (fun | .UserTimeoutMs v => some v.val | _ => none) U64.max =
    StackEffect.countedTimeout s.user_timeout_us.val
  keepAlive : settingNow calls nm (fun | .KeepAliveMs v => some v.val | _ => none) U64.max = s.keep_alive_ms.val

theorem SettingsOf.runs_iff {asked : sockets.tcp.TcpOptions} {kept : sockets.tcp.Settings} (of : SettingsOf asked kept)
    {calls : List UserCall} {nm : TcpName} : RunsWith calls nm asked ↔ RunsAs calls nm kept := by
  have ackDelay : kept.ack_delay_ms.val =
      min 200 (match asked.ack_delay with | some d => d.micros.val / 1000 | none => 0) := by
    rw [of.ackDelay]; cases asked.ack_delay <;> rfl
  have cubic : (match kept.algorithm with | .Cubic => true | .Reno => false) =
      (match asked.congestion_control with | .Cubic => true | .Reno => false) := by
    rw [of.algorithm]
  have userTimeout : StackEffect.countedTimeout kept.user_timeout_us.val = limitOf asked.timeout := by
    rw [of.userTimeout]
    cases asked.timeout with
    | none => exact ite_eq_left rfl
    | some d =>
      have most : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
      have fits : d.micros.val ≤ U64.max := by scalar_tac
      have below : min d.micros.val (U64.max - 1) ≠ U64.max := by omega
      refine (ite_eq_right below).trans ?_
      change (min d.micros.val (U64.max - 1) + 999) / 1000 + 1 = (d.micros.val + 999) / 1000 + 1
      omega
  exact ⟨fun runs => ⟨runs.ackDelay.trans ackDelay.symm, runs.timestamps.trans of.timestamps.symm,
      runs.nagle.trans of.nagle.symm, runs.hopLimit.trans of.hopLimit.symm, runs.tos.trans of.tos.symm,
      runs.cubic.trans cubic.symm, runs.userTimeout.trans userTimeout.symm,
      runs.keepAlive.trans of.keepAlive.symm⟩,
    fun runs => ⟨runs.ackDelay.trans ackDelay, runs.timestamps.trans of.timestamps, runs.nagle.trans of.nagle,
      runs.hopLimit.trans of.hopLimit, runs.tos.trans of.tos, runs.cubic.trans cubic,
      runs.userTimeout.trans userTimeout, runs.keepAlive.trans of.keepAlive⟩⟩

section Give

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {ts one two : sockets.tcp.TcpSockets TM TE B G C O} {nm : TcpName} {old new : sockets.tcp.Settings}
  {calls : List (TcpSettleCall × TcpSettleAnswer)}

private theorem gives_of_step {setting : Option TcpSetting} (step : tcpGiveStep tcp one nm setting = ok (calls, two)) :
    Gives nm (userCalls (tcpHostEvents calls)) setting.toList := by
  cases setting with
  | none => cases Library.ok_inj step; exact .nil
  | some setting =>
    obtain ⟨call, made, step⟩ := Library.bind_ok_inv step
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨answer, _⟩, ran, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    refine .cons ?_ .nil
    rcases TcpTop.host_call_set_answer ran with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

private theorem gives_of_differs {same : Bool} {X : Type} {pick : Result X} {of : X → TcpSetting} {x : X}
    (picked : pick = ok x) (step : (if same then ok ([], one) else do
      let x ← pick
      tcpGiveStep tcp one nm (some (of x))) = ok (calls, two)) :
    Gives nm (userCalls (tcpHostEvents calls)) (if same then none else some (of x)).toList := by
  subst picked
  cases same with
  | true => cases Library.ok_inj step; exact .nil
  | false => exact gives_of_step (setting := some (of x)) (by simpa using step)

private theorem same_hop_limit_iff {a b : Option U8} {same : Bool} (run : sockets.tcp.same_hop_limit a b = ok same) :
    same = true ↔ a = b := by
  cases a <;> cases b <;> cases Library.ok_inj run <;> simp

private theorem same_algorithm_iff {a b : sockets.tcp.Algorithm} {same : Bool}
    (run : sockets.tcp.same_algorithm a b = ok same) : same = true ↔ a = b := by
  cases a <;> cases b <;> simp_all [sockets.tcp.same_algorithm, sockets.tcp.is_cubic]

private theorem same_settings_eq (run : sockets.tcp.same_settings old new = ok true) : old = new := by
  obtain ⟨hop, sameHop, run⟩ := Library.bind_ok_inv run
  obtain ⟨algorithm, sameAlgorithm, run⟩ := Library.bind_ok_inv run
  have := same_hop_limit_iff sameHop
  have := same_algorithm_iff sameAlgorithm
  have := Library.ok_inj run
  cases old; cases new
  simp_all

/-- `give_changed` gives the settings that differ, and the connection that ran with the old ones runs with the new. -/
theorem tcpGiveChangedCalls_gives (named : tcpGiveChangedCalls tcp ts nm old new = ok calls) :
    ∃ settings, Gives nm (userCalls (tcpHostEvents calls)) settings ∧
      ∀ {prior}, RunsAs prior nm old → RunsAs (prior ++ userCalls (tcpHostEvents calls)) nm new := by
  obtain ⟨same, compared, named⟩ := Library.bind_ok_inv named
  cases same with
  | true =>
    cases Library.ok_inj named
    cases same_settings_eq compared
    exact ⟨[], .nil, fun runs => by rw [userCalls_tcpHostEvents_nil, List.append_nil]; exact runs⟩
  | false =>
    obtain ⟨⟨_, _⟩, ackDelay, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, timestamps, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, nagle, named⟩ := Library.bind_ok_inv named
    obtain ⟨sameHop, hop, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, hopLimit, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, tos, named⟩ := Library.bind_ok_inv named
    obtain ⟨sameAlgorithm, algorithm, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, cubic, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, counted, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, userTimeout, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, interval, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨_, _⟩, keepAlive, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    have hopLimit := gives_of_differs (of := id)
      (x := .HopLimit (match new.hop_limit with | some v => .Set v | none => .Default))
      (by cases new.hop_limit <;> rfl) hopLimit
    have cubic := gives_of_differs (x := match new.algorithm with | .Cubic => true | .Reno => false)
      (by cases new.algorithm <;> rfl) cubic
    simp only [userCalls_tcpHostEvents_append]
    have gives := (gives_of_step ackDelay).append (gives_of_step timestamps) |>.append (gives_of_step nagle)
      |>.append hopLimit |>.append (gives_of_step tos) |>.append cubic |>.append (gives_of_step userTimeout)
      |>.append (gives_of_step interval) |>.append (gives_of_step keepAlive)
    refine ⟨_, gives, fun {prior} runs => ?_⟩
    have now {A : Type} (kind : TcpSetting → Option A) (start : A) := (settingNow_append prior _ nm kind start).trans
      (gives.settingNow kind _)
    simp only [List.filterMap_append, apply_ite Option.toList, apply_ite (List.filterMap _)] at now
    constructor <;> rw [now]
    · by_cases is : new.ack_delay_ms = old.ack_delay_ms <;> simp [runs.ackDelay, is]
    · by_cases is : new.timestamps = old.timestamps <;> simp [runs.timestamps, is]
    · by_cases is : new.nagle = old.nagle <;> simp [runs.nagle, is]
    · have same := same_hop_limit_iff hop
      by_cases is : new.hop_limit = old.hop_limit <;> simp [runs.hopLimit, same, is, List.filterMap_cons, hopLimitOf]
      cases new.hop_limit <;> rfl
    · by_cases is : new.tos = old.tos <;> simp [runs.tos, is]
    · have same := same_algorithm_iff algorithm
      by_cases is : new.algorithm = old.algorithm <;> simp [runs.cubic, same, is]
    · by_cases is : new.user_timeout_us = old.user_timeout_us <;>
        simp [runs.userTimeout, StackEffect.counted_user_timeout_val counted, is]
    · by_cases is : new.keep_alive_ms = old.keep_alive_ms <;> simp [runs.keepAlive, is]

/-- `give_changed` from the settings of the old options to those of the new. -/
theorem runsWith_of_give_changed {asked asked' : sockets.tcp.TcpOptions} {prior : List UserCall}
    (named : tcpGiveChangedCalls tcp ts nm old new = ok calls) (of : SettingsOf asked old) (of' : SettingsOf asked' new)
    (runs : RunsWith prior nm asked) : RunsWith (prior ++ userCalls (tcpHostEvents calls)) nm asked' :=
  let ⟨_, _, kept⟩ := tcpGiveChangedCalls_gives named
  of'.runs_iff.2 (kept (of.runs_iff.1 runs))

/-- `give_changed` on a connection just opened, which was settings no setting before. -/
theorem runsWith_of_opened {asked : sockets.tcp.TcpOptions} {prior : List UserCall}
    (named : tcpGiveChangedCalls tcp ts nm sockets.tcp.Settings.OPENED new = ok calls) (of : SettingsOf asked new)
    (unset : NoSetOn nm prior) : RunsWith (prior ++ userCalls (tcpHostEvents calls)) nm asked := by
  obtain ⟨_, _, kept⟩ := tcpGiveChangedCalls_gives named
  refine of.runs_iff.2 (kept ?_)
  constructor <;> rw [unset.settingNow] <;>
    simp [sockets.tcp.Settings.OPENED, sockets.tcp.FAR, core.num.U64.MAX, U64.max, U64.rMax, U64.numBits,
      StackEffect.countedTimeout]

/-- Every user call of `give_changed` is a SET on `nm`, taken or refused for want of a connection. -/
theorem tcpGiveChangedCalls_userCalls (named : tcpGiveChangedCalls tcp ts nm old new = ok calls) :
    ∀ c ∈ userCalls (tcpHostEvents calls), ∃ s, c = .set nm s ∨ c = .refused (.Set nm s) .ConnectionDoesNotExist :=
  fun _ mem => let ⟨_, gives, _⟩ := tcpGiveChangedCalls_gives named
  gives.of_mem mem

end Give

#print axioms runsWith_of_give_changed
#print axioms runsWith_of_opened
#print axioms tcpGiveChangedCalls_userCalls

end StackAccept

import StackProofs.Acceptance.Program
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

private def settingEntry {A : Type} (nm : TcpName) (kind : TcpSetting → Option A) : UserCall → Option A
  | .set n s | .refused (.Set n s) .ConnectionDoesNotExist => if n = nm then kind s else none
  | _ => none

theorem settingNow_eq_filterMap {A : Type} (calls : List UserCall) (nm : TcpName)
    (kind : TcpSetting → Option A) (start : A) :
    settingNow calls nm kind start = ((calls.filterMap (settingEntry nm kind)).getLast?).getD start := rfl

theorem settingNow_nil {A : Type} (nm : TcpName) (kind : TcpSetting → Option A) (start : A) :
    settingNow [] nm kind start = start := rfl

private theorem getLast?_append_eq {α : Type} (a b : List α) :
    (a ++ b).getLast? = (b.getLast?).orElse (fun _ => a.getLast?) := by
  induction b with
  | nil => simp
  | cons x xs _ =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs)]
    cases xs <;> simp

theorem settingNow_append {A : Type} (a b : List UserCall) (nm : TcpName)
    (kind : TcpSetting → Option A) (start : A) :
    settingNow (a ++ b) nm kind start =
      settingNow b nm kind (settingNow a nm kind start) := by
  simp only [settingNow_eq_filterMap, List.filterMap_append, getLast?_append_eq]
  cases h : (b.filterMap (settingEntry nm kind)).getLast? <;> rfl

theorem settingNow_of_none {A : Type} {calls : List UserCall} {nm : TcpName}
    {kind : TcpSetting → Option A} (start : A)
    (hNone : ∀ c ∈ calls, settingEntry nm kind c = none) :
    settingNow calls nm kind start = start := by
  rw [settingNow_eq_filterMap]
  have hNil : calls.filterMap (settingEntry nm kind) = [] := by
    induction calls with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, hNone x (List.mem_cons_self ..)]
      exact ih (fun c hc => hNone c (List.mem_cons_of_mem _ hc))
  rw [hNil]; rfl

theorem settingNow_singleton_some {A : Type} {c : UserCall} {nm : TcpName}
    {kind : TcpSetting → Option A} {v : A} (start : A)
    (hSome : settingEntry nm kind c = some v) :
    settingNow [c] nm kind start = v := by
  simp [settingNow_eq_filterMap, hSome]

theorem settingNow_singleton_none {A : Type} {c : UserCall} {nm : TcpName}
    {kind : TcpSetting → Option A} (start : A)
    (hNone : settingEntry nm kind c = none) :
    settingNow [c] nm kind start = start := by
  simp [settingNow_eq_filterMap, hNone]

section Give

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

private theorem tcpGiveCall_userCall {ts : TcpSocks} {nm : TcpName} {setting : TcpSetting}
    {call : TcpSettleCall × TcpSettleAnswer}
    (hCall : tcpGiveCall tcp ts nm setting = ok call) :
    ∃ ans, call = (.inl (.Set nm setting, tcpNoOctets), .inl (ans, [])) ∧
      (ans = .Taken ∨ ans = .Refused .ConnectionDoesNotExist) := by
  unfold tcpGiveCall at hCall
  obtain ⟨marked, _, hCall⟩ := Library.bind_ok_inv hCall
  obtain ⟨⟨ans, host⟩, hHost, hCall⟩ := Library.bind_ok_inv hCall
  simp only [Std.uncurry_apply_pair] at hCall
  obtain rfl := Library.ok_inj hCall
  exact ⟨ans, rfl, (TcpTop.host_call_set_answer hHost).1⟩

private theorem tcpGiveCall_settingEntry {A : Type} {ts : TcpSocks} {nm : TcpName}
    {setting : TcpSetting} {call : TcpSettleCall × TcpSettleAnswer}
    (hCall : tcpGiveCall tcp ts nm setting = ok call) (kind : TcpSetting → Option A) :
    ∃ c, userCalls (tcpHostEvents [call]) = [c] ∧ settingEntry nm kind c = kind setting := by
  obtain ⟨ans, rfl, hAns⟩ := tcpGiveCall_userCall hCall
  refine ⟨userCallOf (.Set nm setting) tcpNoOctets ans [], rfl, ?_⟩
  rcases hAns with rfl | rfl <;> simp [userCallOf, settingEntry]

private theorem tcpGiveStep_none_settingNow {A : Type} {ts ts' : TcpSocks} {nm : TcpName}
    {calls : HostCalls} {kind : TcpSetting → Option A} (start : A)
    (hStep : tcpGiveStep tcp ts nm none = ok (calls, ts')) :
    settingNow (userCalls (tcpHostEvents calls)) nm kind start = start := by
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj hStep
  rfl

private theorem tcpGiveStep_some_settingNow {A : Type} {ts ts' : TcpSocks} {nm : TcpName}
    {setting : TcpSetting} {calls : HostCalls} {kind : TcpSetting → Option A} (start : A)
    (hStep : tcpGiveStep tcp ts nm (some setting) = ok (calls, ts')) :
    settingNow (userCalls (tcpHostEvents calls)) nm kind start = (kind setting).getD start := by
  unfold tcpGiveStep at hStep
  obtain ⟨call, hCall, hStep⟩ := Library.bind_ok_inv hStep
  obtain ⟨_, _, hStep⟩ := Library.bind_ok_inv hStep
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj hStep
  obtain ⟨c, hEq, hEnt⟩ := tcpGiveCall_settingEntry hCall kind
  rw [hEq]
  cases hk : kind setting with
  | none => exact settingNow_singleton_none start (hEnt.trans hk)
  | some v => exact settingNow_singleton_some start (hEnt.trans hk)

private theorem tcpGiveStep_ite_settingNow {A : Type} {ts ts' : TcpSocks} {nm : TcpName}
    {cond : Bool} {setting : TcpSetting} {calls : HostCalls} {kind : TcpSetting → Option A} (start : A)
    (hStep : tcpGiveStep tcp ts nm (if cond then some setting else none) = ok (calls, ts')) :
    settingNow (userCalls (tcpHostEvents calls)) nm kind start =
      if cond then (kind setting).getD start else start := by
  cases cond with
  | false => simpa using tcpGiveStep_none_settingNow start hStep
  | true => simpa using tcpGiveStep_some_settingNow start hStep

private theorem same_hop_limit_iff (a b : Option U8) {r : Bool}
    (h : sockets.tcp.same_hop_limit a b = ok r) : r = true ↔ a = b := by
  unfold sockets.tcp.same_hop_limit at h
  cases a with
  | none => cases b <;> cases Library.ok_inj h <;> simp
  | some x => cases b <;> cases Library.ok_inj h <;> simp

private theorem same_algorithm_iff (a b : sockets.tcp.Algorithm) {r : Bool}
    (h : sockets.tcp.same_algorithm a b = ok r) : r = true ↔ a = b := by
  unfold sockets.tcp.same_algorithm sockets.tcp.is_cubic at h
  cases a <;> cases b <;> cases Library.ok_inj h <;> simp

private theorem same_settings_iff (a b : sockets.tcp.Settings) {r : Bool}
    (h : sockets.tcp.same_settings a b = ok r) : r = true → a = b := by
  unfold sockets.tcp.same_settings at h
  obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h
  obtain ⟨b2, hb2, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  intro ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := ht
  have hHop := (same_hop_limit_iff _ _ hb1).mp h4
  have hAlg := (same_algorithm_iff _ _ hb2).mp h6
  cases a; cases b
  simp only at h1 h2 h3 h5 h7 h8 hHop hAlg
  subst h1 h2 h3 h5 h7 h8 hHop hAlg
  rfl

private theorem hop_limit_setting_hopLimitOf (h : Option U8) {s : TcpSetting}
    (run : sockets.tcp.hop_limit_setting h = ok s) : hopLimitOf s = some h := by
  unfold sockets.tcp.hop_limit_setting at run
  cases h <;> cases Library.ok_inj run <;> rfl

private theorem hop_limit_setting_other {A : Type} (h : Option U8) {s : TcpSetting}
    (run : sockets.tcp.hop_limit_setting h = ok s) (kind : TcpSetting → Option A)
    (hNone : ∀ v, kind (.HopLimit v) = none) : kind s = none := by
  unfold sockets.tcp.hop_limit_setting at run
  cases h <;> cases Library.ok_inj run <;> exact hNone _

private theorem is_cubic_eq (a : sockets.tcp.Algorithm) {b : Bool}
    (run : sockets.tcp.is_cubic a = ok b) :
    b = match a with | .Cubic => true | .Reno => false := by
  unfold sockets.tcp.is_cubic at run
  cases a <;> cases Library.ok_inj run <;> rfl

/-- `tcpGiveEachCalls` sets every one of the 8 settings tracked by `RunsWith` to `new`'s value,
assuming `prior` already matches `old`. -/
theorem tcpGiveEachCalls_settings {ts : TcpSocks} {nm : TcpName} {old new : sockets.tcp.Settings}
    {calls : HostCalls} {prior : List UserCall}
    (named : tcpGiveEachCalls tcp ts nm old new = ok calls)
    (hAck : settingNow prior nm (fun | .AckDelayMs v => some v.val | _ => none) 0 = old.ack_delay_ms.val)
    (hTs : settingNow prior nm (fun | .Timestamps b => some b | _ => none) false = old.timestamps)
    (hNag : settingNow prior nm (fun | .Nagle b => some b | _ => none) true = old.nagle)
    (hHop : settingNow prior nm hopLimitOf none = old.hop_limit)
    (hTos : settingNow prior nm (fun | .Tos v => some v | _ => none) 0#u8 = old.tos)
    (hCub : settingNow prior nm (fun | .Cubic b => some b | _ => none) false =
      match old.algorithm with | .Cubic => true | .Reno => false)
    (hTo : settingNow prior nm (fun | .UserTimeoutMs v => some v.val | _ => none) U64.max = old.user_timeout_ms.val)
    (hKa : settingNow prior nm (fun | .KeepAliveMs v => some v.val | _ => none) U64.max = old.keep_alive_ms.val) :
    let all := prior ++ userCalls (tcpHostEvents calls)
    settingNow all nm (fun | .AckDelayMs v => some v.val | _ => none) 0 = new.ack_delay_ms.val ∧
    settingNow all nm (fun | .Timestamps b => some b | _ => none) false = new.timestamps ∧
    settingNow all nm (fun | .Nagle b => some b | _ => none) true = new.nagle ∧
    settingNow all nm hopLimitOf none = new.hop_limit ∧
    settingNow all nm (fun | .Tos v => some v | _ => none) 0#u8 = new.tos ∧
    settingNow all nm (fun | .Cubic b => some b | _ => none) false =
      (match new.algorithm with | .Cubic => true | .Reno => false) ∧
    settingNow all nm (fun | .UserTimeoutMs v => some v.val | _ => none) U64.max = new.user_timeout_ms.val ∧
    settingNow all nm (fun | .KeepAliveMs v => some v.val | _ => none) U64.max = new.keep_alive_ms.val := by
  unfold tcpGiveEachCalls at named
  obtain ⟨⟨c1, t1⟩, h1, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c2, t2⟩, h2, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c3, t3⟩, h3, named⟩ := Library.bind_ok_inv named
  obtain ⟨bHop, hbHop, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c4, t4⟩, h4, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c5, t5⟩, h5, named⟩ := Library.bind_ok_inv named
  obtain ⟨bAlg, hbAlg, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c6, t6⟩, h6, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c7, t7⟩, h7, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c8, t8⟩, h8, named⟩ := Library.bind_ok_inv named
  obtain ⟨⟨c9, t9⟩, h9, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  have hHopStep : ∀ {A : Type} (kind : TcpSetting → Option A) (st : A),
      (∀ v, kind (.HopLimit v) = none) →
      settingNow (userCalls (tcpHostEvents c4)) nm kind st = st := by
    intro A kind st hN
    cases hbHop' : bHop with
    | true =>
      rw [hbHop', ↓reduceIte] at h4
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj h4
      rfl
    | false =>
      rw [hbHop', Bool.false_eq_true, ↓reduceIte] at h4
      obtain ⟨x, hx, h4⟩ := Library.bind_ok_inv h4
      rw [tcpGiveStep_some_settingNow st h4, hop_limit_setting_other _ hx kind hN]; rfl
  have hAlgStep : ∀ {A : Type} (kind : TcpSetting → Option A) (st : A),
      (∀ v, kind (.Cubic v) = none) →
      settingNow (userCalls (tcpHostEvents c6)) nm kind st = st := by
    intro A kind st hN
    cases hbAlg' : bAlg with
    | true =>
      rw [hbAlg', ↓reduceIte] at h6
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj h6
      rfl
    | false =>
      rw [hbAlg', Bool.false_eq_true, ↓reduceIte] at h6
      obtain ⟨x, hx, h6⟩ := Library.bind_ok_inv h6
      rw [tcpGiveStep_some_settingNow st h6, hN]; rfl
  have hFold : ∀ {A : Type} (kind : TcpSetting → Option A) (start : A),
      settingNow (prior ++ userCalls (tcpHostEvents (c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9))) nm kind start =
        settingNow (userCalls (tcpHostEvents c9)) nm kind
        (settingNow (userCalls (tcpHostEvents c8)) nm kind
        (settingNow (userCalls (tcpHostEvents c7)) nm kind
        (settingNow (userCalls (tcpHostEvents c6)) nm kind
        (settingNow (userCalls (tcpHostEvents c5)) nm kind
        (settingNow (userCalls (tcpHostEvents c4)) nm kind
        (settingNow (userCalls (tcpHostEvents c3)) nm kind
        (settingNow (userCalls (tcpHostEvents c2)) nm kind
        (settingNow (userCalls (tcpHostEvents c1)) nm kind
        (settingNow prior nm kind start))))))))) := by
    intro A kind start
    simp only [userCalls_tcpHostEvents_append, settingNow_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFold, hAck, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3, hHopStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h5,
      hAlgStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8,
      tcpGiveStep_ite_settingNow _ h9]
    by_cases hEq : new.ack_delay_ms = old.ack_delay_ms <;> simp [hEq]
  · rw [hFold, hTs, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3, hHopStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h5,
      hAlgStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8,
      tcpGiveStep_ite_settingNow _ h9]
    by_cases hEq : new.timestamps = old.timestamps <;> simp [hEq]
  · rw [hFold, hNag, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3, hHopStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h5,
      hAlgStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8,
      tcpGiveStep_ite_settingNow _ h9]
    by_cases hEq : new.nagle = old.nagle <;> simp [hEq]
  · rw [hFold, hHop, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3]
    have h4' : settingNow (userCalls (tcpHostEvents c4)) nm hopLimitOf old.hop_limit = new.hop_limit := by
      cases hbHop' : bHop with
      | true =>
        rw [hbHop', ↓reduceIte] at h4
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj h4
        exact ((same_hop_limit_iff _ _ (hbHop' ▸ hbHop)).mp rfl).symm
      | false =>
        rw [hbHop', Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨x, hx, h4⟩ := Library.bind_ok_inv h4
        rw [tcpGiveStep_some_settingNow _ h4, hop_limit_setting_hopLimitOf _ hx]; rfl
    have h123 : (if (new.nagle != old.nagle) = true then Option.getD (hopLimitOf (TcpSetting.Nagle new.nagle))
        (if (new.timestamps != old.timestamps) = true then Option.getD (hopLimitOf (TcpSetting.Timestamps new.timestamps))
          (if (new.ack_delay_ms != old.ack_delay_ms) = true then Option.getD (hopLimitOf (TcpSetting.AckDelayMs new.ack_delay_ms)) old.hop_limit else old.hop_limit)
        else if (new.ack_delay_ms != old.ack_delay_ms) = true then Option.getD (hopLimitOf (TcpSetting.AckDelayMs new.ack_delay_ms)) old.hop_limit else old.hop_limit)
      else if (new.timestamps != old.timestamps) = true then Option.getD (hopLimitOf (TcpSetting.Timestamps new.timestamps))
        (if (new.ack_delay_ms != old.ack_delay_ms) = true then Option.getD (hopLimitOf (TcpSetting.AckDelayMs new.ack_delay_ms)) old.hop_limit else old.hop_limit)
      else if (new.ack_delay_ms != old.ack_delay_ms) = true then Option.getD (hopLimitOf (TcpSetting.AckDelayMs new.ack_delay_ms)) old.hop_limit else old.hop_limit) = old.hop_limit := by
      simp [hopLimitOf]
    rw [h123, h4', tcpGiveStep_ite_settingNow _ h5, hAlgStep _ _ (fun _ => rfl),
      tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8, tcpGiveStep_ite_settingNow _ h9]
    simp [hopLimitOf]
  · rw [hFold, hTos, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3, hHopStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h5,
      hAlgStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8,
      tcpGiveStep_ite_settingNow _ h9]
    by_cases hEq : new.tos = old.tos <;> simp [hEq]
  · rw [hFold, hCub, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3, hHopStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h5]
    have h6' : settingNow (userCalls (tcpHostEvents c6)) nm (fun | .Cubic b => some b | _ => none)
        (match old.algorithm with | .Cubic => true | .Reno => false) =
        (match new.algorithm with | .Cubic => true | .Reno => false) := by
      cases hbAlg' : bAlg with
      | true =>
        rw [hbAlg', ↓reduceIte] at h6
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj h6
        rw [(same_algorithm_iff _ _ (hbAlg' ▸ hbAlg)).mp rfl]; rfl
      | false =>
        rw [hbAlg', Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨x, hx, h6⟩ := Library.bind_ok_inv h6
        rw [tcpGiveStep_some_settingNow _ h6, is_cubic_eq _ hx]; rfl
    have h5simp : (if (new.tos != old.tos) = true then Option.getD none _ else _) =
        (match old.algorithm with | .Cubic => true | .Reno => false) := by simp
    simp only [Option.getD_none, ite_self]
    rw [h6', tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8, tcpGiveStep_ite_settingNow _ h9]
    simp
  · rw [hFold, hTo, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3, hHopStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h5,
      hAlgStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8,
      tcpGiveStep_ite_settingNow _ h9]
    by_cases hEq : new.user_timeout_ms = old.user_timeout_ms <;> simp [hEq]
  · rw [hFold, hKa, tcpGiveStep_ite_settingNow _ h1, tcpGiveStep_ite_settingNow _ h2,
      tcpGiveStep_ite_settingNow _ h3, hHopStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h5,
      hAlgStep _ _ (fun _ => rfl), tcpGiveStep_ite_settingNow _ h7, tcpGiveStep_ite_settingNow _ h8,
      tcpGiveStep_ite_settingNow _ h9]
    by_cases hEq : new.keep_alive_ms = old.keep_alive_ms <;> simp [hEq]

/-- `give_changed` from `old` to `new` updates `RunsWith` from `oldOpts` to `newOpts`. -/
theorem runsWith_of_give_changed {ts : TcpSocks} {nm : TcpName}
    {old new : sockets.tcp.Settings} {oldOpts newOpts : sockets.tcp.TcpOptions}
    {calls : HostCalls} {prior : List UserCall}
    (named : tcpGiveChangedCalls tcp ts nm old new = ok calls)
    (hOld : SettingsOf oldOpts old) (hNew : SettingsOf newOpts new)
    (hPrior : RunsWith prior nm oldOpts) :
    RunsWith (prior ++ userCalls (tcpHostEvents calls)) nm newOpts := by
  have hAckPrior : settingNow prior nm (fun | .AckDelayMs v => some v.val | _ => none) 0 = old.ack_delay_ms.val := by
    rw [hPrior.ackDelay, hOld.ackDelay]; cases oldOpts.ack_delay <;> rfl
  have hToPrior : settingNow prior nm (fun | .UserTimeoutMs v => some v.val | _ => none) U64.max = old.user_timeout_ms.val :=
    hPrior.userTimeout.trans hOld.userTimeout.symm
  have hKaPrior : settingNow prior nm (fun | .KeepAliveMs v => some v.val | _ => none) U64.max = old.keep_alive_ms.val :=
    hPrior.keepAlive.trans hOld.keepAlive.symm
  have hTsPrior : settingNow prior nm (fun | .Timestamps b => some b | _ => none) false = old.timestamps :=
    hPrior.timestamps.trans hOld.timestamps.symm
  have hNagPrior : settingNow prior nm (fun | .Nagle b => some b | _ => none) true = old.nagle :=
    hPrior.nagle.trans hOld.nagle.symm
  have hHopPrior : settingNow prior nm hopLimitOf none = old.hop_limit :=
    hPrior.hopLimit.trans hOld.hopLimit.symm
  have hTosPrior : settingNow prior nm (fun | .Tos v => some v | _ => none) 0#u8 = old.tos :=
    hPrior.tos.trans hOld.tos.symm
  have hCubPrior : settingNow prior nm (fun | .Cubic b => some b | _ => none) false =
      (match old.algorithm with | .Cubic => true | .Reno => false) := by
    rw [hPrior.cubic, hOld.algorithm]
  unfold tcpGiveChangedCalls at named
  obtain ⟨b, hb, named⟩ := Library.bind_ok_inv named
  cases b with
  | true =>
    simp only [↓reduceIte] at named
    obtain rfl := Library.ok_inj named
    have hEq := same_settings_iff old new hb rfl
    subst hEq
    simp only [userCalls_tcpHostEvents_nil, List.append_nil]
    exact
      { ackDelay := by rw [hAckPrior, hNew.ackDelay]; cases newOpts.ack_delay <;> rfl
        timestamps := hTsPrior.trans hNew.timestamps
        nagle := hNagPrior.trans hNew.nagle
        hopLimit := hHopPrior.trans hNew.hopLimit
        tos := hTosPrior.trans hNew.tos
        cubic := by rw [hCubPrior, hNew.algorithm]
        userTimeout := hToPrior.trans hNew.userTimeout
        keepAlive := hKaPrior.trans hNew.keepAlive }
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at named
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
      tcpGiveEachCalls_settings named hAckPrior hTsPrior hNagPrior hHopPrior hTosPrior hCubPrior hToPrior hKaPrior
    exact
      { ackDelay := by rw [r1, hNew.ackDelay]; cases newOpts.ack_delay <;> rfl
        timestamps := r2.trans hNew.timestamps
        nagle := r3.trans hNew.nagle
        hopLimit := r4.trans hNew.hopLimit
        tos := r5.trans hNew.tos
        cubic := by rw [r6, hNew.algorithm]
        userTimeout := r7.trans hNew.userTimeout
        keepAlive := r8.trans hNew.keepAlive }

/-- No `Set` call (taken or refused for want of a connection) on `nm` appears in `calls`. -/
def NoSetOn (nm : TcpName) (calls : List UserCall) : Prop :=
  ∀ c ∈ calls, ∀ s, c ≠ .set nm s ∧ c ≠ .refused (.Set nm s) .ConnectionDoesNotExist

/-- With no `Set` on `nm`, every setting of it is the one it started with. -/
theorem NoSetOn.settingNow {nm : TcpName} {calls : List UserCall} (none_ : NoSetOn nm calls) {A : Type}
    (kind : TcpSetting → Option A) (start : A) : settingNow calls nm kind start = start := by
  apply settingNow_of_none
  intro c hc
  cases c with
  | set n s =>
    simp only [settingEntry]
    split
    next eq => subst eq; exact ((none_ _ hc s).1 rfl).elim
    next => rfl
  | refused call why =>
    cases call with
    | Set n s =>
      cases why with
      | ConnectionDoesNotExist =>
        simp only [settingEntry]
        split
        next eq => subst eq; exact ((none_ _ hc s).2 rfl).elim
        next => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- On a connection with no earlier `Set` calls, `give_changed` from `Settings.OPENED` to `new`
yields `RunsWith` for the options `SettingsOf opts new`. -/
theorem runsWith_of_opened {ts : TcpSocks} {nm : TcpName}
    {new : sockets.tcp.Settings} {opts : sockets.tcp.TcpOptions}
    {calls : HostCalls} {prior : List UserCall}
    (named : tcpGiveChangedCalls tcp ts nm sockets.tcp.Settings.OPENED new = ok calls)
    (hNew : SettingsOf opts new) (hFresh : NoSetOn nm prior) :
    RunsWith (prior ++ userCalls (tcpHostEvents calls)) nm opts := by
  have hNone : ∀ {A : Type} (kind : TcpSetting → Option A) (start : A),
      settingNow prior nm kind start = start := hFresh.settingNow
  have hFar : sockets.tcp.FAR.val = U64.max := by
    simp [sockets.tcp.FAR, core.num.U64.MAX, U64.max, U64.rMax, U64.numBits]
  let openedOpts : sockets.tcp.TcpOptions :=
    { timeout := none, keep_alive := none, ack_delay := none, nagle_enabled := true,
      hop_limit := none, tos := 0#u8, congestion_control := .Reno, timestamps := false }
  have hOpenedSettings : SettingsOf openedOpts sockets.tcp.Settings.OPENED :=
    { ackDelay := by simp [openedOpts, sockets.tcp.Settings.OPENED]
      timestamps := rfl
      nagle := rfl
      hopLimit := rfl
      tos := rfl
      algorithm := rfl
      userTimeout := by simpa [openedOpts, millisOf, sockets.tcp.Settings.OPENED] using hFar
      keepAlive := by simpa [openedOpts, millisOf, sockets.tcp.Settings.OPENED] using hFar }
  have hOpenedRuns : RunsWith prior nm openedOpts :=
    { ackDelay := hNone _ 0
      timestamps := hNone _ false
      nagle := hNone _ true
      hopLimit := hNone _ none
      tos := hNone _ 0#u8
      cubic := hNone _ false
      userTimeout := hNone _ U64.max
      keepAlive := hNone _ U64.max }
  exact runsWith_of_give_changed named hOpenedSettings hNew hOpenedRuns

/-- Every user call emitted by `tcpGiveChangedCalls` is a `Set` on `nm` that was either taken or
refused for want of a connection. -/
theorem tcpGiveChangedCalls_userCalls {ts : TcpSocks} {nm : TcpName}
    {old new : sockets.tcp.Settings} {calls : HostCalls}
    (named : tcpGiveChangedCalls tcp ts nm old new = ok calls) :
    ∀ c ∈ userCalls (tcpHostEvents calls),
      (∃ s, c = .set nm s) ∨ (∃ s, c = .refused (.Set nm s) .ConnectionDoesNotExist) := by
  have hStep : ∀ {t1 t2 : TcpSocks} {opt : Option TcpSetting} {cs : HostCalls},
      tcpGiveStep tcp t1 nm opt = ok (cs, t2) →
      ∀ c ∈ userCalls (tcpHostEvents cs),
        (∃ s, c = .set nm s) ∨ (∃ s, c = .refused (.Set nm s) .ConnectionDoesNotExist) := by
    intro t1 t2 opt cs hS c hc
    cases opt with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj hS
      cases hc
    | some setting =>
      unfold tcpGiveStep at hS
      obtain ⟨call, hCall, hS⟩ := Library.bind_ok_inv hS
      obtain ⟨_, _, hS⟩ := Library.bind_ok_inv hS
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj hS
      obtain ⟨ans, rfl, hAns⟩ := tcpGiveCall_userCall hCall
      simp only [userCalls_tcpHostEvents_cons_inl, userCalls_tcpHostEvents_nil, List.mem_singleton] at hc
      subst hc
      rcases hAns with rfl | rfl
      · exact .inl ⟨setting, rfl⟩
      · exact .inr ⟨setting, rfl⟩
  have hAppend : ∀ {a b : HostCalls},
      (∀ c ∈ userCalls (tcpHostEvents a), (∃ s, c = .set nm s) ∨ (∃ s, c = .refused (.Set nm s) .ConnectionDoesNotExist)) →
      (∀ c ∈ userCalls (tcpHostEvents b), (∃ s, c = .set nm s) ∨ (∃ s, c = .refused (.Set nm s) .ConnectionDoesNotExist)) →
      ∀ c ∈ userCalls (tcpHostEvents (a ++ b)),
        (∃ s, c = .set nm s) ∨ (∃ s, c = .refused (.Set nm s) .ConnectionDoesNotExist) := by
    intro a b ha hb c hc
    rw [userCalls_tcpHostEvents_append] at hc
    rcases List.mem_append.mp hc with h | h
    · exact ha c h
    · exact hb c h
  unfold tcpGiveChangedCalls at named
  obtain ⟨b, _, named⟩ := Library.bind_ok_inv named
  cases b with
  | true =>
    simp only [↓reduceIte] at named
    obtain rfl := Library.ok_inj named
    intro c hc; cases hc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at named
    unfold tcpGiveEachCalls at named
    obtain ⟨⟨c1, _⟩, h1, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c2, _⟩, h2, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c3, _⟩, h3, named⟩ := Library.bind_ok_inv named
    obtain ⟨bHop, _, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c4, _⟩, h4, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c5, _⟩, h5, named⟩ := Library.bind_ok_inv named
    obtain ⟨bAlg, _, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c6, _⟩, h6, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c7, _⟩, h7, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c8, _⟩, h8, named⟩ := Library.bind_ok_inv named
    obtain ⟨⟨c9, _⟩, h9, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    have hc4 : ∀ c ∈ userCalls (tcpHostEvents c4),
        (∃ s, c = .set nm s) ∨ (∃ s, c = .refused (.Set nm s) .ConnectionDoesNotExist) := by
      cases bHop with
      | true => simp only [↓reduceIte] at h4; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h4; intro c hc; cases hc
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h4
        exact hStep h4
    have hc6 : ∀ c ∈ userCalls (tcpHostEvents c6),
        (∃ s, c = .set nm s) ∨ (∃ s, c = .refused (.Set nm s) .ConnectionDoesNotExist) := by
      cases bAlg with
      | true => simp only [↓reduceIte] at h6; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h6; intro c hc; cases hc
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h6
        exact hStep h6
    exact hAppend (hAppend (hAppend (hAppend (hAppend (hAppend (hAppend (hAppend (hStep h1) (hStep h2))
      (hStep h3)) hc4) (hStep h5)) hc6) (hStep h7)) (hStep h8)) (hStep h9)

end Give

#print axioms runsWith_of_give_changed
#print axioms runsWith_of_opened
#print axioms tcpGiveChangedCalls_userCalls

end StackAccept

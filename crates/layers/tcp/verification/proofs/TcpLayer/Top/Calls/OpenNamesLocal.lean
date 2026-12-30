import TcpLayer.Top.Calls.OpenedNames
import TcpLayer.Top.Join.ProjectCrossed

/-! # An active OPEN names the local address -/

open Aeneas.Std (U8 U32)
open fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance

set_option autoImplicit false

namespace TcpTop

variable {config : TcpHostConfig} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- Every active OPEN on TCP's record crossed as an `OpenActive` call, so its local address is
explicitly named (`some`). -/
theorem active_open_names_local (kept : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle l h)
    {id : Nat} {pair opens t here b route}
    (inside : ⟨pair, opens, .entry (.user t (.openActive here b route))⟩ ∈ subLog id (toHostLog (project l))) :
    ∃ la, here = some (tcpToAddr la) := by
  have inProj := host_of_open inside rfl
  obtain ⟨ask, asks, isActive⟩ : ∃ ask, CallsEv.above (.host (.conn id ⟨pair, opens, .entry (.user t
      (.openActive here b route))⟩) : CallsEv Msg) = [ask] ∧
      (opens = none ∧ ask = .call id (.openActive here b route) ∨
        ∃ o, opens = some o ∧ ask = .opens o (.openActive here b route)) := by
    cases opens with
    | none => exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
    | some o => exact ⟨_, rfl, .inr ⟨o, rfl, rfl⟩⟩
  have inAbove : .base ask ∈ l.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).above :=
    base_above.mpr (List.mem_flatMap.mpr ⟨_, inProj, asks ▸ List.mem_singleton_self _⟩)
  rw [kept.above] at inAbove
  obtain ⟨w, -, reads⟩ := crossed_of_took h [] inAbove
  cases w with
  | unit rq _ | request rq => cases rq
  | refusal _ => rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩ <;> rw [is] at reads <;> cases reads
  | call q =>
    rcases q with ⟨c, data⟩ | _ | _
    · cases c with
      | OpenActive _ la _ _ _ =>
        rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩
        · rw [is] at reads; cases reads
        · rw [is] at reads; cases reads; exact ⟨la, rfl⟩
      | Set _ setting =>
        have notOpen := asked_of_setting setting
        rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩
        · rw [is] at reads
          have h : tcpSettingAsk setting = .openActive here b route := (Above.call.inj (TcpSettleAbove.base.inj reads)).2
          rw [h] at notOpen
          exact notOpen.elim
        · rw [is] at reads; cases reads
      | _ => rcases isActive with ⟨-, is⟩ | ⟨_, -, is⟩ <;> (rw [is] at reads; cases reads)
    · cases reads
    · cases reads

end TcpTop

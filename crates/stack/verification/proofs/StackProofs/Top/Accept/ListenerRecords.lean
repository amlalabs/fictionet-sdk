import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Top.Rfc.RunsLatestKept
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ListenerAfter
import StackProofs.Top.Accept.TcpCallsBridge

/-! # What the calls on the sockets of a listener leave on record

Only TCP's record has them, and one after the other they are on its clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- Only TCP had a part in it. -/
def Records.OnlyTcp (more : Records) : Prop := more = { tcpLog := more.tcpLog, tcpEvents := more.tcpEvents }

theorem Records.OnlyTcp.and {more later : Records} (first : more.OnlyTcp) (then_ : later.OnlyTcp) :
    (more.and later).OnlyTcp := by
  unfold Records.OnlyTcp at first then_ ⊢
  rw [first, then_]
  rfl

/-- Two runs of events at one time, one after the other, are on that clock. -/
theorem OnClock.and {E B U W D : Type} {rules : Machines.Rfc E B U W D} {log more later : List E} {now : Nat}
    (first : OnClock rules log more now) (then_ : OnClock rules (log ++ more) later now) :
    OnClock rules log (more ++ later) now := by
  have same : max now (rules.latest (log ++ more)) = max now (rules.latest log) := by
    have := IpLayerTop.latest_le_of_at rules _ _ first.at
    rw [IpLayerTop.latest_append]
    omega
  obtain ⟨at_, onTime⟩ := then_
  rw [same] at at_ onTime
  exact ⟨fun e here => (List.mem_append.mp here).elim (first.at e) (at_ e),
    fun can => List.append_assoc .. ▸ onTime (first.onTime can)⟩

/-- A call on one socket of a listener leaves nothing but TCP's record. -/
theorem CallRan.onlyTcp {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
    {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
    {r : Records} {step : Step} (c : CallRan o s n call m next seen entries calls items g r step)
    (one : ofListener step.call = true) : (recordsSeen seen items).OnlyTcp := by
  have saw := c.saw
  have read := c.items
  rw [c.ran.shown.said] at one
  cases saw with
  | nothing | receiveLimit =>
    obtain rfl := no_items read rfl
    rfl
  | tcp _ steps _ =>
    obtain rfl := no_items read (udps_tcpRanSeen ..)
    rw [recordsSeen_tcpRanSeen]
    rfl
  | poll _ polls => cases call <;> first | exact absurd one Bool.false_ne_true | cases polls
  | udp _ _ _ named => cases call <;> first | exact absurd one Bool.false_ne_true | cases named
  | made _ _ _ _ named => cases call <;> first | exact absurd one Bool.false_ne_true | cases named
  | setting _ _ _ _ named => cases call <;> first | exact absurd one Bool.false_ne_true | cases named
  | taken => exact absurd one Bool.false_ne_true

/-- What it leaves is of the host calls that the code made. -/
theorem CallRan.tcpCalls {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
    {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
    {r : Records} {step : Step} (c : CallRan o s n call m next seen entries calls items g r step)
    (one : ofListener step.call = true) :
    ∃ made, call.TcpCallsOf made ∧ (recordsSeen seen items).tcpEvents = TcpTop.callEvents made := by
  have saw := c.saw
  rw [c.ran.shown.said] at one
  cases saw with
  | tcp _ made named steps => exact ⟨made, named, congrArg Records.tcpEvents (recordsSeen_tcpRanSeen steps made)⟩
  | nothing _ free => cases call <;> first | exact absurd one Bool.false_ne_true | cases free
  | receiveLimit | taken => exact absurd one Bool.false_ne_true
  | poll _ polls => cases call <;> first | exact absurd one Bool.false_ne_true | cases polls
  | udp _ _ _ named => cases call <;> first | exact absurd one Bool.false_ne_true | cases named
  | made _ _ _ _ named => cases call <;> first | exact absurd one Bool.false_ne_true | cases named
  | setting _ _ _ _ named => cases call <;> first | exact absurd one Bool.false_ne_true | cases named

end StackAccept

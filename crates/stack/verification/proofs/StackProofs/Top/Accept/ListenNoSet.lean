import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpRunsWith
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls

/-! # A refused `listen` sets no option of any connection

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

private theorem noSetOn_of_unopened {nm : fictionet_interface_streams.tcp.TcpName}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (unopened : ∀ c ∈ calls, ∃ slot aborts, TcpUnopened (opensCall · = true) slot aborts c) :
    NoSetOn nm (userCalls (tcpHostEvents calls)) := by
  induction calls with
  | nil => exact fun _ none_ => nomatch none_
  | cons c rest ih =>
    have rest_ := ih fun c here => unopened c (List.mem_cons_of_mem _ here)
    obtain ⟨_, _, one⟩ := unopened c List.mem_cons_self
    cases one with
    | pull => exact rest_
    | refused opens =>
      refine List.forall_mem_cons.mpr ⟨fun _ => ⟨nofun, ?_⟩, rest_⟩
      rintro ⟨⟩
      cases opens
    | abort _ _ said =>
      refine List.forall_mem_cons.mpr ⟨fun _ => ?_, rest_⟩
      rcases said with rfl | ⟨_, rfl⟩ <;> exact ⟨nofun, nofun⟩

theorem CallRan.unset_of_refused {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
    {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
    {r : Records} {step : Step} (c : CallRan o s n call m next seen entries calls items g r step) {h : sockets.TcpHandle}
    {at_ : sockets.ListenEndpoint} {e : sockets.tcp.ListenError} (refused : shownBy call = .tcpListen h at_ (.Err e))
    (nm : fictionet_interface_streams.tcp.TcpName) : NoSetOn nm (userCalls (recordsSeen seen items).tcpEvents) := by
  cases call <;> cases refused
  case listen ran =>
    rw [StackEffect.tcp_view_listen] at ran
    obtain ⟨_, named, -⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
    obtain ⟨_, -, is⟩ := saw_tcp_records c.saw named c.items
    obtain ⟨_, _, -, -, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries ran named
    rw [is]
    exact noSetOn_of_unopened fun c here => (unopened c here).imp fun _ one => ⟨_, one.2⟩

end StackAccept

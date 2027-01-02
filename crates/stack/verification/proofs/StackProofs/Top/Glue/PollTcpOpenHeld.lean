import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollTcpHostRanNumbers
import StackProofs.Top.Glue.PollTcpTableRanOpen
import TcpLayer.Top.Calls.OpenWithoutMemory

/-! # An open the host refused, and the host after it

`open_refused` takes the reports of the layer, and asks again where there was one. So where it answers "insufficient
resources" no report was left to be the cause of the last refusal (`open_asked_refused`).

`tcp_open_passive_keeps`: the rows stay but for their reports, so `tcp_open_passive_left`: the row keeps its state.
`tcp_open_passive_held`: a CLOSED one has no memory, or holds its reset, if a name is left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpBound TcpError TcpHostAnswer TcpHostCall TcpName)
open TcpLayerTopJoin (LayerEvSettle)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {mtu : U32} {ts next : sockets.tcp.TcpSockets TM TE B G C O} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List LayerEvSettle} {nm : TcpName} {port : U16} {bound : TcpBound} {e : TcpError}
  {given : U64}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `call` runs on `one` as on the host with the device MTU `mtu`, and is one host call of the table. -/
def OpenRuns (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (mtu : U32) (call : TcpHostCall)
    (one : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  ∀ {host : fictionet_layer_tcp.Tcp TM B G C O} {answer : TcpHostAnswer},
    fictionet_layer_tcp.Tcp.host_call TcpMem one.host one.now call = ok (answer, host) →
      fictionet_layer_tcp.Tcp.host_call TcpMem (tcpAtMtu one.host mtu) one.now call = ok (answer, tcpAtMtu host mtu) ∧
        TcpTableRanCalls tcp laws mtu (fun _ => True) one [(.inl (call, tcpNoOctets), .inl (answer, []))]
          { one with host }

private theorem keeps_mtu (host : fictionet_layer_tcp.Tcp TM B G C O) (mtu : U32) :
    TcpTop.OpenKeeps TcpMem host (tcpAtMtu host mtu) :=
  ⟨.of_rows (fun _ row => ⟨row.reports, rfl⟩) rfl, rfl, rfl, rfl, rfl⟩

/-- A host that differs from `host` in the clock alone, but for the device MTU, keeps what an open keeps. -/
private theorem keeps_clock {host after : fictionet_layer_tcp.Tcp TM B G C O} {clock : U64}
    (is : tcpAtMtu after mtu = { tcpAtMtu host mtu with clock }) : TcpTop.OpenKeeps TcpMem (tcpAtMtu host mtu) after :=
  (is ▸ .of_clock _ _ : TcpTop.OpenKeeps TcpMem (tcpAtMtu host mtu) (tcpAtMtu after mtu)).trans
    (keeps_mtu _ after.device_mtu)

/-- The last refusal of an open, on a host `last` that has the names, the connections and the resets of the host before
the call and of the one after it. -/
theorem open_asked_refused {call : TcpHostCall} (opens : TcpLayerTopJoin.opensCall call = true)
    (runs : ∀ one : sockets.tcp.TcpSockets TM TE B G C O,
      one.host.device_mtu = ts.host.device_mtu ∨ one.host.device_mtu = mtu → OpenRuns laws mtu call one)
    (rel : TcpTop.TcpRel TcpMem laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (asked : StackEffect.OpenAsked tcp ts call (.Err e) next) :
    ∃ last after now log' events', TcpTop.TcpRel TcpMem laws config key cookieKey mtu last log' events' ∧
      TcpTop.OpenKeeps TcpMem ts.host last ∧ TcpTop.OpenKeeps TcpMem last next.host ∧
      fictionet_layer_tcp.Tcp.host_call TcpMem last now call = ok (.Refused e, after) ∧
      (e = .InsufficientResources → ∃ t final, TcpTop.pull TcpMem after t = ok (.Nothing, final)) := by
  have refused {said : TcpHostAnswer} {now one two}
      (called : fictionet_layer_tcp.Tcp.host_call TcpMem one now call = ok (said, two))
      (unnamed : .Err e = StackEffect.openAnswer said) : said = .Refused e := by
    rcases TcpTop.open_refused_or_named opens called with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases unnamed
    rfl
  obtain ⟨_, host, called, asked⟩ := asked
  obtain ⟨_, rfl, rest⟩ := asked.resolve_right fun ⟨other, unnamed, _⟩ => other _ (refused called unnamed)
  obtain ⟨first, made⟩ := runs ts (.inl rfl) called
  have clock := TcpTop.open_refused_clock rel opens first
  have start := keeps_clock (tcp := tcp) clock
  rcases StackEffect.tcpSockets_open_refused_ran rest with ⟨other, is, rfl⟩ | ⟨rfl, _, mid, pulled, rest⟩
  · cases is
    exact ⟨tcpAtMtu ts.host mtu, _, _, _, _, rel, keeps_mtu .., start, first, fun is => absurd is other⟩
  obtain ⟨_, -, pulls⟩ := tcp_pull_reports_calls (laws := laws) (mtu := mtu) (opens := fun _ => True) pulled
  have both := made.trans pulls
  have counted {a : fictionet_layer_tcp.Tcp TM B G C O} (kept : TcpTop.OpenKeeps TcpMem (tcpAtMtu ts.host mtu) a) :=
    kept.rows.count.trans (related_counted rel).choose_spec
  have later : TcpTop.OpenKeeps TcpMem (tcpAtMtu ts.host mtu) mid.host :=
    (StackEffect.reports_taken_keep (fun kept run => kept.trans (.of_pull laws ⟨_, counted kept⟩ run))
      (StackEffect.tcpSockets_pull_reports_taken pulled) start).1
  rcases rest with ⟨rfl, is, rfl⟩ | ⟨-, _, _, again, unnamed, rfl⟩
  · cases is
    refine ⟨tcpAtMtu ts.host mtu, _, _, _, _, rel, keeps_mtu .., later, first, fun _ => ?_⟩
    obtain ⟨-, one⟩ := (StackEffect.tcpSockets_pull_reports_iff.mp pulled).resolve_right fun is => nomatch is.1
    obtain ⟨up, _, pull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    rcases up with (_ | _ | _) | _ | _ <;> obtain ⟨more, is⟩ := told <;> cases more
    subst is
    exact ⟨_, _, any_mtu_ran (TcpTop.pull_any_mtu _) pull mtu⟩
  · obtain ⟨_, rel'⟩ := both.1.related rel
    cases refused again unnamed
    have last := (runs mid both.2.1 again).1
    obtain ⟨_, none_⟩ := StackEffect.reports_taken_last (StackEffect.tcpSockets_pull_reports_taken pulled)
    exact ⟨tcpAtMtu mid.host mtu, _, _, _, _, rel', ((keeps_mtu ..).trans later).trans (keeps_mtu ..),
      keeps_clock (TcpTop.open_refused_clock rel' opens last), last, fun _ =>
        ⟨_, TcpTop.open_refused_keeps_none rel' opens last
          (any_mtu_ran (TcpTop.pull_any_mtu _) (TcpTop.pull_nothing_again laws.rows none_) mtu)⟩⟩

private theorem passive_runs (one : sockets.tcp.TcpSockets TM TE B G C O) :
    OpenRuns laws mtu (.OpenPassive nm.row port bound) one := fun called =>
  ⟨any_mtu_ran (TcpTop.host_call_any_mtu (mem := TcpMem) _ (.OpenPassive nm.row port bound) nofun) called mtu,
    .of_host_call ⟨nofun, nofun⟩ nofun (fun _ _ => trivial) called⟩

theorem tcp_open_passive_keeps
    (rel : TcpTop.TcpRel TcpMem laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts nm.row port bound = ok (.Err e, next)) :
    TcpTop.OpenKeeps TcpMem ts.host next.host := by
  obtain ⟨_, _, _, _, _, -, first, second, -⟩ := open_asked_refused rfl (fun one _ => passive_runs one) rel
    (StackEffect.tcpSockets_open_passive_ran run)
  exact first.trans second

theorem tcp_open_passive_left {state : fictionet_layer_tcp.conn.State}
    (rel : TcpTop.TcpRel TcpMem laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (stands : TcpTop.RowStands TcpMem ts.host given nm state)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts nm.row port bound = ok (.Err e, next)) :
    TcpTop.RowStands TcpMem next.host given nm state :=
  stands.of_keeps (tcp_open_passive_keeps rel run)

theorem tcp_open_passive_held
    (rel : TcpTop.TcpRel TcpMem laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (closed : TcpTop.RowStands TcpMem ts.host given nm .Closed)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts nm.row port bound = ok (.Err e, next)) :
    TcpTop.Bare TcpMem next.host nm ∨ given = core.num.U64.MAX ∨ TcpTop.ResetHeld laws next.host nm := by
  obtain ⟨_, _, _, _, _, rel', first, second, last, none_⟩ := open_asked_refused rfl (fun one _ => passive_runs one) rel
    (StackEffect.tcpSockets_open_passive_ran run)
  have closed := closed.of_keeps first
  exact (TcpTop.open_passive_refused rel' closed none_ last).imp (fun bare => (closed.bare bare).of_keeps laws second)
    (.imp_right (·.of_keeps second))

#print axioms open_asked_refused
#print axioms tcp_open_passive_left
#print axioms tcp_open_passive_held

end StackGlue.Poll

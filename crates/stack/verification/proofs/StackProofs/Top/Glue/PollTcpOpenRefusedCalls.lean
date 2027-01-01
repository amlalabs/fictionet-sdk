import StackProofs.Top.Glue.PollTcpOpenErrCases
import StackProofs.Top.Glue.PollTcpTableRanConnectEntries
import TcpLayer.Top.Join.OpensWithin

/-! # The host calls of a refused `listen` or `connect`

They are pulled reports, refused OPENs and ABORTs of the handle's own row (`TcpUnopened`): `listen` makes one only
where the row was in TIME-WAIT after the first OPEN (`ListenAborts`), and `connect` only from LISTEN or TIME-WAIT
(`ConnectAborts`). So such a call numbers no row, and sets no option. It leaves the reports in the entries, and
nothing else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open fictionet_interface_streams.tcp (TcpHostCall)
open TcpLayerTopJoin (NumbersWithin OpensWithin TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem TcpUnopened.numbers {asks : TcpHostCall → Prop} {slot : Usize} {aborts : Prop}
    {c : TcpSettleCall × TcpSettleAnswer} (unopened : TcpUnopened asks slot aborts c) {opens : Usize → Prop} : NumbersWithin opens c.1 c.2 := by
  cases unopened with
  | pull | refused => trivial
  | abort => exact OpensWithin.numbers (by exact nofun) _

theorem TcpUnopened.unnamed {asks : TcpHostCall → Prop} {slot : Usize} {aborts : Prop}
    {c : TcpSettleCall × TcpSettleAnswer} (unopened : TcpUnopened asks slot aborts c) :
    ∀ who octets, c.2 ≠ .inl (.Named who, octets) := by
  cases unopened with
  | pull | refused => nofun
  | abort _ _ said => rcases said with rfl | ⟨_, rfl⟩ <;> nofun

theorem TcpUnopened.not_set {slot : Usize} {aborts : Prop} {c : TcpSettleCall × TcpSettleAnswer}
    (unopened : TcpUnopened (opensCall · = true) slot aborts c) (nm setting data) :
    c.1 ≠ .inl (.Set nm setting, data) := by
  rintro is
  cases unopened with
  | pull | abort => cases is
  | refused opens => cases is; cases opens

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle}
  {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}

/-- A `listen` on the row `slot` that the host refused, and that found the row in TIME-WAIT then. -/
def ListenAborts (tcp : sockets.TcpMemory TM TE B G C O) (ts : sockets.tcp.TcpSockets TM TE B G C O) (slot : Usize) :
    Prop :=
  ∃ port bound why one, sockets.tcp_calls.TcpSockets.open_passive tcp ts slot port bound = ok (.Err why, one) ∧
    fictionet_layer_tcp.stream.Tcp.row_state tcp.fictionet_layer_tcpmemoryMemoryInst one.host slot =
      ok (some .TimeWait)

/-- `connect` finds the row `slot` in a state whose connection it lets go. -/
def ConnectAborts (tcp : sockets.TcpMemory TM TE B G C O) (ts : sockets.tcp.TcpSockets TM TE B G C O) (slot : Usize) :
    Prop :=
  ∃ state, sockets.tcp.TcpSockets.state_at tcp ts slot = ok state ∧ StackEffect.tcpConnectAborts state = true

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

theorem public_tcp_listen_err_calls {endpoint : sockets.ListenEndpoint} {error}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle endpoint = ok (.Err error, ts'))
    (named : tcpListenCalls tcp ts handle endpoint = ok calls) :
    ∃ es es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es ∧
      TcpTableAfter tcp ts es calls ts' es' ∧
      ∀ c ∈ calls, ∃ slot, sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot) ∧
        TcpUnopened (opensCall · = true) slot (ListenAborts tcp ts slot) c := by
  obtain ⟨es, _, read, _⟩ := tcpEntries ts.entries
  cases listen_err_cases run with
  | stale row =>
    simp only [tcpListenCalls, row, Std.bind_ok] at named
    cases Library.ok_inj named
    exact ⟨es, es, read, .refl read, List.forall_mem_nil _⟩
  | port row zero =>
    simp only [tcpListenCalls, row, Std.bind_ok, zero, ↓reduceIte] at named
    cases Library.ok_inj named
    exact ⟨es, es, read, .refl read, List.forall_mem_nil _⟩
  | refused row port bound_ first second =>
    simp only [tcpListenCalls, row, Std.bind_ok, port, ↓reduceIte, bound_, first, second,
      core.result.Result.Insts.CoreOpsTry.branch] at named
    obtain ⟨_, firstNamed, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, secondNamed, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    obtain ⟨_, left, unopened⟩ := tcp_ask_open_entries tcpEntries TcpTop.host_call_open_passive_answer
      (StackEffect.tcpSockets_open_passive_ran first) firstNamed read
    obtain ⟨es', more, again⟩ := tcp_listen_after_time_wait_entries tcpEntries second secondNamed left.read
    exact ⟨es, es', read, left.trans more, List.forall_mem_append.mpr
      ⟨fun c mem => ⟨_, row, (unopened c mem).mono (fun _ is => by rw [is]; rfl) False.elim⟩,
        fun c mem => ⟨_, row, (again c mem).mono (fun _ is => by rw [is]; rfl) (⟨_, _, _, _, first, ·⟩)⟩⟩⟩

theorem public_tcp_connect_err_calls {i i' : ifaceOn! lm im} {remote : addresses.Endpoint}
    {endpoint : sockets.ListenEndpoint} {error}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem ts handle i remote endpoint = ok (.Err error, ts', i'))
    (named : tcpConnectCalls tcp ts handle i.cx i.stack remote endpoint = ok calls) :
    ∃ es es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es ∧
      TcpTableAfter tcp ts es calls ts' es' ∧
      ∀ c ∈ calls, ∃ slot, sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot) ∧
        TcpUnopened (opensCall · = true) slot (ConnectAborts tcp ts slot) c := by
  obtain ⟨es, _, read, _⟩ := tcpEntries ts.entries
  cases StackEffect.tcpSockets_connect_ran run with
  | stale row =>
    simp only [tcpConnectCalls, row, Std.bind_ok] at named
    cases Library.ok_inj named
    exact ⟨es, es, read, .refl read, List.forall_mem_nil _⟩
  | busy row state_ past =>
    simp only [tcpConnectCalls, row, Std.bind_ok, state_, past, Bool.false_eq_true, ↓reduceIte] at named
    cases Library.ok_inj named
    exact ⟨es, es, read, .refl read, List.forall_mem_nil _⟩
  | ends row state_ from_ none_ =>
    simp only [tcpConnectCalls, row, Std.bind_ok, state_, from_, ↓reduceIte, none_,
      core.result.Result.Insts.CoreOpsTry.branch] at named
    cases Library.ok_inj named
    exact ⟨es, es, read, .refl read, List.forall_mem_nil _⟩
  | @asked _ _ _ _ _ _ _ _ opened _ _ _ row state_ from_ chosen port_ aborted wide open_ ended =>
    cases opened with
    | Ok _ => cases ended.1
    | Err _ =>
      obtain ⟨-, rfl⟩ := ended
      simp only [tcpConnectCalls, row, Std.bind_ok, state_, from_, ↓reduceIte, chosen,
        core.result.Result.Insts.CoreOpsTry.branch, port_, aborted, iface.context.Context.impl.device_ip_mtu, wide,
        open_] at named
      obtain ⟨_, firstNamed, named⟩ := Library.bind_ok_inv named
      obtain ⟨_, secondNamed, named⟩ := Library.bind_ok_inv named
      cases Library.ok_inj named
      obtain ⟨es', left, unopened⟩ :=
        tcp_connect_open_entries tcpEntries aborted firstNamed open_ secondNamed read
      exact ⟨es, es', read, left, fun c mem =>
        ⟨_, row, (unopened c mem).mono (fun _ ⟨_, _, is⟩ => by rw [is]; rfl) (⟨_, state_, ·⟩)⟩⟩

end StackGlue.Poll

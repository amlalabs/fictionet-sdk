import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicNetListenerAdd
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpSetsNoLimit
import StackProofs.Top.Glue.PollTcpSetsNothing
import TcpLayer.Top.Calls.IoAnswersCore

/-! # A SET is on a connection TCP's log names

`listen`, `connect` and `accept` set the options of the connection they opened, and `set_options` those of the
connection its entry keeps. Either way the entry is in use after the call and keeps that connection
(`SetsKept`), and its row is numbered for it, so TCP's log names it. It is of an option. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

section

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {one two : sockets.tcp.TcpSockets TM TE B G C O}
  {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.TcpHandle}
  {calls : HostCalls}

/-- After a SET come only SETs. -/
def SetsLast (calls : HostCalls) : Prop :=
  calls.Pairwise fun c d => (∃ nm setting data, c.1 = .inl (.Set nm setting, data)) →
    ∃ nm setting data, d.1 = .inl (.Set nm setting, data)

/-- Every SET among the calls is on the connection an entry in use of the table keeps, is of an option, and is behind
every other call. -/
structure SetsKept (tcp : sockets.TcpMemory TM TE B G C O) (calls : HostCalls)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) : Prop where
  kept : ∀ c ∈ calls, ∀ nm setting data, c.1 = .inl (.Set nm setting, data) →
    OfOptions setting ∧ ∃ es e,
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es ∧ es[nm.row]? = some e ∧
      e.state = .Named ∧ e.opened = some nm.generation
  last : SetsLast calls

theorem SetsKept.nil : SetsKept tcp [] two := ⟨List.forall_mem_nil _, .nil⟩

theorem SetsNothing.kept {run : Result HostCalls} (nothing : SetsNothing run) (made : run = ok calls) :
    SetsKept tcp calls two where
  kept c mem nm setting data is := (nothing calls made c mem nm setting data is).elim
  last := List.pairwise_of_forall_mem_list fun c mem _ _ ⟨nm, setting, data, is⟩ =>
    (nothing calls made c mem nm setting data is).elim

/-- The calls of an OPEN that was answered with a name the entry then keeps. -/
private theorem opened_sets_kept {who : TcpName} {call : TcpHostCall} {data : Slice U8} {octets : List U8}
    {pre post : HostCalls} {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry} (opens : opensCall call = true)
    {aborts : Prop} (before : ∀ c ∈ pre, TcpUnopened (opensCall · = true) who.row aborts c)
    (later : ∀ c ∈ post, ∃ setting answer, c = (.inl (.Set who setting, tcpNoOctets), .inl (answer, [])))
    {given : sockets.tcp.Settings}
    (gave : ∃ ts, tcpGiveChangedCalls tcp ts who sockets.tcp.Settings.OPENED given = ok post)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es)
    (here : es[who.row]? = some e) (inUse : e.state = .Named) (opened : e.opened = some who.generation) :
    SetsKept tcp (pre ++ [(.inl (call, data), .inl (.Named who, octets))] ++ post) two := by
  have unset : ∀ c ∈ pre ++ [(.inl (call, data), .inl (.Named who, octets))],
      ¬ ∃ nm setting data, c.1 = .inl (.Set nm setting, data) := by
    rintro c mem ⟨_, _, _, is⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact (before c mem).not_set _ _ _ is
    · cases List.mem_singleton.mp mem
      cases is
      cases opens
  refine ⟨fun c mem nm setting data is => ?_, List.pairwise_append.mpr
    ⟨List.pairwise_of_forall_mem_list fun c mem _ _ is => (unset c mem is).elim,
      List.pairwise_of_forall_mem_list fun _ _ d there _ => ?_, fun c mem _ _ is => (unset c mem is).elim⟩⟩
  · obtain ⟨_, _, rfl⟩ := later c ((List.mem_append.mp mem).resolve_left fun mem => unset c mem ⟨_, _, _, is⟩)
    cases is
    exact ⟨tcpGiveChangedCalls_options gave.choose_spec _
      ((List.mem_append.mp mem).resolve_left fun mem => unset _ mem ⟨_, _, _, rfl⟩) _ _ _ rfl,
      es, e, read, here, inUse, opened⟩
  · obtain ⟨_, _, rfl⟩ := later d there
    exact ⟨_, _, _, rfl⟩

variable (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entries

theorem tcp_set_options_sets_kept (counted : TcpEntriesCounted tcp one) (tag : handle.tag ≠ 0#u64) {options answer}
    (run : sockets.tcp.TcpSockets.set_options tcp one handle options = ok (answer, two))
    (named : tcpSetOptionsCalls tcp one handle options = ok calls) : SetsKept tcp calls two := by
  cases answer with
  | Err _ =>
    cases Library.ok_inj ((tcpSetOptionsCalls_refused entries run).symm.trans named)
    exact .nil
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, -, slot, _, _, row, read', -, -, -, -, -, -, -, -, -, wrote, -, sets⟩ :=
      public_tcp_set_options_ok_entries entries run named read
    obtain ⟨_, e, held, _, here, _⟩ := tcpSockets_row_of_ok_iff.1 row
    cases Library.ok_inj (held.symm.trans read)
    have sets := sets e here
    cases opened : e.opened with
    | none =>
      rw [opened] at sets
      cases sets.1
      exact .nil
    | some _ =>
      rw [opened] at sets
      refine ⟨fun c mem nm setting data is => ?_, List.pairwise_of_forall_mem_list fun _ _ d there _ => ?_⟩
      swap
      · obtain ⟨_, _, rfl⟩ := sets.2 d there
        exact ⟨_, _, _, rfl⟩
      obtain ⟨_, _, rfl⟩ := sets.2 c mem
      cases is
      have inUse := counted.named tag row read here
      exact ⟨tcpGiveChangedCalls_options sets.1 _ mem _ _ _ rfl,
        _, _, read', wrote e here, inUse, opened⟩

/-- The entry `add_tcp` gives keeps no connection, so its first options make no host call and leave the host. -/
theorem tcp_set_options_added {options}
    (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok handle, after))
    (run : sockets.tcp.TcpSockets.set_options tcp after.tcp handle options = ok (.Ok (), two))
    (named : tcpSetOptionsCalls tcp after.tcp handle options = ok calls) :
    calls = [] ∧ two.host = after.tcp.host := by
  obtain ⟨_, _, _, _, taken⟩ := StackEffect.add_tcp_taken entries add
  obtain ⟨-, -, -, -, -, _, _, _, row, -, -, -, -, -, -, -, -, -, -, -, -, sets⟩ :=
    public_tcp_set_options_ok_entries entries run named taken.left
  obtain ⟨_, _, _, rfl, _⟩ := tcpSockets_row_of_ok_iff.1 row
  simpa only [StackEffect.newTcpEntry, tcpEntry_empty_fields.1] using sets _ taken.now

theorem tcpListenCalls_refused_set_nothing {endpoint error}
    (run : sockets.tcp_calls.TcpSockets.listen tcp one handle endpoint = ok (.Err error, two)) :
    SetsNothing (tcpListenCalls tcp one handle endpoint) := fun _ named c mem nm setting data =>
  let ⟨_, _, _, _, unopened⟩ := public_tcp_listen_err_calls entries run named
  let ⟨_, _, unopened⟩ := unopened c mem
  unopened.not_set nm setting data

theorem tcp_listen_sets_kept (counted : TcpEntriesCounted tcp one) (tag : handle.tag ≠ 0#u64) {endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp one handle endpoint = ok (answer, two))
    (named : tcpListenCalls tcp one handle endpoint = ok calls) : SetsKept tcp calls two := by
  cases answer with
  | Err _ => exact (tcpListenCalls_refused_set_nothing entries run).kept named
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, _, nm, _, _, _, _, row, rfl, -, -, read', -, wrote, -, rfl, before, later, gave⟩ :=
      public_tcp_listen_ok_entries entries run named read
    obtain ⟨_, e, held, _, here, _⟩ := tcpSockets_row_of_ok_iff.1 row
    cases Library.ok_inj (held.symm.trans read)
    have inUse := counted.named tag row read here
    exact opened_sets_kept rfl (fun c mem => tcpUnopened_iff.mpr <|
      (before c mem).imp_right (.imp_left fun ⟨error, is⟩ => ⟨_, error, rfl, is⟩))
      later (gave e here) read' (wrote e here) inUse rfl

theorem tcp_connect_sets_kept (counted : TcpEntriesCounted tcp one) (tag : handle.tag ≠ 0#u64) {i i' : ifaceOn! lm R MB}
    {remote endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem one handle i remote endpoint = ok (answer, two, i'))
    (named : tcpConnectCalls tcp one handle i.cx i.stack remote endpoint = ok calls) : SetsKept tcp calls two := by
  cases answer with
  | Err _ =>
    refine SetsNothing.kept (fun made named c mem nm setting data => ?_) named
    obtain ⟨_, _, _, _, unopened⟩ := public_tcp_connect_err_calls entries run named
    obtain ⟨_, _, unopened⟩ := unopened c mem
    exact unopened.not_set nm setting data
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, -, _, nm, _, _, _, _, _, _, row, rfl, -, -, -, read', -, wrote, -, rfl, before, later, gave⟩ :=
      public_tcp_connect_ok_entries entries run named read
    obtain ⟨_, e, held, _, here, _⟩ := tcpSockets_row_of_ok_iff.1 row
    cases Library.ok_inj (held.symm.trans read)
    have inUse := counted.named tag row read here
    exact opened_sets_kept rfl (fun c mem => tcpUnopened_iff.mpr <|
      (before c mem).imp_right (.imp_left fun ⟨_, error, is⟩ => ⟨_, error, rfl, is⟩))
      later (gave e here) read' (wrote e here) inUse rfl

/-- `listen_fresh` sets the options of its new row alone. -/
theorem ListenFreshRun.sets_kept (ready : TcpTableReady tcp ss.tcp) {endpoint options result}
    (arm : ListenFreshRun tcp udp ss endpoint options result after)
    (named : tcpListenFreshCalls tcp udp ss endpoint options = ok calls) : SetsKept tcp calls after.tcp := by
  cases arm with
  | noName none_ =>
    cases Library.ok_inj ((ListenFreshRun.noName none_).no_calls.symm.trans named)
    exact .nil
  | full left add =>
    cases Library.ok_inj ((ListenFreshRun.full left add).no_calls.symm.trans named)
    exact .nil
  | @listening _ _ _ _ taken _ left add set listen =>
    simp only [tcpListenFreshCalls, left, add, set, Std.bind_ok, ↓reduceIte] at named
    obtain ⟨first, asked, named⟩ := Library.bind_ok_inv named
    obtain rfl : first = [] := by
      cases taken with
      | Err _ => exact Library.ok_inj (asked.symm.trans (tcpSetOptionsCalls_refused entries set))
      | Ok _ => exact (tcp_set_options_added entries add set asked).1
    obtain ⟨_, listened, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    have tag := StackEffect.add_tcp_tagged entries add
    exact tcp_listen_sets_kept entries
      ((ready.add_tcp entries add).call tag (tcp_set_options_kept entries set)).entries tag listen listened

theorem tcp_accept_sets_kept (ready : TcpTableReady tcp ss.tcp) {listener kept : sockets.listener.Listening} {answer}
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, after, kept))
    (named : tcpAcceptCalls tcp udp ss listener = ok calls) : SetsKept tcp calls after.tcp := by
  cases accept_run run with
  | port zero | hopLimit _ zero =>
    simp only [tcpAcceptCalls, zero, true_or, or_true, ↓reduceIte] at named
    cases Library.ok_inj named
    exact .nil
  | unarmed row arm usable =>
    simp only [tcpAcceptCalls, usable.1, usable.2, or_self, row, ↓reduceIte] at named
    exact arm.sets_kept entries ready named
  | handover row status state closed acked arm usable =>
    exact arm.sets_kept entries ready ((tcpAcceptCalls_handover row status state closed acked usable).symm.trans named)
  | stale row status =>
    simp only [tcpAcceptCalls, row, status, Std.bind_ok, ite_self] at named
    cases Library.ok_inj named
    exact .nil
  | pending row status state =>
    cases Library.ok_inj ((tcpAcceptCalls_pending row status state).symm.trans named)
    exact .nil
  | relisten row status closed nothing listen usable | relistenRefused row status closed nothing listen _ usable =>
    exact tcp_listen_sets_kept entries ready.entries (minted _ row) listen
      ((tcpAcceptCalls_relisten row status closed nothing usable).symm.trans named)

end

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {call : PublicCall p before after}
  {calls : HostCalls}

private theorem PublicCall.TcpCallsOf.sets_kept (has : call.TcpCallsOf calls)
    (ready : TcpTableReady p.tcp before.sockets.tcp) : SetsKept p.tcp calls after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  cases call with
  | setTcpOptions _ minted _ _ _ ran =>
    exact tcp_set_options_sets_kept entries ready.entries minted (StackEffect.tcp_view_set_options p.tcp ▸ ran) has
  | listen _ minted _ _ _ ran =>
    exact tcp_listen_sets_kept entries ready.entries minted (StackEffect.tcp_view_listen p.tcp ▸ ran) has
  | connect _ minted _ _ _ _ _ ran =>
    exact tcp_connect_sets_kept entries ready.entries minted (StackEffect.tcp_view_connect p.tcp ▸ ran) has
  | accept _ minted _ _ _ ran => exact tcp_accept_sets_kept entries ready minted ran has
  | tcpSendRoom => cases has; exact .nil
  | tcpConsume => exact tcpConsumeCalls_set_nothing.kept has
  | abortTcp => exact tcpAbortCalls_set_nothing.kept has
  | closeTcp => exact tcpCloseCalls_set_nothing.kept has
  | tcpRecvSlice => exact tcpRecvSliceCalls_set_nothing.kept has
  | tcpSendSlice => exact tcpSendSliceCalls_set_nothing.kept has
  | tcpSendWritten => exact tcpSendWrittenCalls_set_nothing.kept has
  | removeTcp => exact (tcpRemoveTcpCalls_set_nothing entries).kept has
  | releaseTcp => exact (tcpReleaseTcpCalls_set_nothing entries).kept has
  | _ => exact has.elim

/-- **The program holds the row of a connection a call sets an option of**, after the call. -/
theorem PublicReached.set_held (reached : PublicReached p before m) (kept : PublicTcpTableKept p before.sockets.tcp)
    (has : call.TcpCallsOf calls) {nm : TcpName} {setting data answer}
    (set : (.inl (.Set nm setting, data), answer) ∈ calls) :
    ∃ row, TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host nm.row row ∧
      HeldFor (some nm.generation) row := by
  obtain ⟨-, es, e, read, here, inUse, opened⟩ := (has.sets_kept kept.ready).kept _ set _ _ _ rfl
  have kept := reached.tcpTableKept kept call
  obtain ⟨row, slot⟩ := kept.seated es read _ e here
  exact ⟨row, slot, opened ▸ kept.named es read _ e row here inUse slot⟩

/-- **A SET a call made is on a connection TCP's log names after the call**, and is of an option. -/
theorem PublicReached.set_named (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (reached' : PublicReached p after next)
    (has : call.TcpCallsOf calls) {nm : TcpName} {setting data answer}
    (set : (.inl (.Set nm setting, data), answer) ∈ calls) :
    OfOptions setting ∧ tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project next.tcpLog)) := by
  obtain ⟨other, -⟩ := (has.sets_kept kept.ready).kept _ set _ _ _ rfl
  obtain ⟨row, slot, held⟩ := reached.set_held kept has set
  exact ⟨other, TcpTop.row_named reached'.tcp.1 slot.choose_spec.2.2 held.generation
    fun zero => held.numbered (congrArg some zero)⟩

/-- **After a SET of a call come only SETs.** -/
theorem PublicCall.TcpCallsOf.sets_last (has : call.TcpCallsOf calls) (kept : PublicTcpTableKept p before.sockets.tcp) :
    SetsLast calls :=
  (has.sets_kept kept.ready).last

/-- **Every SET of a call is of an option.** -/
theorem PublicCall.TcpCallsOf.sets_options (has : call.TcpCallsOf calls) (kept : PublicTcpTableKept p before.sockets.tcp)
    {nm : TcpName} {setting data answer} (set : (.inl (.Set nm setting, data), answer) ∈ calls) : OfOptions setting :=
  ((has.sets_kept kept.ready).kept _ set _ _ _ rfl).1

#print axioms PublicReached.set_held
#print axioms PublicReached.set_named
#print axioms PublicCall.TcpCallsOf.sets_last
#print axioms PublicCall.TcpCallsOf.sets_options

end StackGlue.Poll

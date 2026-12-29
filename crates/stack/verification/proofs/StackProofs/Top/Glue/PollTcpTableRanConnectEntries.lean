import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Top.Glue.PollTcpTableRanOpenEntries

/-! # What `connect` leaves in the entries of the table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open fictionet_interface_streams.tcp (TcpHostCall)
open StackEffect (activeOpen tcpEndsTaken tcpConnectAborts EphemeralTries)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError
local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

/-- The active OPENs of the row `slot` between `ends`, from one of the local ports `ports`. -/
def ActiveOpenFrom (slot : Usize) (ends : sockets.tcp_calls.Active) (ports : U16 → Prop) (call : TcpHostCall) : Prop :=
  ∃ port, ports port ∧ call = activeOpen slot { ends with «local» := { ends.local with port } }

/-- A port `next_ephemeral` gave. -/
def EphemeralPort (port : U16) : Prop := ∃ before, sockets.tcp.next_ephemeral before = ok port

/-- The ports `connect` may open from: the one it chose, and, where that was drawn, the ephemeral ones. -/
def ConnectPort (chosen : U16) (drawn : Bool) (port : U16) : Prop := port = chosen ∨ drawn = true ∧ EphemeralPort port

/-- What the tries of `retry_ephemeral` leave: each is from a port `next_ephemeral` gave. -/
theorem tcp_retry_ephemeral_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {slot : Usize} {ts ts' : TcpSocks} {ends : sockets.tcp_calls.Active} {tries : U32} {result : OpenAnswer}
    (ran : EphemeralTries tcp slot ts ends tries result ts') :
    ∀ {calls : HostCalls} {es : Slice sockets.TcpEntry}, tcpRetryEphemeralCalls tcp ts slot ends tries = ok calls →
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
      ∃ es', TcpTableAfter tcp ts es calls ts' es' ∧
        TcpOpenCalls (ActiveOpenFrom slot ends EphemeralPort) slot False calls result := by
  induction ran with
  | over counted done =>
    intro calls es named read
    unfold tcpRetryEphemeralCalls at named
    rw [counted, Std.bind_ok, ite_eq_right done] at named
    cases Library.ok_inj named
    exact ⟨es, .refl read, List.forall_mem_nil _⟩
  | last counted less drawn add opened free =>
    intro calls es named read
    unfold tcpRetryEphemeralCalls at named
    simp only [counted, Std.bind_ok, eq_true less, ↓reduceIte, drawn, add, opened, free, Bool.false_eq_true] at named
    obtain ⟨_, firstNamed, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    obtain ⟨es', left, made⟩ := tcp_ask_open_entries entriesLaw TcpTop.host_call_open_active_answer
      (StackEffect.tcpSockets_open_active_once_ran opened) firstNamed read
    exact ⟨es', left, made.mono (fun _ is => ⟨_, ⟨_, drawn⟩, is⟩) id⟩
  | more counted less drawn add opened _ ih =>
    intro calls es named read
    unfold tcpRetryEphemeralCalls at named
    simp only [counted, Std.bind_ok, eq_true less, ↓reduceIte, drawn, add, opened, tcpEndsTaken] at named
    obtain ⟨_, firstNamed, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, restNamed, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    obtain ⟨_, left, made⟩ := tcp_ask_open_entries entriesLaw TcpTop.host_call_open_active_answer
      (StackEffect.tcpSockets_open_active_once_ran opened) firstNamed read
    replace made := made.mono (more := ActiveOpenFrom slot _ EphemeralPort) (fun _ is => ⟨_, ⟨_, drawn⟩, is⟩) id
    obtain ⟨es', more, last⟩ := ih restNamed left.read
    exact ⟨es', left.trans more, .after made last⟩

/-- What `open_active` leaves: it opens from the port of its ends, or, where that was drawn, from one
`next_ephemeral` gave. -/
theorem tcp_open_active_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {slot : Usize} {ends : sockets.tcp_calls.Active} {drawn : Bool}
    {result : OpenAnswer} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.open_active tcp ts slot ends drawn = ok (result, ts'))
    (named : tcpOpenActiveCalls tcp ts slot ends drawn = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ∃ es', TcpTableAfter tcp ts es calls ts' es' ∧
      TcpOpenCalls (ActiveOpenFrom slot ends (ConnectPort ends.local.port drawn)) slot False calls result := by
  obtain ⟨opened, mid, once, rest⟩ := StackEffect.tcpSockets_open_active_ran run
  unfold tcpOpenActiveCalls at named
  obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
  rw [once, Std.bind_ok] at named
  obtain ⟨es1, left, made⟩ := tcp_ask_open_entries entriesLaw TcpTop.host_call_open_active_answer
    (StackEffect.tcpSockets_open_active_once_ran once) firstNamed read
  replace made := made.mono (more := ActiveOpenFrom slot ends (ConnectPort ends.local.port drawn))
    (fun _ is => ⟨_, .inl rfl, is⟩) id
  rcases rest with ⟨no, rfl, rfl⟩ | ⟨rfl, rfl, tries⟩
  · simp only [no, Bool.false_eq_true, ↓reduceIte] at named
    cases Library.ok_inj named
    exact ⟨es1, left, made⟩
  · obtain ⟨rest, restNamed, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    obtain ⟨es', more, last⟩ := tcp_retry_ephemeral_entries entriesLaw tries restNamed left.read
    exact ⟨es', left.trans more, .after made (last.mono (fun _ ⟨port, given, is⟩ => ⟨port, .inr ⟨rfl, given⟩, is⟩) id)⟩

/-- What `connect` leaves up to the end of its `open_active`: the ABORT where the state asks for one, then the open. -/
theorem tcp_connect_open_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts mid last : TcpSocks} {host} {slot : Usize} {state : sockets.tcp.State} {ends : sockets.tcp_calls.Active}
    {drawn : Bool} {opened : OpenAnswer} {first second : HostCalls} {es : Slice sockets.TcpEntry}
    (aborted : (if tcpConnectAborts state then sockets.tcp_calls.TcpSockets.abort_before_open tcp ts slot else ok ts) =
      ok mid)
    (firstNamed : (if tcpConnectAborts state then tcpAbortBeforeOpenCalls tcp ts slot else ok []) = ok first)
    (open_ : sockets.tcp_calls.TcpSockets.open_active tcp { mid with host } slot ends drawn = ok (opened, last))
    (secondNamed : tcpOpenActiveCalls tcp { mid with host } slot ends drawn = ok second)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ∃ es', TcpTableAfter tcp ts es (first ++ second) last es' ∧
      TcpOpenCalls (ActiveOpenFrom slot ends (ConnectPort ends.local.port drawn)) slot (tcpConnectAborts state = true)
        (first ++ second) opened := by
  obtain ⟨left, before⟩ : TcpTableAfter tcp ts es first { mid with host } es ∧
      ∀ c ∈ first, TcpUnopened (ActiveOpenFrom slot ends (ConnectPort ends.local.port drawn)) slot
        (tcpConnectAborts state = true) c := by
    split at aborted
    next yes =>
      rw [ite_eq_left yes] at firstNamed
      obtain ⟨left, before⟩ := tcp_abort_before_open_entries yes aborted firstNamed read
      exact ⟨{ left with }, before⟩
    next no =>
      rw [ite_eq_right no] at firstNamed
      cases Library.ok_inj aborted
      cases Library.ok_inj firstNamed
      exact ⟨.of_same read (List.forall_mem_nil _), List.forall_mem_nil _⟩
  obtain ⟨es', more, made⟩ := tcp_open_active_entries entriesLaw open_ secondNamed left.read
  exact ⟨es', left.trans more, .after before (made.mono (fun _ => id) False.elim)⟩

/-- What `connect` leaves in the table and context when it answers `Ok ()`: at the handle's row, the
entry has `opened := some nm.generation`, `listen := ⟨none, 0⟩`, `icmp := none`, `abandoned := 0`,
`room := 0`, and every other row has any reports pulled in `tcpConnectCalls` applied to it. The
connection `nm` is on the handle's row and is the one `OpenActive` named in `calls`, followed only
by `Set` calls on `nm` from `give_changed`. -/
theorem public_tcp_connect_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {i i' : ifaceOn! lm im} {h : sockets.TcpHandle}
    {remote : addresses.Endpoint} {endpoint : sockets.ListenEndpoint}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem ts h i remote endpoint = ok (.Ok (), ts', i'))
    (named : tcpConnectCalls tcp ts h i.cx i.stack remote endpoint = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    i'.cx = { i.cx with ports := i'.cx.ports } ∧
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ slot nm source drawn port es' pre post,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      nm.row = slot ∧
      sockets.tcp_calls.active_ends lm.mem im.mem i.cx i.stack remote endpoint = ok (.Ok (source, drawn)) ∧
      (drawn = false → port = endpoint.port) ∧
      (drawn = true → (∃ cx0, iface.context.Context.draw_port i.cx = ok (port, cx0)) ∨
        (∃ p0, sockets.tcp.next_ephemeral p0 = ok port)) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e →
        es'[slot]? = some { e with
          opened := some nm.generation, listen := { address := none, port := 0#u16 },
          icmp := none, abandoned := 0#u64, room := 0#usize, shown := 0#usize }) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) ∧
      calls = pre ++ [(.inl (.OpenActive slot source port remote.address remote.port, tcpNoOctets),
        .inl (.Named nm, []))] ++ post ∧
      (∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ lp e, c = (.inl (.OpenActive slot source lp remote.address remote.port, tcpNoOctets),
          .inl (.Refused e, []))) ∨
        (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])))) ∧
      (∀ c ∈ post, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, []))) ∧
      (∀ e, es[slot]? = some e → ∃ tsPre,
        tcpGiveChangedCalls tcp tsPre nm sockets.tcp.Settings.OPENED e.settings = ok post) := by
  have frame := congrArg (·.cx) (StackEffect.tcpSockets_connect_frame run)
  cases StackEffect.tcpSockets_connect_ran run with
  | @asked slot state source drawn _ initial mid host opened last _ _ row state_ from_ chosen port_ aborted wide open_
      ended =>
    cases opened with
    | Err _ => cases ended.1
    | Ok nm =>
    simp only [tcpConnectCalls, row, Std.bind_ok, state_, from_, ↓reduceIte, chosen,
      core.result.Result.Insts.CoreOpsTry.branch, port_, aborted, iface.context.Context.impl.device_ip_mtu, wide, open_,
      sockets.ListenEndpoint.Insts.CoreDefaultDefault.default] at named
    obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
    obtain ⟨second, secondNamed, named⟩ := Library.bind_ok_inv named
    obtain ⟨post, postNamed, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    obtain ⟨_, left, here, _, pre, ⟨port, from_, rfl⟩, is, before⟩ :=
      tcp_connect_open_entries entriesLaw aborted firstNamed open_ secondNamed read
    obtain ⟨set, count, now, epoch, sets, given, es', read', length, wrote, others⟩ :=
      tcp_finish_open_entries entriesLaw left ended.2 postNamed
    refine ⟨frame, set, count, now, epoch, slot, nm, source, drawn, port, es', pre, post, row, here, chosen,
      fun undrawn => ?_, fun wasDrawn => ?_, read', length, wrote, others, by rw [is], fun c mem =>
        (tcpUnopened_iff.mp ((before c mem).mono (fun _ => id) fun _ => trivial)).imp_right
          (.imp_left fun ⟨_, e, ⟨from_, _, rfl⟩, is⟩ =>
          ⟨from_, e, is⟩), sets, given⟩
    · rcases StackEffect.tcpConnectPort_ran port_ with ⟨-, initial_, -⟩ | ⟨isDrawn, -⟩
      · exact (from_.resolve_right fun next => by cases undrawn.symm.trans next.1).trans initial_
      · cases undrawn.symm.trans isDrawn
    · rcases StackEffect.tcpConnectPort_ran port_ with ⟨undrawn, -⟩ | ⟨-, drew⟩
      · cases undrawn.symm.trans wasDrawn
      · exact from_.imp (fun initial_ => ⟨_, by rw [initial_]; exact drew⟩) (·.2)

end StackGlue.Poll

import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpRunsWith
import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Accept.TellsTcpAdd
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # `Tells`: `listen`, `connect` and `accept` answering `Ok`

Arms of `TellsTcp` for:
* `.tcpListen h at_ (.Ok ())` (`tellsTcp_listen_ok`),
* `.tcpConnect h remote from_ (.Ok ())` (`tellsTcp_connect_ok`),
* `.tcpAccept listener (.Ok none) kept` (`tellsTcp_accept_unarmed_full_ok`,
  `tellsTcp_accept_unarmed_listening_ok`, `tellsTcp_accept_pending_ok`,
  `tellsTcp_accept_relisten_ok`),
* `.tcpAccept listener (.Ok (some h)) kept` when `listen_fresh` succeeds or finds the table full
  (`tellsTcp_accept_handover_full_ok`, `tellsTcp_accept_handover_listening_ok`).

NOT PROVED here (genuine contradictions against `Acceptance/Tells.lean` reported separately):
* `accept` answering `Err` via `unarmedRefused` (rollback bumps `entries[r].generation` while
  `TellsTcp` keeps `g' = g`),
* `accept` answering `Ok (some h)` when `listen_fresh` returns `Err` (sets `kept.row = none`
  even when free TCP places exist, contradicting `NextRow`'s `NoTcpPlace`).

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (NumbersWithin OpensWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

private theorem listensAt_of_bound_of {slot : Usize} {at_ : sockets.ListenEndpoint}
    {bound : fictionet_interface_streams.tcp.TcpBound}
    (hPort : at_.port ≠ 0#u16) (hBound : sockets.tcp.bound_of at_.address = ok bound) :
    ListensAt at_ (.OpenPassive slot at_.port bound) := by
  refine ⟨hPort, slot, bound, rfl, ?_⟩
  unfold sockets.tcp.bound_of at hBound
  cases hAddr : at_.address with
  | none =>
    rw [hAddr] at hBound
    exact (Library.ok_inj hBound).symm
  | some addr =>
    rw [hAddr] at hBound
    cases addr with
    | V4 octets =>
      simp only [lift, Std.bind_ok] at hBound
      exact (Library.ok_inj hBound).symm
    | V6 octets =>
      simp only [lift, Std.bind_ok] at hBound
      exact (Library.ok_inj hBound).symm

private theorem isOpenCall_ne_set (call : TcpHostCall)
    (hOpen : (∃ r p b, call = .OpenPassive r p b) ∨ (∃ r la lp ra rp, call = .OpenActive r la lp ra rp))
    (n : TcpName) (sv : fictionet_interface_streams.tcp.TcpSetting) : call ≠ .Set n sv := by
  rcases hOpen with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> intro h <;> cases h

/-- A host call of `listen` or `connect` before the OPEN that was answered with a name: a pull, an OPEN that
was refused, or the ABORT of the place `slot`. -/
private def BeforeOpen (slot : Usize) (c : TcpSettleCall × TcpSettleAnswer) : Prop :=
  (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
    (∃ call e, ((∃ r p b, call = .OpenPassive r p b) ∨ (∃ r la lp ra rp, call = .OpenActive r la lp ra rp)) ∧
      c = (.inl (call, tcpNoOctets), .inl (.Refused e, []))) ∨
    (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
      c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])))

private theorem BeforeOpen.quiet {slot : Usize} {c : TcpSettleCall × TcpSettleAnswer} (before : BeforeOpen slot c) :
    NumbersWithin (fun _ => False) c.1 c.2 := by
  rcases before with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · trivial
  · trivial
  · exact OpensWithin.numbers nofun _

private theorem BeforeOpen.abort_at {slot : Usize} {who : TcpName} {answer : TcpSettleAnswer}
    (before : BeforeOpen slot (.inl (.Abort who, tcpNoOctets), answer)) : who.row = slot := by
  rcases before with ⟨_, same⟩ | ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩, same⟩ | ⟨_, _, _, same⟩ <;> cases same
  rfl

private theorem userCalls_aroundOpen_of_pre {calls : List (TcpSettleCall × TcpSettleAnswer)} {slot : Usize}
    {old : Option TcpName} {new : TcpName} (hPre : ∀ c ∈ calls, BeforeOpen slot c)
    (hAbort : ∀ who, (.inl (.Abort who, tcpNoOctets), .inl (.Taken, [])) ∈ calls → old = some who) :
    (∀ c ∈ userCalls (tcpHostEvents calls), AroundOpen old (some new) c) ∧
    NoSetOn new (userCalls (tcpHostEvents calls)) := by
  induction calls with
  | nil => exact ⟨fun _ h => nomatch h, fun _ h => nomatch h⟩
  | cons head rest ih =>
    have hRest := ih (fun c hc => hPre c (List.mem_cons_of_mem _ hc))
      (fun who hw => hAbort who (List.mem_cons_of_mem _ hw))
    rcases hPre head (List.mem_cons_self ..) with ⟨p, rfl⟩ | ⟨call, e, hOpen, rfl⟩ | ⟨number, ans, hAns, rfl⟩
    · exact hRest
    · constructor
      · intro c hc
        rw [userCalls_tcpHostEvents_cons_inl] at hc
        rcases List.mem_cons.mp hc with rfl | mem
        · trivial
        · exact hRest.1 c mem
      · intro c hc sv
        rw [userCalls_tcpHostEvents_cons_inl] at hc
        rcases List.mem_cons.mp hc with rfl | mem
        · refine ⟨by simp [userCallOf], ?_⟩
          simp only [userCallOf]
          intro hEq
          injection hEq with hCallEq _
          exact isOpenCall_ne_set call hOpen new sv hCallEq
        · exact hRest.2 c mem sv
    · rcases hAns with rfl | ⟨e, rfl⟩
      · constructor
        · intro c hc
          rw [userCalls_tcpHostEvents_cons_inl] at hc
          rcases List.mem_cons.mp hc with rfl | mem
          · exact hAbort _ (List.mem_cons_self ..)
          · exact hRest.1 c mem
        · intro c hc sv
          rw [userCalls_tcpHostEvents_cons_inl] at hc
          rcases List.mem_cons.mp hc with rfl | mem
          · simp [userCallOf]
          · exact hRest.2 c mem sv
      · constructor
        · intro c hc
          rw [userCalls_tcpHostEvents_cons_inl] at hc
          rcases List.mem_cons.mp hc with rfl | mem
          · trivial
          · exact hRest.1 c mem
        · intro c hc sv
          rw [userCalls_tcpHostEvents_cons_inl] at hc
          rcases List.mem_cons.mp hc with rfl | mem
          · simp [userCallOf]
          · exact hRest.2 c mem sv

private theorem noSetOn_append {nm : TcpName} {a b : List UserCall}
    (ha : NoSetOn nm a) (hb : NoSetOn nm b) : NoSetOn nm (a ++ b) := by
  intro c hc sv
  rcases List.mem_append.mp hc with h | h
  · exact ha c h sv
  · exact hb c h sv

private theorem noSetOn_opened_singleton {nm : TcpName} {call : TcpHostCall} :
    NoSetOn nm [.opened call nm] := by
  intro c hc sv
  cases List.mem_singleton.mp hc
  exact ⟨by intro h; cases h, by intro h; cases h⟩

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {m : PublicModel p}

/-- The `Ok ()` arm of `TellsTcp` for `.tcpListen`. -/
theorem tellsTcp_listen_ok (program : ProgramOf o s before g r)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {at_ : sockets.ListenEndpoint} {next : p.TcpTable}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ = ok (.Ok (), next))
    (named : tcpListenCalls p.tcp before.sockets.tcp handle at_ = ok calls)
    (hFresh : ∀ nm, (∃ c, UserCall.opened c nm ∈ userCalls (tcpHostEvents calls)) →
      NoSetOn nm (userCalls r.tcpEvents))
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) (step : Step) :
    ∃ nm, TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g
      (g.opened handle nm (some at_)) (.tcpListen handle at_ (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, named', made⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) (timed := false) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, slot, nm, bound, _, pre, post, hRow, _, hPort, hBound, _, _, _, _, rfl, hPre, _, hGive⟩ :=
    public_tcp_listen_ok_entries p.storage.tcpEntries p.storage.tcpLayer ran named read
  obtain ⟨selectedSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selectedSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans read)
  have hNamed : TcpNamed before.sockets handle entry := tcpNamed_of_selected minted selected
  have hHeld : handle ∈ g.tcps := (program.tcps handle).mpr ⟨entry, hNamed⟩
  have hSock := program.tcp handle entry hNamed
  obtain ⟨tsG, hGiveCalls⟩ := hGive entry selected.at_
  have hBefore : ∀ c ∈ pre, BeforeOpen slot c :=
    fun c hc => (hPre c hc).imp id fun h2 => h2.imp (fun ⟨e, hE⟩ => ⟨_, e, .inl ⟨_, _, _, rfl⟩, hE⟩) id
  rw [List.append_assoc] at made
  have hPreChecks := userCalls_aroundOpen_of_pre (old := g.nm handle) (new := nm) hBefore fun _ taken =>
    program.abort_taken reached.tcpLive table minted hRow (hBefore _ taken).abort_at made
      (fun c hc => (hBefore c hc).quiet) taken
  have hPostAround : ∀ c ∈ userCalls (tcpHostEvents post), AroundOpen (g.nm handle) (some nm) c := by
    intro c hc
    rcases tcpGiveChangedCalls_userCalls hGiveCalls c hc with ⟨sv, rfl⟩ | ⟨sv, rfl⟩
    · exact rfl
    · trivial
  have hSplit : userCalls (tcpHostEvents (pre ++ [(.inl (.OpenPassive slot at_.port bound, tcpNoOctets),
      .inl (.Named nm, []))] ++ post)) =
      userCalls (tcpHostEvents pre) ++ .opened (.OpenPassive slot at_.port bound) nm :: userCalls (tcpHostEvents post) := by
    rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
    rfl
  have hOpens : OpensOnce (userCalls (tcpHostEvents (pre ++ [(.inl (.OpenPassive slot at_.port bound, tcpNoOctets),
      .inl (.Named nm, []))] ++ post))) (g.nm handle) (.OpenPassive slot at_.port bound) nm := by
    refine ⟨userCalls (tcpHostEvents pre), userCalls (tcpHostEvents post), hSplit, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hPreChecks.1 c h
    · exact hPostAround c h
  have hFreshNm : NoSetOn nm (userCalls r.tcpEvents) :=
    hFresh nm ⟨.OpenPassive slot at_.port bound, mem_userCalls_openPassive⟩
  have hRuns : RunsWith (userCalls r'.tcpEvents) nm ((g.opened handle nm (some at_)).options handle) := by
    have hOpts : (g.opened handle nm (some at_)).options handle = g.options handle := rfl
    rw [hOpts, hEvents, userCalls_append_tcpHostEvents, hSplit]
    have hRearrange : userCalls r.tcpEvents ++
        (userCalls (tcpHostEvents pre) ++ .opened (.OpenPassive slot at_.port bound) nm :: userCalls (tcpHostEvents post)) =
        (userCalls r.tcpEvents ++ userCalls (tcpHostEvents pre) ++ [.opened (.OpenPassive slot at_.port bound) nm]) ++
          userCalls (tcpHostEvents post) := by simp [List.append_assoc]
    rw [hRearrange]
    exact runsWith_of_opened hGiveCalls hSock.options
      (noSetOn_append (noSetOn_append hFreshNm hPreChecks.2) noSetOn_opened_singleton)
  exact ⟨nm, hHeld, .OpenPassive slot at_.port bound, nm, hOpens, listensAt_of_bound_of hPort hBound, rfl, hRuns⟩

/-- The `Ok ()` arm of `TellsTcp` for `.tcpConnect`. -/
theorem tellsTcp_connect_ok (program : ProgramOf o s before g r)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {remote : sockets.Endpoint} {from_ : sockets.ListenEndpoint}
    {next : p.TcpTable} {cx' : iface.context.Context}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx
      remote from_ = ok (.Ok (), next, cx'))
    (named : tcpConnectCalls p.tcp before.sockets.tcp handle before.ifaceState.cx remote from_ = ok calls)
    (hFresh : ∀ nm, (∃ c, UserCall.opened c nm ∈ userCalls (tcpHostEvents calls)) →
      NoSetOn nm (userCalls r.tcpEvents))
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (step : Step) (hAddr : step.addressing = before.ifaceState.cx.addressing) :
    ∃ nm source port, TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g
      { g.opened handle nm none with
        dials := (g.opened handle nm none).dials ++
          [⟨⟨source, port, remote⟩, handle, nm, step.now, g.sent.length, g.got.length, r'.linkLog.length⟩] }
      (.tcpConnect handle remote from_ (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, named', made⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) (timed := false) p.storage.tcpLayer.rows reached.lower.deviceMtu (fun _ _ => trivial) ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, _, slot, nm, source, drawn, port, _, pre, post, hRow, _, hEnds, hPortFixed, hPortDrawn,
    _, _, _, _, rfl, hPre, _, hGive⟩ :=
    public_tcp_connect_ok_entries p.storage.tcpEntries p.storage.tcpLayer ran named read
  obtain ⟨selectedSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selectedSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans read)
  have hNamed : TcpNamed before.sockets handle entry := tcpNamed_of_selected minted selected
  have hHeld : handle ∈ g.tcps := (program.tcps handle).mpr ⟨entry, hNamed⟩
  have hSock := program.tcp handle entry hNamed
  obtain ⟨tsG, hGiveCalls⟩ := hGive entry selected.at_
  have hPortNz : port ≠ 0#u16 := by
    cases hd : drawn with
    | true =>
      rcases hPortDrawn hd with ⟨_, hDr⟩ | ⟨_, hNx⟩
      · exact draw_port_ne_zero hDr
      · exact next_ephemeral_ne_zero hNx
    | false =>
      have hEq := hPortFixed hd
      have hFromNz : from_.port ≠ 0#u16 := by
        unfold sockets.tcp_calls.active_ends at hEnds
        cases hRem : remote.address with
        | V4 _ =>
          rw [hRem] at hEnds; simp only [lift, Std.bind_ok] at hEnds
          obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
          split at hEnds
          · cases Library.ok_inj hEnds
          · cases hFrom : from_.address with
            | none =>
              rw [hFrom] at hEnds
              obtain ⟨o1, _, hEnds⟩ := Library.bind_ok_inv hEnds
              cases o1 with
              | none => cases Library.ok_inj hEnds
              | some _ =>
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                split at hEnds
                · cases Library.ok_inj hEnds
                · have hdEq := (Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))).2
                  rw [hd] at hdEq; simpa using hdEq
            | some _ =>
              rw [hFrom] at hEnds
              obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
              split at hEnds
              · cases Library.ok_inj hEnds
              · obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                split at hEnds
                · cases Library.ok_inj hEnds
                · have hdEq := (Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))).2
                  rw [hd] at hdEq; simpa using hdEq
        | V6 _ =>
          rw [hRem] at hEnds
          obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
          split at hEnds
          · cases Library.ok_inj hEnds
          · cases hFrom : from_.address with
            | none =>
              rw [hFrom] at hEnds
              obtain ⟨o1, _, hEnds⟩ := Library.bind_ok_inv hEnds
              cases o1 with
              | none => cases Library.ok_inj hEnds
              | some _ =>
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                split at hEnds
                · cases Library.ok_inj hEnds
                · have hdEq := (Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))).2
                  rw [hd] at hdEq; simpa using hdEq
            | some _ =>
              rw [hFrom] at hEnds
              obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
              split at hEnds
              · cases Library.ok_inj hEnds
              · obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                split at hEnds
                · cases Library.ok_inj hEnds
                · have hdEq := (Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))).2
                  rw [hd] at hdEq; simpa using hdEq
      rw [hEq]; exact hFromNz
  have hConnects : ConnectsTo step.addressing remote from_
      (.OpenActive slot source port remote.address remote.port) := by
    rw [hAddr]
    exact connectsTo_of_active_ends hEnds hPortNz hPortFixed
  have hBefore : ∀ c ∈ pre, BeforeOpen slot c :=
    fun c hc => (hPre c hc).imp id fun h2 => h2.imp (fun ⟨lp, e, hE⟩ => ⟨_, e, .inr ⟨_, _, _, _, _, rfl⟩, hE⟩) id
  rw [List.append_assoc] at made
  have hPreChecks := userCalls_aroundOpen_of_pre (old := g.nm handle) (new := nm) hBefore fun _ taken =>
    program.abort_taken reached.tcpLive table minted hRow (hBefore _ taken).abort_at made
      (fun c hc => (hBefore c hc).quiet) taken
  have hPostAround : ∀ c ∈ userCalls (tcpHostEvents post), AroundOpen (g.nm handle) (some nm) c := by
    intro c hc
    rcases tcpGiveChangedCalls_userCalls hGiveCalls c hc with ⟨sv, rfl⟩ | ⟨sv, rfl⟩
    · exact rfl
    · trivial
  have hSplit : userCalls (tcpHostEvents (pre ++ [(.inl (.OpenActive slot source port remote.address remote.port,
      tcpNoOctets), .inl (.Named nm, []))] ++ post)) =
      userCalls (tcpHostEvents pre) ++ .opened (.OpenActive slot source port remote.address remote.port) nm ::
        userCalls (tcpHostEvents post) := by
    rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
    rfl
  have hOpens : OpensOnce (userCalls (tcpHostEvents (pre ++ [(.inl (.OpenActive slot source port remote.address remote.port,
      tcpNoOctets), .inl (.Named nm, []))] ++ post))) (g.nm handle)
      (.OpenActive slot source port remote.address remote.port) nm := by
    refine ⟨userCalls (tcpHostEvents pre), userCalls (tcpHostEvents post), hSplit, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hPreChecks.1 c h
    · exact hPostAround c h
  have hFreshNm : NoSetOn nm (userCalls r.tcpEvents) :=
    hFresh nm ⟨.OpenActive slot source port remote.address remote.port, mem_userCalls_openActive⟩
  have hRuns : RunsWith (userCalls r'.tcpEvents) nm ((g.opened handle nm none).options handle) := by
    have hOpts : (g.opened handle nm none).options handle = g.options handle := rfl
    rw [hOpts, hEvents, userCalls_append_tcpHostEvents, hSplit]
    have hRearrange : userCalls r.tcpEvents ++
        (userCalls (tcpHostEvents pre) ++ .opened (.OpenActive slot source port remote.address remote.port) nm ::
          userCalls (tcpHostEvents post)) =
        (userCalls r.tcpEvents ++ userCalls (tcpHostEvents pre) ++
          [.opened (.OpenActive slot source port remote.address remote.port) nm]) ++
          userCalls (tcpHostEvents post) := by simp [List.append_assoc]
    rw [hRearrange]
    exact runsWith_of_opened hGiveCalls hSock.options
      (noSetOn_append (noSetOn_append hFreshNm hPreChecks.2) noSetOn_opened_singleton)
  exact ⟨nm, source, port, hHeld, .OpenActive slot source port remote.address remote.port, nm, source, port,
    hOpens, hConnects, ⟨slot, rfl⟩, rfl, hRuns⟩

/-- `NextRow` when `listen_fresh` finds no free TCP place (`ListenFreshRun.full`). -/
theorem nextRow_of_listenFresh_full (program : ProgramOf o s before g r)
    (table : PublicTcpTableKept p before.sockets.tcp)
    {listener : sockets.listener.Listening} {ss' : p.Sockets}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err (), ss'))
    (r' : Records) (step : Step) :
    NextRow [] g g s r' listener { listener with row := none } :=
  .inl ⟨rfl, fun _ h => nomatch h, rfl, (tellsTcp_add_refused program table add r' step).2.2⟩

/-- `NextRow` when `listen_fresh` adds a fresh row, sets options, and listens (`ListenFreshRun.listening`). -/
theorem nextRow_of_listenFresh_listening (program : ProgramOf o s before g r)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    {listener : sockets.listener.Listening} {h : sockets.TcpHandle} {ss1 : p.Sockets}
    {ts ts1 : p.TcpTable} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok h, ss1))
    (set : sockets.tcp.TcpSockets.set_options p.tcp ss1.tcp h listener.options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp ts h listener.«local» = ok (.Ok (), ts1))
    (named : tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls)
    (hFresh : ∀ nm, (∃ c, UserCall.opened c nm ∈ userCalls (tcpHostEvents calls)) →
      NoSetOn nm (userCalls r.tcpEvents))
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) :
    ∃ g', NextRow (userCalls (tcpHostEvents calls)) g g' s r' listener { listener with row := some h } := by
  obtain ⟨fresh, notHeld, places, udpEq, _, table1⟩ := TcpTableOf.added program add
  have hMinted : h.tag ≠ 0#u64 := by
    have hIn : h ∈ h :: g.tcps := List.mem_cons_self ..
    obtain ⟨_, minted, _, _⟩ := (table1.tcps h).mp hIn
    exact minted
  -- `set_options` on a freshly added (unopened) row emits no host calls and writes `listener.options`.
  obtain ⟨-, ⟨es1, read1, -⟩, -⟩ := table1.tcpPlaces
  unfold tcpListenFreshCalls at named
  rw [add, Std.bind_ok] at named
  obtain ⟨cSet, hSetNamed, named⟩ := Library.bind_ok_inv named
  rw [set, Std.bind_ok] at named
  obtain ⟨cLis, hLisNamed, named⟩ := Library.bind_ok_inv named
  rw [listen, Std.bind_ok] at named
  obtain rfl := Library.ok_inj named
  obtain ⟨hSs, hCs, hNs, hEps, _, slotSet, esSet, newSet, hRowSet, hRefSet, hLenSet,
    hAck, hTs, hNag, hHL, hTos, hAlg, hTo, hKa, hAtSet, hOtherSet, hSetCalls⟩ :=
    public_tcp_set_options_ok_entries p.storage.tcpEntries set hSetNamed read1
  obtain ⟨slot1, entry1, sel1⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries ss1.tcp h with
    | .inl refused => by rw [hRowSet] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : slot1 = slotSet := core.result.Result.Ok.inj (Library.ok_inj (sel1.selected.symm.trans hRowSet))
  obtain rfl : sel1.entries = es1 := Library.ok_inj (sel1.read.symm.trans read1)
  have hSock1 := table1.tcp h entry1 (tcpNamed_of_selected hMinted sel1)
  have hUnopened : entry1.opened = none := by
    have hNm1 : ({ g.withoutTcp h with tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows } : Program).nm h = none := by
      simp [Program.withoutTcp, put]
    rw [hNm1] at hSock1
    cases ho : entry1.opened with
    | none => rfl
    | some _ => have := hSock1.nm; rw [ho] at this; cases this
  have hCSetNil : cSet = [] := by
    have := hSetCalls entry1 sel1.at_
    rwa [hUnopened] at this
  subst hCSetNil
  simp only [List.nil_append] at hFresh hEvents ⊢
  obtain ⟨_, named', made⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) (timed := false) p.storage.tcpLayer.rows (fun _ _ => trivial) listen
  obtain rfl := Library.ok_inj (named'.symm.trans hLisNamed)
  -- Now `listen` runs on `ts` whose entry at `slotSet` has `settings := newSet`.
  obtain ⟨_, _, _, _, slotLis, nm, bound, _, pre, post, hRowLis, _, hPort, hBound, _, _, _, _, rfl, hPre, _, hGive⟩ :=
    public_tcp_listen_ok_entries p.storage.tcpEntries p.storage.tcpLayer listen hLisNamed hRefSet
  have hRowLisEq : slotLis = slotSet := by
    obtain ⟨slotL, _, selL⟩ :=
      match tcpEntryAt_or_refused p.storage.tcpEntries ts h with
      | .inl refused => by rw [hRowLis] at refused; cases Library.ok_inj refused
      | .inr found => found
    obtain rfl : slotL = slotLis := core.result.Result.Ok.inj (Library.ok_inj (selL.selected.symm.trans hRowLis))
    exact UScalar.eq_of_val_eq (selL.row.trans sel1.row.symm)
  subst hRowLisEq
  have hAtLis : esSet[slotSet]? = some { entry1 with settings := newSet } := hAtSet entry1 sel1.at_
  obtain ⟨tsG, hGiveCalls⟩ := hGive _ hAtLis
  have hNewSettings : SettingsOf listener.options newSet :=
    { ackDelay := hAck, timestamps := hTs, nagle := hNag, hopLimit := hHL, tos := hTos, algorithm := hAlg,
      userTimeout := by rw [hTo]; cases listener.options.timeout <;> rfl,
      keepAlive := by rw [hKa]; cases listener.options.keep_alive <;> rfl }
  let g1 : Program := { g with
    tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows,
    options := put g.options h listener.options }
  have hG1Nm : g1.nm h = none := program.unheld h fresh
  have hBefore : ∀ c ∈ pre, BeforeOpen slotSet c :=
    fun c hc => (hPre c hc).imp id fun h2 => h2.imp (fun ⟨e, hE⟩ => ⟨_, e, .inl ⟨_, _, _, rfl⟩, hE⟩) id
  have live1 := reached.tcpLive.ran (public_tcp_add_calls add).ran
  have numbered := live1.numbered_set_options (reached.tcpLive.numbered_add_tcp table.toTcpRowsNumbered add) set
  rw [List.append_assoc] at made
  have hPreChecks := userCalls_aroundOpen_of_pre (old := g1.nm h) (new := nm) hBefore fun who taken => by
    cases hUnopened.symm.trans ((live1.ran (public_tcp_set_options_ran set)).abort_taken numbered.named made
      (fun c hc => (hBefore c hc).quiet) taken hRefSet (by rw [(hBefore _ taken).abort_at]; exact hAtLis) hSock1.named)
  have hPostAround : ∀ c ∈ userCalls (tcpHostEvents post), AroundOpen (g1.nm h) (some nm) c := by
    intro c hc
    rcases tcpGiveChangedCalls_userCalls hGiveCalls c hc with ⟨sv, rfl⟩ | ⟨sv, rfl⟩
    · exact rfl
    · trivial
  have hSplit : userCalls (tcpHostEvents (pre ++ [(.inl (.OpenPassive slotSet listener.«local».port bound, tcpNoOctets),
      .inl (.Named nm, []))] ++ post)) =
      userCalls (tcpHostEvents pre) ++ .opened (.OpenPassive slotSet listener.«local».port bound) nm ::
        userCalls (tcpHostEvents post) := by
    rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
    rfl
  have hOpens : OpensOnce (userCalls (tcpHostEvents (pre ++ [(.inl (.OpenPassive slotSet listener.«local».port bound, tcpNoOctets),
      .inl (.Named nm, []))] ++ post))) (g1.nm h) (.OpenPassive slotSet listener.«local».port bound) nm := by
    refine ⟨userCalls (tcpHostEvents pre), userCalls (tcpHostEvents post), hSplit, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h' | h'
    · exact hPreChecks.1 c h'
    · exact hPostAround c h'
  have hFreshNm : NoSetOn nm (userCalls r.tcpEvents) :=
    hFresh nm ⟨.OpenPassive slotSet listener.«local».port bound, mem_userCalls_openPassive⟩
  have hRuns : RunsWith (userCalls r'.tcpEvents) nm ((g1.opened h nm (some listener.«local»)).options h) := by
    have hOpts : (g1.opened h nm (some listener.«local»)).options h = listener.options := by simp [g1, Program.opened, put]
    rw [hOpts, hEvents, userCalls_append_tcpHostEvents, hSplit]
    have hRearrange : userCalls r.tcpEvents ++
        (userCalls (tcpHostEvents pre) ++ .opened (.OpenPassive slotSet listener.«local».port bound) nm ::
          userCalls (tcpHostEvents post)) =
        (userCalls r.tcpEvents ++ userCalls (tcpHostEvents pre) ++
          [.opened (.OpenPassive slotSet listener.«local».port bound) nm]) ++
          userCalls (tcpHostEvents post) := by simp [List.append_assoc]
    rw [hRearrange]
    exact runsWith_of_opened hGiveCalls hNewSettings
      (noSetOn_append (noSetOn_append hFreshNm hPreChecks.2) noSetOn_opened_singleton)
  exact ⟨g1.opened h nm (some listener.«local»), .inr ⟨h, rfl, fresh, notHeld,
    .OpenPassive slotSet listener.«local».port bound, nm, hOpens, listensAt_of_bound_of hPort hBound, rfl, hRuns⟩⟩

/-- `TellsTcp` for `.tcpAccept` when the listener has no row and the TCP table is full. -/
theorem tellsTcp_accept_unarmed_full_ok (program : ProgramOf o s before g r)
    (table : PublicTcpTableKept p before.sockets.tcp)
    {listener : sockets.listener.Listening} {ss' : p.Sockets}
    (hRow : listener.row = none)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err (), ss'))
    (r' : Records) (step : Step) :
    TellsTcp o s r' step [] g g (.tcpAccept listener (.Ok none) { listener with row := none }) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [hRow]
  exact nextRow_of_listenFresh_full program table add r' step

/-- `TellsTcp` for `.tcpAccept` when the listener has no row and `listen_fresh` succeeds. -/
theorem tellsTcp_accept_unarmed_listening_ok (program : ProgramOf o s before g r)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    {listener : sockets.listener.Listening} {h : sockets.TcpHandle} {ss1 : p.Sockets}
    {ts ts1 : p.TcpTable} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (hRow : listener.row = none)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok h, ss1))
    (set : sockets.tcp.TcpSockets.set_options p.tcp ss1.tcp h listener.options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp ts h listener.«local» = ok (.Ok (), ts1))
    (named : tcpAcceptCalls p.tcp p.udp before.sockets listener = ok calls)
    (hFresh : ∀ nm, (∃ c, UserCall.opened c nm ∈ userCalls (tcpHostEvents calls)) →
      NoSetOn nm (userCalls r.tcpEvents))
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) (step : Step) :
    ∃ g', TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g g'
      (.tcpAccept listener (.Ok none) { listener with row := some h }) := by
  have hFreshNamed : tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls := by
    simpa [tcpAcceptCalls, hRow] using named
  obtain ⟨g', hNext⟩ := nextRow_of_listenFresh_listening program reached table add set listen hFreshNamed hFresh r' hEvents
  exact ⟨g', rfl, rfl, by rw [hRow]; exact hNext⟩

/-- `TellsTcp` for `.tcpAccept` when the listener's row is in `LISTEN` or `SYN-RECEIVED` (`pending`). -/
theorem tellsTcp_accept_pending_ok {listener : sockets.listener.Listening} {h : sockets.TcpHandle}
    (hRow : listener.row = some h) (r' : Records) (step : Step)
    (hPending : (g.listens h).isSome → ∀ nm, g.nm h = some nm →
      ConnectionNow o s r' nm fun c log => handshakeDone c.agreed log = false) :
    TellsTcp o s r' step [] g g (.tcpAccept listener (.Ok none) listener) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [hRow]
  exact ⟨hRow, .inl ⟨rfl, rfl, hPending⟩⟩

/-- `TellsTcp` for `.tcpAccept` when a CLOSED row with nothing to hand over relistens (`relisten`). -/
theorem tellsTcp_accept_relisten_ok (program : ProgramOf o s before g r)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    {listener : sockets.listener.Listening} {h : sockets.TcpHandle}
    (minted : h.tag ≠ 0#u64) {ts : p.TcpTable}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (hRow : listener.row = some h)
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp h listener.«local» = ok (.Ok (), ts))
    (named : tcpListenCalls p.tcp before.sockets.tcp h listener.«local» = ok calls)
    (hFresh : ∀ nm, (∃ c, UserCall.opened c nm ∈ userCalls (tcpHostEvents calls)) →
      NoSetOn nm (userCalls r.tcpEvents))
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) (step : Step) :
    ∃ nm, TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g
      (g.opened h nm (some listener.«local»)) (.tcpAccept listener (.Ok none) listener) := by
  obtain ⟨nm, _, call, nm', hOpens, hLis, hG', hRuns⟩ :=
    tellsTcp_listen_ok program reached table minted listen named hFresh r' hEvents step
  have hEq : g.opened h nm' (some listener.«local») = g.opened h nm (some listener.«local») := hG'.symm
  refine ⟨nm', rfl, rfl, ?_⟩
  rw [hRow]
  exact ⟨hRow, .inr ⟨call, nm', hOpens, hLis, rfl, by rw [← hG']; exact hRuns⟩⟩

/-- `TellsTcp` for `.tcpAccept` handover (`Ok (some h)`) when `listen_fresh` finds no free TCP place. -/
theorem tellsTcp_accept_handover_full_ok (program : ProgramOf o s before g r)
    (table : PublicTcpTableKept p before.sockets.tcp)
    {listener : sockets.listener.Listening} {h : sockets.TcpHandle} {ss' : p.Sockets}
    (hRow : listener.row = some h)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err (), ss'))
    (r' : Records) (step : Step)
    (hReady : (g.listens h).isSome → ∀ nm, g.nm h = some nm →
      ConnectionNow o s r' nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true) :
    TellsTcp o s r' step [] g g (.tcpAccept listener (.Ok (some h)) { listener with row := none }) :=
  ⟨hRow, rfl, rfl, nextRow_of_listenFresh_full program table add r' step, hReady⟩

/-- `TellsTcp` for `.tcpAccept` handover (`Ok (some h)`) when `listen_fresh` opens a fresh row. -/
theorem tellsTcp_accept_handover_listening_ok (program : ProgramOf o s before g r)
    (reached : PublicReached p before m) (table : PublicTcpTableKept p before.sockets.tcp)
    {listener : sockets.listener.Listening} {h fresh : sockets.TcpHandle} {ss1 : p.Sockets}
    {ts ts1 : p.TcpTable} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (hRow : listener.row = some h)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, ss1))
    (set : sockets.tcp.TcpSockets.set_options p.tcp ss1.tcp fresh listener.options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp ts fresh listener.«local» = ok (.Ok (), ts1))
    (named : tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls)
    (hFresh : ∀ nm, (∃ c, UserCall.opened c nm ∈ userCalls (tcpHostEvents calls)) →
      NoSetOn nm (userCalls r.tcpEvents))
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) (step : Step)
    (hReady : (g.listens h).isSome → ∀ nm, g.nm h = some nm →
      ConnectionNow o s r' nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true) :
    ∃ g', TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g g'
      (.tcpAccept listener (.Ok (some h)) { listener with row := some fresh }) := by
  obtain ⟨g', hNext⟩ := nextRow_of_listenFresh_listening program reached table add set listen named hFresh r' hEvents
  exact ⟨g', hRow, rfl, rfl, hNext, hReady⟩

#print axioms tellsTcp_listen_ok
#print axioms tellsTcp_connect_ok
#print axioms tellsTcp_accept_unarmed_full_ok
#print axioms tellsTcp_accept_unarmed_listening_ok
#print axioms tellsTcp_accept_pending_ok
#print axioms tellsTcp_accept_relisten_ok
#print axioms tellsTcp_accept_handover_full_ok
#print axioms tellsTcp_accept_handover_listening_ok

end StackAccept

import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.Live
import StackProofs.Effect.AddTcp
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.TcpFits
import StackProofs.Top.Accept.TcpRowsFilled
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRuns
import StackProofs.Top.Glue.PollPublicNetListenerCases
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicNetOwnedTcpRefusal
import StackProofs.Top.Glue.PollTcpPlaceSizes
import TcpLayer.Top.Calls.NamesLeftNew

/-! # Wrong opens, accepts and closes do not meet the statement

* `ownOptions`: `listen` listens with the default options, whatever it is given.
* `ownDial`: `connect` gives a stream that has other options than those asked for, where there is one.
* `alwaysCloses`: `close` answers Ok for a stream and gives up no row.
* `deafAccept`: `accept` says that no connection has come, whatever sockets the listener has.
* `noRow`: `listen` says that no row is free, when one is.
* `oneWaits`: `listen` opens one socket, however many clients are to wait.
* `elsewhere`: `listen` listens on port 1, whatever port is named.
* `keepsRow`: `listen` refuses port 0 and keeps a row it took.
* `owesReset`: a refused `listen` leaves a reset to send behind a free row.
* `takesAny`: `connect` takes buffers that no socket can have for the default ones.
* `noSyn`: `connect` answers Ok with a handle, and opens nothing.
* `misnamed`: `connect` says `Unaddressable` where a hop limit of 0 is the reason.
* `zeroPort`: `connect` answers Ok to a local port of 0.
* `noBind`: `bind_udp` answers Ok with a handle, and binds nothing.
* `misnamedBind`: `bind_udp` says `Unaddressable` where a hop limit of 0 is the reason.
* `zeroPortBind`: `bind_udp` answers Ok to a port of 0.

`open_calls_real_use` is a network the constructors make, with a free row, on which a listen on port 80 and a connect are
taken. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackGlue.Poll.TcpLoopback NetCalls StackEffect
open StackAccept (handleRow_val SameOptions TcpMisfit newTcpOptions newUdpOptions)

set_option autoImplicit false

namespace NetAccept

def ownOptions : OpenCalls :=
  { nativeOpens with
    listen := fun p _ into n at_ backlog buffers _ => nativeOpens.listen p into n at_ backlog buffers newTcpOptions }
/-- A stream of a network that reads back other options than `asked`. -/
def ReadsOther {p : PublicProfile} (asked : TcpOptions) (found : TcpStream × NetOf p) : Prop :=
  ∃ read, sockets.tcp.TcpSockets.options p.tcp found.2.sockets.tcp found.1.h = ok (.Ok read) ∧ ¬ SameOptions asked read
open Classical in
noncomputable def ownDial : OpenCalls :=
  { nativeOpens with
    connect := fun p _ _ toRemote toLocal n remote from_ buffers options =>
      if other : ∃ found : TcpStream × NetOf p, ReadsOther options found then ok (.Ok other.choose.1, other.choose.2)
      else nativeOpens.connect p toRemote toLocal n remote from_ buffers options }
def alwaysCloses : OpenCalls := { nativeOpens with closeStream := fun _ n _ => ok (.Ok (), n) }
def deafAccept : OpenCalls := { nativeOpens with accept := fun _ n listener => ok (.Ok none, n, listener) }
def noRow : OpenCalls :=
  { nativeOpens with listen := fun _ _ into n at_ _ _ _ => do let _ ← into.into at_; ok (.Err .Full, n) }
def oneWaits : OpenCalls :=
  { nativeOpens with
    listen := fun p _ into n at_ backlog buffers options =>
      nativeOpens.listen p into n at_ (if backlog = 0#usize then 0#usize else 1#usize) buffers options }
def elsewhere : OpenCalls :=
  { nativeOpens with
    listen := fun p _ into n at_ backlog buffers options =>
      nativeOpens.listen p ⟨fun at_ => do let named ← into.into at_; ok { named with port := 1#u16 }⟩ n at_ backlog
        buffers options }
def keepsRow : OpenCalls :=
  { nativeOpens with
    listen := fun p _ into n at_ backlog buffers options => do
      let named ← into.into at_
      if named.port = 0#u16 then do
        let (added, ss) ← sockets.SocketSet.add_tcp p.tcp p.udp n.sockets buffers
        match added with
        | .Err _ => ok (.Err .Full, withSockets n ss)
        | .Ok _ => ok (.Err .Unaddressable, withSockets n ss)
      else nativeOpens.listen p into n at_ backlog buffers options }
/-- `n` with another count of resets that wait in the TCP layer. -/
def withOwed {p : PublicProfile} (n : NetOf p) (count : Usize) : NetOf p :=
  withSockets n { n.sockets with tcp := { n.sockets.tcp with host := { n.sockets.tcp.host with owed_len := count } } }
def owesReset : OpenCalls :=
  { nativeOpens with
    listen := fun p _ into n at_ backlog buffers options => do
      let (answer, left) ← nativeOpens.listen p into n at_ backlog buffers options
      match answer with
      | .Ok listener => ok (.Ok listener, left)
      | .Err e => ok (.Err e, withOwed left (if n.sockets.tcp.host.owed_len = 0#usize then 1#usize else 0#usize)) }
def takesAny : OpenCalls :=
  { nativeOpens with
    connect := fun p _ _ toRemote toLocal n remote from_ buffers options => do
      let fits ← sockets.layout.tcp_fits buffers
      let usual ← sockets.layout.TcpBuffers.new
      nativeOpens.connect p toRemote toLocal n remote from_ (if fits then buffers else usual) options }
def noSyn : OpenCalls :=
  { nativeOpens with
    connect := fun _ _ _ toRemote toLocal n remote from_ _ _ => do
      let _ ← toRemote.into remote
      let _ ← toLocal.into from_
      ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n) }
def misnamed : OpenCalls :=
  { nativeOpens with
    connect := fun p _ _ toRemote toLocal n remote from_ buffers options =>
      if options.hop_limit = some 0#u8 then ok (.Err .Unaddressable, n)
      else nativeOpens.connect p toRemote toLocal n remote from_ buffers options }
def zeroPort : OpenCalls :=
  { nativeOpens with
    connect := fun p _ _ toRemote toLocal n remote from_ buffers options => do
      let named ← toLocal.into from_
      match forStack named with
      | none => ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n)
      | some _ => nativeOpens.connect p toRemote toLocal n remote from_ buffers options }
def noBind : OpenCalls :=
  { nativeOpens with
    bindUdp := fun _ _ into n at_ _ _ => do
      let _ ← into.into at_
      ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n) }
def misnamedBind : OpenCalls :=
  { nativeOpens with
    bindUdp := fun p _ into n at_ buffers options =>
      if options.hop_limit = some 0#u8 then ok (.Err .Unaddressable, n)
      else nativeOpens.bindUdp p into n at_ buffers options }
def zeroPortBind : OpenCalls :=
  { nativeOpens with
    bindUdp := fun p _ into n at_ buffers options => do
      let named ← into.into at_
      match forStack named with
      | none => ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n)
      | some _ => nativeOpens.bindUdp p into n at_ buffers options }

/-! ## A real network -/

private abbrev Lo := Net
private def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8
private def six : Slice U8 := Slice.from (List.replicate 6 0#u8) (by scalar_tac)

/-- What a program names as it is. -/
private def asIs {T : Type} : core.convert.Into T T := ⟨ok⟩

private def port (n : U16) : ListenEnd := { address := none, port := n }
private def from_ (n : U16) : LocalEnd := { address := none, port := .Number n }
private def remote : RemoteEnd := { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 }
private def udpBuffers : UdpBuffers := ⟨4#usize, 1500#usize⟩

/-- The network of the run, once its interface has its addresses. -/
theorem reached_on_address {i : Lo.Iface} {ss : Lo.Sockets} (start : PublicNetStart Lo (rest i ss))
    (run : Opening 80#u16 1024#u16 i ss) : Reached (p := Lo) { iface := { core := run.iface1 }, sockets := run.told } :=
  ⟨_, _, ⟨start⟩, ⟨.cons (.setIpAddrs bareIpLoopbackCidrs true run.iface1 run.told run.setIpAddrs) (.nil _)⟩⟩

/-- The host has a name left for a connection. -/
private abbrev Names (n : NetOf Lo) : Prop :=
  fictionet_layer_tcp.stream.Tcp.names_left Lo.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok true

/-- A network the constructors make, with a name left, and the row its first `add_tcp` gives. -/
private theorem some_net : ∃ (n : NetOf Lo) (h : sockets.TcpHandle) (added : Lo.Sockets), Reached n ∧ Names n ∧
    sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets loopbackTcpBuffers = ok (.Ok h, added) := by
  obtain ⟨i, ss, start, run, _⟩ := tcp_loopback_rearmed_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ 1#u32 zeros 80#u16 1024#u16
    (by decide) (by decide) (by decide) six six (by decide) (by decide)
  obtain ⟨added, add⟩ := run.adds
  have left := TcpTop.new_names_left start.tcpNew start.installed
  rw [← (socket_set_new_fields start.socketsNew).tcpHostEq] at left
  exact ⟨{ iface := { core := i }, sockets := ss }, run.server, added, ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩, left, add⟩

/-- A row that `add_tcp` takes was a free one. -/
theorem taken {n : NetOf Lo} {h : sockets.TcpHandle} {added : Lo.Sockets} (reached : Reached n)
    (add : sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets loopbackTcpBuffers = ok (.Ok h, added)) :
    ∃ entries final old generation, TcpRowTaken Lo.tcp n.sockets.tcp added.tcp h entries final old generation ∧
      TcpRowSuits Lo.tcp n.sockets.tcp ⟨loopbackTcpBuffers.receive_bytes, loopbackTcpBuffers.send_bytes⟩
        (UScalar.cast .Usize h.row) := by
  obtain ⟨_, _, looked, -, entries, final, old, generation, row⟩ :=
    add_tcp_taken Lo.storage.tcpLayer Lo.storage.tcpMemory Lo.storage.tcpEntries reached.tcp_sized add
  generalize is : some (UScalar.cast .Usize h.row : Usize) = found at looked
  cases looked with
  | kept _ looked =>
    subst is
    obtain ⟨_, _, counted, read, -⟩ := reached.tcp_sized
    obtain ⟨_, again, suits⟩ := tcpSockets_free_row_spec Lo.storage.tcpLayer ((tcpSockets_rows_eq _).trans counted) read
      ⟨loopbackTcpBuffers.receive_bytes, loopbackTcpBuffers.send_bytes⟩
    cases Library.ok_inj (looked.symm.trans again)
    exact ⟨entries, final, old, generation, row, suits.toTcpRowSuits⟩
  | full gives | free gives | made gives => cases Library.ok_inj gives

/-- So a socket with these buffers could have it. -/
theorem suited {n : NetOf Lo} {h : sockets.TcpHandle} {added : Lo.Sockets} (reached : Reached n)
    (add : sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets loopbackTcpBuffers = ok (.Ok h, added)) :
    TcpSuits n loopbackTcpBuffers h.row.val := by
  obtain ⟨entries, _, old, generation, row, suits⟩ := taken reached add
  obtain ⟨_, _, live, kept⟩ := reached.live
  obtain ⟨_, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨_, slot⟩ := kept.tcp.seated.row entries row.read _ old row.was
  obtain ⟨_, held, receive, send, -⟩ := suits.holds
  cases Library.ok_inj ((live.tcp_place_sizes kept.tcp.seated row.read row.was).1.symm.trans held)
  rw [← handleRow_val]
  refine ⟨entries, old, row.read, (slice_getElem?_eq_val _ _).symm.trans row.was, row.free, ?_,
    StackAccept.public_net_tcp_rows_filled start calls rfl _ _ slot, receive, send⟩
  have grown := row.grown
  have bound : generation.val < 2 ^ 32 := generation.hBounds
  show old.generation.val < core.num.U32.MAX.val
  rw [show core.num.U32.MAX.val = 2 ^ 32 - 1 from rfl]
  omega

private theorem room {n : NetOf Lo} {h : sockets.TcpHandle} {added : Lo.Sockets} (reached : Reached n)
    (add : sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets loopbackTcpBuffers = ok (.Ok h, added)) :
    TcpRoom n loopbackTcpBuffers 1 :=
  ⟨[_], List.nodup_singleton _, rfl, fun _ here => List.mem_singleton.mp here ▸ suited reached add⟩

/-- On such a network `listen` for one client is taken, and the listener has what it was given. -/
private theorem one_listens {n left : NetOf Lo} {h : sockets.TcpHandle} {added : Lo.Sockets} {T : Type}
    {into : core.convert.Into T ListenEnd} {from_ : T} {at_ : ListenEnd}
    {options : TcpOptions} {answer : SocketAnswer TcpListener ListenError} (names : Names n)
    (asked : into.into from_ = ok at_)
    (add : sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets loopbackTcpBuffers = ok (.Ok h, added)) (some_ : at_.port ≠ 0#u16)
    (hop : options.hop_limit ≠ some 0#u8)
    (ran : nativeOpens.listen Lo into n from_ 1#usize loopbackTcpBuffers options = ok (answer, left)) :
    ∃ first last, answer = .Ok { listening := ⟨first, last, 1#usize, 1#usize, at_, loopbackTcpBuffers, options⟩ } := by
  -- The one socket is there: nothing refuses it.
  have one {ss' : Lo.Sockets} (fresh : ListenFreshRun Lo.tcp Lo.udp n.sockets
      ⟨none, none, 0#usize, 1#usize, at_, loopbackTcpBuffers, options⟩ none ss') : False := by
    cases fresh with
    | noName none_ => cases Library.ok_inj (names.symm.trans none_)
    | full _ refused => cases Library.ok_inj (add.symm.trans refused)
  have fills {ss' : Lo.Sockets} {listener : sockets.listener.Listening} (fill : FillRun Lo.tcp Lo.udp n.sockets
      ⟨none, none, 0#usize, 1#usize, at_, loopbackTcpBuffers, options⟩ ss' listener) :
      ∃ first last, listener = ⟨first, last, 1#usize, 1#usize, at_, loopbackTcpBuffers, options⟩ := by
    cases fill with
    | whole enough => exact absurd (show 0#usize < 1#usize by decide) enough
    | refused _ fresh => exact (one fresh).elim
    | @socket _ _ _ _ _ _ _ held _ _ _ is more =>
      obtain rfl : held = 1#usize := UScalar.eq_of_val_eq is
      cases more with
      | whole => exact ⟨_, _, rfl⟩
      | refused short | socket short => exact absurd short (lt_irrefl _)
  obtain ⟨_, is, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj (asked.symm.trans is)
  obtain ⟨⟨said, _⟩, listen, ran⟩ := Library.bind_ok_inv ran
  cases listen_run listen with
  | invalid bad =>
    rcases bad with zero | misfit | zero
    · cases zero
    · obtain ⟨_, fits, whether⟩ := StackAccept.tcp_fits_spec loopbackTcpBuffers
      cases Library.ok_inj (misfit.symm.trans fits)
      exact nomatch whether.mpr (by unfold TcpMisfit loopbackTcpBuffers; scalar_tac)
    · exact (hop zero).elim
  | port _ _ _ zero => exact (some_ zero).elim
  | opened _ _ _ _ fill =>
    obtain ⟨_, _, rfl⟩ := fills fill
    cases (Library.ok_pair_inj ran).1
    exact ⟨_, _, rfl⟩
  | full _ _ _ _ fill short =>
    obtain ⟨_, _, rfl⟩ := fills fill
    exact absurd short (lt_irrefl _)

/-- No row was used and is free again where nothing changed. -/
private theorem not_freed {p : PublicProfile} {n : NetOf p} : ¬ TcpFreed n n := by
  rintro ⟨⟨before, after, r, _, new, read, left, -, rfl, now, -, -, more, -⟩, -⟩
  cases Library.ok_inj (read.symm.trans left)
  rw [now] at more
  exact absurd more (Nat.ne_of_lt (Nat.lt_succ_self _))

/-- Of any table there is a handle that names no socket. -/
private theorem some_stray (table : Lo.TcpTable) : ∃ stray : TcpStream,
    sockets.tcp.TcpSockets.row_of Lo.tcp table stray.h = ok (.Err ()) := by
  by_cases one_ : ∃ e, table.entries.slice[UScalar.cast .Usize 0#u32]? = some e ∧ e.tag = 1#u64
  · obtain ⟨e, at_, tag⟩ := one_
    refine ⟨{ h := { tag := 2#u64, row := 0#u32 } },
      tcpSockets_row_of_err_of_ne (es := table.entries.slice) rfl fun other here => ?_⟩
    obtain rfl := Option.some.inj (at_.symm.trans here)
    rw [tag]
    decide
  · exact ⟨{ h := { tag := 1#u64, row := 0#u32 } },
      tcpSockets_row_of_err_of_ne (es := table.entries.slice) rfl fun e here same => one_ ⟨e, here, same⟩⟩

/-- A step that answers `a` hands it on. -/
private theorem next {α β : Type} {a : α} {f : α → Result β} {b : Result β} (same : f a = b) : Std.bind (ok a) f = b := by
  rw [Std.bind_ok, same]

/-! ## The wrong ones -/

theorem ownOptions_refuted : ¬ OpenCallsMeet ownOptions := by
  intro meets
  obtain ⟨n, _, _, reached, names, add⟩ := some_net
  let asked : TcpOptions := { newTcpOptions with nagle_enabled := false }
  obtain ⟨⟨_, _⟩, ran⟩ := meets.2.1.listenReturns (into := asIs) (at_ := port 80#u16) (backlog := 1#usize)
    (buffers := loopbackTcpBuffers) (options := asked) reached rfl
  obtain ⟨_, _, rfl⟩ := one_listens (options := newTcpOptions) names rfl add (by decide) nofun ran
  obtain ⟨_, _, _, _, _, given, _⟩ := meets.2.1.listens reached rfl ran
  exact nomatch (congrArg sockets.tcp.TcpOptions.nagle_enabled given : true = false)

theorem ownDial_refuted : ¬ OpenCallsMeet ownDial := by
  intro meets
  obtain ⟨n, h, added, reached, _, add⟩ := some_net
  obtain ⟨_, live⟩ := reached.live
  obtain ⟨tag, _, _, left, now⟩ := add_tcp_named Lo.storage.tcpEntries add
  obtain ⟨read, reads⟩ : ∃ read, sockets.tcp.TcpSockets.options Lo.tcp added.tcp h = ok (.Ok read) := by
    obtain ⟨answer, reads⟩ := (live.step (.addTcp _ _ _ add)).returns (.tcpOptions h tag) rfl trivial
    replace reads : sockets.tcp.TcpSockets.options Lo.tcp added.tcp h = ok answer := reads
    cases answer with
    | Ok read => exact ⟨read, reads⟩
    | Err _ =>
      rw [sockets.tcp.TcpSockets.options, tcpSockets_row_of_ok_iff.mpr ⟨_, _, left, rfl, now, rfl⟩, Std.bind_ok] at reads
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at reads
      obtain ⟨_, -, reads⟩ := Library.bind_ok_inv reads
      obtain ⟨_, -, reads⟩ := Library.bind_ok_inv reads
      cases Library.ok_inj reads
  let asked : TcpOptions := { newTcpOptions with nagle_enabled := !read.nagle_enabled }
  have other : ∃ found : TcpStream × NetOf Lo, ReadsOther asked found :=
    ⟨({ h }, withSockets n added), read, reads, fun same => by simpa [asked] using same.nagle⟩
  obtain ⟨_, _, _, _, _, _, _, ⟨_, reads, same⟩, _⟩ := meets.2.1.connects (toRemote := asIs) (toLocal := asIs)
    (to_ := remote) (from_ := from_ 1024#u16) (buffers := loopbackTcpBuffers) (options := asked) reached rfl rfl (dite_eq_left other)
  obtain ⟨_, reads', differ⟩ := other.choose_spec
  cases Library.ok_inj (reads.symm.trans reads')
  exact differ same

theorem alwaysCloses_refuted : ¬ OpenCallsMeet alwaysCloses := by
  intro meets
  obtain ⟨n, _⟩ := some_net
  obtain ⟨stray, unknown⟩ := some_stray n.sockets.tcp
  have run := meets.1.closeStream Lo n stray
  rw [ends, socketSet_release_tcp_invalid_handle unknown, Std.bind_ok] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem deafAccept_refuted : ¬ OpenCallsMeet deafAccept := by
  intro meets
  obtain ⟨n, _⟩ := some_net
  obtain ⟨stray, unknown⟩ := some_stray n.sockets.tcp
  let listener : TcpListener :=
    { listening := ⟨some stray.h, some stray.h, 1#usize, 1#usize, ⟨none, 80#u16⟩, loopbackTcpBuffers, newTcpOptions⟩ }
  obtain ⟨⟨answer, _, _⟩, accept, said⟩ := Library.bind_ok_inv (meets.1.accept Lo n listener).symm
  replace said := (Library.ok_pair_inj said).1
  have silent {ss' : Lo.Sockets} (made : MadeRun Lo.tcp Lo.udp ⟨none, 80#u16⟩ n.sockets none (some stray.h) 1#usize false
      (.Ok none) ss') : False := by
    generalize is : (core.result.Result.Ok none : core.result.Result _ sockets.listener.AcceptError) = found at made
    cases made with
    | end_ over => rcases over with over | over <;> cases over
    | stale | made => cases is
    | waits _ stands | again _ stands => cases Library.ok_inj (unknown.symm.trans stands.row)
  cases accept_run accept with
  | refused | client => cases said
  | none made => exact silent made

theorem noRow_refuted : ¬ OpenCallsMeet noRow := by
  intro meets
  obtain ⟨n, _, _, reached, names, add⟩ := some_net
  rcases ((meets.2.2.listen (into := asIs) (at_ := port 80#u16) (backlog := 1#usize) (buffers := loopbackTcpBuffers)
    (options := newTcpOptions) (left := n) reached (next rfl)).2 rfl).2 with none_ | none_
  · exact none_ (room reached add)
  · cases Library.ok_inj (names.symm.trans none_)

theorem oneWaits_refuted : ¬ OpenCallsMeet oneWaits := by
  intro meets
  obtain ⟨n, _, _, reached, names, add⟩ := some_net
  obtain ⟨⟨_, _⟩, ran⟩ := meets.2.1.listenReturns (into := asIs) (at_ := port 80#u16) (backlog := 2#usize)
    (buffers := loopbackTcpBuffers) (options := newTcpOptions) reached rfl
  obtain ⟨_, _, rfl⟩ := one_listens (options := newTcpOptions) names rfl add (by decide) nofun ran
  obtain ⟨_, _, _, _, _, _, _, all, count, _⟩ := meets.2.1.listens reached rfl ran
  cases all.2.1.trans count

theorem elsewhere_refuted : ¬ OpenCallsMeet elsewhere := by
  intro meets
  obtain ⟨n, _, _, reached, names, add⟩ := some_net
  obtain ⟨⟨_, _⟩, ran⟩ := meets.2.1.listenReturns (into := asIs) (at_ := port 80#u16) (backlog := 1#usize)
    (buffers := loopbackTcpBuffers) (options := newTcpOptions) reached rfl
  obtain ⟨_, _, rfl⟩ := one_listens (at_ := port 1#u16) (options := newTcpOptions) names (next rfl) add (by decide) nofun ran
  obtain ⟨_, _, _, same, _⟩ := meets.2.1.listens reached rfl ran
  exact nomatch (congrArg (·.port.val) same : 1 = 80)

theorem keepsRow_refuted : ¬ OpenCallsMeet keepsRow := by
  intro meets
  obtain ⟨n, h, added, reached, _, add⟩ := some_net
  have ran : keepsRow.listen Lo asIs n (port 0#u16) 1#usize loopbackTcpBuffers newTcpOptions =
      ok (.Err .Unaddressable, withSockets n added) := by
    show Std.bind (ok (port 0#u16)) _ = _
    rw [Std.bind_ok, ite_eq_left (show (port 0#u16).port = 0#u16 from rfl), add]
    exact next rfl
  have same : added.tcp = n.sockets.tcp := congrArg (·.sockets.tcp) ((meets.2.2.listen reached ran).1 nofun)
  obtain ⟨_, _, _, _, row, -⟩ := taken reached add
  have more := row.counted
  rw [same] at more
  exact absurd more (Nat.ne_of_lt (Nat.lt_succ_self _))

theorem owesReset_refuted : ¬ OpenCallsMeet owesReset := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨⟨answer, left⟩, ran⟩ := meets.2.1.listenReturns (into := asIs) (at_ := port 0#u16) (backlog := 1#usize)
    (buffers := loopbackTcpBuffers) (options := newTcpOptions) reached rfl
  cases answer with
  | Ok _ => exact (meets.2.1.listens reached rfl ran).1 rfl
  | Err e =>
    have kept := (meets.2.2.listen reached ran).1 fun full => by
      subst full
      exact (meets.2.1.listenRefuses reached rfl ran).2 rfl
    obtain ⟨⟨answer, _⟩, _, told⟩ := Library.bind_ok_inv ran
    cases answer with
    | Ok => cases (Library.ok_pair_inj told).1
    | Err =>
      have same := congrArg (·.sockets.tcp.host.owed_len) ((Library.ok_pair_inj told).2.trans kept)
      simp only [withOwed, withSockets] at same
      split at same
      · rename_i zero; rw [zero] at same; cases same
      · rename_i some_; exact some_ same.symm

theorem takesAny_refuted : ¬ OpenCallsMeet takesAny := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  let huge : TcpBuffers := ⟨core.num.Usize.MAX, core.num.Usize.MAX, 8#usize⟩
  obtain ⟨usual, new⟩ : ∃ usual, sockets.layout.TcpBuffers.new = ok usual := ⟨_, rfl⟩
  have misfit : TcpMisfit huge := .inl (by simp only [huge]; scalar_tac)
  have fit : ¬ TcpMisfit usual := by cases Library.ok_inj new; unfold TcpMisfit; scalar_tac
  have same : takesAny.connect Lo asIs asIs n remote (from_ 0#u16) huge newTcpOptions =
      takesAny.connect Lo asIs asIs n remote (from_ 0#u16) usual newTcpOptions := by
    obtain ⟨fits, wide, whether⟩ := StackAccept.tcp_fits_spec huge
    obtain rfl : fits = false := Bool.eq_false_of_not_eq_true fun yes => whether.mp yes misfit
    obtain ⟨_, small, -⟩ := StackAccept.tcp_fits_spec usual
    simp only [takesAny, wide, small, new, Std.bind_ok, ite_self, Bool.false_eq_true, ite_false]
  obtain ⟨_, _, ran, _⟩ := meets.2.1.connectNoPort (toRemote := asIs) (toLocal := asIs) (options := newTcpOptions)
    (buffers := huge) (to_ := remote) (from_ := from_ 0#u16) reached rfl rfl rfl
  obtain rfl := (meets.2.1.connectRefuses reached ran).2.2 misfit
  obtain rfl := (meets.2.2.connect reached ran).1 misfit
  exact not_freed ((meets.2.2.connect reached (same.symm.trans ran)).2.1 fit nofun)

theorem noSyn_refuted : ¬ OpenCallsMeet noSyn := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, _, _, _, unknown, _, _, _, _, known, _⟩ := meets.2.1.connects (toRemote := asIs) (toLocal := asIs)
    (left := n) (to_ := remote) (from_ := from_ 1024#u16) (buffers := loopbackTcpBuffers) (options := newTcpOptions) reached rfl rfl
    (next (next rfl))
  cases Library.ok_inj (unknown.symm.trans known)

theorem misnamed_refuted : ¬ OpenCallsMeet misnamed := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  have wrong : misnamed.connect Lo asIs asIs n remote (from_ 1024#u16) loopbackTcpBuffers
      { newTcpOptions with hop_limit := some 0#u8 } = ok (.Err .Unaddressable, n) := rfl
  rcases (meets.2.1.connectRefuses reached wrong).2.1 rfl with same | same <;> cases same

theorem zeroPort_refuted : ¬ OpenCallsMeet zeroPort := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, _, run, _⟩ := meets.2.1.connectNoPort (toRemote := asIs) (toLocal := asIs) (options := newTcpOptions)
    (buffers := loopbackTcpBuffers) (to_ := remote) (from_ := from_ 0#u16) reached rfl rfl rfl
  simp [zeroPort, asIs, from_, forStack] at run

theorem noBind_refuted : ¬ OpenCallsMeet noBind := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, _, unknown, _, _, _, _, known, _⟩ := meets.2.1.binds (into := asIs) (at_ := from_ 53#u16)
    (buffers := udpBuffers) (options := newUdpOptions) (left := n) reached (.inl rfl) rfl (next rfl)
  cases Library.ok_inj (unknown.symm.trans known)

theorem misnamedBind_refuted : ¬ OpenCallsMeet misnamedBind := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  have wrong : misnamedBind.bindUdp Lo asIs n (from_ 53#u16) udpBuffers { newUdpOptions with hop_limit := some 0#u8 } =
    ok (.Err .Unaddressable, n) := rfl
  rcases (meets.2.1.bindRefuses reached (.inl rfl) wrong).2.1 rfl with same | same <;> cases same

theorem zeroPortBind_refuted : ¬ OpenCallsMeet zeroPortBind := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, _, run, _⟩ := meets.2.1.bindNoPort (into := asIs) (at_ := from_ 0#u16) (buffers := udpBuffers)
    (options := newUdpOptions) reached (.inl rfl) rfl rfl
  simp [zeroPortBind, asIs, from_, forStack] at run

/-- A real use: a network the constructors make, with a free row and a program that names port 80. Its stack
takes a listen on that port and a connect to it. The native run beside this file makes the calls of `net`. -/
theorem open_calls_real_use : ∃ (n : NetOf Lo) (server client : sockets.TcpHandle) (first both : Lo.Sockets)
    (listening connecting : Lo.TcpTable) (i : Lo.Iface), Reached n ∧ TcpRoom n loopbackTcpBuffers 1 ∧
      (asIs : core.convert.Into ListenEnd ListenEnd).into (port 80#u16) = ok (port 80#u16) ∧
      sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets loopbackTcpBuffers = ok (.Ok server, first) ∧
      sockets.SocketSet.add_tcp Lo.tcp Lo.udp first loopbackTcpBuffers = ok (.Ok client, both) ∧
      sockets.tcp_calls.TcpSockets.listen Lo.tcp both.tcp server (port 80#u16) = ok (.Ok (), listening) ∧
      sockets.tcp_calls.TcpSockets.connect Lo.tcp Lo.link.mem Lo.ip.mem listening client i ⟨.V4 home, 80#u16⟩ ⟨some (.V4 home), 1024#u16⟩ =
        ok (.Ok (), connecting, i) := by
  obtain ⟨i, ss, start, run, _⟩ := tcp_loopback_rearmed_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ 1#u32 zeros 80#u16 1024#u16
    (by decide) (by decide) (by decide) six six (by decide) (by decide)
  exact ⟨_, _, _, _, _, _, _, _, reached_on_address start run, room (reached_on_address start run) run.addServer, rfl,
    run.addServer, run.addClient, run.listen, run.connect⟩

#print axioms ownOptions_refuted
#print axioms alwaysCloses_refuted
#print axioms deafAccept_refuted
#print axioms noRow_refuted
#print axioms elsewhere_refuted
#print axioms keepsRow_refuted
#print axioms owesReset_refuted
#print axioms noSyn_refuted
#print axioms misnamed_refuted
#print axioms zeroPort_refuted
#print axioms noBind_refuted
#print axioms misnamedBind_refuted
#print axioms zeroPortBind_refuted
#print axioms open_calls_real_use

end NetAccept

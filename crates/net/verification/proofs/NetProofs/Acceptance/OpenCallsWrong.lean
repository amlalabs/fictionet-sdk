import NetProofs.Acceptance.OpenCalls
import NetProofs.Top.Calls.Listen
import NetProofs.Top.ListenAnswers
import NetProofs.Top.OpenAnswers
import NetProofs.Top.OpenFull
import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRuns
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicNetOwnedTcpRefusal
import TcpLayer.Top.Calls.NamesLeftNew

/-! # Wrong opens, accepts and closes do not meet the statement

* `ownOptions`: `listen_with` listens with the default options, whatever it is given.
* `alwaysCloses`: `close` answers Ok for a stream and gives up no row.
* `deafAccept`: `accept` says that no connection has come, whatever row the listener has.
* `noRow`: `listen_with` says that no row is free, when one is.
* `elsewhere`: `listen_with` listens on port 1, whatever port is named.
* `keepsRow`: `listen_with` refuses port 0 and keeps the row it took.
* `owesReset`: a refused `listen_with` leaves a reset to send behind the free row.
* `noSyn`: `connect_with` answers Ok with a handle, and opens nothing.
* `misnamed`: `connect_with` says `Unaddressable` where a hop limit of 0 is the reason.
* `zeroPort`: `connect_with` answers Ok to a local port of 0.
* `noBind`: `bind_udp_with` answers Ok with a handle, and binds nothing.
* `misnamedBind`: `bind_udp_with` says `Unaddressable` where a hop limit of 0 is the reason.
* `zeroPortBind`: `bind_udp_with` answers Ok to a port of 0.

`open_calls_real_use` is a network the constructors make, with a free row, on which a listen on port 80 and a connect are
taken. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackGlue.Poll.TcpLoopback NetCalls StackEffect
open StackAccept (newTcpOptions newUdpOptions)

set_option autoImplicit false

namespace NetAccept

def ownOptions : OpenCalls :=
  { nativeOpens with listenWith := fun p _ into n at_ _ => nativeOpens.listenWith p into n at_ newTcpOptions }
def alwaysCloses : OpenCalls := { nativeOpens with closeStream := fun _ n _ => ok (.Ok (), n) }
def deafAccept : OpenCalls := { nativeOpens with accept := fun _ n listener => ok (.Ok none, n, listener) }
def noRow : OpenCalls :=
  { nativeOpens with listenWith := fun _ _ into n at_ _ => do let _ ← into.into at_; ok (.Err .Full, n) }
def elsewhere : OpenCalls :=
  { nativeOpens with
    listenWith := fun p _ into n at_ options =>
      nativeOpens.listenWith p ⟨fun at_ => do let named ← into.into at_; ok { named with port := 1#u16 }⟩ n at_ options }
def keepsRow : OpenCalls :=
  { nativeOpens with
    listenWith := fun p _ into n at_ options => do
      let named ← into.into at_
      if named.port = 0#u16 then do
        let (added, ss) ← sockets.SocketSet.add_tcp p.tcp p.udp n.sockets
        match added with
        | .Err _ => ok (.Err .Full, withSockets n ss)
        | .Ok _ => ok (.Err .Unaddressable, withSockets n ss)
      else nativeOpens.listenWith p into n at_ options }
/-- `n` with another count of resets that wait in the TCP layer. -/
def withOwed {p : PublicProfile} (n : NetOf p) (count : Usize) : NetOf p :=
  withSockets n { n.sockets with tcp := { n.sockets.tcp with host := { n.sockets.tcp.host with owed_len := count } } }
def owesReset : OpenCalls :=
  { nativeOpens with
    listenWith := fun p _ into n at_ options => do
      let (answer, left) ← nativeOpens.listenWith p into n at_ options
      match answer with
      | .Ok listener => ok (.Ok listener, left)
      | .Err e => ok (.Err e, withOwed left (if n.sockets.tcp.host.owed_len = 0#usize then 1#usize else 0#usize)) }
def noSyn : OpenCalls :=
  { nativeOpens with
    connectWith := fun _ _ _ toRemote toLocal n remote from_ _ => do
      let _ ← toRemote.into remote
      let _ ← toLocal.into from_
      ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n) }
def misnamed : OpenCalls :=
  { nativeOpens with
    connectWith := fun p _ _ toRemote toLocal n remote from_ options =>
      if options.hop_limit = some 0#u8 then ok (.Err .Unaddressable, n)
      else nativeOpens.connectWith p toRemote toLocal n remote from_ options }
def zeroPort : OpenCalls :=
  { nativeOpens with
    connectWith := fun p _ _ toRemote toLocal n remote from_ options => do
      let named ← toLocal.into from_
      match forStack named with
      | none => ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n)
      | some _ => nativeOpens.connectWith p toRemote toLocal n remote from_ options }
def noBind : OpenCalls :=
  { nativeOpens with
    bindUdpWith := fun _ _ into n at_ _ => do
      let _ ← into.into at_
      ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n) }
def misnamedBind : OpenCalls :=
  { nativeOpens with
    bindUdpWith := fun p _ into n at_ options =>
      if options.hop_limit = some 0#u8 then ok (.Err .Unaddressable, n)
      else nativeOpens.bindUdpWith p into n at_ options }
def zeroPortBind : OpenCalls :=
  { nativeOpens with
    bindUdpWith := fun p _ into n at_ options => do
      let named ← into.into at_
      match forStack named with
      | none => ok (.Ok { h := { tag := 1#u64, row := 0#u32 } }, n)
      | some _ => nativeOpens.bindUdpWith p into n at_ options }

/-! ## A real network -/

private abbrev Lo := Net
private def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8
private def six : Slice U8 := Slice.from (List.replicate 6 0#u8) (by scalar_tac)

/-- What a program names as it is. -/
private def asIs {T : Type} : core.convert.Into T T := ⟨ok⟩

private def port (n : U16) : ListenEnd := { address := none, port := n }
private def from_ (n : U16) : LocalEnd := { address := none, port := .Number n }

/-- The network of the run, once its interface has its addresses. -/
private theorem addressed {i : Lo.Iface} {ss : Lo.Sockets} (start : PublicNetStart Lo (rest i ss))
    (run : Opening 80#u16 1024#u16 i ss) : Reached (p := Lo) { iface := { core := run.iface1 }, sockets := run.told } :=
  ⟨_, _, ⟨start⟩, ⟨.cons (.setIpAddrs bareIpLoopbackCidrs true run.iface1 run.told run.setIpAddrs) (.nil _)⟩⟩

/-- A network the constructors make, with a name left, and the row its first `add_tcp` gives. -/
private theorem some_net : ∃ (n : NetOf Lo) (h : sockets.TcpHandle) (added : Lo.Sockets), Reached n ∧ ¬ NoNames n ∧
    sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets = ok (.Ok h, added) := by
  obtain ⟨i, ss, start, run, _⟩ := tcp_loopback_rearmed_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ 1#u32 zeros 80#u16 1024#u16
    (by decide) (by decide) (by decide) six six (by decide) (by decide)
  obtain ⟨added, add⟩ := run.adds
  refine ⟨{ iface := { core := i }, sockets := ss }, run.server, added, ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩, fun none_ => ?_, add⟩
  have left := TcpTop.new_names_left start.tcpNew start.installed
  rw [← (socket_set_new_fields start.socketsNew).tcpHostEq] at left
  cases Library.ok_inj (left.symm.trans none_)

/-- A row that `add_tcp` takes was free. -/
private theorem room {n : NetOf Lo} {h : sockets.TcpHandle} {added : Lo.Sockets}
    (add : sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets = ok (.Ok h, added)) : TcpRoom n := by
  obtain ⟨entries, _, old, generation, row⟩ := add_tcp_taken Lo.storage.tcpEntries add
  refine ⟨entries, old, row.read, List.mem_of_getElem? ((slice_getElem?_eq_val _ _).symm.trans row.was), row.free, ?_⟩
  have grown := row.grown
  have bound := generation.hBounds
  show old.generation.val < core.num.U32.MAX.val
  rw [show core.num.U32.MAX.val = 2 ^ 32 - 1 from rfl]
  have : generation.val < 2 ^ 32 := bound
  omega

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
  obtain ⟨⟨answer, left⟩, ran⟩ := meets.2.1.listenReturns (into := asIs) (at_ := port 80#u16) (options := asked) reached rfl
  cases answer with
  | Err e =>
    rcases meets.2.1.listenRefuses reached rfl ran with full | ⟨_, hops⟩ | ⟨_, zero | none_⟩
    · exact (meets.2.2.listen reached ran).2 full (room add)
    · cases hops
    · cases zero
    · exact names none_
  | Ok listener =>
    obtain ⟨_, _, _, given, _⟩ := meets.2.1.listens reached rfl ran
    obtain ⟨_, _, _, own, _⟩ := listen_with_listens reached rfl ran
    exact absurd (congrArg sockets.tcp.TcpOptions.nagle_enabled (given.symm.trans own)) (by decide)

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
    { listening :=
        { row := some stray.h, «local» := ⟨none, 80#u16⟩
          options := { timeout := none, keep_alive := none, ack_delay := none, nagle_enabled := true, hop_limit := none
                       tos := 0#u8, congestion_control := .Reno, timestamps := true } } }
  have run := meets.1.accept Lo n listener
  rw [(AcceptRun.stale (listener := listener.listening) rfl (tcpSockets_status_err_of_row_of_err unknown)
      ⟨by simp [listener], nofun⟩).run,
    Std.bind_ok] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem noRow_refuted : ¬ OpenCallsMeet noRow := by
  intro meets
  obtain ⟨n, _, _, reached, _, add⟩ := some_net
  exact (meets.2.2.listen (into := asIs) (at_ := port 80#u16) (options := newTcpOptions)
    (left := n) reached (next rfl)).2 rfl (room add)

theorem elsewhere_refuted : ¬ OpenCallsMeet elsewhere := by
  intro meets
  obtain ⟨n, _, _, reached, names, add⟩ := some_net
  obtain ⟨⟨answer, left⟩, ran⟩ := meets.2.1.listenReturns (into := asIs) (at_ := port 80#u16)
    (options := newTcpOptions) reached rfl
  cases answer with
  | Err e =>
    rcases meets.2.1.listenRefuses reached rfl ran with full | ⟨_, hops⟩ | ⟨_, zero | none_⟩
    · exact (meets.2.2.listen reached ran).2 full (room add)
    · cases hops
    · cases zero
    · exact names none_
  | Ok listener =>
    obtain ⟨_, _, same, _⟩ := meets.2.1.listens reached rfl ran
    obtain ⟨named, is, calls, made⟩ := NetCalls.listen_with (dev := (⟨[], none⟩ : Lo.D)) ran
    replace is : Std.bind (ok (port 80#u16)) (fun named => ok { named with port := 1#u16 }) = ok named := is
    rw [Std.bind_ok] at is
    obtain rfl := Result.ok_injective is
    generalize stateOf left (⟨[], none⟩ : Lo.D) = last at calls made
    generalize took : (core.result.Result.Ok listener : SocketAnswer TcpListener ListenError) = answer at made
    cases made with
    | full => cases took
    | refusedOptions => cases took
    | refused => cases took
    | taken =>
      cases took
      exact absurd (congrArg sockets.ListenEndpoint.port same) (by simp [port])

theorem keepsRow_refuted : ¬ OpenCallsMeet keepsRow := by
  intro meets
  obtain ⟨n, h, added, reached, _, add⟩ := some_net
  have ran : keepsRow.listenWith Lo asIs n (port 0#u16) newTcpOptions = ok (.Err .Unaddressable, withSockets n added) := by
    show Std.bind (ok (port 0#u16)) _ = _
    rw [Std.bind_ok, ite_eq_left (show (port 0#u16).port = 0#u16 from rfl), add]
    exact next rfl
  obtain ⟨before, after, r, old, new, read, left, was, now, free, freed, grown, _⟩ :=
    ((meets.2.2.listen reached ran).1 nofun).row
  obtain ⟨entries, final, old', generation, row⟩ := add_tcp_taken Lo.storage.tcpEntries add
  cases Library.ok_inj (row.read.symm.trans read)
  cases Library.ok_inj (row.left.symm.trans left)
  by_cases same : r = (UScalar.cast .Usize h.row : Usize).val
  · subst same
    have is := (slice_getElem?_eq_val _ _).symm.trans row.now
    cases is.symm.trans now
    cases freed
  · have bound := (List.getElem?_eq_some_iff.mp was).1
    have fits : r ≤ Usize.max := Nat.le_of_lt (Nat.lt_of_lt_of_le bound before.property)
    let i : Usize := UScalar.ofNatCore r (by scalar_tac)
    have value : i.val = r := UScalar.ofNatCore_val_eq _
    have kept := row.others i fun is => same (by rw [← value, is])
    rw [slice_getElem?_eq_val, slice_getElem?_eq_val, value, was, now] at kept
    cases kept
    omega

theorem owesReset_refuted : ¬ OpenCallsMeet owesReset := by
  intro meets
  obtain ⟨n, _, _, reached, _, add⟩ := some_net
  obtain ⟨⟨answer, left⟩, ran⟩ := meets.2.1.listenReturns (into := asIs) (at_ := port 0#u16)
    (options := newTcpOptions) reached rfl
  cases answer with
  | Ok listener => exact (meets.2.1.listens reached rfl ran).1 rfl
  | Err e =>
    have freed := (meets.2.2.listen reached ran).1 fun full => (meets.2.2.listen reached ran).2 full (room add)
    obtain ⟨⟨answer, native⟩, _, told⟩ := Library.bind_ok_inv ran
    cases answer with
    | Ok => cases (Library.ok_pair_inj told).1
    | Err =>
      have same := freed.noReset
      rw [← (Library.ok_pair_inj told).2] at same
      simp only [withOwed, withSockets] at same
      split at same
      · rename_i zero; rw [zero] at same; cases same
      · rename_i some_; exact some_ same.symm

theorem noSyn_refuted : ¬ OpenCallsMeet noSyn := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, _, _, unknown, _, known, _⟩ := meets.2.1.connects (toRemote := asIs) (toLocal := asIs) (left := n)
    (to_ := { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 }) (from_ := from_ 1024#u16)
    (options := newTcpOptions) reached rfl rfl (next (next rfl))
  cases Library.ok_inj (unknown.symm.trans known)

theorem misnamed_refuted : ¬ OpenCallsMeet misnamed := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  have wrong : misnamed.connectWith Lo asIs asIs n { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 }
      (from_ 1024#u16) { newTcpOptions with hop_limit := some 0#u8 } = ok (.Err .Unaddressable, n) := rfl
  rcases (meets.2.1.connectRefuses reached wrong).2 rfl with same | same <;> cases same

theorem zeroPort_refuted : ¬ OpenCallsMeet zeroPort := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, _, run, _⟩ := meets.2.1.connectNoPort (toRemote := asIs) (toLocal := asIs) (options := newTcpOptions)
    (to_ := { address := .V4 (Array.repeat 4#usize 1#u8), port := 80#u16 }) (from_ := from_ 0#u16)
    (addressesSet_owned _ _ _ _) reached rfl rfl rfl
  simp [zeroPort, asIs, from_, forStack] at run

theorem noBind_refuted : ¬ OpenCallsMeet noBind := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, unknown, _, known, _⟩ := meets.2.1.binds (into := asIs) (at_ := from_ 53#u16) (options := newUdpOptions)
    (left := n) reached rfl (next rfl)
  cases Library.ok_inj (unknown.symm.trans known)

theorem misnamedBind_refuted : ¬ OpenCallsMeet misnamedBind := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  have wrong : misnamedBind.bindUdpWith Lo asIs n (from_ 53#u16) { newUdpOptions with hop_limit := some 0#u8 } =
    ok (.Err .Unaddressable, n) := rfl
  rcases (meets.2.1.bindRefuses reached wrong).2 rfl with same | same <;> cases same

theorem zeroPortBind_refuted : ¬ OpenCallsMeet zeroPortBind := by
  intro meets
  obtain ⟨n, _, _, reached, _⟩ := some_net
  obtain ⟨_, _, run, _⟩ := meets.2.1.bindNoPort (into := asIs) (at_ := from_ 0#u16) (options := newUdpOptions) reached rfl rfl
  simp [zeroPortBind, asIs, from_, forStack] at run

/-- A real use: a network the constructors make, with a free row and a program that names port 80. Its stack
takes a listen on that port and a connect to it. The native run beside this file makes the calls of `net`. -/
theorem open_calls_real_use : ∃ (n : NetOf Lo) (server client : sockets.TcpHandle) (first both : Lo.Sockets)
    (listening connecting : Lo.TcpTable) (i : Lo.Iface), Reached n ∧ TcpRoom n ∧
      (asIs : core.convert.Into ListenEnd ListenEnd).into (port 80#u16) = ok (port 80#u16) ∧
      sockets.SocketSet.add_tcp Lo.tcp Lo.udp n.sockets = ok (.Ok server, first) ∧
      sockets.SocketSet.add_tcp Lo.tcp Lo.udp first = ok (.Ok client, both) ∧
      sockets.tcp_calls.TcpSockets.listen Lo.tcp both.tcp server (port 80#u16) = ok (.Ok (), listening) ∧
      sockets.tcp_calls.TcpSockets.connect Lo.tcp Lo.link.mem listening client i ⟨.V4 home, 80#u16⟩ ⟨some (.V4 home), 1024#u16⟩ =
        ok (.Ok (), connecting, i) := by
  obtain ⟨i, ss, start, run, _⟩ := tcp_loopback_rearmed_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ 1#u32 zeros 80#u16 1024#u16
    (by decide) (by decide) (by decide) six six (by decide) (by decide)
  exact ⟨_, _, _, _, _, _, _, _, addressed start run, room run.addServer, rfl,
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

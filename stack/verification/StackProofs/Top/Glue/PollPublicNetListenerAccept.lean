import StackProofs.Top.Glue.PollPublicNetListenerAdd
import StackProofs.Top.Glue.PollPublicMixedLifecycleTrace

/-! # `Net::accept` listener handoff branches over translated `FictionetStack` calls

## Rust-Wrapper Correspondence Notice

The `fictionet-net` crate (`net/src/net.rs`, `net/src/net/handles.rs`,
`net/src/net/view.rs`) is **not** translated into Lean by Aeneas. Every
underlying operation executed by `Net` **is** translated in `FictionetStack`.
All theorems in this file quantify the actual translated `FictionetStack`
calls directly; the specification-level types (`NetListenerState`,
`NetListenFreshStep`, `NetListenerOpenStep`, `NetListenerAcceptBranch`) mirror
the Rust wrapper's control flow line for line:

- `TcpListener` (`net/src/net/handles.rs:48–56`) ↔ `NetListenerState`
- `Net::listen_with` (`net/src/net.rs:485–510`) ↔ `NetListenerOpenStep`
- `Net::listen_fresh` (`net/src/net.rs:527–539`) ↔ `NetListenFreshStep`
- `Net::accept` (`net/src/net.rs:658–683`) ↔ `NetListenerAcceptBranch`:
  - `listener.row = Some(h)` + `TcpSockets.status(h)`:
    - `Err(InvalidHandle)` → `armedStatusRefused`
    - `Listen | SynReceived` → `pendingOpen`
    - `Closed` + `listen` `Ok(())` / `Err(e)` → `closedRelisten` / `closedRelistenRefused`
    - accepted state + `listen_fresh`:
      - `Ok(fresh)` → `handoffWithRearm` (hands off `h`, rearms on distinct `fresh`)
      - `Err(Full)` → `handoffFullUnarmed` (hands off `h`, unarmed; exact `SocketSet`
        equality under `SliceMutId`)
      - non-`Full` rearm error with `remove_tcp` rollback → `handoffRearmErrorUnarmed`
        (still hands off `h`, records rollback `remove_tcp` result & slot bookkeeping)
  - `listener.row = None`:
    - `listener.net ≠ set` → `unarmedForeignNet` (`InvalidHandle`)
    - `listen_fresh` `Ok(fresh)` → `unarmedRearm`
    - `listen_fresh` `Err(Full)` → `unarmedStillFull`
    - `listen_fresh` non-`Full` error with `remove_tcp` rollback → `unarmedRearmError`
      (propagating the exact non-`Full` error as Rust does)
- `Net::is_listening` (`net/src/net.rs:691–699`) ↔ `NetListenerIsListening` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section NetListenerAccept

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Specification-level mirror of Rust `fictionet_net::TcpListener`
(`net/src/net/handles.rs:48–56`), holding the network identity, optional
armed TCP handle, configured listening endpoint, and configured TCP options. -/
structure NetListenerState where
  net : U32
  row : Option sockets.TcpHandle
  localEp : sockets.ListenEndpoint
  options : sockets.tcp.TcpOptions

/-- Specification-level mirror of the non-`Full` errors returned or forwarded
by `Net::accept` (`net/src/net.rs:658–683`). -/
inductive NetAcceptError where
  | invalidHandle
  | invalidState
  | unaddressable
  | invalidOption
deriving DecidableEq

/-- Specification-level mirror of `Result<Option<TcpStream>, Error>` returned by
`Net::accept`. -/
inductive NetAcceptResult where
  | ok (accepted : Option sockets.TcpHandle)
  | err (error : NetAcceptError)

def optionsErrToNet : sockets.tcp.OptionsError → NetAcceptError
  | .InvalidHandle => .invalidHandle
  | .InvalidOption => .invalidOption

def listenErrToNet : sockets.tcp.ListenError → NetAcceptError
  | .InvalidHandle => .invalidHandle
  | .InvalidState => .invalidState
  | .Unaddressable => .unaddressable

/-- Predicate on `sockets.tcp.State` characterizing states where `Net::accept`
(`net/src/net.rs:677`) hands the row over as a `TcpStream` (every state past
`Listen`, `SynReceived`, and `Closed`). -/
def isAcceptedTcpState (st : sockets.tcp.State) : Prop :=
  st ≠ .Listen ∧ st ≠ .SynReceived ∧ st ≠ .Closed

/-- Predicate matching `Net::is_listening` (`net/src/net.rs:691–699`) over
translated `TcpSockets.status`. -/
def NetListenerIsListening (tcp : sockets.TcpMemory TM TE B G C O)
    (ts : TcpSocks) (listener : NetListenerState) (ans : Bool) : Prop :=
  match listener.row with
  | some h =>
      ∃ st, sockets.tcp.TcpSockets.status tcp ts h = ok (.Ok st) ∧
        ans = match st.state with | .Listen | .SynReceived => true | _ => false
  | none => listener.net = ts.set ∧ ans = false

/-- Outcome of the translated `Net::listen_fresh` sequence
(`add_tcp` → `set_options` → `listen`, with `remove_tcp` rollback on error). -/
inductive NetListenFreshOutcome where
  | rearmed (hFresh : sockets.TcpHandle)
  | full
  | optionsErr (err : sockets.tcp.OptionsError) (hTmp : sockets.TcpHandle)
      (rmRes : core.result.Result Unit sockets.InvalidHandle)
  | listenErr (err : sockets.tcp.ListenError) (hTmp : sockets.TcpHandle)
      (rmRes : core.result.Result Unit sockets.InvalidHandle)

/-- Exact translated `FictionetStack` call sequence corresponding to
`Net::listen_fresh` (`net/src/net.rs:527–539`). -/
inductive NetListenFreshStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (localEp : sockets.ListenEndpoint) (options : sockets.tcp.TcpOptions) :
    State → State → NetListenFreshOutcome → Prop where
  | rearmed {before st1 st2 after : State} {hFresh : sockets.TcpHandle}
      {tsOpts tsListen : TcpSocks}
      (hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Ok hFresh, st1.sockets))
      (hSt1 : st1.ifaceState = before.ifaceState ∧ st1.dev = before.dev)
      (hOpts : sockets.tcp.TcpSockets.set_options tcp st1.sockets.tcp hFresh options =
        ok (.Ok (), tsOpts))
      (hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsOpts } })
      (hListen : sockets.tcp_calls.TcpSockets.listen tcp st2.sockets.tcp hFresh localEp =
        ok (.Ok (), tsListen))
      (hAfter : after = { st2 with sockets := { st2.sockets with tcp := tsListen } }) :
      NetListenFreshStep driver tcp udp localEp options before after (.rearmed hFresh)
  | full {before after : State}
      (hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Err (), after.sockets))
      (hIface : after.ifaceState = before.ifaceState) (hDev : after.dev = before.dev) :
      NetListenFreshStep driver tcp udp localEp options before after .full
  | optionsErr {before st1 st2 after : State} {hTmp : sockets.TcpHandle}
      {err : sockets.tcp.OptionsError} {tsOpts : TcpSocks}
      {rmRes : core.result.Result Unit sockets.InvalidHandle}
      (hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Ok hTmp, st1.sockets))
      (hSt1 : st1.ifaceState = before.ifaceState ∧ st1.dev = before.dev)
      (hOpts : sockets.tcp.TcpSockets.set_options tcp st1.sockets.tcp hTmp options =
        ok (.Err err, tsOpts))
      (hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsOpts } })
      (hRm : sockets.SocketSet.remove_tcp tcp udp st2.sockets hTmp = ok (rmRes, after.sockets))
      (hIface : after.ifaceState = st2.ifaceState) (hDev : after.dev = st2.dev) :
      NetListenFreshStep driver tcp udp localEp options before after (.optionsErr err hTmp rmRes)
  | listenErr {before st1 st2 st3 after : State} {hTmp : sockets.TcpHandle}
      {err : sockets.tcp.ListenError} {tsOpts tsListen : TcpSocks}
      {rmRes : core.result.Result Unit sockets.InvalidHandle}
      (hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Ok hTmp, st1.sockets))
      (hSt1 : st1.ifaceState = before.ifaceState ∧ st1.dev = before.dev)
      (hOpts : sockets.tcp.TcpSockets.set_options tcp st1.sockets.tcp hTmp options =
        ok (.Ok (), tsOpts))
      (hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsOpts } })
      (hListen : sockets.tcp_calls.TcpSockets.listen tcp st2.sockets.tcp hTmp localEp =
        ok (.Err err, tsListen))
      (hSt3 : st3 = { st2 with sockets := { st2.sockets with tcp := tsListen } })
      (hRm : sockets.SocketSet.remove_tcp tcp udp st3.sockets hTmp = ok (rmRes, after.sockets))
      (hIface : after.ifaceState = st3.ifaceState) (hDev : after.dev = st3.dev) :
      NetListenFreshStep driver tcp udp localEp options before after (.listenErr err hTmp rmRes)

theorem NetListenFreshStep.toTcpSixFitSequence {deviceMtu : U32}
    {localEp : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {before after : State} {out : NetListenFreshOutcome}
    (step : NetListenFreshStep driver tcp udp localEp options before after out) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after := by
  cases step with
  | rearmed hAdd hSt1 hOpts hSt2 hListen hAfter =>
    exact .cons (.add_tcp (.Ok _) hAdd hSt1.1 hSt1.2) <|
      .cons (.set_options _ options (.Ok ()) _ hOpts (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
      .cons (.listen _ localEp (.Ok ()) _ hListen (by rw [hAfter]) (by rw [hAfter]) (by rw [hAfter])) <|
      .nil _
  | full hAdd hIface hDev =>
    exact .cons (.add_tcp (.Err ()) hAdd hIface hDev) (.nil _)
  | optionsErr hAdd hSt1 hOpts hSt2 hRm hIface hDev =>
    exact .cons (.add_tcp (.Ok _) hAdd hSt1.1 hSt1.2) <|
      .cons (.set_options _ options (.Err _) _ hOpts (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
      .cons (.remove_tcp _ _ hRm hIface hDev) <|
      .nil _
  | listenErr hAdd hSt1 hOpts hSt2 hListen hSt3 hRm hIface hDev =>
    exact .cons (.add_tcp (.Ok _) hAdd hSt1.1 hSt1.2) <|
      .cons (.set_options _ options (.Ok ()) _ hOpts (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
      .cons (.listen _ localEp (.Err _) _ hListen (by rw [hSt3]) (by rw [hSt3]) (by rw [hSt3])) <|
      .cons (.remove_tcp _ _ hRm hIface hDev) <|
      .nil _

theorem NetListenFreshStep.toMixedLifecycleSequence {deviceMtu : U32}
    {localEp : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {before after : State} {out : NetListenFreshOutcome}
    (step : NetListenFreshStep driver tcp udp localEp options before after out) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after := by
  cases step with
  | rearmed hAdd hSt1 hOpts hSt2 hListen hAfter =>
    exact .cons (.add_tcp (.Ok _) hAdd hSt1.1 hSt1.2) <|
      .cons (.set_options _ options (.Ok ()) _ hOpts (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
      .cons (.listen _ localEp (.Ok ()) _ hListen (by rw [hAfter]) (by rw [hAfter]) (by rw [hAfter])) <|
      .nil _
  | full hAdd hIface hDev =>
    exact .cons (.add_tcp (.Err ()) hAdd hIface hDev) (.nil _)
  | optionsErr hAdd hSt1 hOpts hSt2 hRm hIface hDev =>
    exact .cons (.add_tcp (.Ok _) hAdd hSt1.1 hSt1.2) <|
      .cons (.set_options _ options (.Err _) _ hOpts (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
      .cons (.remove_tcp _ _ hRm hIface hDev) <|
      .nil _
  | listenErr hAdd hSt1 hOpts hSt2 hListen hSt3 hRm hIface hDev =>
    exact .cons (.add_tcp (.Ok _) hAdd hSt1.1 hSt1.2) <|
      .cons (.set_options _ options (.Ok ()) _ hOpts (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
      .cons (.listen _ localEp (.Err _) _ hListen (by rw [hSt3]) (by rw [hSt3]) (by rw [hSt3])) <|
      .cons (.remove_tcp _ _ hRm hIface hDev) <|
      .nil _

/-- Exact `State` and `SocketSet` equality on the `Full` path of
`NetListenFreshStep` (requires `rows ≤ U32.max` and `SliceMutId`). -/
theorem NetListenFreshStep.full_eq
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (hMutId : SliceMutId tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {localEp : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {before after : State} {es : Slice sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp before.sockets.tcp = ok r → r.val ≤ U32.max)
    (step : NetListenFreshStep driver tcp udp localEp options before after .full) :
    after = before := by
  cases step with
  | full hAdd hIface hDev =>
    have hSock := (socketSet_add_tcp_full_spec entriesLaw hRef hRowsLe hAdd).2.2.2.2.2.2.2.2 hMutId
    cases before; cases after
    simp only [EgressState.mk.injEq] at hIface hDev ⊢
    exact ⟨hIface, hDev, hSock⟩

/-- Native slot bookkeeping on `optionsErr` rollback: proves `rmRes = .Ok ()`,
`tcp.count` restored, `udp` preserved, temporary handle invalidated, and all
other live handles preserved. -/
theorem NetListenFreshStep.optionsErr_rollback_bookkeeping
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {localEp : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {before after : State} {es : Slice sockets.TcpEntry}
    {err : sockets.tcp.OptionsError} {hTmp : sockets.TcpHandle}
    {rmRes : core.result.Result Unit sockets.InvalidHandle}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp before.sockets.tcp = ok r → r.val ≤ U32.max)
    (step : NetListenFreshStep driver tcp udp localEp options before after (.optionsErr err hTmp rmRes)) :
    rmRes = .Ok () ∧
    after.sockets.udp = before.sockets.udp ∧
    after.sockets.tcp.set = before.sockets.tcp.set ∧
    after.sockets.tcp.count = before.sockets.tcp.count ∧
    sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp hTmp = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp after.sockets.tcp hTmp = ok (.Err ()) ∧
    ∀ hOther res, hOther.row ≠ hTmp.row →
      sockets.tcp.TcpSockets.row_of tcp before.sockets.tcp hOther = ok res →
      sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp hOther = ok res := by
  cases step with
  | optionsErr hAdd _ hOpts hSt2 hRm _ _ =>
    have hEq := tcpSockets_set_options_err_eq hOpts
    subst hEq; subst hSt2
    exact socketSet_rollback_fresh_add_spec entriesLaw hRef hRowsLe hAdd rfl rfl rfl (.refl tcp _) hRm

/-- Native slot bookkeeping on `listenErr` rollback: proves `rmRes = .Ok ()`,
`tcp.count` restored, `udp` preserved, temporary handle invalidated, and all
other live handles preserved. -/
theorem NetListenFreshStep.listenErr_rollback_bookkeeping
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {localEp : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {before after : State} {es : Slice sockets.TcpEntry}
    {err : sockets.tcp.ListenError} {hTmp : sockets.TcpHandle}
    {rmRes : core.result.Result Unit sockets.InvalidHandle}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp before.sockets.tcp = ok r → r.val ≤ U32.max)
    (step : NetListenFreshStep driver tcp udp localEp options before after (.listenErr err hTmp rmRes)) :
    rmRes = .Ok () ∧
    after.sockets.udp = before.sockets.udp ∧
    after.sockets.tcp.set = before.sockets.tcp.set ∧
    after.sockets.tcp.count = before.sockets.tcp.count ∧
    sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp hTmp = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp after.sockets.tcp hTmp = ok (.Err ()) ∧
    ∀ hOther res, hOther.row ≠ hTmp.row →
      sockets.tcp.TcpSockets.row_of tcp before.sockets.tcp hOther = ok res →
      sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp hOther = ok res := by
  match step with
  | .listenErr (st1 := st1) (st3 := st3) hAdd _ hOpts hSt2 hListen hSt3 hRm _ _ =>
    have ⟨hS1, hC1, hM1⟩ := tcpSockets_set_options_metaEq entriesLaw hOpts
    rw [hSt2] at hListen
    have ⟨hS2, hC2, hM2⟩ := tcpSockets_listen_metaEq entriesLaw hListen
    have hMidUdp : st3.sockets.udp = st1.sockets.udp := by rw [hSt3, hSt2]
    have hMidSet : st3.sockets.tcp.set = st1.sockets.tcp.set := by
      rw [hSt3]; exact hS2.trans hS1
    have hMidCnt : st3.sockets.tcp.count = st1.sockets.tcp.count := by
      rw [hSt3]; exact hC2.trans hC1
    have hMidMeta : TcpEntriesMetaEq tcp st1.sockets.tcp st3.sockets.tcp := by
      rw [hSt3]; exact hM1.trans hM2
    exact socketSet_rollback_fresh_add_spec entriesLaw hRef hRowsLe hAdd
      hMidUdp hMidSet hMidCnt hMidMeta hRm

/-- Exact translated `FictionetStack` call sequence corresponding to a successful
`Net::listen_with` (`net/src/net.rs:485–510`). -/
structure NetListenerOpenStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : State) (listener : NetListenerState) where
  st1 : State
  st2 : State
  h : sockets.TcpHandle
  baseOpts : sockets.tcp.TcpOptions
  tsOpts : TcpSocks
  tsListen : TcpSocks
  hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Ok h, st1.sockets)
  hSt1 : st1.ifaceState = before.ifaceState ∧ st1.dev = before.dev
  hReadOpts : sockets.tcp.TcpSockets.options tcp st1.sockets.tcp h = ok (.Ok baseOpts)
  hSetOpts : sockets.tcp.TcpSockets.set_options tcp st1.sockets.tcp h listener.options =
    ok (.Ok (), tsOpts)
  hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsOpts } }
  hListen : sockets.tcp_calls.TcpSockets.listen tcp st2.sockets.tcp h listener.localEp =
    ok (.Ok (), tsListen)
  hAfter : after = { st2 with sockets := { st2.sockets with tcp := tsListen } }
  hNet : listener.net = before.sockets.tcp.set
  hRow : listener.row = some h

theorem NetListenerOpenStep.toTcpSixFitSequence {deviceMtu : U32}
    {before after : State} {listener : NetListenerState}
    (step : NetListenerOpenStep driver tcp udp before after listener) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after :=
  .cons (.add_tcp (.Ok step.h) step.hAdd step.hSt1.1 step.hSt1.2) <|
  .cons (.set_options step.h listener.options (.Ok ()) step.tsOpts step.hSetOpts
    (by rw [step.hSt2]) (by rw [step.hSt2]) (by rw [step.hSt2])) <|
  .cons (.listen step.h listener.localEp (.Ok ()) step.tsListen step.hListen
    (congrArg (fun s => s.ifaceState) step.hAfter)
    (congrArg (fun s => s.dev) step.hAfter)
    (congrArg (fun s => s.sockets) step.hAfter)) <|
  .nil _

theorem NetListenerOpenStep.toMixedLifecycleSequence {deviceMtu : U32}
    {before after : State} {listener : NetListenerState}
    (step : NetListenerOpenStep driver tcp udp before after listener) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after :=
  .cons (.add_tcp (.Ok step.h) step.hAdd step.hSt1.1 step.hSt1.2) <|
  .cons (.set_options step.h listener.options (.Ok ()) step.tsOpts step.hSetOpts
    (by rw [step.hSt2]) (by rw [step.hSt2]) (by rw [step.hSt2])) <|
  .cons (.listen step.h listener.localEp (.Ok ()) step.tsListen step.hListen
    (congrArg (fun s => s.ifaceState) step.hAfter)
    (congrArg (fun s => s.dev) step.hAfter)
    (congrArg (fun s => s.sockets) step.hAfter)) <|
  .nil _

/-- Complete branch-by-branch characterization of `Net::accept`
(`net/src/net.rs:658–683`) quantified over the actual translated
`FictionetStack` calls: covers all armed paths (`pendingOpen`, `closedRelisten`,
`closedRelistenRefused`, `armedStatusRefused`, `handoffWithRearm`,
`handoffFullUnarmed`, `handoffRearmErrorUnarmed`) and all unarmed paths
(`unarmedForeignNet`, `unarmedRearm`, `unarmedStillFull`, `unarmedRearmError`). -/
inductive NetListenerAcceptBranch
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    NetListenerState → State → NetListenerState → State → NetAcceptResult → Prop where
  | pendingOpen {listener : NetListenerState} {before : State}
      {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
      (hPending : st.state = .Listen ∨ st.state = .SynReceived) :
      NetListenerAcceptBranch driver tcp udp listener before listener before (.ok none)
  | closedRelisten {listener : NetListenerState} {before after : State}
      {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {ts' : TcpSocks}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
      (hClosed : st.state = .Closed)
      (hListen : sockets.tcp_calls.TcpSockets.listen tcp before.sockets.tcp h listener.localEp =
        ok (.Ok (), ts'))
      (hAfter : after = { before with sockets := { before.sockets with tcp := ts' } }) :
      NetListenerAcceptBranch driver tcp udp listener before listener after (.ok none)
  | closedRelistenRefused {listener : NetListenerState} {before after : State}
      {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
      {err : sockets.tcp.ListenError} {ts' : TcpSocks}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
      (hClosed : st.state = .Closed)
      (hListen : sockets.tcp_calls.TcpSockets.listen tcp before.sockets.tcp h listener.localEp =
        ok (.Err err, ts'))
      (hAfter : after = { before with sockets := { before.sockets with tcp := ts' } }) :
      NetListenerAcceptBranch driver tcp udp listener before listener after (.err (listenErrToNet err))
  | armedStatusRefused {listener : NetListenerState} {before : State}
      {h : sockets.TcpHandle}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Err ())) :
      NetListenerAcceptBranch driver tcp udp listener before listener before (.err .invalidHandle)
  | handoffWithRearm {listener : NetListenerState} {before after : State}
      {h hFresh : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
      (hAcc : isAcceptedTcpState st.state)
      (hFreshStep : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after (.rearmed hFresh)) :
      NetListenerAcceptBranch driver tcp udp listener before
        { listener with row := some hFresh } after (.ok (some h))
  | handoffFullUnarmed {listener : NetListenerState} {before after : State}
      {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
      (hAcc : isAcceptedTcpState st.state)
      (hFull : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after .full) :
      NetListenerAcceptBranch driver tcp udp listener before
        { listener with row := none } after (.ok (some h))
  | handoffRearmOptionsErrUnarmed {listener : NetListenerState} {before after : State}
      {h hTmp : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
      {err : sockets.tcp.OptionsError} {rmRes : core.result.Result Unit sockets.InvalidHandle}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
      (hAcc : isAcceptedTcpState st.state)
      (hErr : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after (.optionsErr err hTmp rmRes)) :
      NetListenerAcceptBranch driver tcp udp listener before
        { listener with row := none } after (.ok (some h))
  | handoffRearmListenErrUnarmed {listener : NetListenerState} {before after : State}
      {h hTmp : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
      {err : sockets.tcp.ListenError} {rmRes : core.result.Result Unit sockets.InvalidHandle}
      (hRow : listener.row = some h)
      (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
      (hAcc : isAcceptedTcpState st.state)
      (hErr : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after (.listenErr err hTmp rmRes)) :
      NetListenerAcceptBranch driver tcp udp listener before
        { listener with row := none } after (.ok (some h))
  | unarmedForeignNet {listener : NetListenerState} {before : State}
      (hRow : listener.row = none)
      (hForeign : listener.net ≠ before.sockets.tcp.set) :
      NetListenerAcceptBranch driver tcp udp listener before listener before (.err .invalidHandle)
  | unarmedRearm {listener : NetListenerState} {before after : State}
      {hFresh : sockets.TcpHandle}
      (hRow : listener.row = none)
      (hSameNet : listener.net = before.sockets.tcp.set)
      (hFreshStep : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after (.rearmed hFresh)) :
      NetListenerAcceptBranch driver tcp udp listener before
        { listener with row := some hFresh } after (.ok none)
  | unarmedStillFull {listener : NetListenerState} {before after : State}
      (hRow : listener.row = none)
      (hSameNet : listener.net = before.sockets.tcp.set)
      (hFull : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after .full) :
      NetListenerAcceptBranch driver tcp udp listener before listener after (.ok none)
  | unarmedRearmOptionsErr {listener : NetListenerState} {before after : State}
      {hTmp : sockets.TcpHandle} {err : sockets.tcp.OptionsError}
      {rmRes : core.result.Result Unit sockets.InvalidHandle}
      (hRow : listener.row = none)
      (hSameNet : listener.net = before.sockets.tcp.set)
      (hErr : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after (.optionsErr err hTmp rmRes)) :
      NetListenerAcceptBranch driver tcp udp listener before listener after (.err (optionsErrToNet err))
  | unarmedRearmListenErr {listener : NetListenerState} {before after : State}
      {hTmp : sockets.TcpHandle} {err : sockets.tcp.ListenError}
      {rmRes : core.result.Result Unit sockets.InvalidHandle}
      (hRow : listener.row = none)
      (hSameNet : listener.net = before.sockets.tcp.set)
      (hErr : NetListenFreshStep driver tcp udp listener.localEp listener.options
        before after (.listenErr err hTmp rmRes)) :
      NetListenerAcceptBranch driver tcp udp listener before listener after (.err (listenErrToNet err))

/-- Every `NetListenerAcceptBranch` preserves the listener's network identity,
configured endpoint, and configured TCP options verbatim. -/
theorem NetListenerAcceptBranch.preserves_config
    {l l' : NetListenerState} {before after : State} {res : NetAcceptResult}
    (br : NetListenerAcceptBranch driver tcp udp l before l' after res) :
    l'.net = l.net ∧ l'.localEp = l.localEp ∧ l'.options = l.options := by
  cases br <;> exact ⟨rfl, rfl, rfl⟩

/-- On `handoffWithRearm`, the replacement listening handle `hFresh` is distinct
from the handed-off handle `h` (`hFresh.row ≠ h.row ∧ hFresh ≠ h`), and `h`
remains live in `after.sockets.tcp` after rearm completes. -/
theorem NetListenerAcceptBranch.handoffWithRearm_distinct_and_live
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {l : NetListenerState} {before after : State} {h hFresh : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} {es : Slice sockets.TcpEntry} {eLive : sockets.TcpEntry}
    (hStatus : sockets.tcp.TcpSockets.status tcp before.sockets.tcp h = ok (.Ok st))
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp before.sockets.tcp = ok r → r.val ≤ U32.max)
    (hNotFree : es[UScalar.cast .Usize h.row]? = some eLive ∧ eLive.state ≠ .Free)
    (hFreshStep : NetListenFreshStep driver tcp udp l.localEp l.options before after (.rearmed hFresh)) :
    hFresh.row ≠ h.row ∧ hFresh ≠ h ∧
    sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp h = ok (.Ok (UScalar.cast .Usize h.row)) := by
  obtain ⟨liveSlot, hLiveRow, _⟩ := tcpSockets_status_ok_spec hStatus
  obtain ⟨_, _, _, hSlotEq, _, _⟩ := tcpSockets_row_of_ok_iff.mp hLiveRow
  cases hFreshStep with
  | rearmed hAdd _ hOpts hSt2 hListen hAfter =>
    have ⟨hNeRow, hNeH, hLive1⟩ :=
      socketSet_add_tcp_fresh_distinct_from_live entriesLaw hRef hRowsLe hLiveRow
        (hSlotEq ▸ hNotFree.1) hNotFree.2 hAdd
    have ⟨_, _, hM1⟩ := tcpSockets_set_options_metaEq entriesLaw hOpts
    rw [hSt2] at hListen
    have ⟨_, _, hM2⟩ := tcpSockets_listen_metaEq entriesLaw hListen
    have hLive2 := tcpSockets_row_of_of_entriesMetaEq hM1 hLive1
    have hLive3 := tcpSockets_row_of_of_entriesMetaEq hM2 hLive2
    rw [hAfter, hSt2]; dsimp only
    exact ⟨hNeRow, hNeH, hSlotEq ▸ hLive3⟩

theorem NetListenerAcceptBranch.toTcpSixFitSequence {deviceMtu : U32}
    {l l' : NetListenerState} {before after : State} {res : NetAcceptResult}
    (br : NetListenerAcceptBranch driver tcp udp l before l' after res) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after := by
  cases br with
  | pendingOpen _ _ _ | armedStatusRefused _ _ | unarmedForeignNet _ _ => exact .nil _
  | closedRelisten _ _ _ hL hA =>
    exact .cons (.listen _ _ (.Ok ()) _ hL (by rw [hA]) (by rw [hA]) (by rw [hA])) (.nil _)
  | closedRelistenRefused _ _ _ hL hA =>
    exact .cons (.listen _ _ (.Err _) _ hL (by rw [hA]) (by rw [hA]) (by rw [hA])) (.nil _)
  | handoffWithRearm _ _ _ hF | handoffFullUnarmed _ _ _ hF
  | handoffRearmOptionsErrUnarmed _ _ _ hF | handoffRearmListenErrUnarmed _ _ _ hF
  | unarmedRearm _ _ hF | unarmedStillFull _ _ hF
  | unarmedRearmOptionsErr _ _ hF | unarmedRearmListenErr _ _ hF =>
    exact hF.toTcpSixFitSequence

theorem NetListenerAcceptBranch.toMixedLifecycleSequence {deviceMtu : U32}
    {l l' : NetListenerState} {before after : State} {res : NetAcceptResult}
    (br : NetListenerAcceptBranch driver tcp udp l before l' after res) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after := by
  cases br with
  | pendingOpen _ _ _ | armedStatusRefused _ _ | unarmedForeignNet _ _ => exact .nil _
  | closedRelisten _ _ _ hL hA =>
    exact .cons (.listen _ _ (.Ok ()) _ hL (by rw [hA]) (by rw [hA]) (by rw [hA])) (.nil _)
  | closedRelistenRefused _ _ _ hL hA =>
    exact .cons (.listen _ _ (.Err _) _ hL (by rw [hA]) (by rw [hA]) (by rw [hA])) (.nil _)
  | handoffWithRearm _ _ _ hF | handoffFullUnarmed _ _ _ hF
  | handoffRearmOptionsErrUnarmed _ _ _ hF | handoffRearmListenErrUnarmed _ _ _ hF
  | unarmedRearm _ _ hF | unarmedStillFull _ _ hF
  | unarmedRearmOptionsErr _ _ hF | unarmedRearmListenErr _ _ hF =>
    exact hF.toMixedLifecycleSequence

end NetListenerAccept

#print axioms NetListenFreshStep.full_eq
#print axioms NetListenFreshStep.optionsErr_rollback_bookkeeping
#print axioms NetListenFreshStep.listenErr_rollback_bookkeeping
#print axioms NetListenerAcceptBranch.preserves_config
#print axioms NetListenerAcceptBranch.handoffWithRearm_distinct_and_live
#print axioms NetListenerAcceptBranch.toTcpSixFitSequence
#print axioms NetListenerAcceptBranch.toMixedLifecycleSequence

end StackGlue.Poll

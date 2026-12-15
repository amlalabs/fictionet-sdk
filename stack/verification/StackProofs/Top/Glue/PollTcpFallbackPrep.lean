import StackProofs.Top.Glue.PollLiveEgress
import StackProofs.Top.Glue.PollTcpAfterIdleRetry
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTurn

/-! UDP primary-leg `Nothing` inversion, unconditional idempotence of idle
`Udp.prepare`, turn-level UDP-to-TCP fallback decomposition, and the unified
`TcpFallbackPrep` preparation bundle covering all four cursor × UDP paths
(`exact` / `afterLowerIdle` × skipped UDP / actual idle `udp_turn`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare)
open StackGlue (udpLayer)
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-! ## Section 1: Unconditional idempotence of idle `Udp.prepare` -/

private theorem udp_next_sender_with_chosen
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (c : Usize) :
    fictionet_layer_udp.Udp.next_sender mem { u with chosen := c } =
      fictionet_layer_udp.Udp.next_sender mem u := rfl

private theorem udp_next_sender_deferred_with_chosen
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (c : Usize) :
    fictionet_layer_udp.Udp.next_sender_deferred mem { u with chosen := c } =
      fictionet_layer_udp.Udp.next_sender_deferred mem u := rfl

private theorem udp_first_with_chosen
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (c idx : Usize) :
    fictionet_layer_udp.Udp.first mem { u with chosen := c } idx =
      fictionet_layer_udp.Udp.first mem u idx := rfl

private theorem udp_sendable_with_chosen
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (c : Usize)
    (m : fictionet_layer_udp.Meta) :
    fictionet_layer_udp.Udp.sendable mem { u with chosen := c } m =
      fictionet_layer_udp.Udp.sendable mem u m := rfl

private theorem udp_sendable_unspecified_with_chosen
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (c : Usize)
    (m : fictionet_layer_udp.Meta) :
    fictionet_layer_udp.Udp.sendable_unspecified mem { u with chosen := c } m =
      fictionet_layer_udp.Udp.sendable_unspecified mem u m := rfl

private theorem udp_clear_deferred_fields
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u1 : fictionet_layer_udp.Udp UM U P Rows Addr}
    (h : fictionet_layer_udp.Udp.clear_deferred mem u = ok u1) :
    u1.send_error = u.send_error ∧ u1.deferred_at = core.num.U64.MAX := by
  unfold fictionet_layer_udp.Udp.clear_deferred at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  rw [← Library.ok_inj h]
  exact ⟨rfl, rfl⟩

private theorem ite_true_eq {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : P) :
    (if P then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_false_eq {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by simp only [h, ↓reduceIte]

private def udpSelect
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (tick : U64) :
    Result (fictionet_layer_udp.Udp UM U P Rows Addr × Option Usize) :=
  if u.deferred_at = core.num.U64.MAX then do
    let at1 ← fictionet_layer_udp.Udp.next_sender mem u
    ok (u, at1)
  else do
    let (at1, self2) ← fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u tick
    ok (self2, at1)

private theorem udp_select_idempotent
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u1 : fictionet_layer_udp.Udp UM U P Rows Addr} {tick : U64} {oAt : Option Usize}
    (hSel : udpSelect mem u tick = ok (u1, oAt)) :
    u1.send_error = u.send_error ∧
    udpSelect mem { u1 with chosen := core.num.Usize.MAX } tick =
      ok ({ u1 with chosen := core.num.Usize.MAX }, oAt) := by
  unfold udpSelect at hSel ⊢
  by_cases hMax : u.deferred_at = core.num.U64.MAX
  · rw [ite_true_eq hMax] at hSel
    obtain ⟨at1, hNext, hEq⟩ := Library.bind_ok_inv hSel
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hEq)
    refine ⟨rfl, ?_⟩
    have hDef :
        ({ u with chosen := core.num.Usize.MAX } :
          fictionet_layer_udp.Udp UM U P Rows Addr).deferred_at = core.num.U64.MAX := hMax
    rw [ite_true_eq hDef, udp_next_sender_with_chosen, hNext, bind_ok]
  · rw [ite_false_eq hMax] at hSel
    obtain ⟨⟨at1, u2⟩, hMaybe, hEq⟩ := Library.bind_ok_inv hSel
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hEq)
    unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at hMaybe
    by_cases hNe : (tick != u.deferred_at) = true
    · rw [ite_true_eq hNe] at hMaybe
      obtain ⟨uClr, hClr, hMaybe⟩ := Library.bind_ok_inv hMaybe
      obtain ⟨oNext, hNext, hEq2⟩ := Library.bind_ok_inv hMaybe
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hEq2)
      obtain ⟨hClrErr, hClrDef⟩ := udp_clear_deferred_fields mem hClr
      refine ⟨hClrErr, ?_⟩
      have hDef :
          ({ uClr with chosen := core.num.Usize.MAX } :
            fictionet_layer_udp.Udp UM U P Rows Addr).deferred_at = core.num.U64.MAX := hClrDef
      rw [ite_true_eq hDef, udp_next_sender_with_chosen, hNext, bind_ok]
    · rw [ite_false_eq hNe] at hMaybe
      obtain ⟨oNext, hNext, hEq2⟩ := Library.bind_ok_inv hMaybe
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hEq2)
      refine ⟨rfl, ?_⟩
      have hDef :
          ({ u with chosen := core.num.Usize.MAX } :
            fictionet_layer_udp.Udp UM U P Rows Addr).deferred_at ≠ core.num.U64.MAX := hMax
      rw [ite_false_eq hDef]
      unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred
      have hNe' :
          (tick != ({ u with chosen := core.num.Usize.MAX } :
            fictionet_layer_udp.Udp UM U P Rows Addr).deferred_at) ≠ true := hNe
      rw [ite_false_eq hNe', udp_next_sender_deferred_with_chosen, hNext, bind_ok, bind_ok]
      rfl

private theorem udp_prepare_eq_some
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (tick : U64) {why}
    (hErr : u.send_error = some why) :
    (udpLayer mem).prepare u tick = ok (none, { u with chosen := core.num.Usize.MAX }) := by
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    mem u tick = _
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [hErr]

private def udpPrepareMsg
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (self1 : fictionet_layer_udp.Udp UM U P Rows Addr)
    (at1 : Usize) (m : fictionet_layer_udp.Meta) :
    Result (Option (layer.Header (IpSend U32 Unit)) ×
      fictionet_layer_udp.Udp UM U P Rows Addr) := do
  let b ← fictionet_layer_udp.unspecified_source mem m self1.bootstrap
  if b then fictionet_layer_udp.Udp.prepare_unspecified mem self1 at1 m
  else
    let b1 ← fictionet_layer_udp.Udp.sendable mem self1 m
    if b1 then
      let «local» ← fictionet_layer_udp.resolved m.local self1.source4 self1.source6
      let i ← fictionet_layer_udp.HEADER + m.len
      let is ← fictionet_layer_udp.send_of «local» m.remote m.entry i false
      ok (some { len := i, requested := is, least := 0#usize },
        { self1 with chosen := at1 })
    else ok (none, { self1 with chosen := core.num.Usize.MAX })

private def udpPrepareTail
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (self1 : fictionet_layer_udp.Udp UM U P Rows Addr)
    (oAt : Option Usize) :
    Result (Option (layer.Header (IpSend U32 Unit)) ×
      fictionet_layer_udp.Udp UM U P Rows Addr) :=
  match oAt with
  | none => ok (none, { self1 with chosen := core.num.Usize.MAX })
  | some at1 => do
    let o ← fictionet_layer_udp.Udp.first mem self1 at1
    match o with
    | none => ok (none, { self1 with chosen := core.num.Usize.MAX })
    | some m => udpPrepareMsg mem self1 at1 m

private theorem udpPrepareTail_some
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (self1 : fictionet_layer_udp.Udp UM U P Rows Addr) (at1 : Usize) :
    udpPrepareTail mem self1 (some at1) =
      (do
        let o ← fictionet_layer_udp.Udp.first mem self1 at1
        match o with
        | none => ok (none, { self1 with chosen := core.num.Usize.MAX })
        | some m => udpPrepareMsg mem self1 at1 m) := rfl

private theorem udp_prepare_eq_none
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u : fictionet_layer_udp.Udp UM U P Rows Addr) (tick : U64)
    (hErr : u.send_error = none) :
    (udpLayer mem).prepare u tick =
      (do
        let (self1, «at») ← udpSelect mem u tick
        udpPrepareTail mem self1 «at») := by
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    mem u tick = _
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udpSelect udpPrepareTail udpPrepareMsg
  rw [hErr]
  rfl

/-- Any `Udp.prepare` that returns `none` is unconditionally idempotent at the
same tick: clearing stale `deferred_at` and setting `chosen := Usize.MAX`
reaches a fixed point that re-executes the exact same branch without touching
rows or requiring an unchosen-socket precondition. -/
theorem udp_prepare_none_idempotent
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {tick : U64}
    (h : (udpLayer mem).prepare u tick = ok (none, idleUdp)) :
    (udpLayer mem).prepare idleUdp tick = ok (none, idleUdp) := by
  cases hErr : u.send_error with
  | some why =>
    rw [udp_prepare_eq_some mem u tick hErr] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
    exact udp_prepare_eq_some mem { u with chosen := core.num.Usize.MAX } tick hErr
  | none =>
    rw [udp_prepare_eq_none mem u tick hErr] at h
    obtain ⟨⟨u1, oAt⟩, hSel, hTail⟩ := Library.bind_ok_inv h
    obtain ⟨hU1Err, hU1Sel⟩ := udp_select_idempotent mem hSel
    have hU1ErrNone : u1.send_error = none := hU1Err.trans hErr
    cases oAt with
    | none =>
      unfold udpPrepareTail at hTail
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
      rw [udp_prepare_eq_none mem { u1 with chosen := core.num.Usize.MAX } tick hU1ErrNone,
        hU1Sel, bind_ok]
      rfl
    | some at1 =>
      unfold udpPrepareTail at hTail
      obtain ⟨oFirst, hFirst, hTail⟩ := Library.bind_ok_inv hTail
      cases oFirst with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
        rw [udp_prepare_eq_none mem { u1 with chosen := core.num.Usize.MAX } tick hU1ErrNone,
          hU1Sel, bind_ok]
        change udpPrepareTail mem { u1 with chosen := core.num.Usize.MAX } (some at1) = _
        rw [udpPrepareTail_some, udp_first_with_chosen, hFirst, bind_ok]
      | some m =>
        unfold udpPrepareMsg at hTail
        obtain ⟨bUnspec, hUnspec, hTail⟩ := Library.bind_ok_inv hTail
        cases bUnspec with
        | true =>
          rw [ite_true_eq rfl] at hTail
          unfold fictionet_layer_udp.Udp.prepare_unspecified at hTail
          obtain ⟨bSendU, hSendU, hTail⟩ := Library.bind_ok_inv hTail
          cases bSendU with
          | true =>
            rw [ite_true_eq rfl] at hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            cases (Prod.mk.inj (Library.ok_inj hTail)).1
          | false =>
            rw [ite_false_eq Bool.false_ne_true] at hTail
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
            rw [udp_prepare_eq_none mem { u1 with chosen := core.num.Usize.MAX } tick hU1ErrNone,
              hU1Sel, bind_ok]
            change udpPrepareTail mem { u1 with chosen := core.num.Usize.MAX } (some at1) = _
            rw [udpPrepareTail_some, udp_first_with_chosen, hFirst, bind_ok]
            change udpPrepareMsg mem { u1 with chosen := core.num.Usize.MAX } at1 m = _
            unfold udpPrepareMsg
            have hUnspec' : fictionet_layer_udp.unspecified_source mem m
                ({ u1 with chosen := core.num.Usize.MAX } :
                  fictionet_layer_udp.Udp UM U P Rows Addr).bootstrap = ok true := hUnspec
            rw [hUnspec', bind_ok, ite_true_eq rfl]
            unfold fictionet_layer_udp.Udp.prepare_unspecified
            rw [udp_sendable_unspecified_with_chosen, hSendU, bind_ok,
              ite_false_eq Bool.false_ne_true]
        | false =>
          rw [ite_false_eq Bool.false_ne_true] at hTail
          obtain ⟨bSend, hSend, hTail⟩ := Library.bind_ok_inv hTail
          cases bSend with
          | true =>
            rw [ite_true_eq rfl] at hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            cases (Prod.mk.inj (Library.ok_inj hTail)).1
          | false =>
            rw [ite_false_eq Bool.false_ne_true] at hTail
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
            rw [udp_prepare_eq_none mem { u1 with chosen := core.num.Usize.MAX } tick hU1ErrNone,
              hU1Sel, bind_ok]
            change udpPrepareTail mem { u1 with chosen := core.num.Usize.MAX } (some at1) = _
            rw [udpPrepareTail_some, udp_first_with_chosen, hFirst, bind_ok]
            change udpPrepareMsg mem { u1 with chosen := core.num.Usize.MAX } at1 m = _
            unfold udpPrepareMsg
            have hUnspec' : fictionet_layer_udp.unspecified_source mem m
                ({ u1 with chosen := core.num.Usize.MAX } :
                  fictionet_layer_udp.Udp UM U P Rows Addr).bootstrap = ok false := hUnspec
            rw [hUnspec', bind_ok, ite_false_eq Bool.false_ne_true,
              udp_sendable_with_chosen, hSend, bind_ok, ite_false_eq Bool.false_ne_true]

/-! ## Section 2: UDP primary-leg `Nothing` inversion and turn fallback -/

private theorem prepare_udp_ip_none_inv {s s1 : Stack R MB}
    {u u1 : fictionet_layer_udp.Udp UM U P Rows Addr}
    (h : tx.Stack.prepare_udp_ip Udp s u = ok (.None, s1, u1)) :
    s1 = s ∧ (udpLayer Udp).prepare u s.last_now = ok (none, u1) := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, u'⟩, hPrep, hRest⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hRest
    obtain ⟨_, rfl, rfl⟩ := hRest
    exact ⟨rfl, hPrep⟩
  | some unit =>
    obtain ⟨hdr, _, hRest⟩ := Library.bind_ok_inv hRest
    cases hdr with
    | Now ipHdr =>
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Later =>
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Never why =>
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      cases (Prod.mk.inj (Library.ok_inj hRest)).1

private theorem prepare_udp_eth_unit_ne_none {s s1 : Stack R MB}
    {u u1 : fictionet_layer_udp.Udp UM U P Rows Addr} {tick : U64}
    {unit : layer.Header (IpSend U32 Unit)}
    (h : tx.Stack.prepare_udp_eth_unit Udp s u tick unit = ok (.None, s1, u1)) : False := by
  unfold tx.Stack.prepare_udp_eth_unit at h
  obtain ⟨⟨hdr, ip1⟩, _, hRest⟩ := Library.bind_ok_inv h
  cases hdr with
  | Now ipHdr =>
    obtain ⟨⟨st, l1⟩, _, hRest⟩ := Library.bind_ok_inv hRest
    cases st with
    | Now mac =>
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      split at hRest <;> cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Later =>
      obtain ⟨⟨_, _⟩, _, hRest⟩ := Library.bind_ok_inv hRest
      cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Never why =>
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
      cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | Later =>
    obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
    obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
    cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | Never why =>
    obtain ⟨_, _, hRest⟩ := Library.bind_ok_inv hRest
    cases (Prod.mk.inj (Library.ok_inj hRest)).1

private theorem prepare_udp_eth_none_inv {s s1 : Stack R MB}
    {u u1 : fictionet_layer_udp.Udp UM U P Rows Addr}
    (h : tx.Stack.prepare_udp_eth Udp s u = ok (.None, s1, u1)) :
    s1 = s ∧ (udpLayer Udp).prepare u s.last_now = ok (none, u1) := by
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, u'⟩, hPrep, hRest⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hRest
    obtain ⟨_, rfl, rfl⟩ := hRest
    exact ⟨rfl, hPrep⟩
  | some unit =>
    exact (prepare_udp_eth_unit_ne_none hRest).elim

/-- Whenever `udp_step` returns `Went.Nothing` (bare IP or Ethernet), the
interface state and device are unchanged and the socket set records the exact
idle `Udp.prepare` writeback. -/
theorem udp_step_nothing_inv {isIp : Bool}
    {s s1 : iface.InterfaceOf R MB} {dev dev1 : D} {set set1 : Sockets}
    (ran : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (.Nothing, s1, dev1, set1)) :
    s1 = s ∧ dev1 = dev ∧
    ∃ idleUdp,
      (udpLayer Udp).prepare set.udp.udp s.stack.last_now = ok (none, idleUdp) ∧
      set1 = { set with udp := { set.udp with udp := idleUdp } } := by
  unfold iface.egress.InterfaceOf.udp_step at ran
  cases isIp with
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨uis, st, u⟩, hPrep, hRest⟩ := Library.bind_ok_inv ran
    cases uis with
    | None =>
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨_, rfl, rfl, rfl⟩ := hRest
      obtain ⟨rfl, hIdle⟩ := prepare_udp_ip_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, u, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Emit plan =>
      obtain ⟨⟨b, _, _, _⟩, _, hRest⟩ := Library.bind_ok_inv hRest
      cases b <;> cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨⟨ues, st, u⟩, hPrep, hRest⟩ := Library.bind_ok_inv ran
    cases ues with
    | None =>
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨_, rfl, rfl, rfl⟩ := hRest
      obtain ⟨rfl, hIdle⟩ := prepare_udp_eth_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, u, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Emit plan =>
      obtain ⟨⟨b, _, _, _⟩, _, hRest⟩ := Library.bind_ok_inv hRest
      cases b <;> cases (Prod.mk.inj (Library.ok_inj hRest)).1

/-- On UDP's turn with `tcpDue = true`, `udp_turn` returning `Went.Nothing`
executes a single idle `udp_step`: no frames are sent, `changed` is unchanged,
and the output socket set carries the exact idle `Udp.prepare` writeback. -/
theorem udp_turn_nothing_when_tcp_due {isIp : Bool}
    {s s1 : iface.InterfaceOf R MB} {dev dev1 : D} {set set1 : Sockets}
    {changed changed1 : Bool}
    (ran : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set true changed =
      ok (.Nothing, s1, dev1, set1, changed1)) :
    s1 = s ∧ dev1 = dev ∧ changed1 = changed ∧
    ∃ idleUdp,
      (udpLayer Udp).prepare set.udp.udp s.stack.last_now = ok (none, idleUdp) ∧
      set1 = { set with udp := { set.udp with udp := idleUdp } } := by
  obtain ⟨finalSent, run, hChg⟩ := udp_turn_to_run ran
  cases run with
  | stop _ step =>
    obtain ⟨rfl, rfl, idleUdp, hIdle, rfl⟩ := udp_step_nothing_inv step
    exact ⟨rfl, rfl, by simpa only [Bool.or_false] using hChg, idleUdp, hIdle, rfl⟩
  | sentMore _ noYield _ => cases noYield

/-- Decompose `InterfaceOf.turn` on UDP's turn (`s.stack.turn = .Second`) with
`tcpDue = true` into the TCP fallback call `tcp_turn ... false changed` for
both skipped UDP (`udpMay = false`) and actual idle UDP (`udpMay = true`,
`udp_turn` returned `Went.Nothing`). -/
theorem turn_udp_first_to_tcp_fallback {isIp udpMay changed changed' : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    (udpFirst : s.stack.turn = .Second)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (true, udpMay) changed =
      ok (went, s', dev', set', changed'))
    (udpNothing :
      if udpMay then
        ∃ s1 dev1 set1 c1,
          iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set true changed =
            ok (.Nothing, s1, dev1, set1, c1)
      else
        (udpLayer Udp).prepare set.udp.udp s.stack.last_now = ok (none, set.udp.udp)) :
    ∃ idleUdp midSet,
      (udpLayer Udp).prepare set.udp.udp s.stack.last_now = ok (none, idleUdp) ∧
      midSet = { set with udp := { set.udp with udp := idleUdp } } ∧
      iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev midSet false changed =
        ok (went, s', dev', set', changed') := by
  rw [turn_udp_first_eq isIp driver tcp udp s now dev set true udpMay changed udpFirst] at returned
  cases udpMay with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at returned udpNothing
    exact ⟨set.udp.udp, set, udpNothing, by cases set; rfl, returned⟩
  | true =>
    simp only [↓reduceIte] at returned udpNothing
    obtain ⟨s1, dev1, set1, c1, hUdp⟩ := udpNothing
    rw [hUdp, bind_ok] at returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨rfl, rfl, rfl, idleUdp, hIdle, rfl⟩ := udp_turn_nothing_when_tcp_due hUdp
    exact ⟨idleUdp, { set with udp := { set.udp with udp := idleUdp } }, hIdle, rfl, returned⟩

/-! ## Section 3: Unified fallback preparation (`TcpFallbackPrep`) -/

/-- Shared fallback preparation state on UDP's turn (`turn = .Second`) covering
all four cursor × UDP combinations (`exact` / `afterLowerIdle` × skipped UDP /
actual idle `udp_turn`). -/
structure TcpFallbackPrep
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : Point) (nativeStart : State)
    (networkPending : layer.Pending (Frame U32))
    (idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr) : Prop where
  beforeRelated : RelatedByRows
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    before.concrete.ifaceState before.concrete.sockets before.control before.joined
  udpFirst : nativeStart.ifaceState.stack.turn = .Second
  turnEq : nativeStart.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn
  clockEq : nativeStart.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now
  deviceEq : nativeStart.dev = before.concrete.dev
  facadeEq : nativeStart.ifaceState =
    { before.concrete.ifaceState with stack := nativeStart.ifaceState.stack }
  tcpSame : nativeStart.sockets.tcp.host = before.concrete.sockets.tcp.host
  udpIdle : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
    before.concrete.sockets.udp.udp nativeStart.ifaceState.stack.last_now = ok (none, idleUdp)
  udpWrite : nativeStart.sockets.udp.udp = idleUdp
  quiet : chainPrepare R MB
    (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
    nativeStart.ifaceState.stack.last_now =
    ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩)

/-- Exact cursor + skipped UDP (`udp_may = false`). -/
theorem TcpFallbackPrep.ofExactSkipped {before : Point}
    {networkPending : layer.Pending (Frame U32)}
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (udpFirst : before.concrete.ifaceState.stack.turn = .Second)
    (udpIdle : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, before.concrete.sockets.udp.udp))
    (quiet : chainPrepare R MB
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip,
        networkPending⟩)) :
    TcpFallbackPrep tcp udp before before.concrete networkPending before.concrete.sockets.udp.udp where
  beforeRelated := beforeRelated
  udpFirst := udpFirst
  turnEq := rfl
  clockEq := rfl
  deviceEq := rfl
  facadeEq := by cases before.concrete.ifaceState; rfl
  tcpSame := rfl
  udpIdle := udpIdle
  udpWrite := rfl
  quiet := quiet

/-- Exact cursor + actual idle `udp_turn` returning `Went.Nothing`. -/
theorem TcpFallbackPrep.ofExactUdpIdle {isIp changed changed1 : Bool}
    {before : Point} {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    {networkPending : layer.Pending (Frame U32)}
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (udpFirst : before.concrete.ifaceState.stack.turn = .Second)
    (udpRan : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets true changed = ok (.Nothing, s1, dev1, set1, changed1))
    (quiet : chainPrepare R MB
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip,
        networkPending⟩)) :
    ∃ idleUdp,
      set1 = { before.concrete.sockets with udp := { before.concrete.sockets.udp with udp := idleUdp } } ∧
      TcpFallbackPrep tcp udp before ⟨s1, dev1, set1⟩ networkPending idleUdp := by
  obtain ⟨rfl, rfl, _, idleUdp, hIdle, rfl⟩ := udp_turn_nothing_when_tcp_due udpRan
  exact ⟨idleUdp, rfl,
    { beforeRelated := beforeRelated
      udpFirst := udpFirst
      turnEq := rfl
      clockEq := rfl
      deviceEq := rfl
      facadeEq := by cases before.concrete.ifaceState; rfl
      tcpSame := rfl
      udpIdle := hIdle
      udpWrite := rfl
      quiet := quiet }⟩

/-- After-idle-lower cursor + skipped UDP (`udp_may = false`). -/
theorem TcpFallbackPrep.ofAfterLowerSkipped {before ready : Point}
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ifaceEq : ready.concrete.ifaceState =
      { before.concrete.ifaceState with stack := ready.concrete.ifaceState.stack })
    (udpFirst : ready.concrete.ifaceState.stack.turn = .Second)
    (udpIdle : (udpLayer Udp).prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (none, ready.concrete.sockets.udp.udp)) :
    TcpFallbackPrep tcp udp before ready.concrete ready.control.networkPending
      ready.concrete.sockets.udp.udp := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated lower
  exact
    { beforeRelated := beforeRelated
      udpFirst := udpFirst
      turnEq := turn
      clockEq := clock
      deviceEq := device
      facadeEq := ifaceEq
      tcpSame := congrArg (fun ss => ss.tcp.host) socketsEq
      udpIdle := by simpa only [socketsEq] using udpIdle
      udpWrite := rfl
      quiet := prepared }

/-- After-idle-lower cursor + actual idle `udp_turn` returning `Went.Nothing`. -/
theorem TcpFallbackPrep.ofAfterLowerUdpIdle {isIp changed changed1 : Bool}
    {before ready : Point} {s1 : iface.InterfaceOf R MB} {dev1 : D} {set1 : Sockets}
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows rowOps ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (ifaceEq : ready.concrete.ifaceState =
      { before.concrete.ifaceState with stack := ready.concrete.ifaceState.stack })
    (udpFirst : ready.concrete.ifaceState.stack.turn = .Second)
    (udpRan : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets true changed = ok (.Nothing, s1, dev1, set1, changed1)) :
    ∃ idleUdp,
      set1 = { ready.concrete.sockets with udp := { ready.concrete.sockets.udp with udp := idleUdp } } ∧
      TcpFallbackPrep tcp udp before ⟨s1, dev1, set1⟩ ready.control.networkPending idleUdp := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated lower
  obtain ⟨rfl, rfl, _, idleUdp, hIdle, rfl⟩ := udp_turn_nothing_when_tcp_due udpRan
  exact ⟨idleUdp, rfl,
    { beforeRelated := beforeRelated
      udpFirst := udpFirst
      turnEq := turn
      clockEq := clock
      deviceEq := device
      facadeEq := ifaceEq
      tcpSame := congrArg (fun ss => ss.tcp.host) socketsEq
      udpIdle := by simpa only [socketsEq] using hIdle
      udpWrite := rfl
      quiet := prepared }⟩

end StackGlue.Poll

import StackProofs.Top.Glue.PollEntrySocketSyncSpec
import StackProofs.Top.Glue.PollEntryAddressedPulls
import StackProofs.Top.Glue.PollEntrySync
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources

/-! Native factorization and joined-layer replay of `InterfaceOf.sync_sockets_slow`,
feeding `PrefixOperations.syncSocketsSlow` and `PrefixLive.of_operations`.

Factors the observed UDP source/address write, pre-size pending UDP error drain
(`set_sizes_loop0`, including exact commutation ahead of the source/address write
when `send_error = none ∨ send_error_at ≠ UNFIT`), `Udp.set_sizes` (with exact
zero-send no-drop), post-size unfit/failed UDP error drain (`set_sizes_loop1`),
`Udp.check_sources`, `Tcp.set_device_mtu` (skipped when `s.cx.device_ip_mtu =
ss.tcp.host.device_mtu`), and `SocketSet.unblocked_cold` (replayed by
`ChainScheduleCall.unblock`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Exact 7-step native factorization of `InterfaceOf.sync_sockets_slow`:
observed UDP address/source write, pre-size error drain, `Udp.set_sizes`,
post-size error drain, `Udp.check_sources`, `Tcp.set_device_mtu`, and
transport-pair unblocking. -/
structure SyncSocketsSlowSteps
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Socks)
    (addrs' : Addr) (uPre uSized uDrained uChecked : UdpState)
    (tMtu : TcpState) : Prop where
  setAddresses : udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs'
  preDrain : UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now
    { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
    uPre
  preDrainEmpty : uPre.send_error = none
  setSizes : fictionet_layer_udp.Udp.set_sizes udp.fictionet_layer_udpmemoryMemoryInst
    uPre s.stack.sizes.1 s.stack.sizes.2 = ok uSized
  postDrain : UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now
    uSized uDrained
  postDrainEmpty : uDrained.send_error = none
  checkSources : fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
    uDrained = ok uChecked
  setDeviceMtu : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
    ss.tcp.host s.cx.device_ip_mtu = ok tMtu
  unblocked : ∀ turn holder,
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
      ⟨tMtu, fictionet_layer_tcp.PROTOCOL, uChecked, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
      ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
        turn, holder⟩

/-- Factor any successful `InterfaceOf.sync_sockets_slow` into its exact 7
layer-level steps. -/
theorem sync_sockets_slow_factor
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ addrs' uPre uSized uDrained uChecked tMtu,
      SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu := by
  unfold iface.InterfaceOf.sync_sockets_slow at run
  simp only [StackEffect.sources_eq, StackEffect.sizes_eq, StackEffect.last_now_eq, StackEffect.addresses_eq,
  StackEffect.config_gen_eq] at run
  rcases hsrc : s.stack.sources with ⟨v4, v6⟩
  rcases hsz : s.stack.sizes with ⟨s4, s6⟩
  rw [hsrc, hsz] at run
  simp only [Std.bind_ok] at run
  obtain ⟨addrs', haddr, run⟩ := Library.bind_ok_inv run
  obtain ⟨udp1, hsizes, run⟩ := Library.bind_ok_inv run
  obtain ⟨uChecked, hchk, run⟩ := Library.bind_ok_inv run
  obtain ⟨tMtu, hmtu, run⟩ := Library.bind_ok_inv run
  obtain ⟨acquiring, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨gen', _, run⟩ := Library.bind_ok_inv run
  have hunb : ∀ turn holder,
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
        ⟨tMtu, fictionet_layer_tcp.PROTOCOL, uChecked, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
        ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩ := by
    intro turn holder
    have hupper : (socketUpper tcp udp).unblocked
        { ss with
          tcp := { ss.tcp with host := tMtu },
          udp := { udp1 with udp := uChecked },
          config_gen := gen' } = ok ss' := run
    exact (pair_unblocked_socket_eq tcp udp turn holder hupper).1
  unfold sockets.udp.UdpSockets.set_sizes at hsizes
  obtain ⟨out0, hloop0, hsizes⟩ := Library.bind_ok_inv hsizes
  obtain ⟨uSized, hsetSizes, hsizes⟩ := Library.bind_ok_inv hsizes
  obtain ⟨_, _, hsizes⟩ := Library.bind_ok_inv hsizes
  obtain ⟨_, _, hsizes⟩ := Library.bind_ok_inv hsizes
  obtain ⟨out1, hloop1, hsizes⟩ := Library.bind_ok_inv hsizes
  cases Library.ok_inj hsizes
  obtain ⟨hpre, hpreNone, -, -, -, -, -⟩ :=
    set_sizes_loop0_to_drain udp s.stack.last_now
      { ss.udp with udp := { ss.udp.udp with source4 := v4, source6 := v6, addresses := addrs' } }
      out0 hloop0
  obtain ⟨hpost, hpostNone, -⟩ := set_sizes_loop1_to_drain udp s.stack.last_now _ out1 hloop1
  refine ⟨addrs', _, uSized, _, uChecked, tMtu,
    { setAddresses := haddr
      preDrain := by rw [hsrc]; exact hpre
      preDrainEmpty := hpreNone
      setSizes := by rw [hsz]; exact hsetSizes
      postDrain := hpost
      postDrainEmpty := hpostNone
      checkSources := hchk
      setDeviceMtu := hmtu
      unblocked := hunb }⟩

private theorem udp_refuse_sources_commute
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : UdpState} {v4 : U32} {v6 : U128} {addrs : Addr} {at_ : Usize}
    (run : fictionet_layer_udp.Udp.refuse udpMem
      { u with source4 := v4, source6 := v6, addresses := addrs } at_ = ok u') :
    ∃ uOld, fictionet_layer_udp.Udp.refuse udpMem u at_ = ok uOld ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } := by
  unfold fictionet_layer_udp.Udp.refuse at run ⊢
  obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
  simp only [hrm, Std.bind_ok]
  cases o with
  | none =>
    cases Library.ok_inj run
    exact ⟨{ u with rows := back none }, rfl, rfl⟩
  | some s =>
    obtain ⟨q, hpop, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    refine ⟨{ u with rows := back (some { s with wait_v6 := .None, tx := q }) }, ?_, rfl⟩
    show Std.bind (fictionet_layer_udp.Queue.pop _ _ _ _ s.tx) _ = _
    rw [hpop, Std.bind_ok]

/-- `Udp.queue_failed_v6` never reads `source4`, `source6`, or `addresses`, so it
commutes with writing observed sources and addresses, and any error it queues
has `send_error_at ≠ UNFIT`. -/
theorem udp_queue_failed_v6_sources_commute
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : UdpState} {v4 : U32} {v6 : U128} {addrs : Addr}
    (noErr : u.send_error = none)
    (run : fictionet_layer_udp.Udp.queue_failed_v6 udpMem
      { u with source4 := v4, source6 := v6, addresses := addrs } = ok u') :
    ∃ uOld, fictionet_layer_udp.Udp.queue_failed_v6 udpMem u = ok uOld ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } ∧
      (uOld.send_error = none ∨ uOld.send_error_at ≠ fictionet_layer_udp.UNFIT) := by
  unfold fictionet_layer_udp.Udp.queue_failed_v6 at run ⊢
  simp only [noErr, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run ⊢
  obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨res, hloop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have hcomm : ∀ at_ res,
      fictionet_layer_udp.Udp.queue_failed_v6_loop udpMem u.rows u.turn u.chosen v4 v6 addrs
        u.size4_max u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds
        u.deferred_at u.bootstrap u.too_big u.config cnt at_ = ok res →
      ∃ resOld,
        fictionet_layer_udp.Udp.queue_failed_v6_loop udpMem u.rows u.turn u.chosen
          u.source4 u.source6 u.addresses u.size4_max u.size6_max none u.send_error_at
          u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap u.too_big u.config cnt at_ = ok resOld ∧
        res = (resOld.1, resOld.2.1, resOld.2.2.1, v4, v6, addrs,
          resOld.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.1,
          resOld.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.1,
          resOld.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.1,
          resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ∧
        (resOld.2.2.2.2.2.2.2.2.1 = none ∨
          resOld.2.2.2.2.2.2.2.2.2.1 ≠ fictionet_layer_udp.UNFIT) := by
    apply fictionet_layer_udp.Udp.queue_failed_v6_loop.fixpoint_induct udpMem u.rows u.turn u.chosen
      v4 v6 addrs u.size4_max u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds
      u.deferred_at u.bootstrap u.too_big u.config cnt
      (motive := fun loop => ∀ at_ res, loop at_ = ok res →
        ∃ resOld,
          fictionet_layer_udp.Udp.queue_failed_v6_loop udpMem u.rows u.turn u.chosen
            u.source4 u.source6 u.addresses u.size4_max u.size6_max none u.send_error_at
            u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap u.too_big u.config cnt at_ = ok resOld ∧
          res = (resOld.1, resOld.2.1, resOld.2.2.1, v4, v6, addrs,
            resOld.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.1,
            resOld.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.1,
            resOld.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.1,
            resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ∧
          (resOld.2.2.2.2.2.2.2.2.1 = none ∨
            resOld.2.2.2.2.2.2.2.2.2.1 ≠ fictionet_layer_udp.UNFIT))
    · exact Loop.answers_admissible1 _
    · intro loop ih at_ res hstep
      dsimp only at hstep
      rw [fictionet_layer_udp.Udp.queue_failed_v6_loop.eq_def]
      split at hstep
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨o2, hrow, hstep⟩ := Library.bind_ok_inv hstep
        simp only [hrow, Std.bind_ok]
        cases o2 with
        | none =>
          obtain ⟨at1, hat1, hstep⟩ := Library.bind_ok_inv hstep
          simp only [hat1, Std.bind_ok]
          exact ih at1 res hstep
        | some s =>
          obtain ⟨b, hb, hstep⟩ := Library.bind_ok_inv hstep
          simp only [hb, Std.bind_ok]
          split at hstep
          · rename_i hfailed
            simp only [hfailed, ↓reduceIte]
            split at hstep
            · rename_i hne
              simp only [hne, ↓reduceIte]
              obtain ⟨self1, href, hstep⟩ := Library.bind_ok_inv hstep
              cases Library.ok_inj hstep
              let u0 : UdpState := { u with send_error := none }
              obtain ⟨uRef, hrefOld, hselfEq⟩ := udp_refuse_sources_commute udpMem (u := u0) href
              have hneUnfit : at_ ≠ fictionet_layer_udp.UNFIT := by
                intro heq
                have hltVal : at_.val < cnt.val := hlt
                rw [heq] at hltVal
                have hcn := cnt.hBounds
                simp only [fictionet_layer_udp.UNFIT, core.num.Usize.MAX] at hltVal
                scalar_tac
              refine ⟨_, by rw [hrefOld, Std.bind_ok], ?_, Or.inr hneUnfit⟩
              rw [hselfEq]
            · rename_i hne
              simp only [hne]
              obtain ⟨at1, hat1, hstep⟩ := Library.bind_ok_inv hstep
              simp only [hat1, Std.bind_ok]
              exact ih at1 res hstep
          · rename_i hfailed
            simp only [hfailed]
            obtain ⟨at1, hat1, hstep⟩ := Library.bind_ok_inv hstep
            simp only [hat1, Std.bind_ok]
            exact ih at1 res hstep
      · rename_i hlt
        simp only [hlt, ↓reduceIte]
        cases Library.ok_inj hstep
        exact ⟨_, rfl, rfl, Or.inl rfl⟩
  obtain ⟨resOld, hloopOld, hresEq, hne⟩ := hcomm 0#usize res hloop
  let uOld : UdpState :=
    { rows := resOld.1, turn := resOld.2.1, chosen := resOld.2.2.1,
      source4 := resOld.2.2.2.1, source6 := resOld.2.2.2.2.1,
      addresses := resOld.2.2.2.2.2.1, size4_max := resOld.2.2.2.2.2.2.1,
      size6_max := resOld.2.2.2.2.2.2.2.1, send_error := resOld.2.2.2.2.2.2.2.2.1,
      send_error_at := resOld.2.2.2.2.2.2.2.2.2.1,
      ephemeral_key := resOld.2.2.2.2.2.2.2.2.2.2.1,
      ephemeral_binds := resOld.2.2.2.2.2.2.2.2.2.2.2.1,
      deferred_at := resOld.2.2.2.2.2.2.2.2.2.2.2.2.1,
      bootstrap := resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      too_big := resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, config := resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  refine ⟨uOld, ?_, ?_, hne⟩
  · simp only [hcnt, Std.bind_ok, hloopOld]; rfl
  · rw [hresEq]

/-- Exact pre-drain commutation: when `u.send_error = none ∨ u.send_error_at ≠ UNFIT`
(which holds throughout `SimConfig`), `set_sizes_loop0` after writing observed
`(v4, v6, addrs)` runs the exact same `UdpSendErrorDrain` directly on `u`
(under the original configuration!) before writing `(v4, v6, addrs)`. -/
theorem udp_send_error_drain_sources_commute
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {now : U64} {u uPre : UdpState} {v4 : U32} {v6 : U128} {addrs : Addr}
    (notUnfit : u.send_error = none ∨ u.send_error_at ≠ fictionet_layer_udp.UNFIT)
    (drain : UdpSendErrorDrain udpMem now
      { u with source4 := v4, source6 := v6, addresses := addrs } uPre) :
    ∃ uPreOld,
      UdpSendErrorDrain udpMem now u uPreOld ∧
      uPreOld.send_error = none ∧
      uPre = { uPreOld with source4 := v4, source6 := v6, addresses := addrs } := by
  generalize hstart : ({ u with source4 := v4, source6 := v6, addresses := addrs } : UdpState) = start at drain
  induction drain generalizing u with
  | done noErr =>
    subst hstart
    exact ⟨u, .done noErr, noErr, rfl⟩
  | @step _ mid _ why p someErr hpull rest ih =>
    subst hstart
    have hsomeErr : u.send_error = some _ := someErr
    have hnotUnfit : u.send_error_at ≠ fictionet_layer_udp.UNFIT := by
      rcases notUnfit with hnone | hne
      · rw [hnone] at hsomeErr; cases hsomeErr
      · exact hne
    dsimp only [
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at hpull
    unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hpull
    simp only [hsomeErr, hnotUnfit, ↓reduceIte] at hpull
    obtain ⟨mid', hqf, hok⟩ := Library.bind_ok_inv hpull
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    let u0 : UdpState := { u with send_error := none }
    obtain ⟨midOld, hqfOld, hmidEq, hnotUnfitMid⟩ :=
      udp_queue_failed_v6_sources_commute udpMem (u := u0) rfl hqf
    dsimp only [u0] at hqfOld
    have hpullOld : (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        udpMem).pull u now =
          ok (.Up (.IpResult (some u.send_error_at) (.Refused why)), midOld) := by
      dsimp only [
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple]
      unfold
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      simp only [hsomeErr, hnotUnfit, ↓reduceIte, hqfOld, Std.bind_ok]
    obtain ⟨uPreOld, hrestOld, hnoneOld, huPreEq⟩ := ih hnotUnfitMid hmidEq.symm
    exact ⟨uPreOld, .step hsomeErr hpullOld hrestOld, hnoneOld, huPreEq⟩

/-- Zero-send specialization of `Udp.set_sizes`: when all send queues are empty
(`PrefixUdp mem 0#usize u`, equivalently `waiting = false`) and `u.send_error = none`,
`Udp.set_sizes` writes only `size4_max` and `size6_max` with zero drops and
leaves `send_error = none` (so `set_sizes_loop1` takes 0 steps). -/
theorem udp_set_sizes_zero_send_no_drop
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {u u' : UdpState} {z4 z6 : Usize}
    (zeroSend : PrefixUdp udpMem 0#usize u)
    (noErr : u.send_error = none)
    (run : fictionet_layer_udp.Udp.set_sizes udpMem u z4 z6 = ok u') :
    u' = { u with size4_max := z4, size6_max := z6 } ∧ u'.send_error = none := by
  unfold fictionet_layer_udp.Udp.set_sizes at run
  simp only [noErr, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
  obtain ⟨n, hcount⟩ := zeroSend.readable
  let uMid : UdpState := { u with size4_max := z4, size6_max := z6, send_error := none }
  have huEq : u' = uMid := udp_drop_unfit_zero_send_eq (u := uMid) hcount (zeroSend.empty n hcount rfl) run
  have hmidEq : uMid = { u with size4_max := z4, size6_max := z6 } := by
    cases u; dsimp only [uMid] at noErr ⊢; rw [← noErr]
  exact ⟨huEq.trans hmidEq, by rw [huEq]⟩

/-- Replay native socket sync, requiring a matching input MTU when TCP sync
calls are disabled. -/
theorem sync_sockets_slow_steps_reach_with_sync_admission
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {addrs' uPre uSized uDrained uChecked tMtu} {allowTcp : Bool}
    (admission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial joined)
    (related : Related s ss control joined)
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial (joinedView s ss' control) := by
  unfold Related at related
  subst joined
  rcases steps with ⟨_, hpre, _, hsizes, hpost, _, hchk, hmtu, hunb⟩
  let tick := s.stack.last_now
  let j0 : Layers := joinedView s ss control
  let j1 : Layers := { j0 with upper := { j0.upper with
    second := { ss.udp.udp with
      source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' } } }
  let j2 : Layers := { j1 with upper := { j1.upper with second := uPre } }
  let j3 : Layers := { j2 with upper := { j2.upper with second := uSized } }
  let j4 : Layers := { j3 with upper := { j3.upper with second := uDrained } }
  let j5 : Layers := { j4 with upper := { j4.upper with second := uChecked } }
  let j6 : Layers := { j5 with upper := { j5.upper with first := tMtu } }
  have r1 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j1 :=
    prior.append (udp_set_sources_reaches_joined tick s.stack.sources.1 s.stack.sources.2 addrs' allowTcp)
  have r2 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j2 :=
    r1.append ((embed ((udp_error_drain_reaches_joined
      (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (joined := j1) hpre).withScheduleCalls)).withSocketSyncCalls allowTcp)
  have r3 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j3 :=
    r2.append (udp_set_sizes_reaches_joined (joined := j2) tick hsizes allowTcp)
  have r4 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j4 :=
    r3.append ((embed ((udp_error_drain_reaches_joined
      (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (joined := j3) hpost).withScheduleCalls)).withSocketSyncCalls allowTcp)
  have r5 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j5 :=
    r4.append (udp_check_sources_reaches_joined (joined := j4) tick hchk allowTcp)
  have r6 : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial j6 := by
    by_cases hsame : s.cx.device_ip_mtu = ss.tcp.host.device_mtu
    · have htEq : tMtu = ss.tcp.host := (Library.ok_inj ((TcpTop.set_device_mtu_same hsame.symm).symm.trans hmtu)).symm
      have hj6 : j6 = j5 := by dsimp only [j6, j5, j4, j3, j2, j1, j0, joinedView]; rw [htEq]
      rw [hj6]; exact r5
    · have hAllowed := admission.resolve_right hsame
      subst allowTcp
      exact r5.append (tcp_set_device_mtu_reaches_joined (joined := j5) tick hmtu)
  have hUnbStep : PollReach tcp udp (openPollApi tcp udp deviceMtu) j6 (joinedView s ss' control) :=
    Reach.call (now := tick) (q := .inr .unblock) (x := .inr true) Reach.start trivial
      (chainScheduleApi.call_unblock (hunb s.stack.turn control.holder))
  exact r6.append ((embed hUnbStep).withSocketSyncCalls allowTcp)

/-- Replay the exact component steps of native socket synchronization. -/
theorem sync_sockets_slow_steps_reach_of_lift
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {addrs' uPre uSized uDrained uChecked tMtu}
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp (chainSocketSyncApi tcp udp api) initial joined)
    (related : Related s ss control joined)
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api) initial (joinedView s ss' control) :=
  sync_sockets_slow_steps_reach_with_sync_admission (.inl rfl) embed prior related steps

/-- Replay `InterfaceOf.sync_sockets_slow` in `openPollSocketSyncApi`,
discharging `PrefixOperations.syncSocketsSlow`. Replays both pending-UDP-error
drains through `openPollApi`'s addressed `UdpPullCall.inr ()`, skips
`TcpSyncCall.setDeviceMtu` when `s.cx.device_ip_mtu = ss.tcp.host.device_mtu`,
and replays `SocketSet.unblocked_cold` through `ChainScheduleCall.unblock`. -/
theorem sync_sockets_slow_reaches_of_lift
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp (chainSocketSyncApi tcp udp api) initial joined)
    (related : Related s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    PollReach tcp udp (chainSocketSyncApi tcp udp api) initial (joinedView s ss' control) := by
  obtain ⟨_, _, _, _, _, _, steps⟩ := sync_sockets_slow_factor run
  exact sync_sockets_slow_steps_reach_of_lift embed prior related steps

/-- Replay native socket sync in the open poll scheduler. -/
theorem sync_sockets_slow_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial (joinedView s ss' control) :=
  sync_sockets_slow_reaches_of_lift (fun traced => traced) prior related run

/-- Pre-drain-first variant of `sync_sockets_slow_reaches_joined`: when
`ss.udp.udp.send_error = none ∨ ss.udp.udp.send_error_at ≠ UNFIT`, replays all
pre-existing pending UDP errors via `openPollApi` BEFORE any UDP config write. -/
theorem sync_sockets_slow_reaches_joined_pre_drain_first
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (notUnfit : ss.udp.udp.send_error = none ∨ ss.udp.udp.send_error_at ≠ fictionet_layer_udp.UNFIT)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial (joinedView s ss' control) := by
  unfold Related at related
  subst joined
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu,
    _, hpre, _, hsizes, hpost, _, hchk, hmtu, hunb⟩ := sync_sockets_slow_factor run
  obtain ⟨uPreOld, hpreOld, _, huPreEq⟩ :=
    udp_send_error_drain_sources_commute udp.fictionet_layer_udpmemoryMemoryInst notUnfit hpre
  let tick := s.stack.last_now
  let j0 : Layers := joinedView s ss control
  let j1 : Layers := { j0 with upper := { j0.upper with second := uPreOld } }
  let j2 : Layers := { j1 with upper := { j1.upper with second := uPre } }
  let j3 : Layers := { j2 with upper := { j2.upper with second := uSized } }
  let j4 : Layers := { j3 with upper := { j3.upper with second := uDrained } }
  let j5 : Layers := { j4 with upper := { j4.upper with second := uChecked } }
  let j6 : Layers := { j5 with upper := { j5.upper with first := tMtu } }
  have r1 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j1 :=
    prior.append ((udp_error_drain_reaches_joined
      (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (joined := j0) hpreOld).withScheduleCalls.withSocketSyncCalls)
  have r2 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j2 := by
    have hstep := udp_set_sources_reaches_joined (tcp := tcp) (udp := udp)
      (api := openPollApi tcp udp deviceMtu) (joined := j1) tick
      s.stack.sources.1 s.stack.sources.2 addrs'
    rw [← huPreEq] at hstep
    exact r1.append hstep
  have r3 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j3 :=
    r2.append (udp_set_sizes_reaches_joined (joined := j2) tick hsizes)
  have r4 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j4 :=
    r3.append ((udp_error_drain_reaches_joined
      (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (joined := j3) hpost).withScheduleCalls.withSocketSyncCalls)
  have r5 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j5 :=
    r4.append (udp_check_sources_reaches_joined (joined := j4) tick hchk)
  have r6 : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j6 := by
    by_cases hsame : s.cx.device_ip_mtu = ss.tcp.host.device_mtu
    · have htEq : tMtu = ss.tcp.host := (Library.ok_inj ((TcpTop.set_device_mtu_same hsame.symm).symm.trans hmtu)).symm
      have hj6 : j6 = j5 := by dsimp only [j6, j5, j4, j3, j2, j1, j0, joinedView]; rw [htEq]
      rw [hj6]; exact r5
    · exact r5.append (tcp_set_device_mtu_reaches_joined (joined := j5) tick hmtu)
  have hUnbStep : PollReach tcp udp (openPollApi tcp udp deviceMtu) j6 (joinedView s ss' control) :=
    Reach.call (now := tick) (q := .inr .unblock) (x := .inr true) Reach.start trivial
      (chainScheduleApi.call_unblock (hunb s.stack.turn control.holder))
  exact r6.append hUnbStep.withSocketSyncCalls

/-- Full `PrefixSteps.syncSocketsSlow` postcondition combining
`sync_sockets_slow_reaches_joined` with `PollEntrySync.PrefixLive.sync`. -/
theorem sync_sockets_slow_prefix_step
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (live : PrefixLive tcp udp
      (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
      s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let j' := joinedView s ss' control
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    (ss.tcp.host.reports_owed = false → ss'.tcp.host.reports_owed = false) ∧
    (sockets.udp.UdpSockets.waiting udp ss.udp = ok false →
      ss'.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp ss'.udp = ok false) ∧
    PrefixLive tcp udp
      (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
      s ss' control j' := by
  have reached := sync_sockets_slow_reaches_joined prior related run
  exact ⟨reached, PrefixLive.sync udpRows live run reached⟩

/-- Lift `PrefixReplay` from `openPollApi` into `openPollSocketSyncApi`. -/
theorem prefixReplay_with_socket_sync
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32} :
    PrefixReplay tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial where
  reportFailedV6 := by
    intro l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
      prior hpull hdeliv hread htFail huFail herr hcb hunb
    let start : Layers := ⟨⟨l0, i0, control.networkPending⟩,
      socketPair u0 turn control.holder, control.transportPending⟩
    have step := failed_v6_report_reaches (R := R) (MB := MB) (tcp := tcp) (udp := udp)
      (initial := start) (deviceMtu := deviceMtu)
      l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
      Reach.start hpull hdeliv hread htFail huFail herr hcb hunb
    exact prior.append step.withSocketSyncCalls
  idleLink := by
    intro init joined tick next prior pull
    have step := idle_link_pull_reaches (R := R) (MB := MB) (tcp := tcp) (udp := udp)
      (initial := joined) (deviceMtu := deviceMtu) Reach.start pull
    exact prior.append step.withSocketSyncCalls
  transportReports := by
    intro init s before after control prior pull
    have step := pull_transports_addressed_reaches (R := R) (MB := MB) (tcp := tcp) (udp := udp)
      (initial := joinedView s before control) (deviceMtu := deviceMtu) Reach.start pull
    exact prior.append step.withSocketSyncCalls

/-- Construct the full `PrefixConfigBridge` for `openPollSocketSyncApi` via
`PrefixLive.of_operations`, with `syncSocketsSlow` completely discharged and
only `routesApplied` and `setAcquiring4` remaining. -/
theorem PrefixLive.of_socket_sync_operations
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (routesApplied : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
        s ss control joined →
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
      let j' := joinedView { s with changed := false, stack := s' } ss control
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
      s'.link.medium = s.stack.link.medium)
    (setAcquiring4 : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (acquiring : Bool) (control : Control) (joined : Layers),
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)
        s ss control joined →
      Stack.set_acquiring4 s.stack acquiring = ok s' →
      let j' := joinedView { s with stack := s' } ss control
      PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j') :
    PrefixConfigBridge tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_operations tcpRows udpRows entries
    prefixReplay_with_socket_sync
    { routesApplied := routesApplied
      syncSocketsSlow := fun _ _ _ _ _ prior related _ run =>
        sync_sockets_slow_reaches_joined prior related run
      setAcquiring4 := setAcquiring4 }

#print axioms sync_sockets_slow_factor
#print axioms udp_queue_failed_v6_sources_commute
#print axioms udp_send_error_drain_sources_commute
#print axioms udp_set_sizes_zero_send_no_drop
#print axioms sync_sockets_slow_steps_reach_of_lift
#print axioms sync_sockets_slow_reaches_of_lift
#print axioms sync_sockets_slow_reaches_joined
#print axioms sync_sockets_slow_reaches_joined_pre_drain_first
#print axioms sync_sockets_slow_prefix_step
#print axioms prefixReplay_with_socket_sync
#print axioms PrefixLive.of_socket_sync_operations

#print axioms sync_sockets_slow_steps_reach_with_sync_admission

end StackGlue.Poll

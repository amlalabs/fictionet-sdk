import StackProofs.Top.Glue.PollBuilderPrePollTcp
import StackProofs.Top.Glue.PollPublicUdpLifecycleSequence
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandles
import StackProofs.Top.Glue.PollPublicUdpLifecycleOps
import UdpLayer.Effect.Own
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.MetaOptions
import UdpLayer.Lemmas.Sim.Ready

/-! # Pre-poll UDP operations from cold builder-order initialization

Proves exact native correspondence, normal/refused receipts, and verified
protocol-model mismatches for pre-poll UDP operations starting from
`BuilderColdStart` (`source4 = 0`, `source6 = 0`, `size4_max = 0`,
`size6_max = 0`, `addresses = NONE`, `payload4_max = payload6_max = Usize.MAX`):
1. `SocketSet.add_udp` (`Ok h` and `Err Full`): exact transport stutter on
   `ColdBuilderTcpLive` and `PollLiveStateByRows`, preserving `UdpSocketTableInv`.
2. `UdpSockets.bind`:
   - Refused returns (`InvalidHandle`, `Unaddressable`, `InvalidState`): exact
     stutter on `ss.udp.udp` and `ColdBuilderTcpLive` / `PollLiveStateByRows`.
   - Admissible wildcard `Ok ()` (`loc.address = none`, first unbound slot, no
     overlapping bound port): matches `Udp.call .Bind` and advances
     `UdpConfiguredStableRel` (keeping `q.sending = []`) and `ColdBuilderTcpLive`.
   - Explicit-address pre-poll `Ok ()` (`loc.address = some a`): proves the
     exact verified mismatch — `Udp.own = ok false` for every `a` and
     `Udp.call .Bind` refuses `.NotLocal`, whereas native `UdpSockets.bind`
     returns `Ok ()` with `row'.address = some a` and `checked = .Missing`.
3. `UdpSockets.send_slice`:
   - `Err TooLarge` is provably unreachable while `payload*_max = Usize.MAX`.
   - Refused returns (`InvalidHandle`, `Unaddressable`, `WouldBlock`): exact
     stutter on `ss.udp.udp`, preserving `UdpConfiguredStableRel` (`q.sending = []`).
   - Normal `Ok ()` pre-poll enqueue: proves the exact verified mismatches
     (`Udp.call .Send` refuses every payload with `DoesNotFit` at `size*_max = 0`,
     and family-zero placeholder `m.local` refutes `CheckedSource.resolved` even
     after `sync_sockets_slow` installs nonzero sources and marks `.Held`).
4. General native correspondence for an already-enqueued family-zero IPv4 or IPv6
   placeholder across `Udp.prepare` and `Udp.emit`, distinguishing original
   queue metadata, `check_sources` result, `prepare`-selected source address,
   and `emit`ted UDP pseudo-header address and payload bytes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop UdpLayerSim UdpLayerRfc
open scoped UdpLayerRfc
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section PrePollUdpMatchesAndRefusals

variable {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

local notation "UdpBundle" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst devMtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init

/-- `SocketSet.add_udp` (`Ok h` and `Err Full`) preserves `UdpSocketTableInv`,
`PrefixUdp.socketReady`, `ColdBuilderTcpLive`, and `PollLiveStateByRows`
without touching `ss.udp.udp`, `ss.tcp`, `ss.config_gen`, or `payload*_max`. -/
theorem builder_pre_poll_add_udp_receipt
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : UdpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {res : core.result.Result sockets.UdpHandle sockets.Full}
    (tableInv : UdpSocketTableInv udp ss.udp)
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (run : sockets.SocketSet.add_udp tcp udp ss = ok (res, ss')) :
    ss'.tcp = ss.tcp ∧ ss'.udp.udp = ss.udp.udp ∧ ss'.config_gen = ss.config_gen ∧
    ss'.udp.payload4_max = ss.udp.payload4_max ∧ ss'.udp.payload6_max = ss.udp.payload6_max ∧
    UdpSocketTableInv udp ss'.udp ∧ PrefixUdp.socketReady udp ss' ∧
    ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss' control joinedShadow := by
  obtain ⟨hUdpEq, hTcpEq, hGenEq, hInv', _⟩ := socketSet_add_udp_spec entriesLaw tableInv run
  have hPay : ss'.udp.payload4_max = ss.udp.payload4_max ∧
      ss'.udp.payload6_max = ss.udp.payload6_max := by
    unfold sockets.SocketSet.add_udp sockets.udp.UdpSockets.add at run
    obtain ⟨⟨_, _⟩, hAdd, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, _, hAdd⟩ := Library.bind_ok_inv hAdd
    obtain ⟨⟨_, _, _⟩, _, hAdd⟩ := Library.bind_ok_inv hAdd
    simp only [Std.uncurry_apply_pair] at hAdd
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hAdd
    exact ⟨rfl, rfl⟩
  have hReady : PrefixUdp.socketReady udp ss' := hInv'.toSocketReady (_tcp := tcp)
  have hEqSocks : withTcpMtu ss' deviceMtu =
      { withTcpMtu ss deviceMtu with udp := ss'.udp } := by
    have hRun := run
    unfold sockets.SocketSet.add_udp at hRun
    obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
    simp only [Std.uncurry_apply_pair] at hRun
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
    rfl
  have hReadyM : PrefixUdp.socketReady udp { withTcpMtu ss deviceMtu with udp := ss'.udp } :=
    hEqSocks ▸ hReady
  have hLive0 := pollLiveState_udp_stutter_step
    (ss' := { withTcpMtu ss deviceMtu with udp := ss'.udp }) cold.shadowLive rfl hUdpEq hReadyM
  have hLive' : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s
      (withTcpMtu ss' deviceMtu) control joinedShadow :=
    hEqSocks.symm ▸ hLive0
  exact ⟨hTcpEq, hUdpEq, hGenEq, hPay.1, hPay.2, hInv', hReady,
    { coldTcpMtu := hTcpEq ▸ cold.coldTcpMtu
      coldGen := hGenEq ▸ cold.coldGen
      stackGenMarked := cold.stackGenMarked
      ctxMtu := cold.ctxMtu
      shadowLive := hLive' }⟩

/-- Refused returns of `UdpSockets.bind` (`InvalidHandle`, `Unaddressable`, or
`InvalidState`) leave `ss.udp.udp` completely unchanged (exact stutter on
`UdpConfiguredStableRel`, `ColdBuilderTcpLive`, and `PollLiveStateByRows`). -/
theorem builder_pre_poll_udp_bind_refused_receipt
    (udpRows : RowsLawful (udpRowsOf udp))
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : UdpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {us' : UdpSocks} {control : Control}
    {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint} {err : sockets.udp.BindError}
    (tableInv : UdpSocketTableInv udp ss.udp) (hNz : h.tag ≠ 0#u64)
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (run : sockets.udp_calls.UdpSockets.bind udp ss.udp h loc = ok (.Err err, us')) :
    (∀ i, (udpRowsOf udp).row us'.udp.rows i = (udpRowsOf udp).row ss.udp.udp.rows i) ∧
    (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count ss.udp.udp.rows ∧
    us'.udp.source4 = ss.udp.udp.source4 ∧ us'.udp.source6 = ss.udp.udp.source6 ∧
    us'.udp.addresses = ss.udp.udp.addresses ∧
    us'.udp.size4_max = ss.udp.udp.size4_max ∧ us'.udp.size6_max = ss.udp.udp.size6_max ∧
    us'.payload4_max = ss.udp.payload4_max ∧ us'.payload6_max = ss.udp.payload6_max ∧
    UdpSocketTableInv udp us' ∧ PrefixUdp.socketReady udp { ss with udp := us' } ∧
    (us'.udp = ss.udp.udp →
      ColdBuilderTcpLive bundle linkLaws initial allowTcp s { ss with udp := us' } control joinedShadow) := by
  obtain ⟨hInv', _, _, _, _⟩ := udpSockets_bind_preserves_tableInv udpRows tableInv hNz run
  have hReady : PrefixUdp.socketReady udp { ss with udp := us' } :=
    hInv'.toSocketReady (_tcp := tcp)
  have hUnchanged : (∀ i, (udpRowsOf udp).row us'.udp.rows i = (udpRowsOf udp).row ss.udp.udp.rows i) ∧
      (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count ss.udp.udp.rows ∧
      us'.udp.source4 = ss.udp.udp.source4 ∧ us'.udp.source6 = ss.udp.udp.source6 ∧
      us'.udp.addresses = ss.udp.udp.addresses ∧
      us'.udp.size4_max = ss.udp.udp.size4_max ∧ us'.udp.size6_max = ss.udp.udp.size6_max ∧
      us'.payload4_max = ss.udp.payload4_max ∧ us'.payload6_max = ss.udp.payload6_max := by
    unfold sockets.udp_calls.UdpSockets.bind at run
    obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
    cases r with
    | Err _ =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Ok slot =>
      dsimp only at run
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 ss.udp.udp.rows slot
        rw [hRowMut, Std.bind_ok] at run
        cases oRow with
        | none =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          have hBack := udpRows.2.2.2 ss.udp.udp.rows slot rowBack hRowMut
          refine ⟨fun i => by dsimp only; rw [hBack], by dsimp only; rw [hBack],
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some row =>
          simp only [Std.uncurry_apply_pair] at run
          split at run
          · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨hc, hr⟩ := udpRows.2.1 ss.udp.udp.rows slot row rowBack hRowMut row
            refine ⟨fun i => by dsimp only; rw [hr i]; by_cases hEq : i = slot <;> simp [hEq, hRead],
              hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨⟨bo, row1⟩, hSockB, run⟩ := Library.bind_ok_inv run
            cases bo with
            | Bound _ =>
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              cases (Library.ok_pair_inj run).1
            | Refused _ =>
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
              have hRowEq : row1 = row := by
                unfold Socket.bind at hSockB
                split at hSockB
                · exact (Library.ok_pair_inj hSockB).2.symm
                · obtain ⟨_, _, hSockB⟩ := Library.bind_ok_inv hSockB
                  cases (Library.ok_pair_inj hSockB).1
              obtain ⟨hc, hr⟩ := udpRows.2.1 ss.udp.udp.rows slot row rowBack hRowMut row
              refine ⟨fun i => by dsimp only; rw [hRowEq, hr i]; by_cases hEq : i = slot <;> simp [hEq, hRead],
                by rw [hRowEq]; exact hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hUnchanged.1, hUnchanged.2.1, hUnchanged.2.2.1, hUnchanged.2.2.2.1,
    hUnchanged.2.2.2.2.1, hUnchanged.2.2.2.2.2.1, hUnchanged.2.2.2.2.2.2.1,
    hUnchanged.2.2.2.2.2.2.2.1, hUnchanged.2.2.2.2.2.2.2.2, hInv', hReady, fun hEq => ?_⟩
  exact
    { coldTcpMtu := cold.coldTcpMtu
      coldGen := cold.coldGen
      stackGenMarked := cold.stackGenMarked
      ctxMtu := cold.ctxMtu
      shadowLive := pollLiveState_udp_stutter_step (ss' := withTcpMtu { ss with udp := us' } deviceMtu) cold.shadowLive rfl hEq hReady }

/-- Admissible pre-poll wildcard `UdpSockets.bind` (`loc.address = none`, first
unbound slot, no overlapping bound port) matches `Udp.call .Bind` verbatim
and advances `ColdBuilderTcpLive` (keeping `ss.tcp.host.device_mtu = 0#u32`). -/
theorem builder_pre_poll_udp_bind_wildcard_match
    (udpRows : RowsLawful (udpRowsOf udp))
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : UdpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {us' : UdpSocks} {control : Control}
    {h : sockets.UdpHandle} {port : U16} {count slot : Usize} (now : U64)
    (tableInv : UdpSocketTableInv udp ss.udp) (hNz : h.tag ≠ 0#u64)
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (hCount : (udpRowsOf udp).count ss.udp.udp.rows = ok count)
    (hRowOf : sockets.udp.UdpSockets.row_of udp ss.udp h = ok (.Ok slot))
    (hSlotLt : slot.val < count.val)
    (hFirstFree : ∀ (j : Usize) (sk : Socket U P), j.val < slot.val →
      (udpRowsOf udp).row ss.udp.udp.rows j = ok (some sk) → sk.port ≠ 0#u16)
    (hNoOverlap : ∀ (j : Usize) (sk : Socket U P) rp, j.val < count.val →
      (udpRowsOf udp).row ss.udp.udp.rows j = ok (some sk) → sk.port ≠ 0#u16 →
      Socket.receive_port (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst sk = ok rp →
      overlaps rp { address := none, port, remote := none } = ok false)
    (run : sockets.udp_calls.UdpSockets.bind udp ss.udp h ⟨none, port⟩ = ok (.Ok (), us')) :
    UdpSocketTableInv udp us' ∧
    PrefixUdp.socketReady udp { ss with udp := us' } ∧
    (∃ bo, Udp.call (udpMemOf udp) ss.udp.udp now
      (.Bind { address := none, port, remote := none }) (Slice.new U8) =
      ok (some (.Bound bo (some slot)), us'.udp, Slice.new U8)) ∧
    ColdBuilderTcpLive bundle linkLaws initial allowTcp s { ss with udp := us' } control
      { joinedShadow with upper := { joinedShadow.upper with second := us'.udp } } := by
  obtain ⟨hInv', _, _, hTooBig, _⟩ := udpSockets_bind_preserves_tableInv udpRows tableInv hNz run
  have hReady : PrefixUdp.socketReady udp { ss with udp := us' } :=
    hInv'.toSocketReady (_tcp := tcp)
  obtain ⟨bo, hCall⟩ := udpSockets_bind_eq_udp_call udpRows now (Slice.new U8) hCount hRowOf
    hSlotLt hFirstFree (fun _ hSome => by cases hSome) hNoOverlap run
  have hLive' := pollLiveState_udp_matched_call_step
    (ss' := withTcpMtu { ss with udp := us' } deviceMtu) cold.shadowLive rfl
    (hTooBig.trans cold.shadowLive.quiet.2) hReady hCall
  exact ⟨hInv', hReady, ⟨bo, hCall⟩,
    { coldTcpMtu := cold.coldTcpMtu
      coldGen := cold.coldGen
      stackGenMarked := cold.stackGenMarked
      ctxMtu := cold.ctxMtu
      shadowLive := hLive' }⟩

/-- Verified mismatch for pre-poll explicit-address `UdpSockets.bind`:
at cold `HostConfig.ZERO` + `UdpAddresses.NONE`, `Udp.own` returns `false`
for every address `a`, so `Udp.call .Bind { address := some a, ... }` always
refuses with `BindRefusal.NotLocal`, whereas native `UdpSockets.bind` returns
`Ok ()` with `row'.address = some a` and `checked4`/`checked6 = .Missing`. -/
theorem builder_pre_poll_udp_bind_explicit_obstruction
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {a : addresses.Address} {port : U16} (now : U64) (out : Slice U8)
    (hZero4 : us.udp.source4 = 0#u32) (hZero6 : us.udp.source6 = 0#u128)
    (hNone : UdpEffect.ReadsAs (udpMemOf udp).AddressListInst us.udp.addresses
      (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE))
    (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (hRead : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
    (hBind : sockets.udp_calls.UdpSockets.bind udp us h ⟨some a, port⟩ = ok (.Ok (), us')) :
    Udp.own (udpMemOf udp) us.udp a = ok false ∧
    Udp.call (udpMemOf udp) us.udp now (.Bind { address := some a, port, remote := none }) out =
      ok (some (.Bound (.Refused .NotLocal) none), us.udp, out) ∧
    ∃ row', (udpRowsOf udp).row us'.udp.rows slot = ok (some row') ∧
      row'.port = port ∧ row'.address = some a ∧
      (∀ ip4, a = .V4 ip4 → core.num.U32.from_be_bytes ip4 ≠ 0#u32 → row'.checked4 = .Unchecked) ∧
      (∀ ip6, a = .V6 ip6 → core.num.U128.from_be_bytes ip6 ≠ 0#u128 → row'.checked6 = .Unchecked) := by
  have hHoldsFalse : holds (udpMemOf udp).AddressListInst 0#u32 0#u128 us.udp.addresses a = ok false := by
    rw [UdpEffect.holds_eq hNone 0#u32 0#u128 a]
    cases a with
    | V4 ip4 =>
      simp [UdpEffect.holdsOf, addressListsOf,
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE, UdpEffect.heldTest4]
    | V6 ip6 =>
      simp [UdpEffect.holdsOf, addressListsOf,
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE, UdpEffect.heldTest6]
  have hOwn : Udp.own (udpMemOf udp) us.udp a = ok false := by
    rw [UdpEffect.own_eq (udpMemOf udp) us.udp hNone a, hZero4, hZero6]
    have hEq := UdpEffect.holds_eq hNone 0#u32 0#u128 a
    exact hEq.symm.trans hHoldsFalse
  have hCallRef : Udp.call (udpMemOf udp) us.udp now
      (.Bind { address := some a, port, remote := none }) out =
      ok (some (.Bound (.Refused .NotLocal) none), us.udp, out) := by
    unfold Udp.call Udp.bind
    dsimp only
    rw [hOwn, Std.bind_ok]
    simp
  unfold sockets.udp_calls.UdpSockets.bind at hBind
  rw [hRowOf, Std.bind_ok] at hBind
  dsimp only at hBind
  split at hBind
  · cases (Library.ok_pair_inj hBind).1
  · obtain ⟨oRow, rowBack, hR0, hRowMut⟩ := udpRows.1 us.udp.rows slot
    obtain rfl := Library.ok_inj (hR0.symm.trans hRead)
    rw [hRowMut, Std.bind_ok] at hBind
    simp only [Std.uncurry_apply_pair] at hBind
    split at hBind
    · cases (Library.ok_pair_inj hBind).1
    · obtain ⟨⟨bo, row1⟩, hSockB, hBind⟩ := Library.bind_ok_inv hBind
      simp only [Std.uncurry_apply_pair] at hBind
      cases bo with
      | Refused _ => cases (Library.ok_pair_inj hBind).1
      | Bound _ =>
        obtain ⟨row2, hChk, hTail⟩ := Library.bind_ok_inv hBind
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hTail
        have hRow1Fields : row1.port = port ∧ row1.address = some a := by
          unfold Socket.bind at hSockB
          split at hSockB
          · cases (Library.ok_pair_inj hSockB).1
          · obtain ⟨_, _, hSockB⟩ := Library.bind_ok_inv hSockB
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hSockB
            exact ⟨rfl, rfl⟩
        obtain ⟨_, hRowW⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row2
        have hRow2Check : row2.port = port ∧ row2.address = some a ∧
            (∀ ip4, a = .V4 ip4 → core.num.U32.from_be_bytes ip4 ≠ 0#u32 → row2.checked4 = .Unchecked) ∧
            (∀ ip6, a = .V6 ip6 → core.num.U128.from_be_bytes ip6 ≠ 0#u128 → row2.checked6 = .Unchecked) := by
          unfold Socket.check_source at hChk
          rw [hRow1Fields.2] at hChk
          cases hA : a with
          | V4 ip4 =>
            rw [hA] at hChk hHoldsFalse
            dsimp only at hChk
            obtain ⟨⟨o, c4, c6⟩, hChk1, hChk⟩ := Library.bind_ok_inv hChk
            obtain ⟨⟨scA, scB⟩, hPair, hChk1⟩ := Library.bind_ok_inv hChk1
            obtain ⟨sc4, hSc4, hPair⟩ := Library.bind_ok_inv hPair
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hPair
            obtain ⟨rfl, hC⟩ := Prod.mk.inj (Library.ok_inj hChk1)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hC
            obtain ⟨_, _, hChk⟩ := Library.bind_ok_inv hChk
            cases Library.ok_inj hChk
            refine ⟨hRow1Fields.1, rfl, ?_, (fun _ hImp => by cases hImp)⟩
            intro ip4' hEq4 hNz4
            cases hEq4
            rw [hZero4, hZero6, UdpEffect.check_eq hNone 0#u32 0#u128 (.V4 ip4)] at hSc4
            obtain rfl := Library.ok_inj hSc4
            have hHf : UdpEffect.holdsOf 0#u32 0#u128
                (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE) (.V4 ip4) = false := by
              have hEq := UdpEffect.holds_eq hNone 0#u32 0#u128 (.V4 ip4)
              exact Library.ok_inj (hEq.symm.trans hHoldsFalse)
            dsimp only [UdpEffect.checkOf, UdpEffect.checkHeld]
            by_cases hZ : core.num.U32.from_be_bytes ip4 = 0#u32
            · exact (hNz4 hZ).elim
            · simp only [hZ, ↓reduceIte, hHf]
              rfl
          | V6 ip6 =>
            rw [hA] at hChk hHoldsFalse
            dsimp only at hChk
            obtain ⟨⟨o, c4, c6⟩, hChk1, hChk⟩ := Library.bind_ok_inv hChk
            obtain ⟨⟨scA, scB⟩, hPair, hChk1⟩ := Library.bind_ok_inv hChk1
            obtain ⟨sc6, hSc6, hPair⟩ := Library.bind_ok_inv hPair
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hPair
            obtain ⟨rfl, hC⟩ := Prod.mk.inj (Library.ok_inj hChk1)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hC
            obtain ⟨_, _, hChk⟩ := Library.bind_ok_inv hChk
            cases Library.ok_inj hChk
            refine ⟨hRow1Fields.1, rfl, (fun _ hImp => by cases hImp), ?_⟩
            intro ip6' hEq6 hNz6
            cases hEq6
            rw [hZero4, hZero6, UdpEffect.check_eq hNone 0#u32 0#u128 (.V6 ip6)] at hSc6
            obtain rfl := Library.ok_inj hSc6
            have hHf : UdpEffect.holdsOf 0#u32 0#u128
                (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE) (.V6 ip6) = false := by
              have hEq := UdpEffect.holds_eq hNone 0#u32 0#u128 (.V6 ip6)
              exact Library.ok_inj (hEq.symm.trans hHoldsFalse)
            dsimp only [UdpEffect.checkOf, UdpEffect.checkHeld]
            by_cases hZ : core.num.U128.from_be_bytes ip6 = 0#u128
            · exact (hNz6 hZ).elim
            · simp only [hZ, ↓reduceIte, hHf]
              rfl
        exact ⟨hOwn, hCallRef, row2, by dsimp only; rw [hRowW slot]; simp, hRow2Check⟩

/-- Pre-poll `UdpSockets.send_slice` can never return `Err TooLarge` while
`payload4_max = payload6_max = Usize.MAX`, and every refused return
(`InvalidHandle`, `Unaddressable`, `WouldBlock`) preserves `ss.udp.udp`
(row-for-row unchanged), `UdpSocketTableInv`, `PrefixUdp.socketReady`, and
`ColdBuilderTcpLive`. -/
theorem builder_pre_poll_udp_send_slice_refused_receipt
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {bundleInitial initial joinedShadow : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : UdpBundle deviceMtu bundleInitial} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {us' : UdpSocks} {control : Control}
    {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {res : core.result.Result Unit sockets.udp.UdpSendError}
    (tableInv : UdpSocketTableInv udp ss.udp) (hNz : h.tag ≠ 0#u64)
    (hMax4 : ss.udp.payload4_max = core.num.Usize.MAX)
    (hMax6 : ss.udp.payload6_max = core.num.Usize.MAX)
    (cold : ColdBuilderTcpLive bundle linkLaws initial allowTcp s ss control joinedShadow)
    (run : sockets.udp_calls.UdpSockets.send_slice udp ss.udp h data to_ = ok (res, us')) :
    res ≠ .Err .TooLarge ∧
    (∀ err, res = .Err err →
      (∀ i, (udpRowsOf udp).row us'.udp.rows i = (udpRowsOf udp).row ss.udp.udp.rows i) ∧
      (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count ss.udp.udp.rows ∧
      UdpSocketTableInv udp us' ∧ PrefixUdp.socketReady udp { ss with udp := us' } ∧
      (us'.udp = ss.udp.udp →
        ColdBuilderTcpLive bundle linkLaws initial allowTcp s { ss with udp := us' } control joinedShadow)) := by
  have hNotGtMax : ∀ x : Usize, ¬ x > core.num.Usize.MAX := by
    intro x hx
    change core.num.Usize.MAX.val < x.val at hx
    have hM : core.num.Usize.MAX.val = Usize.max := rfl
    rw [hM] at hx; scalar_tac
  have hEndsNotTooLarge : ∀ (row : Socket U P) (r1 : core.result.Result _ sockets.udp.UdpSendError),
      sockets.udp_calls.ends_of (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        row to_ data.len (ss.udp.payload4_max, ss.udp.payload6_max) = ok r1 →
      r1 ≠ .Err .TooLarge := by
    intro row r1 hEnds hEq
    subst hEq
    unfold sockets.udp_calls.ends_of at hEnds
    rw [hMax4, hMax6] at hEnds
    split at hEnds
    · cases Library.ok_inj hEnds
    · cases hRem : to_.remote.address with
      | V4 _ =>
        rw [hRem] at hEnds
        dsimp only at hEnds
        obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
        split at hEnds
        · cases Library.ok_inj hEnds
        · change (if data.len > core.num.Usize.MAX then _ else _) = _ at hEnds
          split at hEnds
          · rename_i hGt; exact (hNotGtMax data.len hGt).elim
          · cases hLoc : to_.local with
            | none =>
              rw [hLoc] at hEnds; dsimp only at hEnds
              cases hAddr : row.address with
              | none => rw [hAddr] at hEnds; cases Library.ok_inj hEnds
              | some a =>
                rw [hAddr] at hEnds; dsimp only at hEnds
                cases a <;> cases Library.ok_inj hEnds
            | some a =>
              rw [hLoc] at hEnds; dsimp only at hEnds
              cases a with
              | V4 _ =>
                dsimp only at hEnds
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                cases Library.ok_inj hEnds
              | V6 _ => cases Library.ok_inj hEnds
      | V6 _ =>
        rw [hRem] at hEnds
        dsimp only at hEnds
        obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
        split at hEnds
        · cases Library.ok_inj hEnds
        · change (if data.len > core.num.Usize.MAX then _ else _) = _ at hEnds
          split at hEnds
          · rename_i hGt; exact (hNotGtMax data.len hGt).elim
          · cases hLoc : to_.local with
            | none =>
              rw [hLoc] at hEnds; dsimp only at hEnds
              cases hAddr : row.address with
              | none => rw [hAddr] at hEnds; cases Library.ok_inj hEnds
              | some a =>
                rw [hAddr] at hEnds; dsimp only at hEnds
                cases a <;> cases Library.ok_inj hEnds
            | some a =>
              rw [hLoc] at hEnds; dsimp only at hEnds
              cases a with
              | V4 _ => cases Library.ok_inj hEnds
              | V6 _ =>
                dsimp only at hEnds
                obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                cases Library.ok_inj hEnds
  have hPushFalseUnchanged : ∀ (q q' : Queue U P) loc rem dstP ent,
      Queue.push (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        q loc rem dstP ent data = ok (false, q') →
      q' = q := by
    intro q q' loc rem dstP ent hPush
    unfold Queue.push at hPush
    obtain ⟨⟨o, q1⟩, hRes, hPush⟩ := Library.bind_ok_inv hPush
    simp only [Std.uncurry_apply_pair] at hPush
    cases o with
    | none =>
      dsimp only at hPush
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hPush
      unfold Queue.reserve at hRes
      obtain ⟨oP, _, hRes⟩ := Library.bind_ok_inv hRes
      cases oP with
      | none => exact (Library.ok_pair_inj hRes).2.symm
      | some _ =>
        dsimp only at hRes
        obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
        obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
        obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
        obtain ⟨⟨_, _⟩, _, hRes⟩ := Library.bind_ok_inv hRes
        simp only [Std.uncurry_apply_pair] at hRes
        obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
        obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
        obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
        cases (Library.ok_pair_inj hRes).1
    | some _ =>
      dsimp only at hPush
      obtain ⟨⟨_, _⟩, _, hPush⟩ := Library.bind_ok_inv hPush
      simp only [Std.uncurry_apply_pair] at hPush
      obtain ⟨_, _, hPush⟩ := Library.bind_ok_inv hPush
      obtain ⟨⟨_, _⟩, _, hPush⟩ := Library.bind_ok_inv hPush
      simp only [Std.uncurry_apply_pair] at hPush
      obtain ⟨_, _, hPush⟩ := Library.bind_ok_inv hPush
      cases (Library.ok_pair_inj hPush).1
  obtain ⟨hInv', _, _, _⟩ := udpSockets_send_slice_preserves_tableInv udpRows entriesLaw tableInv hNz run
  have hReady : PrefixUdp.socketReady udp { ss with udp := us' } :=
    hInv'.toSocketReady (_tcp := tcp)
  have hUnp := run
  unfold sockets.udp_calls.UdpSockets.send_slice at hUnp
  obtain ⟨r, _, hUnp⟩ := Library.bind_ok_inv hUnp
  cases r with
  | Err _ =>
    dsimp only at hUnp
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hUnp
    exact ⟨(fun h => by cases h), fun _ _ => ⟨fun _ => rfl, rfl, hInv', hReady, fun _ => cold⟩⟩
  | Ok slot =>
    dsimp only at hUnp
    obtain ⟨⟨es, _⟩, _, hUnp⟩ := Library.bind_ok_inv hUnp
    simp only [Std.uncurry_apply_pair] at hUnp
    obtain ⟨⟨oE, _⟩, _, hUnp⟩ := Library.bind_ok_inv hUnp
    simp only [Std.uncurry_apply_pair] at hUnp
    cases oE with
    | none =>
      dsimp only at hUnp
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hUnp
      exact ⟨(fun h => by cases h), fun _ _ => ⟨fun _ => rfl, rfl, hInv', hReady, fun hEq =>
        { coldTcpMtu := cold.coldTcpMtu, coldGen := cold.coldGen,
          stackGenMarked := cold.stackGenMarked, ctxMtu := cold.ctxMtu,
          shadowLive := pollLiveState_udp_stutter_step (ss' := withTcpMtu { ss with udp := _ } deviceMtu) cold.shadowLive rfl hEq hReady }⟩⟩
    | some _ =>
      dsimp only at hUnp
      obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpRows.1 ss.udp.udp.rows slot
      rw [hRowMut, Std.bind_ok, Std.uncurry_apply_pair] at hUnp
      cases oRow with
      | none =>
        dsimp only at hUnp
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hUnp
        have hBack := udpRows.2.2.2 ss.udp.udp.rows slot rowBack hRowMut
        refine ⟨(fun h => by cases h), fun _ _ => ⟨fun i => by dsimp only; rw [hBack],
          by dsimp only; rw [hBack], hInv', hReady, fun hEq =>
            { coldTcpMtu := cold.coldTcpMtu, coldGen := cold.coldGen,
              stackGenMarked := cold.stackGenMarked, ctxMtu := cold.ctxMtu,
              shadowLive := pollLiveState_udp_stutter_step (ss' := withTcpMtu { ss with udp := _ } deviceMtu) cold.shadowLive rfl hEq hReady }⟩⟩
      | some row =>
        dsimp only at hUnp
        obtain ⟨r1, hEnds, hUnp⟩ := Library.bind_ok_inv hUnp
        cases r1 with
        | Err e1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hUnp
          obtain ⟨rErr, hFr, hUnp⟩ := Library.bind_ok_inv hUnp
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
          obtain ⟨e2, hFrom, hFr⟩ := Library.bind_ok_inv hFr
          unfold core.convert.FromSame at hFrom
          cases Library.ok_inj hFrom
          cases Library.ok_inj hFr
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hUnp
          obtain ⟨hc, hr⟩ := udpRows.2.1 ss.udp.udp.rows slot row rowBack hRowMut row
          have hNotTL : core.result.Result.Err (core.convert.FromSame.from e1) ≠
              (core.result.Result.Err sockets.udp.UdpSendError.TooLarge :
                core.result.Result Unit sockets.udp.UdpSendError) := by
            intro hEq
            have hE1 : e1 = .TooLarge := by
              unfold core.convert.FromSame.from at hEq
              cases hEq; rfl
            exact hEndsNotTooLarge row (.Err e1) hEnds (by rw [hE1])
          refine ⟨hNotTL, fun _ _ =>
            ⟨fun i => by dsimp only; rw [hr i]; by_cases hEq : i = slot <;> simp [hEq, hRead],
              hc, hInv', hReady, fun hEq =>
                { coldTcpMtu := cold.coldTcpMtu, coldGen := cold.coldGen,
                  stackGenMarked := cold.stackGenMarked, ctxMtu := cold.ctxMtu,
                  shadowLive := pollLiveState_udp_stutter_step (ss' := withTcpMtu { ss with udp := _ } deviceMtu) cold.shadowLive rfl hEq hReady }⟩⟩
        | Ok ends =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hUnp
          obtain ⟨⟨bPush, q'⟩, hPush, hUnp⟩ := Library.bind_ok_inv hUnp
          simp only [Std.uncurry_apply_pair] at hUnp
          cases bPush with
          | true =>
            simp only [↓reduceIte] at hUnp
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hUnp
            exact ⟨(fun h => by cases h), fun _ hImp => by cases hImp⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hUnp
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hUnp
            have hqEq := hPushFalseUnchanged row.tx q' ends.1 ends.2.1 to_.remote.port _ hPush
            subst hqEq
            obtain ⟨hc, hr⟩ := udpRows.2.1 ss.udp.udp.rows slot row rowBack hRowMut row
            refine ⟨(fun h => by cases h), fun _ _ =>
              ⟨fun i => by dsimp only; rw [hr i]; by_cases hEq : i = slot <;> simp [hEq, hRead],
                hc, hInv', hReady, fun hEq =>
                  { coldTcpMtu := cold.coldTcpMtu, coldGen := cold.coldGen,
                    stackGenMarked := cold.stackGenMarked, ctxMtu := cold.ctxMtu,
                    shadowLive := pollLiveState_udp_stutter_step (ss' := withTcpMtu { ss with udp := _ } deviceMtu) cold.shadowLive rfl hEq hReady }⟩⟩

end PrePollUdpMatchesAndRefusals

#print axioms builder_pre_poll_add_udp_receipt
#print axioms builder_pre_poll_udp_bind_refused_receipt
#print axioms builder_pre_poll_udp_bind_wildcard_match
#print axioms builder_pre_poll_udp_bind_explicit_obstruction
#print axioms builder_pre_poll_udp_send_slice_refused_receipt

end StackGlue.Poll

import StackProofs.Top.Glue.PollTcpSendInPlaceRefusals
import StackProofs.Top.Glue.PollActiveUdpSocketSendRoom
import StackProofs.Top.Glue.PollActiveUdpSocketRecvClose
import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

/-! # Routed and deferred mixed-history bridge for TCP and UDP socket refusals

Lifts the native socket refusal and active-transition theorems from
`PollTcpSendInPlaceRefusals`, `PollActiveUdpSocketRetainedOps`, and
`PollActiveUdpSocketRecvClose` into `PublicRoutedMixedStep`,
`PublicRoutedMixedSequence`, `PublicMixedDeferredSequence`, and an additive
`PublicSocketRefusalMixedSequence` carrying `PollLiveStateByRows`,
`UdpSocketTableInv`, `PublicMixedDeferredObservations`, and
`AppliedRoutesHistory` while leaving all legacy positive theorems intact. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section SocketRefusalMixedBridge

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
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
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Unmodified writeback identity law for row tables: writing back the exact
row read by `row_mut` returns the original table unchanged. -/
def RowsWriteSameLaw {R' T : Type} (rows : layer.Rows R' T) : Prop :=
  ∀ t i s back, rows.row_mut t i = ok (some s, back) → back (some s) = t

/-- The exact native UDP refusal and the state facts used by both replays. -/
structure NativeUdpFacadeRefusal (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : State) where
  call : NativeUdpFacadeCall udp before.sockets.udp after.sockets.udp
  tcpEq : after.sockets.tcp = before.sockets.tcp
  udpEq : after.sockets.udp.udp = before.sockets.udp.udp
  tablePres : UdpSocketTableInv udp before.sockets.udp → UdpSocketTableInv udp after.sockets.udp
  ifaceEq : after.ifaceState = before.ifaceState
  devEq : after.dev = before.dev

def NativeUdpFacadeRefusal.recorded {deviceMtu : U32} {before after : State}
    (receipt : NativeUdpFacadeRefusal udp before after) :
    NativeRoutedMixedCall driver tcp udp deviceMtu before after :=
  .udp_facade_stutter receipt.call receipt.tcpEq receipt.udpEq receipt.tablePres receipt.ifaceEq receipt.devEq

theorem NativeUdpFacadeRefusal.toRoutedMixed {deviceMtu : U32} {before after : State}
    {pollAdmission : State → time.Instant → Prop}
    (receipt : NativeUdpFacadeRefusal udp before after) :
    PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after :=
  .udp_facade_stutter receipt.tcpEq receipt.udpEq receipt.tablePres receipt.ifaceEq receipt.devEq

/-! ### Direct UDP refusal and truncation embeddings into `PublicRoutedMixedStep` -/

/-- Native `UdpSockets.bind` refusal embeds directly into `PublicRoutedMixedStep`
via `udp_facade_stutter` under `RowsWriteSameLaw`. -/
def nativeUdpFacadeRefusal_bind
    (udpRows : RowsLawful UdpRows) (udpSame : RowsWriteSameLaw UdpRows)
    {before after : State} {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint}
    {err : sockets.udp.BindError} {us' : UdpSocks}
    (hNz : h.tag ≠ 0#u64)
    (hBind : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp h loc = ok (.Err err, us'))
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (sockEq : after.sockets = { before.sockets with udp := us' }) :
    NativeUdpFacadeRefusal udp before after := by
  have hUdpEq : us'.udp = before.sockets.udp.udp := by
    unfold sockets.udp_calls.UdpSockets.bind at hBind
    obtain ⟨r, _, hBind⟩ := Library.bind_ok_inv hBind
    cases r with
    | Err _ => exact congrArg sockets.udp.UdpSockets.udp (Prod.mk.inj (Library.ok_inj hBind)).2.symm
    | Ok slot =>
      dsimp only at hBind
      split at hBind
      · exact congrArg sockets.udp.UdpSockets.udp (Prod.mk.inj (Library.ok_inj hBind)).2.symm
      · obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 before.sockets.udp.udp.rows slot
        rw [hRowMut, Std.bind_ok] at hBind
        cases oRow with
        | none =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
          simp [udpRows.2.2.2 before.sockets.udp.udp.rows slot rowBack hRowMut]
        | some row =>
          simp only [uncurry_apply_pair] at hBind
          split at hBind
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
            simp [udpSame _ slot row rowBack hRowMut]
          · obtain ⟨⟨bo, row1⟩, hSB, hBind⟩ := Library.bind_ok_inv hBind
            cases bo with
            | Bound _ => obtain ⟨_, _, hBind⟩ := Library.bind_ok_inv hBind; cases (Prod.mk.inj (Library.ok_inj hBind)).1
            | Refused _ =>
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
              have hRow1 : row1 = row := by
                unfold Socket.bind at hSB
                split at hSB
                · exact (Prod.mk.inj (Library.ok_inj hSB)).2.symm
                · obtain ⟨_, _, hSB⟩ := Library.bind_ok_inv hSB; cases (Prod.mk.inj (Library.ok_inj hSB)).1
              rw [hRow1]; simp [udpSame _ slot row rowBack hRowMut]
  exact ⟨.bindRefused h loc err (by rw [sockEq]; exact hBind), (by rw [sockEq]), (by rw [sockEq]; exact hUdpEq),
    (fun inv => by rw [sockEq]; exact (udpSockets_bind_preserves_tableInv udpRows inv hNz hBind).1),
    ifaceEq, devEq⟩

theorem publicRoutedMixedStep_of_udp_bind_refused
    {deviceMtu : U32} {pollAdmission : State → time.Instant → Prop}
    (udpRows : RowsLawful UdpRows) (udpSame : RowsWriteSameLaw UdpRows)
    {before after : State} {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint}
    {err : sockets.udp.BindError} {us' : UdpSocks}
    (hNz : h.tag ≠ 0#u64)
    (hBind : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp h loc = ok (.Err err, us'))
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (sockEq : after.sockets = { before.sockets with udp := us' }) :
    PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after :=
  (nativeUdpFacadeRefusal_bind udpRows udpSame hNz hBind ifaceEq devEq sockEq).toRoutedMixed

/-- Native `UdpSockets.send_slice` refusal embeds directly into
`PublicRoutedMixedStep` via `udp_facade_stutter` under `RowsWriteSameLaw`. -/
def nativeUdpFacadeRefusal_send_slice
    (udpRows : RowsLawful UdpRows) (udpSame : RowsWriteSameLaw UdpRows)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : State} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {err : sockets.udp.UdpSendError} {us' : UdpSocks}
    (hNz : h.tag ≠ 0#u64)
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp before.sockets.udp h data to_ = ok (.Err err, us'))
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (sockEq : after.sockets = { before.sockets with udp := us' }) :
    NativeUdpFacadeRefusal udp before after := by
  have hUdpEq : us'.udp = before.sockets.udp.udp := by
    unfold sockets.udp_calls.UdpSockets.send_slice at hSend
    obtain ⟨r, _, hSend⟩ := Library.bind_ok_inv hSend
    cases r with
    | Err _ => exact congrArg sockets.udp.UdpSockets.udp (Prod.mk.inj (Library.ok_inj hSend)).2.symm
    | Ok slot =>
      dsimp only at hSend
      obtain ⟨es0, eBack, _, hMut0, _⟩ := entriesLaw before.sockets.udp.entries
      rw [hMut0, Std.bind_ok] at hSend
      simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at hSend
      cases hG : es0[slot]? with
      | none =>
        simp only [hG] at hSend
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend); rfl
      | some _ =>
        simp only [hG] at hSend
        obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 before.sockets.udp.udp.rows slot
        rw [hRowMut, Std.bind_ok] at hSend
        cases oRow with
        | none =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          simp [udpRows.2.2.2 before.sockets.udp.udp.rows slot rowBack hRowMut]
        | some row =>
          obtain ⟨r1, _, hSend⟩ := Library.bind_ok_inv hSend
          cases r1 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
            obtain ⟨_, _, hSend⟩ := Library.bind_ok_inv hSend
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
            simp [udpSame _ slot row rowBack hRowMut]
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
            obtain ⟨⟨b, q⟩, hPush, hSend⟩ := Library.bind_ok_inv hSend
            simp only [uncurry_apply_pair] at hSend
            cases b with
            | true => simp only [↓reduceIte] at hSend; cases (Prod.mk.inj (Library.ok_inj hSend)).1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hSend
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
              have hQ : q = row.tx := by
                unfold Queue.push at hPush
                obtain ⟨⟨o, q1⟩, hRes, hPush⟩ := Library.bind_ok_inv hPush
                cases o with
                | none =>
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPush)
                  unfold Queue.reserve at hRes
                  obtain ⟨o2, _, hRes⟩ := Library.bind_ok_inv hRes
                  cases o2 with
                  | none => exact (Prod.mk.inj (Library.ok_inj hRes)).2.symm
                  | some _ =>
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨⟨_, _⟩, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    cases (Prod.mk.inj (Library.ok_inj hRes)).1
                | some _ =>
                  obtain ⟨⟨_, _⟩, _, hPush⟩ := Library.bind_ok_inv hPush
                  obtain ⟨_, _, hPush⟩ := Library.bind_ok_inv hPush
                  obtain ⟨⟨_, _⟩, _, hPush⟩ := Library.bind_ok_inv hPush
                  obtain ⟨_, _, hPush⟩ := Library.bind_ok_inv hPush
                  cases (Prod.mk.inj (Library.ok_inj hPush)).1
              rw [hQ]; simp [udpSame _ slot row rowBack hRowMut]
  exact ⟨.sendSliceRefused h data to_ err (by rw [sockEq]; exact hSend), (by rw [sockEq]), (by rw [sockEq]; exact hUdpEq),
    (fun inv => by rw [sockEq]; exact (udpSockets_send_slice_preserves_tableInv udpRows entriesLaw inv hNz hSend).1),
    ifaceEq, devEq⟩

theorem publicRoutedMixedStep_of_udp_send_slice_refused
    {deviceMtu : U32} {pollAdmission : State → time.Instant → Prop}
    (udpRows : RowsLawful UdpRows) (udpSame : RowsWriteSameLaw UdpRows)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : State} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {err : sockets.udp.UdpSendError} {us' : UdpSocks}
    (hNz : h.tag ≠ 0#u64)
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp before.sockets.udp h data to_ = ok (.Err err, us'))
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (sockEq : after.sockets = { before.sockets with udp := us' }) :
    PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after :=
  (nativeUdpFacadeRefusal_send_slice udpRows udpSame entriesLaw hNz hSend ifaceEq devEq sockEq).toRoutedMixed

/-- Native `UdpSockets.send_written` refusal embeds directly into
`PublicRoutedMixedStep` via `udp_facade_stutter` under `RowsWriteSameLaw`. -/
def nativeUdpFacadeRefusal_send_written
    (udpRows : RowsLawful UdpRows) (udpSame : RowsWriteSameLaw UdpRows)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : State} {h : sockets.UdpHandle}
    {err : sockets.udp.UdpSendError} {us' : UdpSocks}
    (hNz : h.tag ≠ 0#u64)
    (hWr : sockets.udp_calls.UdpSockets.send_written udp before.sockets.udp h = ok (.Err err, us'))
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (sockEq : after.sockets = { before.sockets with udp := us' }) :
    NativeUdpFacadeRefusal udp before after := by
  have hUdpEq : us'.udp = before.sockets.udp.udp := by
    unfold sockets.udp_calls.UdpSockets.send_written at hWr
    obtain ⟨r, _, hWr⟩ := Library.bind_ok_inv hWr
    cases r with
    | Err _ => exact congrArg sockets.udp.UdpSockets.udp (Prod.mk.inj (Library.ok_inj hWr)).2.symm
    | Ok slot =>
      dsimp only at hWr
      obtain ⟨es0, eBack, _, hMut0, _⟩ := entriesLaw before.sockets.udp.entries
      rw [hMut0, Std.bind_ok] at hWr
      simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at hWr
      cases hG : es0[slot]? with
      | none =>
        simp only [hG, Std.bind_ok, uncurry_apply_pair, sockets.udp.Pending.NONE, ↓reduceIte] at hWr
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr); rfl
      | some eSlot =>
        simp only [hG, Std.bind_ok, uncurry_apply_pair] at hWr
        by_cases hMax : eSlot.pending.len = core.num.Usize.MAX
        · simp only [hMax, ↓reduceIte] at hWr
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr); rfl
        · simp only [hMax, ↓reduceIte] at hWr
          obtain ⟨_, _, hWr⟩ := Library.bind_ok_inv hWr
          obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 before.sockets.udp.udp.rows slot
          rw [hRowMut, Std.bind_ok] at hWr
          cases oRow with
          | none =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
            simp [udpRows.2.2.2 before.sockets.udp.udp.rows slot rowBack hRowMut]
          | some row =>
            obtain ⟨_, _, hWr⟩ := Library.bind_ok_inv hWr
            obtain ⟨b, _, hWr⟩ := Library.bind_ok_inv hWr
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hWr
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
              simp [udpSame _ slot row rowBack hRowMut]
            | true =>
              simp only [↓reduceIte] at hWr
              obtain ⟨⟨o3, q⟩, hRes, hWr⟩ := Library.bind_ok_inv hWr
              cases o3 with
              | some _ => cases (Prod.mk.inj (Library.ok_inj hWr)).1
              | none =>
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
                have hQ : q = row.tx := by
                  unfold Queue.reserve at hRes
                  obtain ⟨o2, _, hRes⟩ := Library.bind_ok_inv hRes
                  cases o2 with
                  | none => exact (Prod.mk.inj (Library.ok_inj hRes)).2.symm
                  | some _ =>
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨⟨_, _⟩, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                    cases (Prod.mk.inj (Library.ok_inj hRes)).1
                rw [hQ]; simp [udpSame _ slot row rowBack hRowMut]
  exact ⟨.sendWrittenRefused h err (by rw [sockEq]; exact hWr), (by rw [sockEq]), (by rw [sockEq]; exact hUdpEq),
    (fun inv => by rw [sockEq]; exact (udpSockets_send_written_preserves_tableInv udpRows entriesLaw inv hNz hWr).1),
    ifaceEq, devEq⟩

theorem publicRoutedMixedStep_of_udp_send_written_refused
    {deviceMtu : U32} {pollAdmission : State → time.Instant → Prop}
    (udpRows : RowsLawful UdpRows) (udpSame : RowsWriteSameLaw UdpRows)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : State} {h : sockets.UdpHandle}
    {err : sockets.udp.UdpSendError} {us' : UdpSocks}
    (hNz : h.tag ≠ 0#u64)
    (hWr : sockets.udp_calls.UdpSockets.send_written udp before.sockets.udp h = ok (.Err err, us'))
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (sockEq : after.sockets = { before.sockets with udp := us' }) :
    PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after :=
  (nativeUdpFacadeRefusal_send_written udpRows udpSame entriesLaw hNz hWr ifaceEq devEq sockEq).toRoutedMixed

/-- Native `UdpSockets.recv_slice` returning `Err .Truncated` embeds directly
into `PublicRoutedMixedStep` via `udp_layer_call (.Receive slot)` — faithfully
modeling the mutating `row.rx.pop()` with `out' = out` (never a stutter). -/
theorem publicRoutedMixedStep_of_udp_recv_slice_truncated
    {deviceMtu : U32} {pollAdmission : State → time.Instant → Prop}
    (udpRows : RowsLawful UdpRows)
    {before after : State} {h : sockets.UdpHandle} {slot : Usize}
    {out out' : Slice U8} {us' : UdpSocks}
    (now : U64) {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (hNz : h.tag ≠ 0#u64) (hTB : before.sockets.udp.udp.too_big = none)
    (hRowOf : sockets.udp.UdpSockets.row_of udp before.sockets.udp h = ok (.Ok slot))
    (hRecv : sockets.udp_calls.UdpSockets.recv_slice udp before.sockets.udp h out =
      ok (.Err .Truncated, us', out'))
    (hSockRecv : ∀ row q,
      (UdpRows).row before.sockets.udp.udp.rows slot = ok (some row) →
      Queue.pop
        (UdpMem).coreconvertAsRefSelf_MetaSliceMetaInst
        (UdpMem).coreconvertAsMutSelf_MetaSliceMetaInst
        (UdpMem).coreconvertAsRefSelf_PayloadSliceU8Inst
        (UdpMem).coreconvertAsMutSelf_PayloadSliceU8Inst row.rx = ok q →
      Socket.receive
        (UdpMem).coreconvertAsRefSelf_MetaSliceMetaInst
        (UdpMem).coreconvertAsMutSelf_MetaSliceMetaInst
        (UdpMem).coreconvertAsRefSelf_PayloadSliceU8Inst
        (UdpMem).coreconvertAsMutSelf_PayloadSliceU8Inst row slot scratch =
        ok (ans, { row with rx := q }, scratch'))
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (sockEq : after.sockets = { before.sockets with udp := us' }) :
    out' = out ∧
    PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after := by
  obtain ⟨hOutEq, hCall⟩ :=
    udpSockets_recv_slice_truncated_eq_udp_call udpRows now hRowOf hRecv hSockRecv
  refine ⟨hOutEq, .udp_layer_call now (.Receive slot) scratch scratch' ans
    (by rw [sockEq]; exact hCall) (by rw [sockEq]) ?_
    (fun inv => by rw [sockEq]; exact (udpSockets_recv_slice_preserves_tableInv udpRows inv hNz hRecv).1)
    ifaceEq devEq⟩
  rw [sockEq]
  have hUnch : us'.udp.too_big = before.sockets.udp.udp.too_big := by
    unfold sockets.udp_calls.UdpSockets.recv_slice at hRecv
    rw [hRowOf, Std.bind_ok] at hRecv; dsimp only at hRecv
    obtain ⟨oRow, _, _, hMut⟩ := udpRows.1 before.sockets.udp.udp.rows slot
    rw [hMut, Std.bind_ok] at hRecv
    cases oRow with
    | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
    | some row =>
      simp only [uncurry_apply_pair] at hRecv
      obtain ⟨o1, _, hRecv⟩ := Library.bind_ok_inv hRecv
      cases o1 with
      | none => cases (Prod.mk.inj (Library.ok_inj hRecv)).1
      | some _ =>
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        split at hRecv
        · obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv; cases (Prod.mk.inj (Library.ok_inj hRecv)).1
        · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv); rfl
  rw [hUnch, hTB]

/-! ### Direct routed-mixed lifts for TCP `send_room` / `send_written` refusals -/

/-- Lift `TcpSockets.send_room` refusals onto `AdmittedRouteLifecycleStagedLive`. -/
theorem public_routedMixed_tcp_send_room_refused_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpBufInj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    {h : sockets.TcpHandle} {err : sockets.tcp.SendError}
    {back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks}
    (hwf : ∀ at_ row, layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer)
    (w : core.result.Result (Slice U8) sockets.tcp.SendError)
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (hPred : socketPred { ss with tcp := back w })
    (hRoom : sockets.tcp_data.TcpSockets.send_room tcp ss.tcp h = ok (.Err err, back)) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s
      { ss with tcp := back w } control joined :=
  routedMixed_live_of_empty_aid
    (public_tcp_send_room_refused_preserves_live (bundle := bundle) tcpLaws tcpBufInj hwf
      (routedMixed_live_to_empty_aid live) hRoom w) hPred

/-- Lift standalone `TcpSockets.send_written` (all outcomes, including
`InvalidHandle`, `n = 0`, `InvalidCount` with `drop_room`, `InvalidState`, and
`Ok ()`) onto `AdmittedRouteLifecycleStagedLive`. -/
theorem public_routedMixed_tcp_send_written_outcome_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    (tcpBufInj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : TcpSocks} {control : Control}
    {h : sockets.TcpHandle} {n : Usize}
    {res : core.result.Result Unit sockets.tcp.SendError}
    (hwf : ∀ at_ row, layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer)
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (hPred : socketPred { ss with tcp := ts' })
    (hWritten : sockets.tcp_data.TcpSockets.send_written tcp ss.tcp h n = ok (res, ts')) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s
        { ss with tcp := ts' } control final := by
  obtain ⟨final, hMid, _⟩ :=
    public_tcp_send_written_outcome_preserves_live (bundle := bundle) tcpLaws tcpBufInj hwf
      (routedMixed_live_to_empty_aid live) hWritten
  exact ⟨final, routedMixed_live_of_empty_aid hMid hPred⟩

/-! ### Additive routed-and-deferred sequence including all socket refusals -/

/-- Additive mixed sequence extending `PublicMixedDeferredSequence.WithPollAdmission`
with native TCP `send_room` refusals and standalone `send_written` outcomes
(while all UDP refusals and `recv_slice` truncations already embed directly as
`PublicRoutedMixedStep.WithPollAdmission` steps). -/
inductive PublicSocketRefusalMixedSequence.WithPollAdmission
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (pollAdmission : State → time.Instant → Prop) : State → State → Prop where
  | nil (s : State) :
      PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s s
  | mixed {before middle after : State}
      (call : PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before middle)
      (rest : PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | setAddressing {before middle after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok middle.ifaceState)
      (devEq : middle.dev = before.dev) (sockEq : middle.sockets = before.sockets)
      (rest : PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | tcp_send_room_refused {before middle after : State}
      (h : sockets.TcpHandle) (err : sockets.tcp.SendError)
      (back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks)
      (w : core.result.Result (Slice U8) sockets.tcp.SendError)
      (ran : sockets.tcp_data.TcpSockets.send_room tcp before.sockets.tcp h = ok (.Err err, back))
      (ifaceEq : middle.ifaceState = before.ifaceState) (devEq : middle.dev = before.dev)
      (sockEq : middle.sockets = { before.sockets with tcp := back w })
      (rest : PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | tcp_send_written_outcome {before middle after : State}
      (h : sockets.TcpHandle) (n : Usize)
      (res : core.result.Result Unit sockets.tcp.SendError) (ts' : TcpSocks)
      (ran : sockets.tcp_data.TcpSockets.send_written tcp before.sockets.tcp h n = ok (res, ts'))
      (ifaceEq : middle.ifaceState = before.ifaceState) (devEq : middle.dev = before.dev)
      (sockEq : middle.sockets = { before.sockets with tcp := ts' })
      (rest : PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after

/-- Lossless embedding of any `PublicMixedDeferredSequence.WithPollAdmission`
(and hence any `PublicRoutedMixedSequence` or `PublicMixedLifecycleSequence`)
into `PublicSocketRefusalMixedSequence.WithPollAdmission`. -/
theorem PublicSocketRefusalMixedSequence.of_deferred {deviceMtu : U32}
    {pollAdmission : State → time.Instant → Prop} {before after : State}
    (seq : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after) :
    PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after := by
  induction seq with
  | nil s => exact .nil s
  | mixed call _ ih => exact .mixed call ih
  | setAddressing addr ran devEq sockEq _ ih => exact .setAddressing addr ran devEq sockEq ih

/-- Full inductive preservation of `PollLiveStateByRows`, `UdpSocketTableInv`,
`PublicMixedDeferredObservations`, `AppliedRoutesHistory`, and
`InstalledRoutesFrom` across any `PublicSocketRefusalMixedSequence.WithPollAdmission`. -/
theorem admitted_socket_refusal_mixed_sequence_with_poll
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {lawSocketPred : Socks → Prop} {pollAdmission : State → time.Instant → Prop}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws TcpMem) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufInj : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer ∧
        TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ lawSocketPred)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (pollReplay : ∀ {before after : State} {joined : Layers} {control : Control}
      {timestamp : time.Instant} {answer : iface.PollResult},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets control joined →
      pollAdmission before timestamp →
      iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple) →
      ∃ controlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets controlOut final)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicSocketRefusalMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  have replay :
      ∃ ctrlOut final, PublicMixedDeferredObservations driver tcp udp before after ∧
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets ctrlOut final := by
    clear installedBefore applied
    induction calls generalizing ctrl j with
    | nil s => exact ⟨ctrl, j, .nil s, stateInv⟩
    | @mixed start mid _ call _ ih =>
      have ipEq : j.lower.upper = start.ifaceState.stack.ip := by rw [stateInv.related.2]; rfl
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2 ipEq
      obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
      have obs := public_mixed_deferred_observation_of_step bounds owed call
      obtain ⟨_, _, live, _⟩ :=
        admitted_routed_mixed_step_with_poll tcpLaws.rows udpLaws tcpEntriesLaw
          (TcpLayerTopInv.bufLaw tcpLaws) tcpBufInj
          tcpRingWf laws entries copyValid pollReplay stateInv call
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
    | @setAddressing start mid _ addressing ran devEq sockEq _ ih =>
      obtain ⟨ifaceEq, _, _, _, _, _, sameRoutes⟩ := iface_set_addressing_exact ran
      have obs : PublicMixedDeferredObservation driver tcp udp start mid :=
        .route (.setAddressing addressing) (.setAddressing addressing ifaceEq devEq sockEq sameRoutes)
      have live := deferredRoute_iface_set_addressing_step stateInv ran
      rw [← sockEq] at live
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
    | @tcp_send_room_refused start mid _ h err back w ran ifaceEq devEq sockEq _ ih =>
      have obs : PublicMixedDeferredObservation driver tcp udp start mid :=
        .socket (congrArg (·.stack) ifaceEq) (congrArg (·.cx.addressing) ifaceEq)
          (congrArg (·.changed) ifaceEq) devEq
      have hwfStart : ∀ at_ row, layer.Rows.row TcpRows start.sockets.tcp.host.rows at_ = ok (some row) →
          TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer := by
        intro at_ row hRow
        have hTcpLive : ∃ g₃ h₃, Rel₃ j.upper.first g₃ h₃ := by
          rcases stateInv.startLive.2.2.2 with outer | ⟨_, _, staged⟩
          · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, hL⟩, _, _⟩, _⟩ := outer; exact ⟨g₃, _, hL⟩
          · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, hL⟩, _, _⟩, _⟩ := staged; exact ⟨g₃, _, hL⟩
        obtain ⟨g₃, h₃, hL⟩ := hTcpLive
        exact (tcpRingWf hL ((stateInv.related.1.2 at_).symm.trans hRow)).1
      have hLive := public_routedMixed_tcp_send_room_refused_preserves_live (bundle := bundle)
        (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
        tcpLaws tcpBufInj hwfStart w stateInv stateInv.startLive.2.2.1 ran
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih (ifaceEq ▸ sockEq ▸ hLive)
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
    | @tcp_send_written_outcome start mid _ h n res ts' ran ifaceEq devEq sockEq _ ih =>
      have obs : PublicMixedDeferredObservation driver tcp udp start mid :=
        .socket (congrArg (·.stack) ifaceEq) (congrArg (·.cx.addressing) ifaceEq)
          (congrArg (·.changed) ifaceEq) devEq
      have hwfStart : ∀ at_ row, layer.Rows.row TcpRows start.sockets.tcp.host.rows at_ = ok (some row) →
          TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer := by
        intro at_ row hRow
        have hTcpLive : ∃ g₃ h₃, Rel₃ j.upper.first g₃ h₃ := by
          rcases stateInv.startLive.2.2.2 with outer | ⟨_, _, staged⟩
          · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, hL⟩, _, _⟩, _⟩ := outer; exact ⟨g₃, _, hL⟩
          · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, hL⟩, _, _⟩, _⟩ := staged; exact ⟨g₃, _, hL⟩
        obtain ⟨g₃, h₃, hL⟩ := hTcpLive
        exact (tcpRingWf hL ((stateInv.related.1.2 at_).symm.trans hRow)).1
      obtain ⟨jMid, hLive⟩ := public_routedMixed_tcp_send_written_outcome_preserves_live (bundle := bundle)
        (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
        tcpLaws tcpBufInj hwfStart stateInv
        (show UdpSocketTableInv udp ({ start.sockets with tcp := ts' }).udp from stateInv.startLive.2.2.1) ran
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih (ifaceEq ▸ sockEq ▸ hLive)
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
  obtain ⟨ctrlOut, final, obs, liveOut⟩ := replay
  obtain ⟨appliedAfter, history⟩ := obs.appliedRoutesHistory applied
  exact ⟨ctrlOut, final, appliedAfter, obs, history, history.keeps_routes_from installedBefore, liveOut⟩

end SocketRefusalMixedBridge

#print axioms NativeUdpFacadeRefusal.recorded
#print axioms nativeUdpFacadeRefusal_bind
#print axioms nativeUdpFacadeRefusal_send_slice
#print axioms nativeUdpFacadeRefusal_send_written
#print axioms publicRoutedMixedStep_of_udp_bind_refused
#print axioms publicRoutedMixedStep_of_udp_send_slice_refused
#print axioms publicRoutedMixedStep_of_udp_send_written_refused
#print axioms publicRoutedMixedStep_of_udp_recv_slice_truncated
#print axioms public_routedMixed_tcp_send_room_refused_preserves_live
#print axioms public_routedMixed_tcp_send_written_outcome_preserves_live
#print axioms PublicSocketRefusalMixedSequence.of_deferred
#print axioms admitted_socket_refusal_mixed_sequence_with_poll

end StackGlue.Poll

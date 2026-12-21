import StackProofs.Top.Glue.PollBuilderPrePollUdpPlaceholder
import StackProofs.Top.Glue.PollPublicUdpLifecycleHeadline
import StackProofs.Top.Glue.PollPublicFullRangeEmptyRoutes
import StackProofs.Top.Glue.PollPublicRoutedMixedSequence
import StackProofs.Top.Glue.PollBareIpLoopbackOwnedSend
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.ClearDeferred

/-! # First completed `InterfaceOf.poll` from cold builder-order initialization

Proves the complete first-poll correspondence starting from `BuilderColdStart`
(`ss.tcp.host.device_mtu = 0#u32`, `ss.config_gen = 0#u64`, cold `HostConfig.ZERO`
UDP state, both borrowed `&mut [T]` and owned `Vec<T>` storage, optional TCP
cookie key `cookieKey : Option TcpCookieKey`, all three link media):
1. First-sync order (`builder_first_poll_forces_sync_slow` and
   `builder_first_poll_eq_with_device_mtu`): proves that after `advance_time`
   and optional deferred `routes_due` (recording the native `Stack.configure`
   result), `ss.config_gen ≠ s.stack.config_gen` and `needs_config_sync = ok true`
   hold unconditionally on both the ordinary path (`sync_sockets_slow`) and the
   intervening bootstrap path (`acquisition_poll` → `prepare_sockets_bootstrap`
   → `sync_sockets_slow`), so `InterfaceOf.poll` on the actual cold `ss`
   produces the exact same result as on `withTcpMtu ss s.cx.device_ip_mtu`.
2. Empty-UDP-send intermediate first-poll theorems:
   - `builder_cold_first_poll_reduces_to_device_mtu`: from any cold builder
     socket set (`ss.config_gen` low bit `0`, after any cold pre-poll TCP/UDP
     operations), completing the actual first `InterfaceOf.poll` equals
     calling `InterfaceOf.poll` on `withTcpMtu ss s.cx.device_ip_mtu`.
   - `builder_cold_first_poll_admitted_of_new`: constructor-selected cold
     first-poll headline (generic over both `&mut [T]` and `Vec<T>`, optional
     `cookieKey`, all three media, full `68..65535` MTU) producing
     `out.sockets.tcp.host.device_mtu = s.cx.device_ip_mtu` and full
     four-layer `AdmittedNativeEmptyRoutesOutcome`.
3. Live queued UDP sends in the final builder result:
   - `builder_owned_cold_live_udp_exchange_correspondence`: end-to-end concrete
     builder-order live UDP exchange from `StandardOwnedSocketStartBeforeSync`
     (`device_mtu = 0#u32`, `source4 = 0`, `payload4_max = Usize.MAX`),
     distinguishing original queue metadata (`0.0.0.0`, `.Unchecked`), post-sync
     check (`.Held`), `prepare`-selected source (`127.0.0.1 ≠ 0.0.0.0`),
     emitted IPv4/UDP wire bytes, and the exact verified `CheckedSource`
     mismatch on the current protocol model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim UdpLayerRfc
open scoped UdpLayerRfc
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section FirstSyncOrderAndEquality

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- `InterfaceOf.advance_time` preserves `changed`, `cx`, and `StackConfigGenMarked`. -/
theorem iface_advance_time_preserves_config_gen_marked
    {s s1 : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (hMarked : StackConfigGenMarked s.stack.config_gen)
    (hAdv : iface.InterfaceOf.advance_time s timestamp = ok (eff, s1)) :
    s1.changed = s.changed ∧ s1.cx = s.cx ∧
    s1.stack.config_gen = s.stack.config_gen ∧
    StackConfigGenMarked s1.stack.config_gen := by
  unfold iface.InterfaceOf.advance_time time.Instant.total_micros Stack.impl.last_now
    time.Instant.from_micros at hAdv
  simp only [Std.bind_ok] at hAdv
  by_cases hsame : timestamp.micros = s.now.micros
  · rw [ite_eq_left hsame] at hAdv
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hAdv
    exact ⟨rfl, rfl, rfl, hMarked⟩
  · rw [ite_eq_right hsame] at hAdv
    obtain ⟨clamped, _, hAdv⟩ := Library.bind_ok_inv hAdv
    obtain ⟨st1, hSt1, hAdv⟩ := Library.bind_ok_inv hAdv
    have hGen1 : st1.config_gen = s.stack.config_gen := by
      cases hma : clamped.ms_advanced with
      | false =>
        simp only [hma, Bool.false_eq_true, ↓reduceIte] at hSt1
        cases Library.ok_inj hSt1; rfl
      | true =>
        simp only [hma, ↓reduceIte] at hSt1
        obtain ⟨⟨_, st2⟩, hClk, hSt1⟩ := Library.bind_ok_inv hSt1
        simp only [Std.uncurry_apply_pair] at hSt1
        cases Library.ok_inj hSt1
        unfold Stack.advance_clock Stack.clamped_now at hClk
        split at hClk <;> (simp only [Std.bind_ok] at hClk; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hClk; rfl)
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hAdv
    exact ⟨rfl, rfl, hGen1, hGen1 ▸ hMarked⟩

/-- `InterfaceOf.sync_sockets_slow` overwrites `ss.tcp.host.device_mtu` with
`s.cx.device_ip_mtu` without ever reading the previous `device_mtu`, so
calling it on cold `ss` produces the exact same result as on
`withTcpMtu ss m` for any `m`. -/
theorem sync_sockets_slow_eq_withTcpMtu
    (s : iface.InterfaceOf R MB) (ss : Socks) (m : U32) :
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss =
      iface.InterfaceOf.sync_sockets_slow tcp udp s (withTcpMtu ss m) := by
  unfold iface.InterfaceOf.sync_sockets_slow
  simp only [withTcpMtu, withTcpSocksMtu, fictionet_layer_tcp.Tcp.set_device_mtu]

private theorem result_bind_congr_eq {α β : Type} {x : Result α} {f g : α → Result β}
    (h : ∀ a, x = ok a → f a = g a) :
    Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  cases x with
  | ret a => simp [h a rfl]
  | vis i _ => cases i; simp; congr 1; funext e; cases e
  | div => simp

/-- Whenever `ss.config_gen` has low bit `0` and `s.stack.config_gen` is
marked, `InterfaceOf.prepare_sockets_bootstrap` always takes the
`needs_config_sync = true` branch (`sync_sockets_slow` first), so calling it
on cold `ss` produces the exact same result as on `withTcpMtu ss m`. -/
theorem prepare_sockets_bootstrap_eq_withTcpMtu
    (s : iface.InterfaceOf R MB) (ss : Socks) (m : U32)
    (hColdGen : ss.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (hMarked : StackConfigGenMarked s.stack.config_gen) :
    iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss =
      iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s (withTcpMtu ss m) := by
  have hNeeds := (cold_config_gen_needs_sync hColdGen hMarked).2.2
  unfold iface.InterfaceOf.prepare_sockets_bootstrap Stack.impl.config_gen
  rw [Std.bind_ok, Std.bind_ok]
  rw [show (withTcpMtu ss m).config_gen = ss.config_gen from rfl, hNeeds, Std.bind_ok, Std.bind_ok]
  simp only [↓reduceIte, sync_sockets_slow_eq_withTcpMtu s ss m]

/-- First-poll sync-order and cold-to-device equality theorem:
from any interface with `StackConfigGenMarked s.stack.config_gen` (after
`InterfaceOf.new`, `configure`, or deferred `set_addressing`) and any socket
set with cold `ss.config_gen` (low bit `0`, including `0#u64` and
`0#u64 ||| AUX_GEN_BIT`), `InterfaceOf.poll` runs `advance_time`, optional
`routes_due` (native `Stack.configure`), and then MUST run `sync_sockets_slow`
(on both ordinary and bootstrap paths) before any `receive_frames`,
`pull_phase`, or `finish_frame_cycle` — producing the exact same result as
calling `InterfaceOf.poll` on `withTcpMtu ss m`. -/
theorem builder_first_poll_eq_with_device_mtu
    (s : iface.InterfaceOf R MB) (timestamp : time.Instant) (dev : D) (ss : Socks) (m : U32)
    (hColdGen : ss.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (hMarked : StackConfigGenMarked s.stack.config_gen) :
    iface.InterfaceOf.poll driver tcp udp s timestamp dev ss =
      iface.InterfaceOf.poll driver tcp udp s timestamp dev (withTcpMtu ss m) := by
  have hMedEq : ∀ (isIp : Bool),
      iface.InterfaceOf.poll_medium isIp driver tcp udp s timestamp dev ss =
        iface.InterfaceOf.poll_medium isIp driver tcp udp s timestamp dev (withTcpMtu ss m) := by
    intro isIp
    unfold iface.InterfaceOf.poll_medium
    apply result_bind_congr_eq; intro ⟨eff, s1⟩ hAdv
    simp only [Std.uncurry_apply_pair]
    obtain ⟨_, _, _, hMarked1⟩ := iface_advance_time_preserves_config_gen_marked hMarked hAdv
    have hAfterRoutes : ∀ (s2 : iface.InterfaceOf R MB),
        StackConfigGenMarked s2.stack.config_gen →
        (do
          let g ← Stack.impl.config_gen s2.stack
          if ss.config_gen != g then
            let b ← sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss
            if b then
              iface.InterfaceOf.acquisition_poll driver tcp udp s2 eff dev ss
            else do
              let ss1 ← iface.InterfaceOf.sync_sockets_slow tcp udp s2 ss
              let (changed, s3, dev1, ss2) ←
                iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp s2 eff dev ss1
              let (udpQuiet, s4, ss3) ← iface.InterfaceOf.pull_phase tcp udp s3 ss2
              iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp s4 eff dev1 ss3 changed udpQuiet
          else do
            let (changed, s3, dev1, ss2) ←
              iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp s2 eff dev ss
            let (udpQuiet, s4, ss3) ← iface.InterfaceOf.pull_phase tcp udp s3 ss2
            iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp s4 eff dev1 ss3 changed udpQuiet) =
        (do
          let g ← Stack.impl.config_gen s2.stack
          if (withTcpMtu ss m).config_gen != g then
            let b ← sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp (withTcpMtu ss m)
            if b then
              iface.InterfaceOf.acquisition_poll driver tcp udp s2 eff dev (withTcpMtu ss m)
            else do
              let ss1 ← iface.InterfaceOf.sync_sockets_slow tcp udp s2 (withTcpMtu ss m)
              let (changed, s3, dev1, ss2) ←
                iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp s2 eff dev ss1
              let (udpQuiet, s4, ss3) ← iface.InterfaceOf.pull_phase tcp udp s3 ss2
              iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp s4 eff dev1 ss3 changed udpQuiet
          else do
            let (changed, s3, dev1, ss2) ←
              iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp s2 eff dev (withTcpMtu ss m)
            let (udpQuiet, s4, ss3) ← iface.InterfaceOf.pull_phase tcp udp s3 ss2
            iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp s4 eff dev1 ss3 changed udpQuiet) := by
      intro s2 hMarked2
      have hBne := (cold_config_gen_needs_sync hColdGen hMarked2).2.1
      apply result_bind_congr_eq; intro g hg
      rw [Stack.impl.config_gen] at hg
      cases Library.ok_inj hg
      change (if (ss.config_gen != s2.stack.config_gen) = true then _ else _) =
        (if (ss.config_gen != s2.stack.config_gen) = true then _ else _)
      simp only [hBne, ↓reduceIte]
      have hBootEq : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp (withTcpMtu ss m) =
          sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss := rfl
      rw [hBootEq]
      apply result_bind_congr_eq; intro acquiring _
      cases acquiring with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sync_sockets_slow_eq_withTcpMtu s2 ss m]
        apply result_bind_congr_eq; intro ss1 _
        apply result_bind_congr_eq; intro ⟨changed, s3, dev1, ss2⟩ _
        apply result_bind_congr_eq; intro ⟨udpQuiet, s4, ss3⟩ _
        rfl
      | true =>
        simp only [↓reduceIte]
        unfold iface.InterfaceOf.acquisition_poll
        rw [prepare_sockets_bootstrap_eq_withTcpMtu s2 ss m hColdGen hMarked2]
    cases hChg : s1.changed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      exact hAfterRoutes s1 hMarked1
    | true =>
      simp only [↓reduceIte]
      apply result_bind_congr_eq; intro s2 hDue
      obtain ⟨_, _, _, _, _, hMarked2⟩ :=
        iface_routes_due_preserves_config_gen_marked hMarked1 hDue
      exact hAfterRoutes s2 hMarked2
  unfold iface.InterfaceOf.poll
  apply result_bind_congr_eq; intro isIp _
  cases isIp with
  | true => simp only [↓reduceIte]; exact hMedEq true
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hMedEq false

/-- Explicit first-poll sync witness: any completed first `InterfaceOf.poll`
from a cold `ss` (`ss.config_gen` low bit `0`, marked `s.stack.config_gen`)
executes `advance_time`, optional deferred `routes_due` (native
`Stack.configure`), and `sync_sockets_slow` (installing
`synced.tcp.host.device_mtu = s.cx.device_ip_mtu` and updating
`synced.udp.payload4_max`, `synced.udp.payload6_max`, `synced.udp.udp.source4`,
`synced.udp.udp.source6`, `synced.udp.udp.addresses`) BEFORE `receive_frames`,
on BOTH the ordinary path and the bootstrap `acquisition_poll` path. -/
theorem builder_first_poll_forces_sync_slow
    (udpRows : RowsLawful (udpRowsOf udp))
    {s : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev : D} {ss : Socks}
    {answer : iface.PollResult} {out : State} {n : Usize}
    (hColdGen : ss.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (hMarked : StackConfigGenMarked s.stack.config_gen)
    (hCount : (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev ss = ok (answer, out.toTuple)) :
    ∃ (eff : time.Instant) (s1 s2 : iface.InterfaceOf R MB) (synced : Socks)
      (addrs' : Addr) (uPre uSized uDrained uChecked : Udp UM U P Rows Addr)
      (tMtu : fictionet_layer_tcp.Tcp TM B G C O)
      (preReports postReports : List Ab) (k : Nat) (ipReports : List Ab),
      iface.InterfaceOf.advance_time s timestamp = ok (eff, s1) ∧
      (if s1.changed then iface.InterfaceOf.routes_due s1 else ok s1) = ok s2 ∧
      s2.cx.device_ip_mtu = s.cx.device_ip_mtu ∧
      StackConfigGenMarked s2.stack.config_gen ∧
      ss.config_gen ≠ s2.stack.config_gen ∧
      facade.needs_config_sync ss.config_gen s2.stack.config_gen = ok true ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp s2 ss = ok synced ∧
      synced.tcp.host.device_mtu = s.cx.device_ip_mtu ∧
      UdpSyncDrainReceipt tcp udp s2 ss synced n addrs' uPre uSized uDrained uChecked tMtu
        preReports postReports k ipReports := by
  unfold iface.InterfaceOf.poll at returned
  obtain ⟨isIp, _, returned⟩ := Library.bind_ok_inv returned
  have hPollMed : ∀ (flag : Bool),
      iface.InterfaceOf.poll_medium flag driver tcp udp s timestamp dev ss = ok (answer, out.toTuple) →
      ∃ (eff : time.Instant) (s1 s2 : iface.InterfaceOf R MB) (synced : Socks),
        iface.InterfaceOf.advance_time s timestamp = ok (eff, s1) ∧
        (if s1.changed then iface.InterfaceOf.routes_due s1 else ok s1) = ok s2 ∧
        s2.cx.device_ip_mtu = s.cx.device_ip_mtu ∧
        StackConfigGenMarked s2.stack.config_gen ∧
        iface.InterfaceOf.sync_sockets_slow tcp udp s2 ss = ok synced := by
    intro flag hMed
    unfold iface.InterfaceOf.poll_medium at hMed
    obtain ⟨⟨eff, s1⟩, hAdv, hMed⟩ := Library.bind_ok_inv hMed
    simp only [Std.uncurry_apply_pair] at hMed
    obtain ⟨_, hCx1, _, hMarked1⟩ := iface_advance_time_preserves_config_gen_marked hMarked hAdv
    obtain ⟨s2, hRoutes, hMed⟩ := Library.bind_ok_inv hMed
    have ⟨hCx2, hMarked2⟩ : s2.cx.device_ip_mtu = s.cx.device_ip_mtu ∧
        StackConfigGenMarked s2.stack.config_gen := by
      cases hChg : s1.changed with
      | false =>
        rw [hChg] at hRoutes; simp only [Bool.false_eq_true, ↓reduceIte] at hRoutes
        cases Library.ok_inj hRoutes; exact ⟨by rw [hCx1], hMarked1⟩
      | true =>
        rw [hChg] at hRoutes; simp only [↓reduceIte] at hRoutes
        obtain ⟨_, hCx2, _, _, _, hM2⟩ := iface_routes_due_preserves_config_gen_marked hMarked1 hRoutes
        exact ⟨by rw [hCx2, hCx1], hM2⟩
    obtain ⟨g, hg, hMed⟩ := Library.bind_ok_inv hMed
    unfold Stack.impl.config_gen at hg; cases Library.ok_inj hg
    have hSyncInfo := cold_config_gen_needs_sync hColdGen hMarked2
    rw [hSyncInfo.2.1] at hMed
    simp only [↓reduceIte] at hMed
    obtain ⟨acquiring, _, hMed⟩ := Library.bind_ok_inv hMed
    cases acquiring with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hMed
      obtain ⟨synced, hSync, _⟩ := Library.bind_ok_inv hMed
      exact ⟨eff, s1, s2, synced, hAdv, hRoutes, hCx2, hMarked2, hSync⟩
    | true =>
      simp only [↓reduceIte] at hMed
      unfold iface.InterfaceOf.acquisition_poll at hMed
      obtain ⟨⟨_, _⟩, hPrep, _⟩ := Library.bind_ok_inv hMed
      unfold iface.InterfaceOf.prepare_sockets_bootstrap Stack.impl.config_gen at hPrep
      simp only [Std.bind_ok, hSyncInfo.2.2, ↓reduceIte] at hPrep
      obtain ⟨synced, hSync, _⟩ := Library.bind_ok_inv hPrep
      exact ⟨eff, s1, s2, synced, hAdv, hRoutes, hCx2, hMarked2, hSync⟩
  obtain ⟨eff, s1, s2, synced, hAdv, hRoutes, hCx2, hMarked2, hSync⟩ := by
    cases isIp with
    | true => exact hPollMed true returned
    | false => exact hPollMed false returned
  have hSyncInfo := cold_config_gen_needs_sync hColdGen hMarked2
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, preRep, postRep, k, ipRep, hRec⟩ :=
    sync_sockets_slow_native_drain_and_payload_order udpRows hCount hSync
  have hMtuSync : synced.tcp.host.device_mtu = s.cx.device_ip_mtu := by
    have hMtuStep := hRec.steps.setDeviceMtu
    have hEqMtu := tcp_set_device_mtu_eq.mp hMtuStep
    have hPair := hRec.steps.unblocked s2.stack.turn .First
    change (do
      let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
      let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
      ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s2.stack.turn, .First⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at hPair
    obtain ⟨tU, htU, hPair⟩ := Library.bind_ok_inv hPair
    obtain ⟨_, _, hPair⟩ := Library.bind_ok_inv hPair
    have hTUeq : tU = synced.tcp.host :=
      congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.first) (Library.ok_inj hPair)
    have hKeepMtu : tU.device_mtu = tMtu.device_mtu := by
      dsimp only [tcpLayer] at htU
      rw [TcpEffect.Tcp.layer_unblocked_eq] at htU
      split at htU
      · rw [TcpEffect.Tcp.clear_deferred_eq] at htU
        obtain ⟨_, _, htU⟩ := Library.bind_ok_inv htU
        split at htU
        · obtain ⟨_, _, htU⟩ := Library.bind_ok_inv htU
          obtain ⟨_, _, htU⟩ := Library.bind_ok_inv htU
          cases Library.ok_inj htU; rfl
        · cases Library.ok_inj htU; rfl
      · cases Library.ok_inj htU; rfl
    rw [← hTUeq, hKeepMtu, hEqMtu, ← hCx2]
  exact ⟨eff, s1, s2, synced, addrs', uPre, uSized, uDrained, uChecked, tMtu, preRep, postRep,
    k, ipRep, hAdv, hRoutes, hCx2, hMarked2, hSyncInfo.1, hSyncInfo.2.2, hSync, hMtuSync, hRec⟩

end FirstSyncOrderAndEquality

section ColdBuilderFirstPollAdmitted

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- Cold-builder first-poll step from `ColdBuilderTcpLive`:
starting from a cold builder socket set (`ss.tcp.host.device_mtu = 0#u32`,
`ss.config_gen` low bit `0`, after any cold pre-poll TCP/UDP operations),
completing the actual first `InterfaceOf.poll` yields the exact same
post-poll fixed-MTU `PollLiveStateByRows` (with `out.sockets.tcp.host.device_mtu = deviceMtu`)
and four-layer `AdmittedLayerStatesLive` as starting from `withTcpMtu ss deviceMtu`. -/
theorem builder_cold_first_poll_reduces_to_device_mtu
    {s : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev : D} {ss : Socks}
    {answer : iface.PollResult} {out : State}
    (hColdGen : ss.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (hMarked : StackConfigGenMarked s.stack.config_gen)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev ss = ok (answer, out.toTuple)) :
    iface.InterfaceOf.poll driver tcp udp s timestamp dev (withTcpMtu ss s.cx.device_ip_mtu) =
      ok (answer, out.toTuple) := by
  rw [← builder_first_poll_eq_with_device_mtu s timestamp dev ss s.cx.device_ip_mtu hColdGen hMarked]
  exact returned

/-- Proof-side MTU installation commutes with construction of the socket set. -/
theorem socketSet_new_with_tcp_mtu
    {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpState : fictionet_layer_udp.Udp UM U P Rows Addr}
    {udpEntries : UE} {caps : sockets.Capacities} {ss : Socks} (mtu : U32)
    (hNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss)) :
    sockets.SocketSet.new tcp udp id ({ tcpHost with device_mtu := mtu }, tcpEntries)
      (udpState, udpEntries) caps = ok (.Ok (withTcpMtu ss mtu)) := by
  let tcpSized : fictionet_layer_tcp.Tcp TM B G C O := { tcpHost with device_mtu := mtu }
  unfold sockets.SocketSet.new sockets.tcp.TcpSockets.new sockets.udp.UdpSockets.new at hNew ⊢
  simp only [Std.bind_ok] at hNew ⊢
  obtain ⟨⟨b, tcp2⟩, hTcpMatch, hNew⟩ := Library.bind_ok_inv hNew
  have hTcpMatchS : sockets.tcp.TcpSockets.entries_match tcp
      { set := id, host := tcpSized, entries := tcpEntries, count := 0#usize,
        receive_bytes := caps.tcp_receive, send_bytes := caps.tcp_send,
        now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false,
        called := false, reported := false, pending := false, epoch := 0#u64, room_given := false } =
      ok (b, withTcpSocksMtu tcp2 mtu) := by
    unfold sockets.tcp.TcpSockets.entries_match sockets.tcp.TcpSockets.rows
      fictionet_layer_tcp.Tcp.memory at hTcpMatch ⊢
    simp only [Std.bind_ok] at hTcpMatch ⊢
    obtain ⟨nT, hnT, hTcpMatch⟩ := Library.bind_ok_inv hTcpMatch
    rw [hnT, Std.bind_ok]
    obtain ⟨⟨esT, backT⟩, hMutT, hTcpMatch⟩ := Library.bind_ok_inv hTcpMatch
    rw [hMutT, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [Std.uncurry_apply_pair] at hTcpMatch
    by_cases hNe : (Slice.len esT != nT) = true
    · simp only [hNe, ↓reduceIte] at hTcpMatch ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hTcpMatch; rfl
    · simp only [hNe] at hTcpMatch ⊢
      obtain ⟨esT1, hLoopT, hTcpMatch⟩ := Library.bind_ok_inv hTcpMatch
      rw [hLoopT, Std.bind_ok]
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hTcpMatch; rfl
  change (do
    let (b, tcp2) ← sockets.tcp.TcpSockets.entries_match tcp
      { set := id, host := tcpSized, entries := tcpEntries, count := 0#usize,
        receive_bytes := caps.tcp_receive, send_bytes := caps.tcp_send,
        now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false,
        called := false, reported := false, pending := false, epoch := 0#u64, room_given := false }
    if b = true then do
      let (b1, udp2) ← sockets.udp.UdpSockets.entries_match udp
        { set := id, udp := udpState, entries := udpEntries, count := 0#usize,
          queue_entries := caps.udp_entries, queue_bytes := caps.udp_payload,
          payload4_max := core.num.Usize.MAX, payload6_max := core.num.Usize.MAX }
      if b1 = true then do
        let i ← sockets.tcp.TcpSockets.rows tcp tcp2
        let o ← sockets.row_u32 i
        let i1 ← sockets.udp.UdpSockets.rows udp udp2
        let o1 ← sockets.row_u32 i1
        if (core.option.Option.is_none o || core.option.Option.is_none o1) = true then
          ok (core.result.Result.Err sockets.NewError.TooManyRows)
        else
          ok (core.result.Result.Ok
            { tcp := tcp2, udp := udp2, config_gen := 0#u64, arrived_changed := false, udp_quiet := false })
      else ok (core.result.Result.Err sockets.NewError.UdpEntries)
    else ok (core.result.Result.Err sockets.NewError.TcpEntries)) =
    ok (core.result.Result.Ok (withTcpMtu ss mtu))
  rw [hTcpMatchS, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [Std.uncurry_apply_pair] at hNew
  cases b with
  | false => cases Library.ok_inj hNew
  | true =>
    simp only [↓reduceIte] at hNew ⊢
    obtain ⟨⟨b1, udp2⟩, hUdpMatch, hNew⟩ := Library.bind_ok_inv hNew
    rw [hUdpMatch, Std.bind_ok, Std.uncurry_apply_pair]
    cases b1 with
    | false => cases Library.ok_inj hNew
    | true =>
      simp only [↓reduceIte] at hNew ⊢
      obtain ⟨nT, hnT, hNew⟩ := Library.bind_ok_inv hNew
      have hnTS : sockets.tcp.TcpSockets.rows tcp (withTcpSocksMtu tcp2 mtu) = ok nT := hnT
      rw [hnTS, Std.bind_ok]
      obtain ⟨oT, hoT, hNew⟩ := Library.bind_ok_inv hNew
      rw [hoT, Std.bind_ok]
      obtain ⟨nU, hnU, hNew⟩ := Library.bind_ok_inv hNew
      rw [hnU, Std.bind_ok]
      obtain ⟨oU, hoU, hNew⟩ := Library.bind_ok_inv hNew
      rw [hoU, Std.bind_ok]
      split at hNew
      · cases Library.ok_inj hNew
      · rename_i hNone
        obtain rfl := core.result.Result.Ok.inj (Library.ok_inj hNew)
        simp only [hNone]
        rfl

/-- Constructor-selected cold builder-order first-poll headline (generic over
both borrowed `&mut [T]` and owned `Vec<T>` storage, optional TCP cookie key
`cookieKey : Option TcpCookieKey`, all three link media, and full `68..65535`
device MTU):
starting from `BuilderColdStart` (`ss.tcp.host.device_mtu = 0#u32`,
`ss.config_gen = 0#u64`, zero UDP sources and sizes, `payload*_max = Usize.MAX`),
the actual first completed `InterfaceOf.poll` produces `out.sockets.tcp.host.device_mtu = s.cx.device_ip_mtu`
and the complete four-layer composed RFC outcome (`AdmittedNativeEmptyRoutesOutcome`). -/
theorem builder_cold_first_poll_admitted_of_new
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R MB cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    out.sockets.tcp.host.device_mtu = s.cx.device_ip_mtu ∧
    AdmittedNativeEmptyRoutesOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s
      (withTcpMtu ss s.cx.device_ip_mtu) out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', withTcpMtu ss s.cx.device_ip_mtu⟩ out
          timestamp answer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', withTcpMtu ss s.cx.device_ip_mtu⟩ out timestamp) := by
  have hInit := initial_sockets_of_builder_cold tcpLaws.rows udpLaws.rows entries cold
  have hMarked := hInit.2.2.2.2.2.1
  have hColdMtu := hInit.2.2.2.2.2.2.1
  have hColdGen := hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPollShadow := builder_cold_first_poll_reduces_to_device_mtu
    (by rw [hColdGen]; decide) hMarked returned
  let tcpSized : fictionet_layer_tcp.Tcp TM B G C O := { tcp₁ with device_mtu := s.cx.device_ip_mtu }
  have hOnDev : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpSized := rfl
  have hSockSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have hOutcome := inductive_empty_routes_public_udp_lifecycle_then_poll
    tcpLaws udpLaws entries udpAddresses cold.ifaceNew cold.startTcp cold.installed hOnDev
    cold.startUdp hSockSized arriveOfStart retainedExclusion
    (.nil ⟨s, dev', withTcpMtu ss s.cx.device_ip_mtu⟩) hPollShadow
  have hOutMtu : out.sockets.tcp.host.device_mtu = s.cx.device_ip_mtu := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, final, _, _, _, _, hRows, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hTcpRel, _⟩ := hOutcome
    obtain ⟨_, _, top, _, _, _, _⟩ := hTcpRel
    have hFirstMtu : final.upper.first.device_mtu = out.sockets.tcp.host.device_mtu :=
      congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.upper.first.device_mtu) hRows.2
    exact hFirstMtu.symm.trans top.clock_inv.device_mtu_eq
  exact ⟨hColdMtu, hColdGen, hOutMtu, hOutcome⟩

/-- Replay successful polling after an actual cold builder setup across the
full device MTU range. Native observations start with the cold sockets.
The first poll's proven MTU adjustment supplies the proof-side starting state
for the same reached four-layer execution. -/
theorem public_full_range_cold_builder_poll_sequence_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {first out : State} {answer : iface.PollResult}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, first.toTuple))
    (tail : PollSequence driver tcp udp first calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s
      (withTcpMtu ss s.cx.device_ip_mtu) out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ ((timestamp, answer) :: calls) out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ ((timestamp, answer) :: calls) out) := by
  have hInit := initial_sockets_of_builder_cold tcpLaws.rows udpLaws.rows entries cold
  have hMarked := hInit.2.2.2.2.2.1
  have hColdGen := hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have adjusted := builder_cold_first_poll_reduces_to_device_mtu
    (by rw [hColdGen]; decide) hMarked returned
  have hOnDev : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have hSockSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have warm := public_full_range_empty_routes_poll_sequence_native_tx
    tcpLaws udpLaws entries udpAddresses cold.ifaceNew cold.startTcp cold.installed hOnDev
    cold.startUdp hSockSized (.cons adjusted tail)
  have actual : PollSequence driver tcp udp ⟨s, dev', ss⟩ ((timestamp, answer) :: calls) out :=
    .cons returned tail
  have obs := public_grant_poll_sequence_observations_iff.1 actual
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    mtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, final, sameDev, _, rest⟩ := warm
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    mtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, final, sameDev,
    ⟨obs, obs.toGrantPollSequenceTraces⟩, rest⟩

/-- The same native cold execution with exact transmit bytes on devices that
offer exactly the requested transmit extent. -/
theorem public_full_range_cold_builder_poll_sequence_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {first out : State} {answer : iface.PollResult}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, first.toTuple))
    (tail : PollSequence driver tcp udp first calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s
      (withTcpMtu ss s.cx.device_ip_mtu) out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ ((timestamp, answer) :: calls) out ∧
        PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ ((timestamp, answer) :: calls) out) := by
  have native := public_full_range_cold_builder_poll_sequence_native_tx
    tcpLaws udpLaws entries udpAddresses cold returned tail
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    mtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, final, sameDev, ⟨obs, trace⟩, rest⟩ := native
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    mtu, linkForm, linkRel, udpForm, udpRel, bundle, ctrl, final, sameDev,
    ⟨obs.toPublicPollSequenceObservations exactTx, trace.toPollSequenceTraces exactTx⟩, rest⟩

section ColdBuilderRoutedSequence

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
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The first native cold poll and a routed mixed suffix share the same reached
socket set and interface. The first observation starts at the actual builder
socket set. The native first synchronization supplies the device MTU for the
layer replay. Subsequent observations keep the applied addressing history. -/
theorem builder_cold_first_poll_then_routed_mixed_sequence_at_reached_clock
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {middle out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws Udp)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (seed : AdmittedLayerStatesLive bundle (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl))
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, middle.toTuple))
    (calls : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp s.cx.device_ip_mtu
      (fun _ _ => True) middle out) :
    ∃ controlOut final appliedAfter,
      dev' = dev ∧
      PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ middle timestamp answer ∧
      GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ middle timestamp ∧
      PublicMixedDeferredObservations driver tcp udp middle out ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
        middle s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s (withTcpMtu ss s.cx.device_ip_mtu) initControl)
        out.ifaceState out.sockets controlOut final := by
  have ctor := initial_sockets_of_builder_cold tcpRows udpLaws.rows entries cold
  have hMarked := ctor.2.2.2.2.2.1
  have hColdGen := ctor.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have adjusted := builder_cold_first_poll_reduces_to_device_mtu
    (by rw [hColdGen]; decide) hMarked returned
  let sized := withTcpMtu ss s.cx.device_ip_mtu
  have onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have sockSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have table := (udpSocketTableInv_of_new udpLaws.rows entries cold.startUdp sockSized).1
  obtain ⟨sameDev, _, live, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpRows udpLaws.rows cold.ifaceNew cold.startTcp cold.installed onDevice cold.startUdp sockSized
    ⟨admittedNativePollReady_of_new cold.ifaceNew (table.toSocketReady (_tcp := tcp)), rfl,
      table, Or.inl seed.outerInv⟩
  have trimmed := poll_trimmed_of_native (start := ⟨s, dev', sized⟩) (out := middle) adjusted
  obtain ⟨controlMid, joinedMid, _, _, liveMid, _⟩ :=
    admitted_routedMixed_poll_step_at_reached_clock (driver := trimmedDriver driver) laws
      (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws.rows entries copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent live trimmed
  have initialInstalled : InstalledRoutesFrom s s.cx.addressing :=
    InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new cold.ifaceNew)
  have unchanged : s.changed = false :=
    (iface_new_initial_facts driver address linkSources ports dev dev' now s cold.ifaceNew).changedFalse
  have kept := (poll_keeps_installed_routes (start := ⟨s, dev', ss⟩) (out := middle) unchanged returned).1
  obtain ⟨controlOut, final, appliedAfter, obs, history, installed, liveOut⟩ :=
    admitted_mixed_deferred_sequence_at_reached_clock tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
      tcpRingWf laws entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus
      ethCoherent liveMid (InstalledRoutesFrom.of_same initialInstalled kept) calls
  have first := (public_grant_poll_step_observation_iff (start := ⟨s, dev', ss⟩)).1 returned
  exact ⟨controlOut, final, appliedAfter, sameDev, first, first.toGrantPollStepTrace, obs, history,
    installed, liveOut⟩

end ColdBuilderRoutedSequence

end ColdBuilderFirstPollAdmitted

section LiveQueuedUdpSendBuilderResult

/-- Concrete end-to-end builder-order live UDP send correspondence (owned
storage, cold `device_mtu = 0#u32`, `source4 = 0`, `payload4_max = Usize.MAX`):
1. Starts from `StandardOwnedSocketStartBeforeSync` (`Tcp.new` + `Udp.new`
   passed directly to `SocketSet.new` without any preceding setter).
2. Pre-poll `add_udp` pair, wildcard `bind` pair, and live `ownedUdpSend`
   enqueue a family-zero placeholder (`m.local = V4 [0;4]`) with exact payload
   `data.val` while `Udp.call .Send` refuses every send with `DoesNotFit`.
3. The first completed public `InterfaceOf.poll` runs `sync_sockets_slow`
   (installing `final.tcp.host.device_mtu = 1500#u32 = s.cx.device_ip_mtu`,
   `source4 = 127.0.0.1`, `size4_max = 1480`, `payload4_max = 1472`), updates
   the queued check to `.Held` while retaining `m.local = V4 [0;4]` (which
   still refutes `UdpLayerSim.CheckedSource.resolved`), resolves `0.0.0.0` to
   `127.0.0.1` (`≠ m.local`) in native `Udp.prepare`, and emits the exact
   IPv4/UDP wire frame with exact `Udp.Encodes` and exact payload bytes
   `data.val`. -/
theorem builder_owned_cold_live_udp_exchange_correspondence
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh s : iface.InterfaceOf 7172#usize 6000#usize)
      (ss s₁ s₂ s₃ s₄ queued synced : AppVecSockets)
      (a b : sockets.UdpHandle) (m : Meta) (next : iface.InterfaceOf 7172#usize 6000#usize)
      (final : AppVecSockets) (frame : Slice U8) (packet : Ipv4Datagram),
      iface.InterfaceOf.new 7172#usize 6000#usize bareIpLoopbackDevice none sources ports ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_ip_addrs fresh bareIpLoopbackCidrs = ok (true, s) ∧
      StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss ∧
      ss.tcp.host.device_mtu = 0#u32 ∧
      ss.udp.udp.source4 = 0#u32 ∧ ss.udp.udp.source6 = 0#u128 ∧
      ss.udp.payload4_max = core.num.Usize.MAX ∧ ss.udp.payload6_max = core.num.Usize.MAX ∧
      ss.config_gen = 0#u64 ∧
      StandardOwnedUdpPair ss s₁ s₂ a b ∧
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), 
        ownedUdpSend s₄ st a data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s queued = ok synced ∧
      m.local = .V4 (Array.repeat 4#usize 0#u8) ∧
      m.entry = .Outbound portA .Held 0#u8 none .Want ∧
      (∀ (c : Cfg), c.s4 = bareIpLoopbackCidr.address → ¬ UdpLayerSim.CheckedSource c m .Held) ∧
      resolved m.local synced.udp.udp.source4 synced.udp.udp.source6 =
        ok (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) ∧
      addresses.Address.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address) ≠ m.local ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        s stamp ⟨[], none⟩ queued = ok (.SocketStateChanged, next, ⟨[frame], none⟩, final) ∧
      final.tcp.host.device_mtu = s.cx.device_ip_mtu ∧
      Ipv4Encodes packet (octs frame.val) ∧
      packet.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      packet.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      packet.payload = octs (frame.val.drop 20) ∧
      (frame.val.drop 20).drop 8 = data.val ∧
      Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
        packet.payload := by
  obtain ⟨fresh, s, ss, s₁, s₂, s₃, s₄, queued, synced, a, b, rowA, rowB, m, met, pay, read,
    hIfaceNew, hCfg, _, _, _, _, _, hStart, hPair, hBindA, hBindB, hSend, _, hSync,
    _, hSrc4, _, _, _, _, _, _, _, _, _, _, _, _, hMLocal, _, _, _,
    ⟨len, total, hEntry, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨next, out, final, sender, frame, packet, _, _, _, _, _, _, _, hFinalMtu, _, hPoll, _,
      hIpEnc, _, _, _, _, _, _, hSrcIp, hDstIp, hPayEq, hDropEq, hUdpEnc, _, _⟩⟩ :=
    bare_ip_loopback_owned_send_and_sync sources ports stamp id tcpKey udpKey portA portB
      nonzeroA nonzeroB differentPorts data nonempty fits 0#u32
  have hBefore := hStart.before_sync
  have hCidrNz : bareIpLoopbackCidr.address ≠ 0#u32 := by decide
  have hResolved := bare_ip_loopback_resolve_ipv4 m synced.udp.udp.source4 synced.udp.udp.source6 hMLocal hSrc4
  have hNeLocal : addresses.Address.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address) ≠ m.local := by
    intro hEq
    rw [hMLocal] at hEq
    have hZeroFrom : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    have hBack := congrArg core.num.U32.from_be_bytes (addresses.Address.V4.inj hEq)
    rw [from_to_u32, hZeroFrom] at hBack
    exact hCidrNz hBack
  refine ⟨fresh, s, ss, s₁, s₂, s₃, s₄, queued, synced, a, b, m, next, final, frame, packet,
    hIfaceNew, hCfg, hBefore, ?_, ?_, ?_, ?_, ?_, ?_, hPair, hBindA, hBindB, hSend,
    hSync, hMLocal, hEntry, ?_, hResolved, hNeLocal, hPoll, hFinalMtu, hIpEnc, hSrcIp, hDstIp,
    hPayEq, hDropEq, hUdpEnc⟩
  · obtain ⟨_, _, _, _, _, _, hT, _, hM, _⟩ := hBefore; rw [hT]; exact hM
  · obtain ⟨_, _, _, _, _, _, _, hU, _, hS4, _⟩ := hBefore; rw [hU]; exact hS4
  · obtain ⟨_, _, _, _, _, _, _, hU, _, _, hS6, _⟩ := hBefore; rw [hU]; exact hS6
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hP4, _⟩ := hBefore; exact hP4
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hP6, _⟩ := hBefore; exact hP6
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIdle⟩ := hBefore; exact hIdle.generation
  · intro c hc4
    exact builder_wildcard_placeholder_refutes_checkedSource (Or.inl ⟨hMLocal, hc4 ▸ hCidrNz⟩)

end LiveQueuedUdpSendBuilderResult

#print axioms iface_advance_time_preserves_config_gen_marked
#print axioms sync_sockets_slow_eq_withTcpMtu
#print axioms prepare_sockets_bootstrap_eq_withTcpMtu
#print axioms builder_first_poll_eq_with_device_mtu
#print axioms builder_first_poll_forces_sync_slow
#print axioms builder_cold_first_poll_reduces_to_device_mtu
#print axioms builder_cold_first_poll_admitted_of_new
#print axioms builder_cold_first_poll_then_routed_mixed_sequence_at_reached_clock
#print axioms public_full_range_cold_builder_poll_sequence_native_tx
#print axioms public_full_range_cold_builder_poll_sequence_exact_tx
#print axioms builder_owned_cold_live_udp_exchange_correspondence

end StackGlue.Poll

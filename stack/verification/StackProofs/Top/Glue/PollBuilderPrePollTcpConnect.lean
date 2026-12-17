import StackProofs.Top.Glue.PollBuilderPrePollTcpCommute
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs

/-! # Cold-to-device-MTU case split for pre-poll `TcpSockets.connect` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section PreSyncConnectCommutation

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

private theorem flush_row_reset_keeps_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O} {row : Usize}
    (h : Tcp.flush_row_reset mem s row = ok t) :
    t.device_mtu = s.device_mtu := by
  rw [TcpLayerFlushRowReset.flush_row_reset_effect] at h
  cases h with
  | vacant _ => rfl
  | quiet _ _ => rfl
  | owed _ _ howe =>
    rw [TcpEffect.owe_with_ts_effect] at howe
    cases howe with
    | none _ | advise _ => rfl
    | reset _ hq | resetAck _ hq =>
      cases hq <;> rfl

private theorem host_open_active_tail_keeps_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O}
    {now : U64} {row : Usize} {network : fictionet_proto_tcp.segment.Network}
    {local_port remote_port : U16} {mtu : U32} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : (do
      let b2 ← Tcp.row_reusable mem s row
      if b2 = true then do
        let b3 ← Tcp.owed_matches_ends mem s { network, local_port, remote_port }
        if b3 = true then
          ok (.Refused .InsufficientResources, s)
        else if TcpEffect.deviceMss network mtu = 0#u64 then
          ok (.Refused .InsufficientResources, s)
        else do
          let self1 ← Tcp.flush_row_reset mem s row
          let generation ← self1.generation + 1#u64
          let (o2, row_mut_back) ←
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self1.rows row
          match o2 with
          | none => ok (.Refused .InsufficientResources, { self1 with rows := row_mut_back none })
          | some c => do
            let (r, c1) ← user.Conn.open_active_on_device
              mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst c
              { network, local_port, remote_port } now generation mtu
            match r with
            | .Ok _ => ok (.Named { row, generation }, { self1 with rows := row_mut_back (some c1), generation })
            | .Err e => do
              let te ← tcp_error_of e
              ok (.Refused te, { self1 with rows := row_mut_back (some c1) })
      else ok (.Refused .InsufficientResources, s)) = ok (ans, t)) :
    t.device_mtu = s.device_mtu := by
  obtain ⟨b2, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨b3, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl
    · split at h
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl
      · obtain ⟨sFl, hFl, h⟩ := Library.bind_ok_inv h
        have hFlMtu := flush_row_reset_keeps_device_mtu hFl
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨oM, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases oM with
        | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hFlMtu
        | some _ =>
          obtain ⟨⟨r, _⟩, _, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          cases r with
          | Ok _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hFlMtu
          | Err _ =>
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hFlMtu
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl

private theorem host_call_open_active_keeps_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O} {now : U64}
    {row : Usize} {la ra : addresses.Address} {lp rp : U16}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_call mem s now (.OpenActive row la lp ra rp) = ok (ans, t)) :
    t.device_mtu = s.device_mtu := by
  rw [TcpEffect.Tcp.host_call_eq] at h
  obtain ⟨⟨_, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hMtu1 := (step_clock_ignores_device_mtu (m := 0#u32) hclk).1
  rw [TcpEffect.Tcp.host_open_active_eq] at h
  obtain ⟨oNet, _, h⟩ := Library.bind_ok_inv h
  cases oNet with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hMtu1
  | some _ =>
    obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
    cases o1 with
    | none =>
      simp only [core.option.Option.is_none] at h
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hMtu1
    | some _ =>
      simp only [core.option.Option.is_none] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hMtu1
      · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        split at h
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hMtu1
        · obtain ⟨o2, _, h⟩ := Library.bind_ok_inv h
          cases o2 with
          | none => exact (host_open_active_tail_keeps_device_mtu h).trans hMtu1
          | some _ =>
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hMtu1

/-- Exact case split of native `TcpSockets.connect` from a cold TCP host:
either an early refusal (`InvalidHandle`, `InvalidState` from row state, or
`Unaddressable` from `active_ends`) leaves `ts` and `cx` untouched (keeping
`device_mtu` cold), OR `connect` executes `abort_before_open` (if `Listen` or
`TimeWait`, at original `device_mtu`), installs `cx.device_ip_mtu` via
`Tcp.set_device_mtu`, runs `open_active`, and returns the exact same
`(res, ts', cx')` as calling `TcpSockets.connect` on `withTcpSocksMtu ts cx.device_ip_mtu`
with `ts'.host.device_mtu = cx.device_ip_mtu`. -/
theorem tcp_connect_cold_or_installs_mtu
    {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {cx cx' : iface.context.Context} {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx remote ep = ok (res, ts', cx')) :
    (ts' = ts ∧ cx' = cx ∧
      (res = .Err .InvalidHandle ∨ res = .Err .InvalidState ∨ res = .Err .Unaddressable)) ∨
    (ts'.host.device_mtu = cx.device_ip_mtu ∧
      cx'.device_ip_mtu = cx.device_ip_mtu ∧
      cx'.addressing = cx.addressing ∧
      sockets.tcp_calls.TcpSockets.connect tcp (withTcpSocksMtu ts cx.device_ip_mtu) h cx remote ep =
        ok (res, ts', cx')) := by
  have hrun := run
  unfold sockets.tcp_calls.TcpSockets.connect at hrun
  obtain ⟨r, hr, hrun⟩ := Library.bind_ok_inv hrun
  cases r with
  | Err _ =>
    obtain ⟨rfl, h2⟩ := Library.ok_pair_inj hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  | Ok at_ =>
    obtain ⟨st, hst, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨bOk, hbOk, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · rename_i hbOkTrue
      obtain ⟨rEnds, hEnds, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨cf, hcf, hrun⟩ := Library.bind_ok_inv hrun
      cases cf with
      | Break _ =>
        obtain ⟨rErr, hFr, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨rfl, h2⟩ := Library.ok_pair_inj hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        unfold core.result.Result.Insts.CoreOpsTry.branch at hcf
        cases rEnds with
        | Ok _ => cases Library.ok_inj hcf
        | Err ce =>
          cases Library.ok_inj hcf
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
          obtain ⟨ce2, _, hFr⟩ := Library.bind_ok_inv hFr
          cases Library.ok_inj hFr
          exact Or.inl ⟨rfl, rfl, by cases ce2 <;> simp⟩
      | Continue val =>
        rcases val with ⟨src, drawn⟩
        obtain ⟨⟨cx1, lp⟩, hcx, hrun⟩ := Library.bind_ok_inv hrun
        simp only [Std.uncurry_apply_pair] at hrun
        have hcxKeep : cx1.device_ip_mtu = cx.device_ip_mtu ∧ cx1.addressing = cx.addressing := by
          split at hcx
          · unfold iface.context.Context.draw_port at hcx
            obtain ⟨⟨_, _⟩, hdp, hcx⟩ := Library.bind_ok_inv hcx
            simp only [Std.uncurry_apply_pair] at hcx
            obtain ⟨⟨_, _⟩, _, hdp⟩ := Library.bind_ok_inv hdp
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdp
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcx
            exact ⟨rfl, rfl⟩
          · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcx; exact ⟨rfl, rfl⟩
        obtain ⟨bAb, hbAb, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨ts1, hab, hrun⟩ := Library.bind_ok_inv hrun
        have habM : (if bAb then sockets.tcp_calls.TcpSockets.abort_before_open tcp
              (withTcpSocksMtu ts cx.device_ip_mtu) at_
            else ok (withTcpSocksMtu ts cx.device_ip_mtu)) =
            ok (withTcpSocksMtu ts1 cx.device_ip_mtu) := by
          cases bAb with
          | true => exact (tcp_abort_before_open_commutes_device_mtu (m := cx.device_ip_mtu) hab).2
          | false => cases Library.ok_inj hab; rfl
        obtain ⟨mtu1, hmtu1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨hostMtu, hsetMtu, hrun⟩ := Library.bind_ok_inv hrun
        unfold iface.context.Context.impl.device_ip_mtu at hmtu1
        cases Library.ok_inj hmtu1
        unfold Tcp.set_device_mtu at hsetMtu
        cases Library.ok_inj hsetMtu
        have hSameAfterSet :
            ({ (withTcpSocksMtu ts1 cx.device_ip_mtu) with
                host := { (withTcpSocksMtu ts1 cx.device_ip_mtu).host with device_mtu := cx1.device_ip_mtu } } :
              TcpSocks) =
            { ts1 with host := { ts1.host with device_mtu := cx1.device_ip_mtu } } := by
          rfl
        have hMtuTail : ts'.host.device_mtu = cx1.device_ip_mtu := by
          have hOpenOnce : ∀ {tA tB : TcpSocks} {endsA} {rA},
              sockets.tcp_calls.TcpSockets.open_active_once tcp tA at_ endsA = ok (rA, tB) →
              tB.host.device_mtu = tA.host.device_mtu := by
            intro tA tB endsA rA hoa1
            unfold sockets.tcp_calls.TcpSockets.open_active_once at hoa1
            obtain ⟨⟨tha, h1⟩, hc1, hoa1⟩ := Library.bind_ok_inv hoa1
            simp only [Std.uncurry_apply_pair] at hoa1
            have hm1 := host_call_open_active_keeps_device_mtu hc1
            cases tha with
            | Refused _ =>
              unfold sockets.tcp_calls.TcpSockets.open_refused at hoa1
              obtain ⟨_, _, hoa1⟩ := Library.bind_ok_inv hoa1
              split at hoa1
              · obtain ⟨⟨_, t2⟩, hp2, hoa1⟩ := Library.bind_ok_inv hoa1
                simp only [Std.uncurry_apply_pair] at hoa1
                have hm2 := (tcp_pull_reports_ignores_device_mtu (m := 0#u32) hp2).1
                split at hoa1
                · obtain ⟨⟨tha2, h3⟩, hc2, hoa1⟩ := Library.bind_ok_inv hoa1
                  simp only [Std.uncurry_apply_pair] at hoa1
                  have hm3 := host_call_open_active_keeps_device_mtu hc2
                  cases tha2 <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hoa1; exact hm3.trans (hm2.trans hm1))
                · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hoa1; exact hm2.trans hm1
              · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hoa1; exact hm1
            | Named _ | Taken | Received _ | Status _ =>
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj hoa1; exact hm1
          obtain ⟨⟨r2, ts2⟩, hoa, hrun⟩ := Library.bind_ok_inv hrun
          simp only [Std.uncurry_apply_pair] at hrun
          have hm2 : ts2.host.device_mtu = cx1.device_ip_mtu := by
            unfold sockets.tcp_calls.TcpSockets.open_active at hoa
            obtain ⟨⟨r2a, ts2a⟩, ho1, hoa⟩ := Library.bind_ok_inv hoa
            simp only [Std.uncurry_apply_pair] at hoa
            have hm2a : ts2a.host.device_mtu = cx1.device_ip_mtu := hOpenOnce ho1
            cases r2a with
            | Ok _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hoa; exact hm2a
            | Err te =>
              cases te with
              | ConnectionAlreadyExists =>
                dsimp only at hoa
                split at hoa
                · have hRetry : ∀ tR endsR trR resR,
                      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp tR at_ endsR trR = ok resR →
                      resR.2.host.device_mtu = tR.host.device_mtu := by
                    apply sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.fixpoint_induct tcp at_
                      (motive := fun loop => ∀ tR endsR trR resR, loop tR endsR trR = ok resR →
                        resR.2.host.device_mtu = tR.host.device_mtu)
                    · exact Loop.answers_admissible3 _
                    · intro loop ih tR endsR trR resR hstR
                      dsimp only at hstR
                      obtain ⟨_, _, hstR⟩ := Library.bind_ok_inv hstR
                      split at hstR
                      · obtain ⟨_, _, hstR⟩ := Library.bind_ok_inv hstR
                        obtain ⟨_, _, hstR⟩ := Library.bind_ok_inv hstR
                        obtain ⟨⟨r1R, tA⟩, hoR, hstR⟩ := Library.bind_ok_inv hstR
                        simp only [Std.uncurry_apply_pair] at hstR
                        have hmA := hOpenOnce hoR
                        obtain ⟨⟨tB, _, _⟩, hmt, hstR2⟩ := Library.bind_ok_inv hstR
                        simp only [Std.uncurry_apply_pair] at hstR2
                        have htB : tB = tA := by
                          cases r1R with
                          | Ok _ =>
                            dsimp only at hmt
                            exact (Prod.mk.inj (Library.ok_inj hmt)).1.symm
                          | Err _ =>
                            dsimp only at hmt
                            obtain ⟨_, _, hmt⟩ := Library.bind_ok_inv hmt
                            exact (Prod.mk.inj (Library.ok_inj hmt)).1.symm
                        rw [htB] at hstR2
                        split at hstR2
                        · exact (ih _ _ _ _ hstR2).trans hmA
                        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstR2; exact hmA
                      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstR; rfl
                  exact (hRetry _ _ _ _ hoa).trans hm2a
                · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hoa; exact hm2a
              | ConnectionDoesNotExist | ConnectionClosing | RemoteSocketUnspecified
              | InvalidRemote | InsufficientResources | ConnectionReset | ConnectionRefused
              | ConnectionTimedOut | PortInUse =>
                obtain ⟨_, rfl⟩ := Library.ok_pair_inj hoa; exact hm2a
          cases r2 with
          | Ok _ =>
            obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨ts3, hfin, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, h2⟩ := Library.ok_pair_inj hrun
            obtain ⟨rfl, _⟩ := Prod.mk.inj h2
            exact (tcp_finish_open_commutes_device_mtu (m := 0#u32) hfin).1.trans hm2
          | Err te =>
            cases te <;> (obtain ⟨_, h2⟩ := Library.ok_pair_inj hrun; obtain ⟨rfl, _⟩ := Prod.mk.inj h2; exact hm2)
        have hCxEq : cx' = cx1 := by
          obtain ⟨⟨r2, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
          simp only [Std.uncurry_apply_pair] at hrun
          cases r2 with
          | Ok _ =>
            obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, h2⟩ := Library.ok_pair_inj hrun
            exact (Prod.mk.inj h2).2.symm
          | Err te =>
            cases te <;> (obtain ⟨_, h2⟩ := Library.ok_pair_inj hrun; exact (Prod.mk.inj h2).2.symm)
        refine Or.inr ⟨hMtuTail.trans hcxKeep.1, hCxEq ▸ hcxKeep.1, hCxEq ▸ hcxKeep.2, ?_⟩
        unfold sockets.tcp_calls.TcpSockets.connect
        have hrM : sockets.tcp.TcpSockets.row_of tcp (withTcpSocksMtu ts cx.device_ip_mtu) h = ok (.Ok at_) := hr
        have hstM : sockets.tcp.TcpSockets.state_at tcp (withTcpSocksMtu ts cx.device_ip_mtu) at_ = ok st := hst
        rw [hrM, Std.bind_ok]
        dsimp only
        rw [hstM, Std.bind_ok, hbOk, Std.bind_ok]
        simp only [hbOkTrue, ↓reduceIte, hEnds, Std.bind_ok, hcf, hcx, Std.uncurry_apply_pair, hbAb, habM]
        rw [show iface.context.Context.impl.device_ip_mtu cx1 = ok cx1.device_ip_mtu from rfl, Std.bind_ok]
        rw [show Tcp.set_device_mtu TcpMem (withTcpSocksMtu ts1 cx.device_ip_mtu).host cx1.device_ip_mtu =
            ok { (withTcpSocksMtu ts1 cx.device_ip_mtu).host with device_mtu := cx1.device_ip_mtu } from rfl,
          Std.bind_ok]
        simpa only [hSameAfterSet] using hrun
    · obtain ⟨rfl, h2⟩ := Library.ok_pair_inj hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩

end PreSyncConnectCommutation

#print axioms tcp_connect_cold_or_installs_mtu

end StackGlue.Poll

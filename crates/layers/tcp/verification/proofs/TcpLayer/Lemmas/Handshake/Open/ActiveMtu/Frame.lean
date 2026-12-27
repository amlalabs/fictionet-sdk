import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone

/-! # The active OPEN at a device MTU, framed on the standalone OPEN

`open_active_with_mtu` at a device MTU `mtu` runs the same steps as the
standalone `open_active` (`mtu = 0`) and differs only where it reads `mtu`:
the receive MSS (`device_mss`), the send MSS (`min(default, device_mss)`) and
the congestion state `Congestion::opened` builds from that send MSS.

* `mtuRow c rM sM cg`: the row `c` with those three parts replaced.
* `refresh_cold_mask_mtuRow`: the cold mask reads neither MSS and only the
  recovery of the congestion state, so refreshing commutes with `mtuRow`.
* `open_active_with_mtu_frame`: a taken OPEN at `mtu` is `mtuRow` of the
  taken standalone OPEN.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenMtu

open TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `c` with the receive MSS `rM`, the send MSS `sM` and the congestion state `cg`. -/
abbrev mtuRow (c : conn.Conn B E) (rM sM : U64) (cg : congestion.Congestion) : conn.Conn B E :=
  { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with send_mss := sM, receive_mss := rM }
      congestion := cg } }

/-- The send MSS of the active OPEN on `network` at device MTU `mtu`. -/
abbrev activeSendMss (network : fictionet_proto_tcp.segment.Network) (mtu : U32) : U64 :=
  lesser (defaultSendMss network) (deviceMss network mtu)

private theorem bind_ok_step {α β : Type} {m : Result α} {f : α → Result β} {v : α} {y : β}
    (hm : m = Result.ok v) (hf : f v = Result.ok y) : (do let x ← m; f x) = Result.ok y := by
  rw [hm, bind_ok]; exact hf

/-- Refreshing the cold mask commutes with `mtuRow` when the congestion state
keeps the recovery. -/
theorem refresh_cold_mask_mtuRow (x d : conn.Conn B E) (rM sM : U64) (cg : congestion.Congestion)
    (hrec : cg.recovery = x.incarnation.congestion.recovery)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    conn.Conn.refresh_cold_mask iR iM eR eM (mtuRow x rM sM cg) = ok (mtuRow d rM sM cg) := by
  simp only [conn.Conn.refresh_cold_mask_eq] at h ⊢
  dsimp only [mtuRow]
  rw [hrec]
  obtain ⟨⟨r0, f0⟩, h0, h⟩ := Library.bind_ok_inv h
  have hr0 : r0 = x.incarnation.congestion.recovery := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at h0 <;>
      exact (Prod.mk.inj (Result.ok_injective h0)).1.symm
  refine bind_ok_step h0 ?_
  obtain ⟨kt, ht, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step ht ?_
  obtain ⟨⟨o1, f1⟩, h1, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h1 ?_
  obtain ⟨⟨e2, f2⟩, h2, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h2 ?_
  obtain ⟨⟨e3, f3⟩, h3, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h3 ?_
  obtain ⟨⟨s4, f4⟩, h4, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h4 ?_
  obtain ⟨⟨s5, f5⟩, h5, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h5 ?_
  obtain ⟨⟨g6, f6⟩, h6, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h6 ?_
  obtain ⟨k7, h7, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h7 ?_
  obtain ⟨k8, h8, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h8 ?_
  obtain ⟨k9, h9, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h9 ?_
  obtain ⟨k10, h10, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h10 ?_
  obtain ⟨k11, h11, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h11 ?_
  obtain ⟨k12, h12, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h12 ?_
  obtain ⟨k13, h13, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h13 ?_
  obtain ⟨k14, h14, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h14 ?_
  obtain ⟨k15, h15, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h15 ?_
  obtain ⟨k16, h16, h⟩ := Library.bind_ok_inv h
  refine bind_ok_step h16 ?_
  obtain rfl := Result.ok_injective h
  rw [hr0, ← hrec]

/-- `Congestion::opened` always leaves recovery off. -/
theorem opened_recovery {mss iss : U64} {repair : congestion.Repair} {cg : congestion.Congestion}
    (h : congestion.Congestion.opened mss iss repair = ok cg) : cg.recovery = .None := by
  obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state h
  rfl

private theorem defaultSendMss_le (network : fictionet_proto_tcp.segment.Network) :
    (lesser (defaultSendMss network) (deviceMss network 0#u32)).val ≤ 65535 := by
  rw [lesser_val]
  cases network <;>
    simp only [defaultSendMss, conn.DEFAULT_MSS_V4_val, conn.DEFAULT_MSS_V6_val] <;> omega

/-- A taken active OPEN at device MTU `mtu` is `mtuRow` of the taken
standalone OPEN: the receive MSS is `device_mss`, the send MSS is
`min(default, device_mss)`, and the congestion state is opened at that send
MSS from the same ISS. -/
theorem open_active_with_mtu_frame {c c' : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    (h : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    ∃ (c0 : conn.Conn B E) (cg : congestion.Congestion),
      user.Conn.open_active iR iM eR eM c ends now generation = ok (.Ok (), c0) ∧
      congestion.Congestion.opened (activeSendMss ends.network mtu) c0.incarnation.send.iss
        congestion.Repair.Partial = ok cg ∧
      c' = mtuRow c0 (deviceMss ends.network mtu) (activeSendMss ends.network mtu) cg := by
  cases open_active_with_mtu_to_run iR iM eR eM h with
  | @opened reset started refreshed pseudo withLocal baseSum maxLen cg refusal resetSettings
      pseudoConst addLocal addRemote maxSegmentLen startSending congestionOpened refreshColdMask =>
    obtain ⟨cg0, hcg0, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec
      (lesser (defaultSendMss ends.network) (deviceMss ends.network 0#u32))
      started.incarnation.send.iss .Partial (defaultSendMss_le ends.network)
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (synSentRow started (deviceMss ends.network 0#u32)
        (lesser (defaultSendMss ends.network) (deviceMss ends.network 0#u32)) cg0)
    have hrun0 := open_active_with_mtu_of_run iR iM eR eM
      (OpenActiveMtuRun.opened (mtu := 0#u32) refusal resetSettings pseudoConst addLocal addRemote
        maxSegmentLen startSending hcg0 hmask)
    rw [← open_active_eq_mtu_zero] at hrun0
    refine ⟨_, cg, hrun0, congestionOpened, ?_⟩
    have hrec : cg.recovery = cg0.recovery := by
      rw [opened_recovery congestionOpened, opened_recovery hcg0]
    have hmtu := refresh_cold_mask_mtuRow iR iM eR eM _ _ (deviceMss ends.network mtu)
      (activeSendMss ends.network mtu) cg hrec hmask
    have heq := hmtu.symm.trans refreshColdMask
    obtain rfl := Result.ok_injective heq
    rfl

end TcpLayerTopHandshakeOpenMtu

import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.StartSending
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff.ReportsAndUrgent
import TcpLayer.Lemmas.Walk

/-! # An active OPEN that is taken

RFC 9293 section 3.10.1: an active OPEN with the remote socket given puts the connection in SYN-SENT.
`open_active_dials`: the row the answer names is in SYN-SENT between the ends asked for, under the generation it names,
and belongs to its user. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp fictionet_interface_streams.tcp TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private theorem start_sending_owner {iR iM eR eM} {row next : conn.Conn Bf Rn}
    (run : user.Conn.start_sending iR iM eR eM row = ok next) :
    next.incarnation.ends = row.incarnation.ends ∧ next.generation = row.generation ∧ next.orphaned = row.orphaned := by
  match TcpEffect.start_sending_to_run iR iM eR eM run with
  | .started (seatIss := seat) (settleIdle := settle) (startIdle := idle) (refreshColdMask := refresh) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ refresh
    rw [TcpEffect.start_idle_eq] at idle
    obtain rfl := Library.ok_inj idle
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Library.ok_inj settle
    cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp seat <;> exact ⟨rfl, rfl, rfl⟩

private theorem row_dials {iR iM eR eM} {row next : conn.Conn Bf Rn} {ends now generation mtu}
    (run : user.Conn.open_active_with_mtu iR iM eR eM row ends now generation mtu = ok (.Ok (), next)) :
    next.generation = generation ∧ next.orphaned = false ∧ next.incarnation.state = .SynSent ∧
      next.incarnation.ends = ends := by
  cases (TcpEffect.open_active_with_mtu_effect iR iM eR eM row ends now generation mtu _).mp run with
  | opened _ reset _ _ _ _ start _ refresh =>
    rw [TcpEffect.reset_settings_eq] at reset
    obtain rfl := Library.ok_inj reset
    obtain ⟨ends_, generation_, owned⟩ := start_sending_owner start
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ refresh
    exact ⟨generation_, owned, rfl, ends_⟩

theorem open_active_dials (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {slot : Usize}
    {here there : fictionet_core.addresses.Address} {port remote : U16} {«name» : TcpName}
    (ran : Tcp.host_call mem s now (.OpenActive slot here port there remote) = ok (.Named «name», s')) :
    port ≠ 0#u16 ∧ «name».row = slot ∧ ∃ network row, network_of here there = ok (some network) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows slot = ok (some row) ∧
      row.generation = «name».generation ∧ row.orphaned = false ∧ row.incarnation.state = .SynSent ∧
      row.incarnation.ends = ⟨network, port, remote⟩ := by
  rw [TcpEffect.Tcp.host_call_eq] at ran
  obtain ⟨⟨_, s1⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair, TcpEffect.Tcp.host_open_active_eq, TcpEffect.open_active_on_device_eq] at ran
  repeat' (first
    | (cases (Library.ok_pair_inj ran).1; done)
    | (obtain ⟨is, rfl⟩ := Library.ok_pair_inj ran
       cases is
       exact ⟨by assumption, rfl, _, _, by assumption,
         ((laws.rows.2.1 _ _ _ _ (by assumption) _).2 slot).trans (ite_eq_left rfl), row_dials (by assumption)⟩)
    | (have step := Library.bind_ok_inv ran; obtain ⟨_, _, ran⟩ := step); split_pairs
    | (simp only [uncurry_apply_pair] at ran)
    | (split at ran))

#print axioms open_active_dials

end TcpTop

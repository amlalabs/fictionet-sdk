import IpLayer.Lemmas.SettleDrops
import IpLayer.Top.RoutesClock

/-! # What `prepare` leaves owed while no reassembly ends -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- **`prepare`**, before a reassembly ends, drops at most the first messages owed, and keeps the reassemblies. The clock
doesn't pass the time of the call, and is that time on a host with static routes. -/
theorem prepare_owes (laws : MemLaws mem) {owed : List StackBoundary.Frame} (owes : Owes mem ip.host.icmp owed)
    (small : ip.host.payload_max.2.val ≤ 65535) (behind : ip.host.now ≤ now) (early : now < ip.reasm.earliest) {offer}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok (offer, after)) :
    (∃ left, left <:+ owed ∧ Owes mem after.host.icmp left) ∧ after.reasm = ip.reasm ∧ after.host.now ≤ now ∧
      (IpLayerNoRoutes.RouteHeld ip.host → after.host.now = now) := by
  obtain ⟨_, timed, aged, settled, ended, ran⟩ := prepare_ran run
  have limit : now.val < U64.max := by scalar_tac
  have same := Machines.callNow_of_lt limit
  obtain ⟨from_, upTo⟩ := ran.clocks laws behind limit
  have still : ended = { ip with host := settled } := by
    obtain ⟨_, is, due, expire⟩ | ⟨still, -⟩ := ran.ended
    · have := (IpLayerMoves.ip_expire_moves laws expire).host.clock
      rw [same] at is
      rw [ran.host] at upTo
      scalar_tac
    · exact still
  have start : timed.icmp = ip.host.icmp ∧ timed.payload_max = ip.host.payload_max ∧
      (IpLayerNoRoutes.RouteHeld ip.host → now.val ≤ timed.now.val) := by
    obtain ⟨_, time⟩ | ⟨none_, rfl⟩ := ran.timed
    · have value := set_now_now_val _ _ _ _ time
      rw [same, same] at value
      rw [set_now_route_cache_eq] at time
      cases Library.ok_inj time
      exact ⟨rfl, rfl, fun _ => by omega⟩
    · exact ⟨rfl, rfl, fun held => (held.elim (· none_.1) (· none_.2)).elim⟩
  have older : aged.icmp = timed.icmp ∧ aged.payload_max = timed.payload_max := by
    have ages := ran.aged
    rw [IpLayerPmtu.path_mtu_clock_eq] at ages
    split at ages
    · obtain ⟨⟨_, _⟩, ticked, ages⟩ := Library.bind_ok_inv ages
      cases Library.ok_inj ages
      obtain ⟨_, _, tick⟩ := host_tick_val mem timed (Machines.callNow now)
      cases (Library.ok_pair_inj (tick.run.symm.trans ticked)).2
      rw [tick.host_eq]
      exact ⟨rfl, rfl⟩
    · cases Library.ok_inj ages
      exact ⟨rfl, rfl⟩
  rw [← start.1, ← older.1] at owes
  rw [← start.2.1, ← older.2] at small
  refine ⟨?_, by rw [ran.reasm, still], upTo, fun held => UScalar.eq_of_val_eq (by have := start.2.2 held; omega)⟩
  rw [ran.host, still]
  obtain settle | rfl := ran.settled
  · obtain ⟨_, left, went, owes, -⟩ := IpLayerFrontFitting.settle_owed_drops_six small owes settle
    exact ⟨left, went.suffix, owes⟩
  · exact ⟨_, List.suffix_rfl, owes⟩

end IpLayerTop

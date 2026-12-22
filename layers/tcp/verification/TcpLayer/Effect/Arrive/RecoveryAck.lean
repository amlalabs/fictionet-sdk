import FictionetLayerTcp.Groups.arrive_Conn_ep_round_ack
import Library
import FictionetLayerTcp.Groups.arrive_Conn_recovery_ack

/-! # `Conn::recovery_ack`, the one place proofs read it

`Conn::recovery_ack self acked ack` processes an ACK arriving in congestion
recovery: it runs `ep_round_ack`, updates the congestion state with
`congestion::recovery_ack`, and runs `recovery_acked`. When `ack` passes
`self.incarnation.congestion.recover`, it finishes fast recovery
(`finish_fast_recovery`) and refreshes the cold mask (`refresh_cold_mask`);
otherwise it returns the `recovery_acked` row.

`recovery_ack_effect` states a run as `RecoveryAckRun`. This is the only
file that unfolds `arrive.Conn.recovery_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.recovery_ack` produces. -/
inductive RecoveryAckRun (self : conn.Conn B E) (acked ack : U64) : conn.Conn B E → Prop
  /-- `ack` passes `recover`: finishes fast recovery and refreshes the cold mask. -/
  | exited {self1 self2 self3 out : conn.Conn B E} {c : congestion.Congestion}
      (ep_ok : arrive.Conn.ep_round_ack iR iM eR eM self ack = ok self1)
      (cong_ok : congestion.recovery_ack self1.incarnation.congestion acked ack = ok c)
      (acked_ok : arrive.Conn.recovery_acked iR iM eR eM
        { self1 with incarnation := { self1.incarnation with congestion := c } } = ok self2)
      (past_recover : ack > self.incarnation.congestion.recover)
      (finish_ok : arrive.Conn.finish_fast_recovery iR iM eR eM self2 ack = ok self3)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM self3 = ok out) :
      RecoveryAckRun self acked ack out
  /-- `ack` does not pass `recover`: returns the `recovery_acked` row. -/
  | stayed {self1 self2 : conn.Conn B E} {c : congestion.Congestion}
      (ep_ok : arrive.Conn.ep_round_ack iR iM eR eM self ack = ok self1)
      (cong_ok : congestion.recovery_ack self1.incarnation.congestion acked ack = ok c)
      (acked_ok : arrive.Conn.recovery_acked iR iM eR eM
        { self1 with incarnation := { self1.incarnation with congestion := c } } = ok self2)
      (within_recover : ack ≤ self.incarnation.congestion.recover) :
      RecoveryAckRun self acked ack self2

/-- Every run of `arrive.Conn.recovery_ack` produces the same row. -/
theorem RecoveryAckRun.det {self : conn.Conn B E} {acked ack : U64} {r1 r2 : conn.Conn B E}
    (h1 : RecoveryAckRun iR iM eR eM self acked ack r1)
    (h2 : RecoveryAckRun iR iM eR eM self acked ack r2) :
    r1 = r2 := by
  match h1 with
  | .exited (ep_ok := hep1) (cong_ok := hcong1) (acked_ok := hack1)
      (past_recover := hgt1) (finish_ok := hfin1) (refresh_ok := href1) =>
    match h2 with
    | .exited (ep_ok := hep2) (cong_ok := hcong2) (acked_ok := hack2)
        (finish_ok := hfin2) (refresh_ok := href2) .. =>
      cases Library.ok_inj (hep1.symm.trans hep2)
      cases Library.ok_inj (hcong1.symm.trans hcong2)
      cases Library.ok_inj (hack1.symm.trans hack2)
      cases Library.ok_inj (hfin1.symm.trans hfin2)
      exact Library.ok_inj (href1.symm.trans href2)
    | .stayed (within_recover := hle2) .. =>
      exact absurd hgt1 (Nat.not_lt_of_le hle2)
  | .stayed (ep_ok := hep1) (cong_ok := hcong1) (acked_ok := hack1)
      (within_recover := hle1) =>
    match h2 with
    | .exited (past_recover := hgt2) .. =>
      exact absurd hgt2 (Nat.not_lt_of_le hle1)
    | .stayed (ep_ok := hep2) (cong_ok := hcong2) (acked_ok := hack2) .. =>
      cases Library.ok_inj (hep1.symm.trans hep2)
      cases Library.ok_inj (hcong1.symm.trans hcong2)
      exact Library.ok_inj (hack1.symm.trans hack2)

/-- `arrive.Conn.recovery_ack` succeeds with `out` iff `RecoveryAckRun` holds. -/
theorem recovery_ack_effect (self : conn.Conn B E) (acked ack : U64) (out : conn.Conn B E) :
    arrive.Conn.recovery_ack iR iM eR eM self acked ack = ok out ↔
      RecoveryAckRun iR iM eR eM self acked ack out := by
  constructor
  · intro h
    unfold arrive.Conn.recovery_ack at h
    obtain ⟨self1, hep, h⟩ := Library.bind_ok_inv h
    obtain ⟨c, hcong, h⟩ := Library.bind_ok_inv h
    obtain ⟨self2, hack, h⟩ := Library.bind_ok_inv h
    by_cases hgt : ack > self.incarnation.congestion.recover
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨self3, hfin, h⟩ := Library.bind_ok_inv h
      exact .exited hep hcong hack hgt hfin h
    · simp only [hgt, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .stayed hep hcong hack (Nat.le_of_not_lt hgt)
  · intro h
    unfold arrive.Conn.recovery_ack
    match h with
    | .exited (ep_ok := hep) (cong_ok := hcong) (acked_ok := hack)
        (past_recover := hgt) (finish_ok := hfin) (refresh_ok := href) =>
      simp only [hep, bind_ok, hcong, hack, hgt, ↓reduceIte, hfin, href]
    | .stayed (ep_ok := hep) (cong_ok := hcong) (acked_ok := hack)
        (within_recover := hle) =>
      have hnot : ¬ ack > self.incarnation.congestion.recover := Nat.not_lt_of_le hle
      simp only [hep, bind_ok, hcong, hack, hnot, ↓reduceIte]

end TcpEffect

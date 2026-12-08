import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.OfferWindow
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SentPostSpec

/-- Full bounds on `arrive.Conn.offer_window` including `edge' - next ≤ room` and `edge' < LIMIT - 1`. -/
private theorem offer_window_full_bounds {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hsh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_sh : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1) :
    ∃ edge' : U64,
      arrive.Conn.offer_window bR bM eR eM c =
        ok { c with incarnation.recv := { c.incarnation.recv with edge := edge' } } ∧
      c.incarnation.recv.edge.val ≤ edge'.val ∧
      edge'.val - c.incarnation.recv.next.val ≤
        (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
      edge'.val - c.incarnation.recv.next.val ≤ 1073741824 ∧
      edge'.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
      edge'.val < seq.LIMIT.val - 1 := by
  obtain ⟨w, hw, hw_room, hw_lim, -⟩ :=
    window_offered_bounds bR bM eR eM lw c hbuf_le hsh hedge_1g hedge_room hnxt_le hedge_lt
  have hsh_lt : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  obtain ⟨wsh, hwsh, hwshv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_spec w c.incarnation.agreed.receive_shift hsh_lt)
  obtain ⟨fld, hfld, hfldv⟩ := TcpEffect.min64_exists wsh 65535#u64
  obtain ⟨fsh, hfsh, hfshv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec fld c.incarnation.agreed.receive_shift (UScalar.size .U64) hsh_lt rfl)
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) hsh
  have hf_eq : fld.val = min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 := by
    have h65 : (65535#u64 : U64).val = 65535 := rfl
    rw [hfldv, hwshv, h65]
  have hfsh_eq : fsh.val = fld.val * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hfshv, Nat.shiftLeft_eq]
    have hf1 : fld.val ≤ 65535 := by rw [hf_eq]; exact Nat.min_le_right _ _
    have hlt64 : fld.val * 2 ^ c.incarnation.agreed.receive_shift.val < UScalar.size .U64 := by
      have h1 : fld.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
        Nat.mul_le_mul hf1 hpow
      have h2 : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
      omega
    exact Nat.mod_eq_of_lt hlt64
  have hfsh_le_w : fsh.val ≤ w.val := by
    rw [hfsh_eq, hf_eq]
    calc min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val
        ≤ (w.val >>> c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val :=
          Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      _ = (w.val / 2 ^ c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val := by rw [Nat.shiftRight_eq_div_pow]
      _ ≤ w.val := Nat.div_mul_le_self _ _
  have hfsh_le_sh : fsh.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hfsh_eq, hf_eq]; exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  have hfsh_le_1g : fsh.val ≤ 1073741824 := by
    have h1 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
      Nat.mul_le_mul_left _ hpow
    omega
  have hlim_u64 : seq.LIMIT.val - 1 ≤ UScalar.max .U64 := by
    have h1 : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have h2 : UScalar.max .U64 = 18446744073709551615 := by rw [UScalar.max_def]; decide
    omega
  obtain ⟨ed, hed, hedv⟩ := ok_of_spec
    (UScalar.add_spec (x := c.incarnation.recv.next) (y := fsh) (by rw [hfsh_eq, hf_eq] at *; omega))
  have hmax : seq.max64 c.incarnation.recv.edge ed = ok (TcpEffect.greater c.incarnation.recv.edge ed) :=
    TcpEffect.max64_eq c.incarnation.recv.edge ed
  have hoff := (TcpEffect.offer_window_effect bR bM eR eM c _).mpr
    (.offered hw hwsh hfld hfsh hed hmax)
  by_cases hlt : c.incarnation.recv.edge < ed
  · have hgr : TcpEffect.greater c.incarnation.recv.edge ed = ed := by
      unfold TcpEffect.greater; simp only [hlt, ↓reduceIte]
    rw [hgr] at hoff
    refine ⟨ed, hoff, by scalar_tac, by omega, by omega, by omega, ?_⟩
    rw [hedv, hfsh_eq, hf_eq]; exact hw_lim
  · have hgr : TcpEffect.greater c.incarnation.recv.edge ed = c.incarnation.recv.edge := by
      unfold TcpEffect.greater; simp only [hlt, ↓reduceIte]
    rw [hgr] at hoff
    exact ⟨c.incarnation.recv.edge, hoff, le_rfl, hedge_room, hedge_1g, hedge_sh, hedge_lt⟩

end SentPostSpec
end TcpLayerTopTimersRowEmitResidual

import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.User.Consume

import TcpLayer.Effect.Conn.MatchesName

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUser

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)

theorem user_consume_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) (count : Usize)
    (hwf : RingWf lw c.recv_buffer)
    (hw : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hsh : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2 →
      c.incarnation.agreed.receive_shift.val ≤ 14)
    (hlimit : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2 →
      c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ c', user.Conn.consume bR bM eR eM c count = ok c' ∧
      c' = { c with
        recv_buffer := c'.recv_buffer
        incarnation.recv_cold := c'.incarnation.recv_cold
        incarnation.cold_mask := c'.incarnation.cold_mask
        owes := c'.owes
        incarnation.ack_owed := c'.incarnation.ack_owed } ∧
      RingWf lw c'.recv_buffer ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.len.val = c.recv_buffer.len.val - min count.val c.recv_buffer.len.val ∧
      ringBytes lw c'.recv_buffer =
        (ringBytes lw c.recv_buffer).drop (min count.val c.recv_buffer.len.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_IW.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) ∧
      (c.owes = true → c'.owes = true) ∧
      (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
      (c.incarnation.ack_owed = false → c'.incarnation.ack_owed = true →
        0 < min count.val c.recv_buffer.len.val ∧
        c.incarnation.recv.edge.val - c.incarnation.recv.next.val <
          wndScaled
            (wndOf ((lw.view c.recv_buffer.storage).length - c'.recv_buffer.len.val)
              (c.incarnation.recv.edge.val - c.incarnation.recv.next.val) c.incarnation.recv.next.val
              c.incarnation.agreed.receive_shift.val
              (min (((lw.view c.recv_buffer.storage).length + 1) / 2) c.incarnation.agreed.send_mss.val))
            c.incarnation.agreed.receive_shift.val) ∧
      (c.state = .SynReceived → c'.ack_owed = c.ack_owed) := by
  simp only [TcpEffect.consume_eq, TcpEffect.consumeTrim, TcpEffect.consumeRemember, TcpEffect.consumeWindowUpdate]
  obtain ⟨freed, hfr, hfv⟩ : ∃ freed : Usize,
      (if count < c.recv_buffer.len then ok count else ok c.recv_buffer.len : Result Usize) =
        ok freed ∧ freed.val = min count.val c.recv_buffer.len.val := by
    by_cases hcl : count < c.recv_buffer.len
    · refine ⟨count, by simp [hcl], ?_⟩
      have : count.val < c.recv_buffer.len.val := hcl
      omega
    · refine ⟨c.recv_buffer.len, by simp [hcl], ?_⟩
      have : ¬ count.val < c.recv_buffer.len.val := hcl
      omega
  rw [hfr, bind_ok]
  have hbuf_step : ∃ r,
      (if (count >= c.recv_buffer.len) && (c.early.len = 0#usize) then
        ring.Ring.clear bR bM c.recv_buffer
       else ring.Ring.consume bR bM c.recv_buffer count) = ok r ∧
      RingWf lw r ∧
      r.storage = c.recv_buffer.storage ∧
      r.len.val = c.recv_buffer.len.val - min count.val c.recv_buffer.len.val ∧
      ringBytes lw r = (ringBytes lw c.recv_buffer).drop (min count.val c.recv_buffer.len.val) := by
    by_cases hclr : ((count >= c.recv_buffer.len) && (c.early.len = 0#usize)) = true
    · simp only [hclr, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hclr
      have hge : c.recv_buffer.len.val ≤ count.val := hclr.1
      obtain ⟨r, hr, hst, -, hlen0, hwf', hrb⟩ := ring_clear_spec lw c.recv_buffer hwf
      refine ⟨r, hr, hwf', hst, by rw [hlen0]; have h0 : (0#usize).val = 0 := rfl; omega, ?_⟩
      rw [hrb]
      by_cases hcap0 : (lw.view c.recv_buffer.storage).length = 0
      · simp [ringBytes, ringSlice, show (lw.view c.recv_buffer.storage).val.length = 0 from hcap0]
      · have hpos : 0 < (lw.view c.recv_buffer.storage).val.length := Nat.pos_of_ne_zero hcap0
        rw [List.drop_eq_nil_of_le (by rw [ringBytes, ringSlice_length _ _ _ hpos]; omega)]
    · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hr, hst, hwf', hlen', -, hrb⟩ := ring_consume_spec lw c.recv_buffer count hwf
      exact ⟨r, hr, hwf', hst, hlen', hrb⟩
  obtain ⟨r, hr, hwf_r, hst_r, hlen_r, hrb_r⟩ := hbuf_step
  rw [hr, bind_ok]
  simp only [lift, bind_ok]
  set c0 : conn.Conn B E := { c with recv_buffer := r }
  have hc1_step : ∃ c1,
      (if (c.incarnation.cold_mask &&& conn.COLD_RX) != 0#u8 then user.Conn.consume_cold bR bM eR eM c0 else ok c0) = ok c1 ∧
      c1 = { c0 with incarnation.recv_cold := c1.incarnation.recv_cold, incarnation.cold_mask := c1.incarnation.cold_mask } ∧
      (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c1.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
      (c1.incarnation.cold_mask.val &&& conn.COLD_IW.val) = (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
    by_cases hcold : ((c.incarnation.cold_mask &&& conn.COLD_RX) != 0#u8) = true
    · simp only [hcold, ↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hdef, -, -, -, -, -, hlim, hiw, -⟩ := user_consume_cold_spec bR bM eR eM c0
        (by show r.len.val ≤ Usize.max / 2; have := hwf_r.1; have := hwf_r.2.1; omega)
      exact ⟨c1, hc1, hc1eq, hdef, hlim, hiw⟩
    · simp only [hcold, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c0, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨c1, hc1, hc1eq, hdef1, hlim1, hiw1⟩ := hc1_step
  rw [hc1, bind_ok]
  have hc1_recv : c1.incarnation.recv = c0.incarnation.recv := by rw [hc1eq]
  have hc1_buffer : c1.recv_buffer = c0.recv_buffer := by rw [hc1eq]
  have hc1_st : c1.incarnation.state = c.incarnation.state := by rw [hc1eq]
  have hc1_owes : c1.owes = c.owes := by rw [hc1eq]
  have hc1_ack : c1.incarnation.ack_owed = c.incarnation.ack_owed := by rw [hc1eq]
  obtain ⟨off, hoff, hoffv⟩ := receive_window_spec bR bM eR eM c1
  rw [hoff, bind_ok]
  have hcap_eq : ring.Ring.capacity bR bM c1.recv_buffer = ok (Slice.len (lw.view c1.recv_buffer.storage)) :=
    TcpEffect.capacity_lawful lw _
  rw [hcap_eq, bind_ok]
  have hstep {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = ok a) :
      Std.bind m f = f a := by rw [hm, bind_ok]
  rw [hstep (a := (c1.incarnation.state, match c1.incarnation.state with | .Established | .FinWait1 | .FinWait2 => true | _ => false))
    (by cases c1.incarnation.state <;> rfl)]
  simp only [uncurry_apply_pair]
  by_cases hsync : (match c1.incarnation.state with | .Established | .FinWait1 | .FinWait2 => true | _ => false) = true
  swap
  · have quiet : (match c1.incarnation.state with | .Established | .FinWait1 | .FinWait2 => true | _ => false) = false := by
      cases state : c1.incarnation.state <;> simp [state] at hsync ⊢
    simp only [quiet, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
      by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
      fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
      ⟨(fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1), fun _ => hc1_ack⟩⟩
  simp only [hsync, ↓reduceIte]
  have receives : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 := by
    rw [← hc1_st]
    cases state : c1.incarnation.state <;> simp [state] at hsync ⊢
  by_cases hfz : freed > 0#usize
  swap
  · simp only [hfz, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
      by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
      fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
      ⟨(fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1), fun _ => hc1_ack⟩⟩
  simp only [hfz, ↓reduceIte]
  have hfreed_pos : 0 < min count.val c.recv_buffer.len.val := by
    rw [← hfv]; exact hfz
  have hsh := hsh receives
  have hoff_le : off.val ≤ 1073741824 := by rw [hoffv, hc1_recv]; exact hw
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := off) (by
      have h2 : (2#u64).val = 2 := by decide
      rw [h64, h2]; omega))
  rw [hi2, bind_ok]
  set cap64 := UScalar.cast .U64 (Slice.len (lw.view c1.recv_buffer.storage))
  by_cases hle : i2 <= cap64
  · simp only [hle, ↓reduceIte]
    have hc1_sh : c1.incarnation.agreed.receive_shift = c.incarnation.agreed.receive_shift := by rw [hc1eq]
    have hc1_mss : c1.incarnation.agreed.send_mss = c.incarnation.agreed.send_mss := by rw [hc1eq]
    have hsh64 : c1.incarnation.agreed.receive_shift.val < 64 := by rw [hc1_sh]; omega
    obtain ⟨next, hnext, hnextv⟩ := window_offered_val eR eM lw c1
      (by rw [hc1_buffer]; exact hwf_r) (by rw [hc1_recv]; exact hw) (by rw [hc1_sh]; exact hsh)
      (by rw [hc1_recv]; exact hlimit receives)
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
      (U64.ShiftRight_spec next c1.incarnation.agreed.receive_shift hsh64)
    obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i3 65535#u64
    obtain ⟨sc, hsc, hscv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec i4 c1.incarnation.agreed.receive_shift (UScalar.size .U64)
        (by simp only [UScalarTy.numBits]; exact hsh64) rfl)
    have hsc_val : sc.val =
        (min (next.val >>> c.incarnation.agreed.receive_shift.val) 65535) <<<
          c.incarnation.agreed.receive_shift.val := by
      have hsz64 : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
      have hi4_le : i4.val ≤ 65535 := by rw [hi4v]; exact Nat.min_le_right _ _
      have hpow_le : 2 ^ c1.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
        Nat.pow_le_pow_right (by decide) (by rw [hc1_sh]; exact hsh)
      have hlt64 : i4.val <<< c1.incarnation.agreed.receive_shift.val < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        calc i4.val * 2 ^ c1.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hi4_le hpow_le
          _ < 2 ^ 64 := by decide
      rw [hscv, hsz64, Nat.mod_eq_of_lt hlt64, hi4v, hi3v, hc1_sh]
      rfl
    erw [hnext, bind_ok, hi3, bind_ok, hi4, bind_ok, hsc, bind_ok]
    by_cases hgt : sc > off
    · simp only [hgt, ↓reduceIte]
      have hsc_gt : c.incarnation.recv.edge.val - c.incarnation.recv.next.val < sc.val := by
        have : off.val < sc.val := hgt
        rw [hoffv, hc1_recv] at this; exact this
      refine ⟨{ c1 with owes := true, incarnation.ack_owed := true }, rfl, by rw [hc1eq],
        by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
        by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
        fun _ => rfl, fun _ => rfl, fun _ _ => ⟨hfreed_pos, by
          dsimp only
          rw [hc1_buffer]
          have hsc_eq : sc.val = wndScaled next.val c.incarnation.agreed.receive_shift.val := hsc_val
          rw [hsc_eq, hnextv] at hsc_gt
          simpa only [hc1_buffer, hc1_recv, hc1_sh, hc1_mss, c0, hst_r] using hsc_gt⟩,
        fun hs => by rw [show c.incarnation.state = .SynReceived from hs] at receives; simp at receives⟩
    · simp only [hgt, ↓reduceIte]
      refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
        by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
        fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
        ⟨(fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1), fun _ => hc1_ack⟩⟩
  · simp only [hle, ↓reduceIte]
    refine ⟨c1, rfl, by rw [hc1eq], by rw [hc1_buffer]; exact hwf_r, by rw [hc1_buffer]; exact hst_r,
      by rw [hc1_buffer]; exact hlen_r, by rw [hc1_buffer]; exact hrb_r, hdef1, hlim1, hiw1,
      fun h => by rw [hc1_owes]; exact h, fun h => by rw [hc1_ack]; exact h,
      ⟨(fun h0 h1 => by rw [hc1_ack] at h1; rw [h0] at h1; cases h1), fun _ => hc1_ack⟩⟩

/-! ## `Tcp.host_receive` and `Tcp.host_send` -/

variable {M Bf Rn Rw Ow : Type}

theorem tcp_host_receive_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv_buffer ∧
      (row.incarnation.state ≠ .Closed → row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824) ∧
      (row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 →
        row.incarnation.agreed.receive_shift.val ≤ 14 ∧ row.recv.next.val ≤ seq.LIMIT.val - 2)) :
    ∃ ans s', Tcp.host_receive mem s now nm count = ok (ans, s') ∧
      (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s') ∧
      s'.clock = s.clock ∧ s'.generation = s.generation ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      s'.cookies = s.cookies ∧
      s'.cookie_ack_mtu = s.cookie_ack_mtu ∧
      s'.device_mtu = s.device_mtu ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ i, i ≠ nm.row →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∧
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none →
        ans = .Refused .ConnectionDoesNotExist ∧ s' = s) ∧
      (∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        (¬ TcpEffect.ownsName row nm.generation →
          ans = .Refused .ConnectionDoesNotExist ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row)) ∧
        (TcpEffect.ownsName row nm.generation →
          let now' := if now > row.now then now else row.now
          (row.incarnation.state = .Closed →
            ans = .Refused .ConnectionDoesNotExist ∧
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row =
              ok (some { row with now := now' })) ∧
          (row.incarnation.state ≠ .Closed → row.recv_buffer.len.val = 0 →
            (row.incarnation.recv.fin = true ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨ row.incarnation.state = .TimeWait) →
            ans = .Refused .ConnectionClosing ∧
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row =
              ok (some { row with now := now' })) ∧
          (row.incarnation.state ≠ .Closed →
            (0 < row.recv_buffer.len.val ∨
              (row.incarnation.recv.fin = false ∧ row.incarnation.state ≠ .Closing ∧ row.incarnation.state ≠ .LastAck ∧ row.incarnation.state ≠ .TimeWait)) →
            ∃ n row', ans = .Received n ∧
              n.val = min count.val row.recv_buffer.len.val ∧
              user.Conn.consume
                mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                { row with now := now' } n = ok row' ∧
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row =
                ok (some row')))) := by
  simp only [TcpEffect.Tcp.host_receive_eq]
  obtain ⟨o, back, hrow, hmut⟩ := laws.rows.1 s.rows nm.row
  simp only [hmut, bind_ok, uncurry_apply_pair]
  cases o with
  | none =>
    have hback_id : back none = s.rows := laws.rows.2.2.2 s.rows nm.row back hmut
    have hs_eq : ({ s with rows := back none } : Tcp M Bf Rn Rw Ow) = s := by rw [hback_id]
    refine ⟨.Refused .ConnectionDoesNotExist, s, by rw [hs_eq], id,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun row hr => by rw [hrow] at hr; cases ok_inj hr⟩
  | some row =>
    have hrow_inj : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) → r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (ok_inj hr)).symm
    simp only [conn.Conn.matches_name_eq, bind_ok]
    by_cases hgen : ¬ TcpEffect.ownsName row nm.generation
    · have stale := Bool.eq_false_of_not_eq_true (hgen ∘ (TcpEffect.matchesName_iff row nm.generation).mp)
      simp only [stale, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row
      refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some row) }, rfl,
        fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut rfl (keep nm.row row),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
        (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
        (fun hn => by rw [hrow] at hn; cases ok_inj hn),
        fun r hr => by
          obtain rfl := hrow_inj r hr
          exact ⟨fun _ => ⟨rfl, by rw [hread nm.row]; simp⟩, fun heq => absurd heq hgen⟩⟩
    · have hgen_eq : TcpEffect.ownsName row nm.generation := Classical.not_not.mp hgen
      have current := (TcpEffect.matchesName_iff row nm.generation).mpr hgen_eq
      simp only [current, ↓reduceIte]
      let now' : U64 := if now > row.now then now else row.now
      have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
        by_cases h : now > row.now <;> simp [now', h]
      rw [hnow_eq, bind_ok]
      have clocked (keep : RowsPlanningFlightWf laws s) :
          RowsPlanningFlightWf laws { s with rows := back (some { row with now := now' }) } :=
        TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut rfl
          (fun present => (keep nm.row row present).kept rfl rfl rfl)
      obtain ⟨rec, hrec, hrec_dne, hrec_pos, hrec_cl, hrec_ok⟩ := user_receive_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := now' }
      simp only [hrec, bind_ok]
      cases hrc : rec with
      | DoesNotExist =>
        have hst_cl : row.incarnation.state = .Closed := by
          by_contra hne
          by_cases hp : 0 < row.recv_buffer.len.val
          · have := hrec_pos hne hp; rw [hrc] at this; cases this
          · have h0 : row.recv_buffer.len.val = 0 := by omega
            by_cases hor : row.incarnation.recv.fin = true ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨ row.incarnation.state = .TimeWait
            · have := hrec_cl hne h0 hor; rw [hrc] at this; cases this
            · push Not at hor
              have hf : row.incarnation.recv.fin = false := Bool.eq_false_iff.mpr hor.1
              have := hrec_ok hne h0 hf hor.2.1 hor.2.2.1 hor.2.2.2
              rw [hrc] at this; cases this
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut { row with now := now' }
        refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some { row with now := now' }) },
          rfl, clocked, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun _ => ⟨rfl, by rw [hread nm.row]; simp [now']⟩,
               fun hne _ _ => absurd hst_cl hne,
               fun hne _ => absurd hst_cl hne⟩⟩⟩
      | Closing =>
        have hne_cl : row.incarnation.state ≠ .Closed := fun hc => by
          have := hrec_dne hc; rw [hrc] at this; cases this
        have h0 : row.recv_buffer.len.val = 0 := by
          by_contra hp
          have := hrec_pos hne_cl (Nat.pos_of_ne_zero hp); rw [hrc] at this; cases this
        have hclosing_cond : row.incarnation.recv.fin = true ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨ row.incarnation.state = .TimeWait := by
          by_contra hnot; push Not at hnot
          have hf : row.incarnation.recv.fin = false := Bool.eq_false_iff.mpr hnot.1
          have := hrec_ok hne_cl h0 hf hnot.2.1 hnot.2.2.1 hnot.2.2.2
          rw [hrc] at this; cases this
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut { row with now := now' }
        refine ⟨.Refused .ConnectionClosing, { s with rows := back (some { row with now := now' }) },
          rfl, clocked, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun hc => absurd hc hne_cl,
               fun _ _ _ => ⟨rfl, by rw [hread nm.row]; simp [now']⟩,
               fun _ hor => False.elim (hor.elim (fun hp => by omega) (fun ⟨hf, h1, h2, h3⟩ =>
                 by rcases hclosing_cond with h | h | h | h
                    · rw [hf] at h; cases h
                    · exact h1 h
                    · exact h2 h
                    · exact h3 h))⟩⟩⟩
      | Ready =>
        have hne_cl : row.incarnation.state ≠ .Closed := fun hc => by
          have := hrec_dne hc; rw [hrc] at this; cases this
        have hready_cond : 0 < row.recv_buffer.len.val ∨
            (row.incarnation.recv.fin = false ∧ row.incarnation.state ≠ .Closing ∧ row.incarnation.state ≠ .LastAck ∧ row.incarnation.state ≠ .TimeWait) := by
          by_cases hp : 0 < row.recv_buffer.len.val
          · exact Or.inl hp
          · right
            have h0 : row.recv_buffer.len.val = 0 := by omega
            refine ⟨?_, ?_, ?_, ?_⟩
            · cases hf : row.incarnation.recv.fin
              · rfl
              · have := hrec_cl hne_cl h0 (Or.inl hf); rw [hrc] at this; cases this
            · intro h; have := hrec_cl hne_cl h0 (Or.inr (Or.inl h)); rw [hrc] at this; cases this
            · intro h; have := hrec_cl hne_cl h0 (Or.inr (Or.inr (Or.inl h))); rw [hrc] at this; cases this
            · intro h; have := hrec_cl hne_cl h0 (Or.inr (Or.inr (Or.inr h))); rw [hrc] at this; cases this
        obtain ⟨hwf_rx, hwin_rx, hsh_rx⟩ := hwf row hrow
        let n : Usize := if count < row.recv_buffer.len then count else row.recv_buffer.len
        have hn_eq : (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) = ok n := by
          by_cases h : count < row.recv_buffer.len <;> simp [n, h]
        have hnv : n.val = min count.val row.recv_buffer.len.val := by
          by_cases h : count < row.recv_buffer.len
          · have : count.val < row.recv_buffer.len.val := h
            simp only [n, h, ↓reduceIte]; omega
          · have : ¬ count.val < row.recv_buffer.len.val := h
            simp only [n, h, ↓reduceIte]; omega
        obtain ⟨row1, hcons, shape, -, -, -, -, -, -, -, -, -, -, -⟩ := user_consume_spec
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) { row with now := now' } n hwf_rx (hwin_rx hne_cl)
          (fun state => (hsh_rx state).1) (fun state => (hsh_rx state).2)
        simp only [hn_eq, hcons, bind_ok, uncurry_apply_pair]
        obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row1
        have consumed (keep : RowsPlanningFlightWf laws s) :
            RowsPlanningFlightWf laws { s with rows := back (some row1) } := by
          apply TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut rfl
          intro present
          rw [shape]
          exact (keep nm.row row present).kept rfl rfl rfl
        refine ⟨.Received n, { s with rows := back (some row1) }, rfl, consumed,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            refine ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨fun hc => absurd hc hne_cl,
               fun _ h0 hor => False.elim (hready_cond.elim (fun hp => by omega) (fun ⟨hf, h1, h2, h3⟩ =>
                 by rcases hor with h | h | h | h
                    · rw [hf] at h; cases h
                    · exact h1 h
                    · exact h2 h
                    · exact h3 h)),
               fun _ _ => ⟨n, row1, rfl, hnv, hcons, by rw [hread nm.row]; simp⟩⟩⟩⟩

theorem tcp_host_send_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize) (urgent : Bool)
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer) :
    ∃ ans s', Tcp.host_send mem s now nm count urgent = ok (ans, s') ∧
      (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s') ∧
      s'.clock = s.clock ∧ s'.generation = s.generation ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.reports_owed = s.reports_owed ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      s'.cookies = s.cookies ∧
      s'.cookie_ack_mtu = s.cookie_ack_mtu ∧
      s'.device_mtu = s.device_mtu ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ i, i ≠ nm.row →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) ∧
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none →
        ans = .Refused .ConnectionDoesNotExist ∧ s' = s) ∧
      (∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        (¬ TcpEffect.ownsName row nm.generation →
          ans = .Refused .ConnectionDoesNotExist ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row)) ∧
        (TcpEffect.ownsName row nm.generation →
          let now' := if now > row.now then now else row.now
          ∃ res row',
            user.Conn.send_written_urgent
              mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := now' } count urgent = ok (res, row') ∧
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row') ∧
            (res = .Ok () → ans = .Taken) ∧
            (∀ e, res = .Err e → ∃ te, tcp_error_of e = ok te ∧ ans = .Refused te))) := by
  simp only [TcpEffect.Tcp.host_send_eq]
  obtain ⟨o, back, hrow, hmut⟩ := laws.rows.1 s.rows nm.row
  simp only [hmut, bind_ok, uncurry_apply_pair]
  cases o with
  | none =>
    have hback_id : back none = s.rows := laws.rows.2.2.2 s.rows nm.row back hmut
    have hs_eq : ({ s with rows := back none } : Tcp M Bf Rn Rw Ow) = s := by rw [hback_id]
    refine ⟨.Refused .ConnectionDoesNotExist, s, by rw [hs_eq],
      id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun row hr => by rw [hrow] at hr; cases ok_inj hr⟩
  | some row =>
    have hrow_inj : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) → r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (ok_inj hr)).symm
    simp only [conn.Conn.matches_name_eq, bind_ok]
    by_cases hgen : ¬ TcpEffect.ownsName row nm.generation
    · have stale := Bool.eq_false_of_not_eq_true (hgen ∘ (TcpEffect.matchesName_iff row nm.generation).mp)
      simp only [stale, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row
      refine ⟨.Refused .ConnectionDoesNotExist, { s with rows := back (some row) }, rfl,
        fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut rfl (keep nm.row row),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
        (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
        (fun hn => by rw [hrow] at hn; cases ok_inj hn),
        fun r hr => by
          obtain rfl := hrow_inj r hr
          exact ⟨fun _ => ⟨rfl, by rw [hread nm.row]; simp⟩, fun heq => absurd heq hgen⟩⟩
    · have hgen_eq : TcpEffect.ownsName row nm.generation := Classical.not_not.mp hgen
      have current := (TcpEffect.matchesName_iff row nm.generation).mpr hgen_eq
      simp only [current, ↓reduceIte]
      let now' : U64 := if now > row.now then now else row.now
      have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
        by_cases h : now > row.now <;> simp [now', h]
      rw [hnow_eq, bind_ok]
      obtain ⟨res, row', hsd, -, -, -, -, -, -⟩ := user_send_written_spec
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := now' } count urgent (hwf row hrow)
      simp only [hsd, bind_ok, uncurry_apply_pair]
      obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows nm.row row back hmut row'
      have keepsFlight (keep : RowsPlanningFlightWf laws s) :
          RowsPlanningFlightWf laws { s with rows := back (some row') } := by
        apply TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut rfl
        intro present
        have clocked : PlanningFlightWf (runsLaw laws) { row with now := now' } :=
          (keep nm.row row present).kept rfl rfl rfl
        exact user_send_written_preserves_planning_flight
          (before := { row with now := now' }) (hwf row hrow) clocked hsd
      cases res with
      | Ok u =>
        cases u
        refine ⟨.Taken, { s with rows := back (some row') }, rfl, keepsFlight,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            exact ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨.Ok (), row', hsd, by rw [hread nm.row]; simp, fun _ => rfl, (fun _ h => by cases h)⟩⟩⟩
      | Err e =>
        have hte : ∃ te, tcp_error_of e = ok te := by cases e <;> exact ⟨_, rfl⟩
        obtain ⟨te, hte_eq⟩ := hte
        simp only [hte_eq, bind_ok]
        refine ⟨.Refused te, { s with rows := back (some row') }, rfl, keepsFlight,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt,
          (fun i hi => by rw [hread i]; simp only [hi, ↓reduceIte]),
          (fun hn => by rw [hrow] at hn; cases ok_inj hn),
          fun r hr => by
            obtain rfl := hrow_inj r hr
            exact ⟨fun hne => absurd hgen_eq hne, fun _ =>
              ⟨.Err e, row', hsd, by rw [hread nm.row]; simp,
               (fun h => by cases h),
               fun e' he' => by cases he'; exact ⟨te, hte_eq, rfl⟩⟩⟩⟩

/-- The application SEND call keeps the host's flight table well formed. -/
theorem tcp_host_call_send_preserves_planning_flight
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s after : Tcp M Bf Rn Rw Ow} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {urgent : Bool}
    (buffer : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer)
    (flight : RowsPlanningFlightWf laws s)
    (native : Tcp.host_call mem s now (.SendWritten nm count urgent) = ok (answer, after)) :
    RowsPlanningFlightWf laws after := by
  let stepped := TcpLayerStepClock.stepped s now
  have sameRows : stepped.rows = s.rows := by
    change (TcpLayerStepClock.stepped s now).rows = s.rows
    rw [TcpLayerStepClock.stepped_eq]
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, bind_ok, uncurry_apply_pair] at native
  obtain ⟨observedAnswer, observedState, observed, kept, _⟩ :=
    tcp_host_send_spec mem laws stepped (TcpLayerStepClock.effNow s now) nm count urgent
      (fun row read => buffer row (by rwa [sameRows] at read))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (native.symm.trans observed))
  exact kept (TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq flight sameRows)

/-- The application RECEIVE call keeps the host's flight table well formed. -/
theorem tcp_host_call_receive_preserves_planning_flight
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s after : Tcp M Bf Rn Rw Ow} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize}
    (ready : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv_buffer ∧
      (row.incarnation.state ≠ .Closed → row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824) ∧
      (row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 →
        row.incarnation.agreed.receive_shift.val ≤ 14 ∧ row.recv.next.val ≤ seq.LIMIT.val - 2))
    (flight : RowsPlanningFlightWf laws s)
    (native : Tcp.host_call mem s now (.ReceiveRead nm count) = ok (answer, after)) :
    RowsPlanningFlightWf laws after := by
  let stepped := TcpLayerStepClock.stepped s now
  have sameRows : stepped.rows = s.rows := by
    change (TcpLayerStepClock.stepped s now).rows = s.rows
    rw [TcpLayerStepClock.stepped_eq]
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, bind_ok, uncurry_apply_pair] at native
  obtain ⟨observedAnswer, observedState, observed, kept, _⟩ :=
    tcp_host_receive_spec mem laws stepped (TcpLayerStepClock.effNow s now) nm count
      (fun row read => ready row (by rwa [sameRows] at read))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (native.symm.trans observed))
  exact kept (TcpLayerTopFrameRows.RowsPlanningFlightWf.of_rows_eq flight sameRows)

#print axioms user_consume_spec
#print axioms tcp_host_receive_spec
#print axioms tcp_host_send_spec

theorem user_consume_urgent_and_cold {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E) (count : Usize)
    (hwf : RingWf lw c.recv_buffer)
    (h : user.Conn.consume bR bM eR eM c count = ok c')
    (hcm : ColdMaskSound c) :
    ColdMaskSound c' ∧
    (0 < c.early.len.val → 0 < (lw.view c.recv_buffer.storage).length →
      c'.recv_buffer.start.val =
        (c.recv_buffer.start.val + min count.val c.recv_buffer.len.val) %
          (lw.view c.recv_buffer.storage).length) ∧
    (c.incarnation.recv_cold.urgent_signaled = false → c'.incarnation.recv_cold.urgent_signaled = false) ∧
    (c.incarnation.recv_cold.urgent_signaled = true →
      c'.incarnation.recv_cold.consumed.val =
        c'.incarnation.recv.next.val - (c'.recv_buffer.len.val + if c'.incarnation.recv.fin then 1 else 0) ∧
      c'.incarnation.recv_cold.urgent_signaled =
        (if c.incarnation.recv.urgent.val ≤ c'.incarnation.recv_cold.consumed.val then false else true)) ∧
    c'.incarnation.recv_cold.ts_recent_at = c.incarnation.recv_cold.ts_recent_at ∧
    c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin ∧
    c'.incarnation.recv_cold.early_last = c.incarnation.recv_cold.early_last ∧
    c'.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at := by
  simp only [TcpEffect.consume_eq, TcpEffect.consumeTrim, TcpEffect.consumeRemember, TcpEffect.consumeWindowUpdate] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hr_props : RingWf lw r ∧
      (0 < c.early.len.val → 0 < (lw.view c.recv_buffer.storage).length →
        r.start.val =
          (c.recv_buffer.start.val + min count.val c.recv_buffer.len.val) %
            (lw.view c.recv_buffer.storage).length) := by
    by_cases hclr : ((count >= c.recv_buffer.len) && (c.early.len = 0#usize)) = true
    · simp only [hclr, ↓reduceIte] at hr
      obtain ⟨r0, hr0, -, -, -, hwf0, -⟩ := ring_clear_spec lw c.recv_buffer hwf
      rw [hr0] at hr; obtain rfl := ok_inj hr
      refine ⟨hwf0, fun hearly _ => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hclr
      have h0 : c.early.len.val = 0 := by rw [hclr.2]; rfl
      omega
    · simp only [hclr, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨r0, hr0, -, hwf0, -, hstart0, -⟩ := ring_consume_spec lw c.recv_buffer count hwf
      rw [hr0] at hr; obtain rfl := ok_inj hr
      exact ⟨hwf0, fun _ hcap => hstart0 hcap⟩
  obtain ⟨hwf_r, hstart_r⟩ := hr_props
  set c0 : conn.Conn B E := { c with recv_buffer := r }
  have hcm0 : ColdMaskSound c0 := hcm
  simp only [lift, bind_ok] at h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have hc1_props :
      c1 = { c0 with incarnation.recv_cold := c1.incarnation.recv_cold, incarnation.cold_mask := c1.incarnation.cold_mask } ∧
      ColdMaskSound c1 ∧
      (c.incarnation.recv_cold.urgent_signaled = false → c1.incarnation.recv_cold.urgent_signaled = false) ∧
      (c.incarnation.recv_cold.urgent_signaled = true →
        c1.incarnation.recv_cold.consumed.val =
          c1.incarnation.recv.next.val - (c1.recv_buffer.len.val + if c1.incarnation.recv.fin then 1 else 0) ∧
        c1.incarnation.recv_cold.urgent_signaled =
          (if c.incarnation.recv.urgent.val ≤ c1.incarnation.recv_cold.consumed.val then false else true)) ∧
      c1.incarnation.recv_cold.ts_recent_at = c.incarnation.recv_cold.ts_recent_at ∧
      c1.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin ∧
      c1.incarnation.recv_cold.early_last = c.incarnation.recv_cold.early_last ∧
      c1.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at := by
    by_cases hcold : ((c.incarnation.cold_mask &&& conn.COLD_RX) != 0#u8) = true
    · simp only [hcold, ↓reduceIte] at hc1
      obtain ⟨c1', hc1', hc1'eq, -, hcons, hlast, htsra, hurg, marker, -, -, hinv⟩ := user_consume_cold_spec bR bM eR eM c0
        (by show r.len.val ≤ Usize.max / 2; have := hwf_r.1; have := hwf_r.2.1; omega)
      rw [hc1'] at hc1; obtain rfl := ok_inj hc1
      refine ⟨hc1'eq, user_consume_cold_sound bR bM eR eM c0 c1' hc1' hcm0,
        fun huf => by rw [hurg, huf]; split <;> rfl,
        fun hus => ⟨by rw [hc1'eq]; exact hcons, by rw [hurg, hus]⟩, htsra, marker, hlast, hinv⟩
    · simp only [hcold, Bool.false_eq_true, ↓reduceIte] at hc1
      obtain rfl := ok_inj hc1
      refine ⟨rfl, hcm0, fun huf => huf, fun hus => ?_, rfl, rfl, rfl, rfl⟩
      exfalso
      have hrx : coldRx c = true := by simp [coldRx, hus]
      have hne : (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) ≠ 0 := hcm.2 hrx
      have hne_u8 : (c.incarnation.cold_mask &&& conn.COLD_RX) ≠ 0#u8 := by
        intro heq; apply hne
        have hv := congrArg UScalar.val heq
        simpa [UScalar.val_and] using hv
      exact hcold (by simp [hne_u8])
  obtain ⟨hc1eq, hcm1, hurg0, hurg1, htsra1, marker, hlast1, hinv1⟩ := hc1_props
  obtain ⟨off, -, h⟩ := bind_ok_inv h
  obtain ⟨cap, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨state, sync⟩, hs, h⟩ := bind_ok_inv h
  have hs_eq : state = c1.incarnation.state := by
    cases hx : c1.incarnation.state <;> rw [hx] at hs <;>
      exact (Prod.mk.inj (ok_inj hs)).1.symm
  subst hs_eq
  simp only [uncurry_apply_pair] at h
  have hc'_eq : c' = { c1 with owes := c'.owes, incarnation.ack_owed := c'.incarnation.ack_owed } := by
    split at h
    · split at h
      · obtain ⟨i2, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          split at h <;> (obtain rfl := ok_inj h; rfl)
        · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  have hcm' : ColdMaskSound c' := by
    have htx : coldTx c' = coldTx c1 := by rw [hc'_eq]; rfl
    have hrx : coldRx c' = coldRx c1 := by rw [hc'_eq]; rfl
    have hmask : c'.cold_mask = c1.cold_mask := by rw [hc'_eq]
    exact ⟨fun h1 => by rw [hmask]; exact hcm1.1 (htx ▸ h1),
           fun h2 => by rw [hmask]; exact hcm1.2 (hrx ▸ h2)⟩
  refine ⟨hcm', ?_, fun huf => by rw [hc'_eq]; exact hurg0 huf, fun hus => ?_, by rw [hc'_eq]; exact htsra1,
    by rw [hc'_eq]; exact marker, by rw [hc'_eq]; exact hlast1, by rw [hc'_eq]; exact hinv1⟩
  · intro hearly hcap
    have buffer : c'.recv_buffer = c1.recv_buffer := by rw [hc'_eq]
    have consumed : c1.recv_buffer = c0.recv_buffer := by rw [hc1eq]
    rw [buffer, consumed]
    exact hstart_r hearly hcap
  · have hrc : c'.incarnation.recv_cold = c1.incarnation.recv_cold := by rw [hc'_eq]
    have hrv : c'.incarnation.recv = c1.incarnation.recv := by rw [hc'_eq]
    have buffer : c'.recv_buffer = c1.recv_buffer := by rw [hc'_eq]
    rw [hrc, hrv, buffer]
    exact hurg1 hus

#print axioms user_consume_urgent_and_cold
end TcpLayerTopDataUser

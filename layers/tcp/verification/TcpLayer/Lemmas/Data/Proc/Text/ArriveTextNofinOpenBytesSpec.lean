import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveHoldEarlySpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataRunsMem
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcText

open TcpLayerAcceptable (lifted ok_of_spec lift_seq_spec)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat cast_usize_u64)
open TcpLayerSackInv (boardOf RunsInv)

private theorem take_text_nofin_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos_u : U64)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hskip_bound : c.recv.next.val - pos_u.val ≤ Usize.max)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c ∨
      (c.recv.next.val < pos_u.val ∨ pos_u.val + seg.text.val ≤ c.recv.next.val)) :
    ∃ whole c', arrive.Conn.take_text bR bM eR eM c seg bytes pos_u = ok (whole, c') ∧
      TakeTextBytesPost lwB lwE c c' seg bytes pos_u.val ∧
      (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
      MarkerKept c c' := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hedge_u64 : c.recv.edge.val ≤ U64.max := by
    have := c.recv.edge.hBounds; rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits] at *; omega
  set lo_acc := max pos_u.val c.recv.next.val
  set hi_acc := min (pos_u.val + seg.text.val) c.recv.edge.val
  set b0 := boardOf (lwE.view c.early.rows) c.early.len
  unfold arrive.Conn.take_text
  by_cases hgt : pos_u > c.recv.next
  · have hgtv : c.recv.next.val < pos_u.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨c2, hc2, hc2eq, marker, backed2, hwf2, hcap2, hst2, hlen2, hrb2, hinv2, hcapE2, hboard2,
      hbytes2⟩ :=
      arrive_hold_early_bytes_spec lwB lwE c seg.at seg.text bytes pos_u c.recv.next.val c.recv.edge.val
        hwf_rx hinv_early (by omega) (Nat.le_refl _) (by omega) hseg hwin_le_rm rfl hedge_u64
    obtain ⟨c2', hc2', -, -, -, -, -, -, -, -, hdef2⟩ :=
      arrive_hold_early_spec lwB lwE c seg.at seg.text bytes pos_u c.recv.next.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        hwf_rx (runsInv_mono_hi hinv_early (by omega)) (by omega) (by omega) hseg (Nat.le_refl _)
        (by have := hwf_rx.1; have h64 : Usize.max ≤ 2 ^ 64 - 1 := by
              have h := usize_max_le_u64_max; simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
            rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits]; omega)
    have heq2 : c2 = c2' := TcpLayerArrive.ok_inj (hc2.symm.trans hc2')
    have hc2_nxt : c2.recv.next = c.recv.next := by rw [hc2eq]
    rw [hc2, bind_ok]
    refine ⟨false, c2, rfl, ?_, fun hnk' => (noKeptFin_of_marker_frame hnk'
      (by rw [hc2_nxt]) (by rw [hc2eq]) marker hedge_lt).1, fun kept => ?_, marker⟩
    swap
    · refine ⟨hc2_nxt, fun _ => by rw [hc2eq], by rw [hc2eq], marker, fun q hq hn => ?_, backed2⟩
      rcases hboard2 q hq with h0 | ⟨-, -, below⟩
      · exact absurd h0 hn
      · exact below kept.1
    refine {
      shape := by rw [hc2eq],
      ring := hwf2,
      storage := hcap2,
      start := hst2,
      next_lower := by rw [hc2_nxt],
      next_upper := by rw [hc2_nxt]; exact hnext_le_edge,
      length := by rw [hc2_nxt, hlen2]; simp,
      runs := by rw [hc2_nxt]; exact hinv2,
      run_storage := hcapE2,
      deferred := by rw [heq2]; exact hdef2,
      ack_owed := fun _ => by rw [hc2eq],
      retransmit := by rw [hc2eq],
      time_wait := by rw [hc2eq],
      persist := by rw [hc2eq],
      idle := by rw [hc2eq],
      wake := Or.inr (by rw [hc2eq]),
      covered := fun q h1 h2 => by rw [hc2_nxt] at h2; omega,
      first_gap := by rw [hc2_nxt]; rintro (h0 | ⟨h1, _⟩); exact hnot_at_next h0; omega,
      retained := ?_,
      old_bytes := ?_,
      new_bytes := fun k hk => by rw [hc2_nxt] at hk; omega,
      queued_bytes := ?_ }
    · intro q hq
      rcases hboard2 q hq with h0 | ⟨hp1, hp2, -⟩
      · exact Or.inl h0
      · right; omega
    · intro k hk
      have h1 := (ringByteAt_eq_of_ringBytes_getElem? lwB c2.recv_buffer hwf2 (k := k) (by rw [hlen2]; exact hk)).1.symm
      have h2 := (ringByteAt_eq_of_ringBytes_getElem? lwB c.recv_buffer hwf_rx (k := k) hk).1
      have hget_eq := Option.some.inj (h1.trans (by rw [hrb2]; exact h2))
      unfold ringByteAt
      have hpos1 : (lwB.view c2.recv_buffer.storage).length ≠ 0 := by have := hwf2.2.1; rw [hlen2] at this; omega
      have hpos2 : (lwB.view c.recv_buffer.storage).length ≠ 0 := by have := hwf_rx.2.1; omega
      simp only [hpos1, hpos2, ↓reduceIte, hget_eq]
    · intro q hq
      have hby := hbytes2 q hq
      rw [hc2_nxt, hlen2]; exact hby
  · have hle_pos : pos_u.val ≤ c.recv.next.val := by have : ¬ c.recv.next.val < pos_u.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := c.recv.next) (y := pos_u) hle_pos)
    rw [hdiff, bind_ok]; simp only [lift, bind_ok]
    set skip := UScalar.cast .Usize diff
    have hskipv : skip.val = c.recv.next.val - pos_u.val := by
      rw [cast_u64_usize diff (by omega), hdiffv]
    by_cases hsk : skip >= seg.text
    · have hskv : seg.text.val ≤ skip.val := hsk
      simp only [hsk, ↓reduceIte]
      refine ⟨decide (skip = seg.text), { c with incarnation.ack_owed := true }, rfl, ?_, id,
        fun _ => ⟨rfl, fun _ => rfl, rfl, Or.inl rfl, fun q hq hn => absurd hq hn,
          fun held hm _ _ p h1 h2 => ⟨held, hm, h1, h2⟩⟩, Or.inl rfl⟩
      refine {
        shape := rfl,
        ring := hwf_rx,
        storage := rfl,
        start := rfl,
        next_lower := Nat.le_refl _,
        next_upper := hnext_le_edge,
        length := by simp,
        runs := hinv_early,
        run_storage := rfl,
        deferred := rfl,
        ack_owed := fun _ => rfl,
        retransmit := rfl,
        time_wait := rfl,
        persist := rfl,
        idle := rfl,
        wake := Or.inr rfl,
        covered := fun q h1 h2 => by change q < c.recv.next.val at h2; omega,
        first_gap := by rintro (h0 | ⟨_, h2⟩); exact hnot_at_next h0; omega,
        retained := fun q hq => Or.inl hq,
        old_bytes := fun _ _ => rfl,
        new_bytes := fun _ hk => by
          change _ < c.recv.next.val - c.recv.next.val at hk; omega,
        queued_bytes := fun q hq => by dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] }
    · have hsk_lt : skip.val < seg.text.val := by have : ¬ seg.text.val ≤ skip.val := hsk; omega
      have hnk' : ¬ TcpLayerArrive.KeptFin c := hnk.resolve_right (by omega)
      have offPost : ∀ c' : conn.Conn B E, KeptOffNextPost lwE c c' seg :=
        fun _ kept => absurd kept hnk'
      simp only [hsk, ↓reduceIte]
      obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
      change win.val = c.recv.edge.val - c.recv.next.val at hwinv
      obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
      obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 off) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c hwf_rx
      obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i2 rm
      have hoff64 : (UScalar.cast .U64 off).val = off.val := cast_usize_u64 off
      have hi4_eq : i4.val = hi_acc - c.recv.next.val := by
        rw [hi4v, hi2v, hoff64, hoffv, hwinv, hrmv]; dsimp only [hi_acc]; omega
      have hi4_us : i4.val ≤ Usize.max := by have := hwf_rx.1; omega
      set cnt := UScalar.cast .Usize i4
      have hcntv : cnt.val = hi_acc - c.recv.next.val := by rw [cast_u64_usize i4 hi4_us, hi4_eq]
      have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
      have hbytes_le : bytes.length ≤ Usize.max := by
        have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
      obtain ⟨from_, hfrom, hfromv⟩ := ok_of_spec (UScalar.add_spec (x := seg.at) (y := skip) (by rw [usize_max_eq]; omega))
      obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := from_) (y := cnt) (by rw [usize_max_eq]; omega))
      obtain ⟨s_sl, hs_sl, hs_slv, hs_sll⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := from_, «end» := i5 } bytes (by change from_.val ≤ i5.val; omega) (by dsimp only; omega))
      dsimp only at hs_slv hs_sll
      have hs_sl_get : ∀ j, j < cnt.val → s_sl.val.getD j 0#u8 = bytes.val.getD (seg.at.val + (c.recv.next.val + j - pos_u.val)) 0#u8 := by
        intro j hj
        have hjs : j < s_sl.val.length := by show j < s_sl.length; omega
        have hjb : seg.at.val + (c.recv.next.val + j - pos_u.val) < bytes.val.length := by show _ < bytes.length; omega
        rw [List.getD_eq_getElem _ _ hjs, List.getD_eq_getElem _ _ hjb]
        have hg : s_sl.val[j]? = bytes.val[seg.at.val + (c.recv.next.val + j - pos_u.val)]? := by
          rw [hs_slv]; simp only [List.slice, List.getElem?_take_of_lt (by omega : j < i5.val - from_.val), List.getElem?_drop]
          congr 1; omega
        rw [List.getElem?_eq_getElem hjs, List.getElem?_eq_getElem hjb] at hg
        exact Option.some.inj hg
      simp only [hwin, hoff, hi2, hrm, hi4, hfrom, lift, bind_ok]
      dsimp only [cnt] at hi5
      by_cases hz : c.early.len = 0#usize
      · simp only [hz, ↓reduceIte]
        have hb0_nil : b0 = [] := by dsimp only [b0]; rw [hz]; exact boardOf_zero
        obtain ⟨taken, r1, hwr, hr1_wf, hr1_cap, htakv, hr1_st, hr1_len, hr1_old, hr1_new⟩ :=
          ringByteAt_of_write_spec lwB c.recv_buffer s_sl hwf_rx (by omega)
        have htak64 : (UScalar.cast .U64 taken).val = taken.val := cast_usize_u64 taken
        obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
          (UScalar.add_spec (x := c.recv.next) (y := UScalar.cast .U64 taken) (by rw [u64_max_eq]; omega))
        set c2 := { c with incarnation.recv.next := i7, recv_buffer := r1 }
        obtain ⟨c3, hc3, hc3eq, hack3, hrt3, htw3, hper3, hidle3, hwake3, -⟩ :=
          arrive_text_taken_spec bR bM eR eM { c2 with changed := true }
        dsimp only [c2] at hc3
        simp only [hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs_sl, hwr, hi7, lift, hc3,
          bind_ok, uncurry_apply_pair]
        have hi7_eq : i7.val = hi_acc := by rw [hi7v, htak64, htakv, hs_sll]; omega
        have hc3_nxt : c3.recv.next = i7 := by rw [hc3eq]
        have hc3_early : c3.early = c.early := by rw [hc3eq]
        have hc3_buf : c3.recv_buffer = r1 := by rw [hc3eq]
        refine ⟨decide (taken = off), c3, rfl, ?_, fun _ => (noKeptFin_of_marker_frame hnk'
          (by rw [hc3_nxt]; omega) (by rw [hc3eq]) (Or.inl (by rw [hc3eq])) hedge_lt).1, offPost c3,
          Or.inl (by rw [hc3eq])⟩
        refine {
          shape := by rw [hc3eq],
          ring := by rw [hc3_buf]; exact hr1_wf,
          storage := by rw [hc3_buf]; exact hr1_cap,
          start := by rw [hc3_buf]; exact hr1_st,
          next_lower := by rw [hc3_nxt]; omega,
          next_upper := by rw [hc3_nxt]; omega,
          length := by rw [hc3_buf, hc3_nxt]; omega,
          runs := by
            rw [hc3_early, hc3_nxt]
            have he : c.early = { c.early with len := 0#usize } := by
              cases hr : c.early
              simp [hr] at hz
              simp [hz]
            rw [he]
            exact runsInv_clear lwE c.early i7.val c.recv.edge.val,
          run_storage := by rw [hc3_early],
          deferred := by rw [hc3eq],
          ack_owed := fun ha => hack3 ha,
          retransmit := hrt3,
          time_wait := htw3,
          persist := hper3,
          idle := hidle3,
          wake := hwake3,
          covered := fun q h1 h2 => by rw [hc3_nxt] at h2; right; omega,
          first_gap := by rw [hc3_nxt]; change ¬ (inBoard b0 i7.val ∨ _); rw [hb0_nil]; rintro (hn | ⟨_, h2⟩); exact inBoard_nil _ hn; omega,
          retained := fun q hq => by rw [hc3_early] at hq; exact Or.inl hq,
          old_bytes := fun k hk => by rw [hc3_buf]; exact hr1_old k hk,
          new_bytes := fun k hk => ?_,
          queued_bytes := fun q hq => by rw [hc3_early] at hq; change inBoard b0 q at hq; rw [hb0_nil] at hq; exact False.elim (inBoard_nil _ hq) }
        rw [hc3_nxt] at hk
        rw [hc3_buf]
        dsimp only
        have hnot0 : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) (c.recv.next.val + k) := by
          change ¬ inBoard b0 _; rw [hb0_nil]; exact inBoard_nil _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0), hr1_new k (by omega), hs_sl_get k (by omega)]
      · simp only [hz, ↓reduceIte]
        obtain ⟨room, roomRun, roomValue⟩ := TcpLayerArrive.fin_room_spec bR bM eR eM c
        change room.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
          c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at roomValue
        have countFits : (UScalar.cast .Usize i4).val ≤ room.val := by
          have size := TcpLayerArrive.usize_lt (UScalar.cast .Usize i4)
          change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
            c.recv_cold.early_fin.val < c.recv.edge.val) at hnk'
          dsimp only [cnt, hi_acc] at hcntv
          rw [roomValue]
          split <;> omega
        obtain ⟨kept, keptRun, keptValue⟩ :=
          TcpEffect.min64_exists (UScalar.cast .U64 (UScalar.cast .Usize i4)) room
        have keptEq : UScalar.cast .Usize kept = UScalar.cast .Usize i4 := by
          apply UScalar.eq_of_val_eq
          have castValue : (UScalar.cast .U64 (UScalar.cast .Usize i4)).val =
              (UScalar.cast .Usize i4).val := cast_usize_u64 _
          have keptFits : kept.val ≤ Usize.max := by
            rw [keptValue, castValue, show (UScalar.cast .Usize i4).val = _ from hcntv]
            dsimp only [hi_acc]
            have := hwf_rx.1
            omega
          rw [cast_u64_usize kept keptFits, keptValue, castValue]
          omega
        simp only [roomRun, bind_ok, keptRun, keptEq]
        simp only [hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs_sl, lift, bind_ok, uncurry_apply_pair]
        obtain ⟨c3, hdo, hpost, noKept⟩ := take_text_nofin_early_nonempty_spec lwB lwE c seg bytes s_sl pos_u cnt off
          hno_fin hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hle_pos (by omega) hcntv (by omega)
          hs_sl_get hnk'
        dsimp only [cnt] at hdo
        exact ⟨decide (cnt = off), c3, hdo, hpost, fun _ => noKept.1, offPost c3, noKept.2⟩

/-- Exact byte + board + urgent specification of `arrive.Conn.arrive_text` for a
pre-FIN open data row (`Established | FinWait1 | FinWait2`, `c.recv.fin = false`)
on a no-FIN segment (`(seg.flags &&& arrive.FIN) = 0#u8`), with no FIN kept ahead of RCV.NXT
or with text that does not reach RCV.NXT in order (`KeptOffNextPost`). -/
theorem arrive_text_open_bytes_marker {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hnofin_row : c.recv.fin = false)
    (hno_syn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hoff : ¬ TcpLayerArrive.KeptFin c ∨
      (c.recv.next.val < lifted c.recv.next.val seg.seq.val ∨
        lifted c.recv.next.val seg.seq.val + seg.text.val ≤ c.recv.next.val)) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      ArriveTextOpenPost lwB lwE c c' seg bytes ∧
      (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
      MarkerKept c c' := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos_u, hpos_u, hpos_uv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext_lt)
  have hadd0 : pos_u + 0#u64 = ok pos_u := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := pos_u) (y := 0#u64) (by
      have := pos_u.hBounds; have h0v : (0#u64).val = 0 := rfl
      simp only [UScalar.max, U64.max_def, U64.numBits, UScalarTy.numBits] at *; omega))
    have h0v : (0#u64).val = 0 := rfl
    rw [hz]; congr 1; exact UScalar.eq_of_val_eq (by omega)
  have hskip_bound : c.recv.next.val - pos_u.val ≤ Usize.max := by
    have h231 : 2 ^ 31 ≤ Usize.max := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
    unfold lifted TcpLayerAcceptable.dist at hpos_uv; split at hpos_uv <;> omega
  set urg_on := ((seg.flags &&& arrive.URG) != 0#u8)
  set cons := c.recv.next.val - c.recv_buffer.len.val
  set up := lifted c.recv.next.val ((seg.seq.val + seg.urgent.val) % 4294967296)
  set newUrg := if urg_on then max c.recv.urgent.val up else c.recv.urgent.val
  set notify := urg_on && decide (cons < up) && ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))
  have hstep_body : ∀ (s : conn.State), s = c.state →
      ∃ c', (do
        let position ← seq.lift_seq c.recv.next seg.seq
        let b ← arrive.has seg.flags arrive.SYN
        let i ← lift (core.convert.num.FromU64Bool.from b)
        let text_pos ← position + i
        let b1 ← arrive.has seg.flags arrive.URG
        let self1 ← if (b1 && true) && decide (¬ c.recv.fin = true) then
          arrive.Conn.note_urgent bR bM eR eM { c with incarnation.state := s } seg c.recv.next
        else ok { c with incarnation.state := s }
        let (self2, whole) ← if true && (seg.text > 0#usize) then do
          let i1 ← conn.Conn.receive_window bR bM eR eM self1
          if i1 > 0#u64 then do
            let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes text_pos
            ok (self3, whole1)
          else ok (self1, false)
        else
          if True then do
            let (b2, b3) ←
              if text_pos = self1.recv.next then ok (self1.ack_owed, true)
              else do
                let b4 ← arrive.has seg.flags arrive.FIN
                let b5 ← if b4 && (text_pos > self1.recv.next) then ok true else ok self1.ack_owed
                ok (b5, false)
            ok ({ self1 with incarnation.ack_owed := b2 }, b3)
          else ok (self1, true)
        let b2 ← arrive.has seg.flags arrive.FIN
        let self3 ← if b2 && whole then
          if self2.recv.fin || (self2.recv.next < self2.recv.edge) then
            arrive.Conn.arrive_fin bR bM eR eM self2
          else ok { self2 with incarnation.ack_owed := true }
        else if b2 && true then do
          let len ← lift (UScalar.cast .U64 seg.text)
          let finAt ← text_pos + len
          arrive.Conn.hold_fin bR bM eR eM self2 finAt
        else ok self2
        if self3.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM self3 else ok self3) = ok c' ∧
        ArriveTextOpenPost lwB lwE c c' seg bytes ∧
        (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
        MarkerKept c c' := by
    intro s hs; subst hs
    have hrec_id : { c with incarnation.state := c.state } = c := rfl
    have hfrom0 : core.convert.num.FromU64Bool.from false = 0#u64 := rfl
    simp only [hpos_u, TcpLayerHas.has_eq, hno_syn, bne_self_eq_false, hfrom0, hadd0, hrec_id,
      Bool.and_true, Bool.true_and, hnofin_row,
      Bool.false_eq_true, not_false_eq_true, decide_true, lift, bind_ok]
    have hurg : ∃ c1,
        (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
          arrive.Conn.note_urgent bR bM eR eM c seg c.recv.next else ok c) = ok c1 ∧
        c1 = { c with
          incarnation.recv := { c.recv with urgent := c1.recv.urgent }
          reports := c1.reports
          incarnation.recv_cold := c1.recv_cold
          incarnation.cold_mask := c1.cold_mask } ∧
        c1.recv_cold.early_last = c.recv_cold.early_last ∧
        c1.recv_cold.sack_recent = c.recv_cold.sack_recent ∧
        c1.recv_cold.sack_recent_len = c.recv_cold.sack_recent_len ∧
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        c1.recv.urgent.val = newUrg ∧
        (urg_on = true → c1.recv_cold.consumed.val = cons) ∧
        (urg_on = false → c1.recv_cold.consumed = c.recv_cold.consumed) ∧
        c1.recv_cold.urgent_signaled = (notify || c.recv_cold.urgent_signaled) ∧
        (notify = true →
          c1.reports = { c.reports with urgent := true, urgent_remaining := c1.reports.urgent_remaining, pending := true } ∧
          c1.reports.urgent_remaining.val = newUrg - cons) ∧
        (notify = false → c1.reports = c.reports) :=
      arrive_urgent_stage_spec lwB c seg hwf_rx hnext_lt hnofin_row
    obtain ⟨c1, hc1, hc1eq, hel1, hsr1, hsrl1, hdef1, hurg1, hcons1_t, hcons1_f, hsig1, hrep1_t, hrep1_f⟩ := hurg
    have hc1_early_fin : c1.recv_cold.early_fin = c.recv_cold.early_fin := by
      split at hc1
      · exact TcpLayerArrive.note_urgent_early_fin bR bM eR eM c c1 seg _ hc1
      · rw [← TcpLayerArrive.ok_inj hc1]
    rw [hc1, bind_ok]
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hc1_next : c1.recv.next = c.recv.next := by rw [hc1eq]
    have hc1_edge : c1.recv.edge = c.recv.edge := by rw [hc1eq]
    have hc1_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
    have hc1_early : c1.early = c.early := by rw [hc1eq]
    have keptIff : TcpLayerArrive.KeptFin c1 ↔ TcpLayerArrive.KeptFin c := by
      change (c1.recv.next.val ≤ c1.recv_cold.early_fin.val ∧
        c1.recv_cold.early_fin.val < c1.recv.edge.val) ↔ _
      rw [hc1_next, hc1_early_fin, hc1_edge]
      rfl
    have selfOff : seg.text.val = 0 → KeptOffNextPost lwE c1 c1 seg := fun h0 _ =>
      ⟨rfl, fun hp => absurd hp (by omega), rfl, Or.inl rfl, fun _ hq hn => absurd hq hn,
        fun held hm _ _ _ h1 h2 => ⟨held, hm, h1, h2⟩⟩
    have hfinish : ∀ (c2 : conn.Conn B E),
        TakeTextBytesPost lwB lwE c1 c2 seg bytes pos_u.val →
        (¬ TcpLayerArrive.KeptFin c1 → ¬ TcpLayerArrive.KeptFin c2) → KeptOffNextPost lwE c1 c2 seg →
        MarkerKept c1 c2 →
        ∃ c', (if c2.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM c2 else ok c2) = ok c' ∧
          ArriveTextOpenPost lwB lwE c c' seg bytes ∧
          (¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c') ∧ KeptOffNextPost lwE c c' seg ∧
          MarkerKept c c' := by
      intro c2 hpost2 noKeptOutput off2 mark2
      have hc2eq := hpost2.shape
      have hwf2 := hpost2.ring
      have hcap2 := hpost2.storage
      have hst2 := hpost2.start
      have hge2 := hpost2.next_lower
      have hle2 := hpost2.next_upper
      have hlen2 := hpost2.length
      have hinv2 := hpost2.runs
      have hcapE2 := hpost2.run_storage
      have hdef2 := hpost2.deferred
      have hack2 := hpost2.ack_owed
      have hrt2 := hpost2.retransmit
      have htw2 := hpost2.time_wait
      have hper2 := hpost2.persist
      have hidle2 := hpost2.idle
      have hwake2 := hpost2.wake
      have hcov2 := hpost2.covered
      have hstop2 := hpost2.first_gap
      have hb1_2 := hpost2.retained
      have hold2 := hpost2.old_bytes
      have hnew2 := hpost2.new_bytes
      have hearly2 := hpost2.queued_bytes
      dsimp only at hc2eq hwf2 hcap2 hst2 hge2 hle2 hlen2 hinv2 hcapE2 hdef2 hack2 hrt2 htw2 hper2 hidle2 hwake2 hcov2 hstop2 hb1_2 hold2 hnew2 hearly2
      have hnot_lim : ¬ (c2.recv.next >= seq.LIMIT) := fun h => by
        have : seq.LIMIT.val ≤ c2.recv.next.val := h; rw [hc1_edge] at hle2; omega
      simp only [hnot_lim, ↓reduceIte]
      have hc2_c : c2 = { c with
          incarnation.ack_owed := c2.ack_owed
          changed := c2.changed
          incarnation.cold_mask := c2.cold_mask
          incarnation.timers := c2.timers
          reports := c2.reports
          incarnation.recv_cold := c2.recv_cold
          incarnation.recv := { c.recv with
            next := c2.recv.next
            urgent := c2.recv.urgent
            unacknowledged := c2.recv.unacknowledged }
          recv_buffer := c2.recv_buffer
          early := c2.early } := by
        rw [hc2eq]; dsimp only; rw [hc1eq]
      have hc2_urg : c2.recv.urgent = c1.recv.urgent := by rw [hc2eq]
      have hc2_rep : c2.reports = c1.reports := by rw [hc2eq]
      have hc2_cons : c2.recv_cold.consumed = c1.recv_cold.consumed := by rw [hc2eq]
      have hc2_sig : c2.recv_cold.urgent_signaled = c1.recv_cold.urgent_signaled := by rw [hc2eq]
      have hc2_rc_eq : { c2.recv_cold with
          early_last := c.recv_cold.early_last
          sack_recent := c.recv_cold.sack_recent
          sack_recent_len := c.recv_cold.sack_recent_len
          early_fin := c.recv_cold.early_fin } = c1.recv_cold := by
        rw [hc2eq]; cases hrc : c1.recv_cold
        simp [hrc] at hel1 hsr1 hsrl1 hc1_early_fin
        simp [hel1, hsr1, hsrl1, hc1_early_fin]
      have hc1_view : { c with
          incarnation.recv := { c.recv with urgent := c2.recv.urgent }
          reports := c2.reports
          incarnation.recv_cold := { c2.recv_cold with
            early_last := c.recv_cold.early_last
            sack_recent := c.recv_cold.sack_recent
            sack_recent_len := c.recv_cold.sack_recent_len
            early_fin := c.recv_cold.early_fin }
          incarnation.cold_mask := c.cold_mask } = { c1 with incarnation.cold_mask := c.cold_mask } := by
        rw [hc2_urg, hc2_rep, hc2_rc_eq]; rw [hc1eq]
      refine ⟨c2, rfl, ?_, fun h => noKeptOutput (fun k => h (keptIff.mp k)), ?_, by
        unfold MarkerKept; rw [← hc1_early_fin]; exact mark2⟩
      swap
      · intro kept
        obtain ⟨n2, a2, u2, m2, q2, b2⟩ := off2 (keptIff.mpr kept)
        refine ⟨n2.trans hc1_next, a2, u2.trans (by rw [hc1eq]), by rw [hc1_early_fin] at m2; exact m2,
          ?_, ?_⟩
        · rw [hc1_early, hc1_early_fin] at q2; exact q2
        · rw [hc1_early, hc1_early_fin] at b2; exact b2
      refine ⟨hc2_c, by rw [hc2_urg]; exact hurg1,
        fun ht => by rw [hc2_cons]; exact hcons1_t ht,
        fun hf => by rw [hc2_cons]; exact hcons1_f hf,
        by rw [hc2_sig]; exact hsig1,
        fun ht => by rw [hc2_rep]; exact hrep1_t ht,
        fun hf => by rw [hc2_rep]; exact hrep1_f hf, ?_⟩
      rw [hc1_view, ← hpos_uv]
      refine ⟨by rw [hc2eq], hwf2, hcap2, hst2, hge2, hle2, hlen2, hinv2, hcapE2,
        by rw [hdef2]; exact hdef1, hack2, hrt2, htw2, hper2, hidle2, hwake2,
        hcov2, hstop2, hb1_2, hold2, hnew2, hearly2⟩
    by_cases htxt : seg.text > 0#usize
    · simp only [htxt, decide_true, ↓reduceIte]
      obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c1
      rw [hrwin, bind_ok]
      by_cases hwpos : rwin > 0#u64
      · simp only [hwpos, ↓reduceIte]
        obtain ⟨whole, c2, htk, hpost2, noKeptOutput, off2, mark2⟩ := take_text_nofin_bytes_spec lwB lwE c1 seg bytes pos_u hno_fin
          (by rw [hc1_buf]; exact hwf_rx) (by rw [hc1_early, hc1_next, hc1_edge]; exact hinv_early)
          (by rw [hc1_edge, hc1_next, hc1_buf]; exact hwin_le_rm)
          (by rw [hc1_next, hc1_edge]; exact hnext_le_edge) (by rw [hc1_edge]; exact hedge_lt)
          (by rw [hc1_next]; exact hskip_bound) (by rw [hc1_early, hc1_next]; exact hnot_at_next) hseg
          (hoff.imp (fun h k => h (keptIff.mp k)) (fun h => by rw [hc1_next, hpos_uv]; exact h))
        simp only [htk, bind_ok, uncurry_apply_pair]
        exact hfinish c2 hpost2 noKeptOutput off2 mark2
      · simp only [hwpos, ↓reduceIte, bind_ok, uncurry_apply_pair]
        have hedge_eq : c1.recv.edge.val = c1.recv.next.val := by
          have h0 : ¬ (0 < rwin.val) := hwpos
          rw [hc1_next, hc1_edge] at hrwinv ⊢; omega
        have hc1_nv : c1.recv.next.val = c.recv.next.val := by rw [hc1_next]
        have hc1_ev : c1.recv.edge.val = c.recv.edge.val := by rw [hc1_edge]
        have hpost_c1 : TakeTextBytesPost lwB lwE c1 c1 seg bytes pos_u.val := by
          refine {
            shape := rfl,
            ring := by rw [hc1_buf]; exact hwf_rx,
            storage := rfl,
            start := rfl,
            next_lower := Nat.le_refl _,
            next_upper := by rw [hc1_next, hc1_edge]; exact hnext_le_edge,
            length := by simp,
            runs := by rw [hc1_early, hc1_next, hc1_edge]; exact hinv_early,
            run_storage := rfl,
            deferred := rfl,
            ack_owed := fun h => h,
            retransmit := rfl,
            time_wait := rfl,
            persist := rfl,
            idle := rfl,
            wake := Or.inr rfl,
            covered := fun _ h1 h2 => by omega,
            first_gap := by rw [hc1_early, hc1_next]; rintro (h0 | ⟨h1, h2⟩); exact hnot_at_next h0; omega,
            retained := fun _ hq => Or.inl hq,
            old_bytes := fun _ _ => rfl,
            new_bytes := fun _ hk => by omega,
            queued_bytes := fun q hq => by dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] }
        exact hfinish c1 hpost_c1 id (fun kept => absurd kept (fun k => by
          change c1.recv.next.val ≤ c1.recv_cold.early_fin.val ∧
            c1.recv_cold.early_fin.val < c1.recv.edge.val at k
          omega)) (Or.inl rfl)
    · have htxt0 : seg.text.val = 0 := by have : ¬ 0 < seg.text.val := htxt; omega
      simp only [htxt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpost_c1 : TakeTextBytesPost lwB lwE c1 c1 seg bytes pos_u.val := by
        refine {
          shape := rfl,
          ring := by rw [hc1_buf]; exact hwf_rx,
          storage := rfl,
          start := rfl,
          next_lower := Nat.le_refl _,
          next_upper := by rw [hc1_next, hc1_edge]; exact hnext_le_edge,
          length := by simp,
          runs := by rw [hc1_early, hc1_next, hc1_edge]; exact hinv_early,
          run_storage := rfl,
          deferred := rfl,
          ack_owed := fun h => h,
          retransmit := rfl,
          time_wait := rfl,
          persist := rfl,
          idle := rfl,
          wake := Or.inr rfl,
          covered := fun _ h1 h2 => by omega,
          first_gap := by rw [hc1_early, hc1_next]; rintro (h0 | ⟨h1, h2⟩); exact hnot_at_next h0; omega,
          retained := fun _ hq => Or.inl hq,
          old_bytes := fun _ _ => rfl,
          new_bytes := fun _ hk => by omega,
          queued_bytes := fun q hq => by dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] }
      by_cases hp : pos_u = c1.recv.next
      · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
        have hrec_id2 : { c1 with incarnation.ack_owed := c1.ack_owed } = c1 := rfl
        rw [hrec_id2]; exact hfinish c1 hpost_c1 id (selfOff htxt0) (Or.inl rfl)
      · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
        have hrec_id2 : { c1 with incarnation.ack_owed := c1.ack_owed } = c1 := rfl
        rw [hrec_id2]; exact hfinish c1 hpost_c1 id (selfOff htxt0) (Or.inl rfl)
  cases hst : c.state with
  | Established | FinWait1 | FinWait2 =>
    simp only [arrive.Conn.arrive_text, hst, bind_ok, uncurry_apply_pair]
    exact hstep_body _ hst.symm
  | _ => rcases hstate with h | h | h <;> rw [hst] at h <;> cases h

/-- Exact byte + board + urgent specification of `arrive.Conn.arrive_text` for a
pre-FIN open data row (`Established | FinWait1 | FinWait2`, `c.recv.fin = false`)
on a no-FIN segment (`(seg.flags &&& arrive.FIN) = 0#u8`). -/
theorem arrive_text_nofin_open_bytes_with_fin_frame {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hnofin_row : c.recv.fin = false)
    (hno_syn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      ArriveTextOpenPost lwB lwE c c' seg bytes ∧ ¬ TcpLayerArrive.KeptFin c' ∧ MarkerKept c c' := by
  obtain ⟨c', run, post, noKept, -, mark⟩ := arrive_text_open_bytes_marker lwB lwE c seg bytes hstate
    hnofin_row hno_syn hno_fin hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hnot_at_next hseg
    (Or.inl hnk)
  exact ⟨c', run, post, noKept hnk, mark⟩

/-- Post-FIN `arrive.Conn.arrive_text` (`CloseWait | Closing | LastAck | TimeWait`,
no-FIN segment): leaves the connection completely unchanged (`ok c`). -/
theorem arrive_text_nofin_open_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hnofin_row : c.recv.fin = false)
    (hno_syn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      ArriveTextOpenPost lwB lwE c c' seg bytes := by
  obtain ⟨final, run, post, _⟩ :=
    arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c seg bytes hstate hnofin_row hno_syn hno_fin
      hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hnot_at_next hseg hnk
  exact ⟨final, run, post⟩

#print axioms arrive_text_open_bytes_marker
#print axioms arrive_text_nofin_open_bytes_with_fin_frame
#print axioms arrive_text_nofin_open_bytes_spec
end TcpLayerTopDataProcText

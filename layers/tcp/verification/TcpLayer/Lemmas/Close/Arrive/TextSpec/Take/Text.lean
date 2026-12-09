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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Join
import TcpLayer.Lemmas.Close.Arrive.TextSpec.RingWrite
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.WriteUncovered
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

/-! # TcpLayerTopCloseArriveTextSpec: take_text total spec -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem take_text_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ (whole : Bool) (ao ch : Bool) (cm : U8) (tm : conn.Timers)
      (nxt' : U64) (buf' : ring.Ring B) (unack' : U8) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
      arrive.Conn.take_text iR iM eR eM c seg bytes position =
        ok (whole, { c with
          incarnation.ack_owed := ao, changed := ch, incarnation.cold_mask := cm, incarnation.timers := tm,
          incarnation.recv := { c.recv with next := nxt', unacknowledged := unack' }, recv_buffer := buf', early := early',
          incarnation.recv_cold := rcold' }) ∧
      c.recv.next.val ≤ nxt'.val ∧ nxt'.val ≤ c.recv.edge.val ∧
      (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      RingWf lwB buf' ∧
      buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8 ∧ whole = true ∧ nxt'.val < c.recv.edge.val) ∨
        TcpLayerSackInv.RunsInv lwE early' nxt'.val
          (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val)))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := ao, changed := ch, incarnation.cold_mask := cm, incarnation.timers := tm,
        incarnation.recv := { c.recv with next := nxt', unacknowledged := unack' }, recv_buffer := buf', early := early',
        incarnation.recv_cold := rcold' } ∧
      tm.retransmit = c.timers.retransmit ∧ tm.time_wait = c.timers.time_wait ∧
      tm.persist = c.timers.persist ∧ tm.idle = c.timers.idle ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = c.timers) ∧
      rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
      rcold'.ts_recent_at = c.recv_cold.ts_recent_at ∧ (c.ack_owed = true → ao = true) := by
  unfold arrive.Conn.take_text
  by_cases hgt : position > c.recv.next
  · have hgtv : c.recv.next.val < position.val := hgt
    obtain ⟨cm, buf', early', rcold', hhe, _, hln, hcp, hwf', hby, hearly', hcapE, hdef, hcms', hrc1, hrc2, hrc3⟩ :=
      hold_early_total_spec iR iM eR eM lwB lwE c seg.at seg.text bytes position hcms hwfB hearly
        hnext_le hedge_lim hgtv hat_fit
    exact ⟨false, true, c.changed, cm, c.timers, c.recv.next, buf', c.recv.unacknowledged, early', rcold',
      by simp only [hgt, ↓reduceIte, hhe, bind_ok], Nat.le_refl _, hnext_le, hcp, hwf', by rw [hln]; omega,
      hby, Or.inr hearly', hcapE, hdef, hcms', rfl, rfl, rfl, rfl, Or.inr rfl, hrc1, hrc2, hrc3, fun _ => rfl⟩
  · have hle : position.val ≤ c.recv.next.val := by have : ¬ (c.recv.next.val < position.val) := hgt; omega
    obtain ⟨diff, hdiff, hdiffv⟩ := sub_ok c.recv.next position hle
    have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    set skip := UScalar.cast .Usize diff
    simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
    by_cases hsk : skip >= seg.text
    · have hcms' : ColdMaskSound { c with incarnation.ack_owed := true } := by constructor <;> [exact hcms.1; exact hcms.2]
      refine ⟨decide (skip = seg.text), true, c.changed, c.cold_mask, c.timers, c.recv.next, c.recv_buffer,
        c.recv.unacknowledged, c.early, c.recv_cold, ?_,
        Nat.le_refl _, hnext_le, rfl, hwfB, by omega, fun _ _ => rfl, Or.inr hearly, rfl, rfl, hcms',
        rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, fun _ => rfl⟩
      change (if skip >= seg.text then _ else _) = _
      simp only [hsk, ↓reduceIte]; rfl
    · have hsk_lt : skip.val < seg.text.val := by have : ¬ (seg.text.val ≤ skip.val) := hsk; omega
      obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM c
      change win.val = c.recv.edge.val - c.recv.next.val at hwinv
      obtain ⟨offd, hoffd, hoffdv⟩ := sub_ok seg.text skip (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 offd) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB c hwfB
      obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i2 rm
      have hoffd_u64 : (UScalar.cast .U64 offd).val = offd.val := cast_u64_usize offd
      have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
        slice_len_lt_usize_bits _
      have hcnt_v : (UScalar.cast .Usize i4).val = i4.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      set cnt := UScalar.cast .Usize i4
      have hmaxB := usize_max_ge_slice_len bytes
      obtain ⟨fr, hfr, hfrv⟩ := add_ok seg.at skip (by omega)
      obtain ⟨to_, hto, htov⟩ := add_ok fr cnt (by omega)
      obtain ⟨sl, hsl, _, hsl_len⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := fr, «end» := to_ } bytes
          (by change fr.val ≤ to_.val; omega) (by change to_.val ≤ bytes.length; omega))
      dsimp only at hsl_len
      have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_u64_usize cnt
      obtain ⟨nxt1, hnxt1, hnxt1v⟩ := add_ok c.recv.next (UScalar.cast .U64 cnt) (by rw [u64_max_eq]; omega)
      have hmid : ∃ (ao1 : Bool) (cm1 : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
          (if c.early.len = 0#usize then do
            let i5 ← fr + cnt
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
            let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
            let i6 ← lift (UScalar.cast .U64 n)
            let i7 ← c.recv.next + i6
            ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
           else do
            let i5 ← lift (UScalar.cast .U64 cnt)
            let i6 ← arrive.Conn.fin_room iR iM eR eM c
            let i7 ← seq.min64 i5 i6
            let count1 ← lift (UScalar.cast .Usize i7)
            let i8 ← fr + count1
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
            let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
            let r ← ring.Ring.extend iR iM self2.recv_buffer count1
            let i9 ← lift (UScalar.cast .U64 count1)
            let i10 ← self2.recv.next + i9
            let b ← arrive.has seg.flags arrive.FIN
            let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
                ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
              else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
            ok (c', count1)) =
          ok ({ c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' }, cnt) ∧
          c.recv.next.val ≤ nxt'.val ∧ nxt'.val ≤ c.recv.edge.val ∧
          (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
          RingWf lwB buf' ∧ buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
          (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
          (((seg.flags &&& arrive.FIN) != 0#u8 ∧ decide (cnt = offd) = true ∧ nxt'.val < c.recv.edge.val) ∨
            TcpLayerSackInv.RunsInv lwE early' nxt'.val
              (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val)))) ∧
          (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
          (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          ColdMaskSound { c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' } ∧
          (c.ack_owed = true → ao1 = true) := by
        by_cases he0 : c.early.len = 0#usize
        · obtain ⟨buf', hwr, _, hln', hcp', hwf', hby', _⟩ :=
            ring_write_total_spec iR iM lwB c.recv_buffer sl hwfB (by omega)
          have hsl_eq : sl.len = cnt := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsl_len]; omega)
          have he0_v : c.early.len.val = 0 := by rw [he0]; rfl
          have hearly' : TcpLayerSackInv.RunsInv lwE c.early nxt1.val
              (min c.recv.edge.val (nxt1.val + ((lwB.view buf'.storage).length - buf'.len.val))) :=
            ⟨hearly.len_le, hearly.apart, fun x hx => by simp [TcpLayerSackInv.boardOf, he0_v] at hx⟩
          have hcms' : ColdMaskSound { c with incarnation.recv.next := nxt1, recv_buffer := buf' } := by
            constructor <;> [exact hcms.1; exact hcms.2]
          refine ⟨c.ack_owed, c.cold_mask, nxt1, buf', c.early, ?_,
            by omega, by omega, hcp', hwf', by omega, hby', Or.inr hearly', rfl, rfl, hcms', fun h => h⟩
          simp only [he0, ↓reduceIte, hto, bind_ok,
            core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwr, hsl_eq, lift, hnxt1,
            uncurry_apply_pair]
        · have hcap_win : cnt.val ≤ c.recv.edge.val - c.recv.next.val := by
            have h1 : i4.val ≤ i2.val := by rw [hi4v]; exact Nat.min_le_left _ _
            have h2 : i2.val ≤ win.val := by rw [hi2v]; exact Nat.min_le_right _ _
            rw [hcnt_v]; omega
          rw [TcpLayerArrive.take_text_cap_nokept iR iM eR eM c cnt hcap_win hnk]
          obtain ⟨buf1, hwu, hst1, hln1, hcp1, hwf1, hby1⟩ :=
            write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next sl hwfB hearly.len_le
              (Nat.le_refl _) (by omega) (by omega)
          obtain ⟨buf2, hext, hst2, hstart2, hln2, hwf2⟩ :=
            ring_extend_total_spec iR iM lwB buf1 cnt hwf1 (by rw [hcp1, hln1]; omega)
          have hby2 : ∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf2 k = ringByteAt lwB c.recv_buffer k := by
            intro k hk
            have h1 : ringByteAt lwB buf2 k = ringByteAt lwB buf1 k := by
              unfold ringByteAt; rw [hst2, hstart2]
            exact h1.trans (hby1 k hk)
          have hhi_eq : min c.recv.edge.val (nxt1.val + ((lwB.view buf2.storage).length - buf2.len.val)) =
              min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) := by
            rw [hst2, hcp1, hln2, hln1]; omega
          let c_mid : conn.Conn B E := { c with incarnation.recv.next := nxt1, recv_buffer := buf2 }
          have hcms_mid : ColdMaskSound c_mid := by constructor <;> [exact hcms.1; exact hcms.2]
          by_cases hskip_join : (((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)
          · have hsp := hskip_join
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
            refine ⟨c.ack_owed, c.cold_mask, nxt1, buf2, c.early, ?_,
              by omega, by omega, by rw [hst2, hcp1], hwf2, by rw [hln2, hln1]; omega, hby2,
              Or.inl ⟨hsp.1.1, decide_eq_true hsp.1.2, hsp.2⟩, rfl, rfl, hcms_mid, fun h => h⟩
            simp only [he0, ↓reduceIte, hto, bind_ok,
              core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
              hnxt1, TcpLayerHas.has_eq, hskip_join]
          · obtain ⟨cm', nxt', buf', early', hje, hge', hle', hst', hstart', hlen', hwf', hearly', hcapE', hdef', hcms'⟩ :=
              join_early_held_total_spec iR iM eR eM lwB lwE c_mid c.recv.next.val hcms_mid hwf2
                (by change TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val _; rw [hhi_eq]; exact hearly)
                (by change c.recv.next.val ≤ nxt1.val; omega)
                (by change nxt1.val ≤ c.recv.edge.val; omega)
                (by
                  change ¬ (nxt1.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
                  change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
                    c.recv_cold.early_fin.val < c.recv.edge.val) at hnk
                  omega)
            dsimp only [c_mid] at hge' hle' hst' hstart' hlen' hearly' hcapE' hdef'
            have hby' : ∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k := by
              intro k hk
              have h1 : ringByteAt lwB buf' k = ringByteAt lwB buf2 k := by
                unfold ringByteAt; rw [hst', hstart']
              exact h1.trans (hby2 k hk)
            change nxt1.val ≤ nxt'.val at hge'
            change nxt'.val ≤ min c.recv.edge.val
              (nxt1.val + ((lwB.view buf2.storage).length - buf2.len.val)) at hle'
            refine ⟨true, cm', nxt', buf', early', ?_, by omega, (Nat.le_min.mp hle').1,
              by rw [hst', hst2, hcp1], hwf', by rw [hlen', hln2, hln1]; omega, hby',
              Or.inr hearly', hcapE', hdef', hcms', fun _ => rfl⟩
            simp only [he0, ↓reduceIte, hto, bind_ok,
              core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
              hnxt1, TcpLayerHas.has_eq, hskip_join, Bool.false_eq_true, hje, c_mid]
      obtain ⟨ao1, cm1, nxt', buf', early', hmid_ok, hge', hle', hcp', hwf', hlen', hby', hearly_or, hcapE', hdef', hcms1,
        hmono1⟩ := hmid
      let c1 : conn.Conn B E := { c with
        incarnation.ack_owed := ao1, changed := true, incarnation.cold_mask := cm1,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
      obtain ⟨ao2, tm2, htt, hr, htw, hp, hi, hwk, hkeep⟩ := text_taken_total_spec iR iM eR eM c1
      have hcms2 : ColdMaskSound { c1 with
          incarnation.ack_owed := ao2, incarnation.timers := tm2,
          incarnation.recv := { c1.recv with unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 } } := by
        constructor <;> [exact hcms1.1; exact hcms1.2]
      refine ⟨decide (cnt = offd), ao2, true, cm1, tm2, nxt', buf',
        core.num.U8.saturating_add c.recv.unacknowledged 1#u8, early', c.recv_cold, ?_,
        hge', hle', hcp', hwf', hlen', hby', hearly_or, hcapE', hdef', hcms2, hr, htw, hp, hi, hwk, rfl, rfl, rfl,
        fun h => hkeep (hmono1 h)⟩
      dsimp only [skip] at hsk hoffd hfr
      dsimp only [cnt] at hmid_ok
      simp only [hsk, ↓reduceIte, hwin, bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
      refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hmid_ok)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      rw [htt, bind_ok]

end ConnText

end TcpLayerTopCloseArriveTextSpec

import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Plan.HeldFits
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import CoreProofs.Lemmas.Loop.For
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.FillSack
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.WindowField
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Conn.UpdateStep
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit
import TcpLayer.Lemmas.PathRetry.PlanFacts

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

section Helpers

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem fill_sack_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (opts : fictionet_proto_tcp.segment.Summary) (cap : Usize)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ opts', output.Conn.fill_sack bR bM eR eM row opts cap = ok opts' := by
  by_cases h0 : cap = 0#usize
  · exact ⟨opts, (TcpEffect.fill_sack_effect bR bM eR eM row opts cap opts).mpr (.zero h0)⟩
  · have hrows : eR.as_ref row.early.rows = ok (lwE.view row.early.rows) := lwE.as_ref _
    set rows := lwE.view row.early.rows
    have hfirst : ∃ opts1 used1 out1,
        TcpEffect.FillSackFirst row rows opts (opts1, used1, out1) := by
      by_cases hf : (TcpEffect.fillSackFirst row).val < row.early.len.val
      · have hfv : (TcpEffect.fillSackFirst row).val < rows.length := Nat.lt_of_lt_of_le hf hEarly
        obtain ⟨r, hr, _⟩ := ok_of_spec (Slice.index_usize_spec rows (TcpEffect.fillSackFirst row) hfv)
        obtain ⟨w1, hw1⟩ := wire_total r.start
        obtain ⟨w2, hw2⟩ := wire_total r.end
        obtain ⟨a, ha, _⟩ := ok_of_spec
          (Array.update_spec opts.sack 0#usize ({ left := w1, right := w2 } :
            fictionet_proto_tcp.segment.SackBlock) (by simp))
        obtain ⟨a1, ha1, _⟩ := ok_of_spec
          (Array.update_spec (Array.repeat 4#usize row.early.len) 0#usize
            (TcpEffect.fillSackFirst row) (by simp))
        exact ⟨{ opts with sack := a }, a1, 1#usize, .some hf (.mk hr hw1 hw2 ha ha1)⟩
      · exact ⟨opts, Array.repeat 4#usize row.early.len, 0#usize, .none (Nat.le_of_not_lt hf)⟩
    obtain ⟨opts1, used1, out1, hfirst_run⟩ := hfirst
    have hrecent : ∀ fuel r opts used out,
        (TcpEffect.fillSackRecentLimit row.incarnation.recv_cold.sack_recent_len).val - r.val ≤ fuel →
        ∃ opts' used' out', Loop.LoopFold
          (TcpEffect.fillSackRecentLimit row.incarnation.recv_cold.sack_recent_len)
          (TcpEffect.FillSackRecentStep row.incarnation.recv_cold.sack_recent cap rows row.early.len)
          r (opts, used, out) (opts', used', out') := by
      intro fuel
      induction fuel with
      | zero =>
        intro r opts used out hf
        exact ⟨opts, used, out, .done (by omega)⟩
      | succ fuel ih =>
        intro r opts used out hf
        by_cases hlt : r.val < (TcpEffect.fillSackRecentLimit row.incarnation.recv_cold.sack_recent_len).val
        · have hr4 : r.val < 4 := by
            unfold TcpEffect.fillSackRecentLimit at hlt
            have h4v : (4#usize : Usize).val = 4 := rfl
            split at hlt
            · rename_i hlt4
              have : row.incarnation.recv_cold.sack_recent_len.val < (4#usize : Usize).val := hlt4
              omega
            · omega
          have hroom_r : r.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Usize.add_spec (x := r) (y := 1#usize) hroom_r)
          have hr1v1 : r1.val = r.val + 1 := hr1v
          have hstep : ∃ optsN usedN outN,
              TcpEffect.FillSackRecentStep row.incarnation.recv_cold.sack_recent cap rows row.early.len
                r (opts, used, out) (optsN, usedN, outN) := by
            by_cases hcap : cap.val ≤ out.val
            · exact ⟨opts, used, out, .full hcap⟩
            · obtain ⟨pos, hpos, _⟩ := ok_of_spec
                (Array.index_usize_spec row.incarnation.recv_cold.sack_recent r (by simpa using hr4))
              obtain ⟨j, hj⟩ := find_run_covering_total rows row.early.len pos hEarly
              by_cases hcond : j.val < row.early.len.val ∧
                  TcpEffect.usedContainsValue used out j = false ∧ out.val < 4
              · have hjv : j.val < rows.length := Nat.lt_of_lt_of_le hcond.1 hEarly
                obtain ⟨run, hrun, _⟩ := ok_of_spec (Slice.index_usize_spec rows j hjv)
                obtain ⟨w1, hw1⟩ := wire_total run.start
                obtain ⟨w2, hw2⟩ := wire_total run.end
                obtain ⟨a1, ha1, _⟩ := ok_of_spec
                  (Array.update_spec opts.sack out ({ left := w1, right := w2 } :
                    fictionet_proto_tcp.segment.SackBlock) (by simpa using hcond.2.2))
                obtain ⟨a2, ha2, _⟩ := ok_of_spec
                  (Array.update_spec used out j (by simpa using hcond.2.2))
                have hroom_o : out.val + (1#usize).val ≤ Usize.max := by scalar_tac
                obtain ⟨out2, hout2, _⟩ := ok_of_spec (Usize.add_spec (x := out) (y := 1#usize) hroom_o)
                exact ⟨{ opts with sack := a1 }, a2, out2,
                  .add (by omega) hpos hj hcond.1 hcond.2.1 hcond.2.2
                    (.mk hrun hw1 hw2 ha1 ha2) hout2⟩
              · exact ⟨opts, used, out, .skip (by omega) hpos hj hcond⟩
          obtain ⟨optsN, usedN, outN, hst⟩ := hstep
          obtain ⟨opts', used', out', htail⟩ := ih r1 optsN usedN outN (by omega)
          exact ⟨opts', used', out', .step hlt hst hr1 htail⟩
        · exact ⟨opts, used, out, .done hlt⟩
    obtain ⟨opts2, used2, out2, hrecent_run⟩ :=
      hrecent (TcpEffect.fillSackRecentLimit row.incarnation.recv_cold.sack_recent_len).val
        0#usize opts1 used1 out1 (by omega)
    have hrest : ∀ fuel i opts used out,
        row.early.len.val - i.val ≤ fuel →
        ∃ opts' used' out', Loop.LoopFold row.early.len (TcpEffect.FillSackRestStep cap rows)
          i (opts, used, out) (opts', used', out') := by
      intro fuel
      induction fuel with
      | zero =>
        intro i opts used out hf
        exact ⟨opts, used, out, .done (by omega)⟩
      | succ fuel ih =>
        intro i opts used out hf
        by_cases hlt : i.val < row.early.len.val
        · have hroom_i : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) hroom_i)
          have hi1v1 : i1.val = i.val + 1 := hi1v
          have hstep : ∃ optsN usedN outN,
              TcpEffect.FillSackRestStep cap rows i (opts, used, out) (optsN, usedN, outN) := by
            by_cases hcap : cap.val ≤ out.val
            · exact ⟨opts, used, out, .full hcap⟩
            · by_cases hcond : TcpEffect.usedContainsValue used out i = false ∧ out.val < 4
              · have hiv : i.val < rows.length := Nat.lt_of_lt_of_le hlt hEarly
                obtain ⟨run, hrun, _⟩ := ok_of_spec (Slice.index_usize_spec rows i hiv)
                obtain ⟨w1, hw1⟩ := wire_total run.start
                obtain ⟨w2, hw2⟩ := wire_total run.end
                obtain ⟨a1, ha1, _⟩ := ok_of_spec
                  (Array.update_spec opts.sack out ({ left := w1, right := w2 } :
                    fictionet_proto_tcp.segment.SackBlock) (by simpa using hcond.2))
                obtain ⟨a2, ha2, _⟩ := ok_of_spec
                  (Array.update_spec used out i (by simpa using hcond.2))
                have hroom_o : out.val + (1#usize).val ≤ Usize.max := by scalar_tac
                obtain ⟨out2, hout2, _⟩ := ok_of_spec (Usize.add_spec (x := out) (y := 1#usize) hroom_o)
                exact ⟨{ opts with sack := a1 }, a2, out2,
                  .add (by omega) hcond.1 hcond.2 (.mk hrun hw1 hw2 ha1 ha2) hout2⟩
              · exact ⟨opts, used, out, .skip (by omega) hcond⟩
          obtain ⟨optsN, usedN, outN, hst⟩ := hstep
          obtain ⟨opts', used', out', htail⟩ := ih i1 optsN usedN outN (by omega)
          exact ⟨opts', used', out', .step hlt hst hi1 htail⟩
        · exact ⟨opts, used, out, .done hlt⟩
    obtain ⟨opts3, used3, out3, hrest_run⟩ :=
      hrest row.early.len.val 0#usize opts2 used2 out2 (by omega)
    exact ⟨_, (TcpEffect.fill_sack_effect bR bM eR eM row opts cap _).mpr
      (.fill h0 hrows hfirst_run hrecent_run hrest_run)⟩

theorem options_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (flags : U8) (has_text : Bool)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ opts, output.Conn.options bR bM eR eM row flags has_text = ok opts := by
  have htsOff : ∃ b, conn.Conn.syn_timestamp_offer bR bM eR eM row = ok b := by
    rewrite [conn.Conn.syn_timestamp_offer_eq]
    cases row.incarnation.send_cold.active_ts_offer <;> exact ⟨_, rfl⟩
  obtain ⟨offer, hoffer⟩ := htsOff
  have hbase : ∃ base, TcpEffect.OptionsBase bR bM eR eM row flags base := by
    cases hcond : TcpEffect.optionsStampsOn row || (TcpEffect.optionsSynOnly flags && offer) with
    | false => exact ⟨_, .no_timestamps hoffer hcond⟩
    | true =>
      have hts : ∃ tsval, conn.Conn.tx_tsval bR bM eR eM row = ok tsval := by
        rewrite [conn.Conn.tx_tsval_eq]
        obtain ⟨w, hw⟩ := wire_total row.now
        rw [hw, bind_ok]
        cases row.incarnation.agreed.stamps <;> exact ⟨_, rfl⟩
      obtain ⟨tsval, htsval⟩ := hts
      exact ⟨_, .with_timestamps hoffer hcond htsval⟩
  obtain ⟨base, hbase_run⟩ := hbase
  cases hsyn : (flags &&& arrive.SYN) != 0#u8 with
  | true =>
    exact ⟨_, (TcpEffect.options_effect bR bM eR eM row flags has_text _).mpr
      (.syn hsyn hbase_run)⟩
  | false =>
    cases htry : TcpEffect.optionsTrySack row flags with
    | false =>
      exact ⟨_, (TcpEffect.options_effect bR bM eR eM row flags has_text _).mpr
        (.no_sack hsyn hbase_run htry)⟩
    | true =>
      obtain ⟨cap, hcap, _⟩ := TcpLayerTopTimersPlan.sack_blocks_cap_total bR bM eR eM row has_text
      by_cases hpos : cap > 0#usize
      · obtain ⟨out, hout⟩ := fill_sack_total bR bM eR eM lwE row base cap hEarly
        exact ⟨out, (TcpEffect.options_effect bR bM eR eM row flags has_text _).mpr
          (.sack_filled hsyn hbase_run htry hcap hpos hout)⟩
      · exact ⟨base, (TcpEffect.options_effect bR bM eR eM row flags has_text _).mpr
          (.sack_zero_cap hsyn hbase_run htry hcap hpos)⟩

/-- `conn.Conn.window_offered` never errors on a row whose window is at most 2^30. -/
private theorem window_offered_total_any (lwB : PoolProofs.Lawful bR bM)
    (row : conn.Conn B E) (hRing : RingWf lwB row.recv_buffer)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hNxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ w, conn.Conn.window_offered bR bM eR eM row = ok w := by
      rewrite [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq]
      obtain ⟨kept, hkept, hkeptv⟩ := TcpLayerTopTimersPlan.sub0_exists
        row.incarnation.recv.edge row.incarnation.recv.next
      obtain ⟨rm, hrm⟩ := room_total bR bM eR eM lwB row hRing
      rw [hkept, bind_ok, hrm, bind_ok]
      by_cases heq : rm = kept
      · simp only [heq, ↓reduceIte]; exact ⟨kept, rfl⟩
      · simp only [heq, ↓reduceIte]
        have hstep : ∃ step, conn.Conn.update_step bR bM eR eM row = ok step ∧
            step.val ≤ 9223372036854775808 := by
          rewrite [conn.Conn.update_step_eq]
          rw [TcpEffect.capacity_lawful lwB, bind_ok]
          obtain ⟨q, hq, _, hq_hi⟩ := ok_of_spec
            (core.num.Usize.div_ceil.spec_bounds (Slice.len (lwB.view row.recv_buffer.storage)) 2#usize (by decide))
          rw [hq, bind_ok]
          simp only [lift, bind_ok]
          obtain ⟨mn, hmn, hmnv⟩ := TcpEffect.min64_exists
            (UScalar.cast .U64 q) row.incarnation.agreed.send_mss
          refine ⟨mn, hmn, ?_⟩
          have hlen_lt : (Slice.len (lwB.view row.recv_buffer.storage)).val < 2 ^ 64 := by
            have hb := (Slice.len (lwB.view row.recv_buffer.storage)).hBounds
            rcases System.Platform.numBits_eq with e | e
            · change (Slice.len (lwB.view row.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
              rw [e] at hb; omega
            · change (Slice.len (lwB.view row.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
              rw [e] at hb; omega
          have h2 : (2#usize : Usize).val = 2 := by scalar_tac
          rw [h2] at hq_hi
          have hcast : (UScalar.cast .U64 q).val ≤ q.val := by
            rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
          have hmin := Nat.min_le_left (UScalar.cast .U64 q).val row.incarnation.agreed.send_mss.val
          rw [hmnv]
          omega
        obtain ⟨step, hstep, hstep_le⟩ := hstep
        rw [hstep, bind_ok]
        have hsum_ok : kept.val + step.val ≤ U64.max := by
          have : U64.max = 18446744073709551615 := by
            rw [U64.max_def]; simp [U64.numBits, UScalarTy.numBits]
          omega
        obtain ⟨sum, hsum, _⟩ := ok_of_spec (U64.add_spec (x := kept) (y := step) hsum_ok)
        rw [hsum, bind_ok]
        by_cases hge : rm >= sum
        · simp only [hge, ↓reduceIte]
          obtain ⟨sh, hsh, hshv, _⟩ := ok_of_spec
            (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64)
              (by decide) (by simp [UScalarTy.numBits]) rfl)
          rw [hsh, bind_ok]
          have hsh_le : sh.val ≤ seq.LIMIT.val := by
            have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
            have : sh.val = 2147483648 := by
              rw [hshv]; simp only [UScalar.size, UScalarTy.numBits]; decide
            omega
          obtain ⟨lim, hlim, _⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := sh) hsh_le)
          rw [hlim, bind_ok]
          by_cases hnear : row.incarnation.recv.next >= lim
          · simp only [hnear, ↓reduceIte]
            rewrite [conn.Conn.window_offered_near_limit_eq]
            have hs64 : row.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
              simp only [UScalarTy.numBits]; omega
            obtain ⟨mw, hmw, _, _⟩ := ok_of_spec
              (UScalar.ShiftLeft_spec 65535#u64 row.incarnation.agreed.receive_shift (UScalar.size .U64) hs64 rfl)
            obtain ⟨mn, hmn, _⟩ := TcpEffect.min64_exists rm mw
            have h1le : (1#u64).val ≤ seq.LIMIT.val := by
              have : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
              change 1 ≤ _; omega
            obtain ⟨l1, hl1, _⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := 1#u64) h1le)
            rw [hmw, bind_ok, hmn, bind_ok, lift, bind_ok, hl1, bind_ok]
            split
            · exact ⟨_, rfl⟩
            · have h2le : (2#u64).val ≤ seq.LIMIT.val := by
                have : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
                change 2 ≤ _; omega
              obtain ⟨l2, hl2, hl2v⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := 2#u64) h2le)
              rw [hl2, bind_ok]
              obtain ⟨l3, hl3, _⟩ := ok_of_spec (U64.sub_spec (x := l2) (y := row.incarnation.recv.next) (by
                have h2 : (2#u64 : U64).val = 2 := rfl
                omega))
              exact ⟨l3, hl3⟩
          · simp only [hnear, ↓reduceIte]; exact ⟨rm, rfl⟩
        · simp only [hge, ↓reduceIte]; exact ⟨kept, rfl⟩

theorem window_field_total (lwB : PoolProofs.Lawful bR bM)
    (row : conn.Conn B E) (flags : U8)
    (hRing : RingWf lwB row.recv_buffer)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hNxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ win, output.Conn.window_field bR bM eR eM row flags = ok win := by
  by_cases hsyn : (flags &&& arrive.SYN) = 0#u8
  · obtain ⟨w, hw⟩ := window_offered_total_any bR bM eR eM lwB row hRing hShift hWnd hNxt
    have hs64 : row.incarnation.agreed.receive_shift.val < 64 := by omega
    obtain ⟨ws, hws, _, _⟩ := ok_of_spec
      (U64.ShiftRight_spec w row.incarnation.agreed.receive_shift hs64)
    obtain ⟨mn, hmn, _⟩ := TcpEffect.min64_exists ws 65535#u64
    obtain ⟨_, choice⟩ := TcpEffect.tryRoundedWindow_total bR bM eR eM row mn hs64
      (room_total bR bM eR eM lwB row hRing)
    exact ⟨_, (TcpEffect.window_field_effect bR bM eR eM row flags _).mpr (.scaled hsyn hw hws hmn choice)⟩
  · obtain ⟨w, hw⟩ := window_offered_total_any bR bM eR eM lwB row hRing hShift hWnd hNxt
    obtain ⟨mn, hmn, _⟩ := TcpEffect.min64_exists w 65535#u64
    exact ⟨_, (TcpEffect.window_field_effect bR bM eR eM row flags _).mpr (.syn hsyn hw hmn)⟩

/-- The empty ACK `plan_ask` plans (a closed window's probe or a keep-alive) is quiet:
SND.NXT - 1 with nothing outstanding. -/
private theorem plan_ask_quietAt (r : conn.Conn B E) (plan : output.Plan)
    (h : output.Conn.plan_ask bR bM eR eM r = ok (some plan)) : QuietAt r plan := by
  obtain ⟨hmu, hseq, htext, hflags⟩ := TcpEffect.plan_ask_some bR bM eR eM h
  obtain ⟨s, t, f⟩ := plan
  dsimp only at hseq htext hflags
  subst htext hflags
  have due := TcpEffect.plan_ask_due bR bM eR eM h
  exact ⟨ack_not_occupies, Or.inr ⟨hseq, hmu, TcpEffect.ack_not_owed_of_askDue due, fun _ => due⟩, rfl⟩

private theorem plan_new_tx_una_le_or_quiet (r : conn.Conn B E) (u : U64) (counted : Bool) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_new_tx bR bM eR eM r u counted = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  have goEcn : ∀ out, TcpEffect.PlanEcnHoldRun bR bM eR eM r u out →
      out = .Segment plan → UnaLeHot r plan ∨ QuietAt r plan := by
    intro out run heq
    have goTail : ∀ out0, TcpEffect.PlanEcnHoldTail bR bM eR eM r u out0 →
        out0 = .Segment plan → UnaLeHot r plan ∨ QuietAt r plan := by
      intro out0 tr heq0
      match tr with
      | .bare_fin .. =>
        have e := output.Planned.Segment.inj heq0; subst e
        exact Or.inl ⟨hle, Or.inl (Nat.le_refl _),
          Or.inr (by simp only [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]; decide)⟩
      | .ask (ask_ok := hk) .. =>
        have e := output.Planned.Segment.inj heq0; subst e
        exact Or.inr (plan_ask_quietAt bR bM eR eM r _ hk)
      | .ack (ack_ok := ho) .. =>
        have e := output.Planned.Segment.inj heq0; subst e
        exact Or.inr (plan_ack_quietAt bR bM eR eM r _ ho)
      | .no_ack .. =>
        split at heq0 <;> cases heq0
    match run with
    | .data (text_pos := htp) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), Or.inl htp⟩
    | .zero_text (tail_run := htail) .. => exact goTail _ htail heq
    | .no_room (tail_run := htail) .. => exact goTail _ htail heq
  have goTail : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail bR bM eR eM r u mss tsRoom epHolds out →
      out = .Segment plan → UnaLeHot r plan ∨ QuietAt r plan := by
    intro mss tsRoom epHolds out run heq
    match run with
    | .persist_text (fits := fits) (fits_pos := hfp) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), Or.inl (by have : 0 < fits.val := hfp; exact this)⟩
    | .ask (ask_ok := hk) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inr (plan_ask_quietAt bR bM eR eM r _ hk)
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inr (plan_ack_quietAt bR bM eR eM r _ ho)
    | .no_ack .. =>
      split at heq <;> cases heq
  have go : ∀ out, TcpEffect.PlanNewTxRun bR bM eR eM r u counted out →
      out = .Segment plan → UnaLeHot r plan ∨ QuietAt r plan := by
    intro out run heq
    match run with
    | .ecn_hold (ecn_ok := hecn) .. =>
      rw [heq] at hecn
      exact goEcn _ ((TcpEffect.plan_ecn_hold_effect bR bM eR eM r u _).mp hecn) rfl
    | .send (text := text) (fin := fin) (emit := hemit) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      cases fin with
      | true =>
        exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), Or.inr (occ_or_fin _)⟩
      | false =>
        have htp : 0 < text.val := by
          rcases hemit with hp | hfalse
          · exact hp
          · cases hfalse
        exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), Or.inl htp⟩
    | .zero_text (tail_run := htail) .. => exact goTail htail heq
    | .held_by_ep (tail_run := htail) .. => exact goTail htail heq
  exact go _ ((TcpEffect.plan_new_tx_effect bR bM eR eM r u counted _).mp h) rfl

private theorem plan_new_cold_una_le_or_quiet (r : conn.Conn B E) (u : U64) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_new_cold bR bM eR eM r u = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  have go : ∀ out, TcpEffect.PlanNewColdRun bR bM eR eM r u out →
      out = .Segment plan → UnaLeHot r plan ∨ QuietAt r plan := by
    intro out run heq
    match run with
    | .awaits_ack (ack_ok := ack) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact Or.inr (plan_ack_quietAt bR bM eR eM r _ ack)
    | .awaits .. => cases heq
    | .limited_transmit (lt_ok := hlt) .. =>
      have e := output.Planned.Segment.inj heq; rw [e] at hlt
      have goLt : ∀ o, TcpEffect.PlanLimitedTransmitRun bR bM eR eM r u o →
          o = some plan → UnaLeHot r plan ∨ QuietAt r plan := by
        intro o rLt heqLt
        match rLt with
        | .no_credit .. | .skipped .. | .blocked .. => cases heqLt
        | .planned (text := text) (room := room) (not_blocked := hnb) .. =>
          have e := Option.some.inj heqLt; subst e
          have hpos : 0 < text.val := Nat.pos_of_ne_zero fun hz => by
            have htrue : TcpEffect.planLimitedTransmitBlocked text room = true := by
              have hzero : text = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
              simp [TcpEffect.planLimitedTransmitBlocked, hzero]
            rw [htrue] at hnb; cases hnb
          exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), Or.inl hpos⟩
      exact goLt _ ((TcpEffect.plan_limited_transmit_effect bR bM eR eM r u _).mp hlt) rfl
    | .initial (initial_ok := hi) .. =>
      rw [heq] at hi
      have goInit : ∀ out0, TcpEffect.PlanNewInitialRun bR bM eR eM r u out0 →
          out0 = .Segment plan → UnaLeHot r plan ∨ QuietAt r plan := by
        intro out0 rInit heq0
        match rInit with
        | .cold_tx (tx_ok := htx) .. =>
          rw [heq0] at htx
          exact plan_new_tx_una_le_or_quiet bR bM eR eM r u true plan hle htx
        | .hot_pos (clear := hot) (text := txt) (text_ok := htxt) .. =>
          rw [heq0] at htxt
          exact plan_new_text_una_le_or_quiet bR bM eR eM r u txt plan hot hle htxt
        | .hot_zero (clear := hot) (text_ok := htxt) .. =>
          rw [heq0] at htxt
          exact plan_new_text_una_le_or_quiet bR bM eR eM r u 0#u64 plan hot hle htxt
      exact goInit _ ((TcpEffect.plan_new_initial_effect bR bM eR eM r u _).mp hi) rfl
    | .tx (tx_ok := htx) .. =>
      rw [heq] at htx
      exact plan_new_tx_una_le_or_quiet bR bM eR eM r u false plan hle htx
  exact go _ ((TcpEffect.plan_new_cold_effect bR bM eR eM r u _).mp h) rfl

private theorem plan_no_resend_una_le_or_quiet (r : conn.Conn B E) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_no_resend bR bM eR eM r = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  have go : ∀ out, TcpEffect.PlanNoResendRun bR bM eR eM r out →
      out = .Segment plan → UnaLeHot r plan ∨ QuietAt r plan := by
    intro out run heq
    match run with
    | .ack_only (ack_ok := ho) (seg_ok := hseg) .. =>
      rw [heq] at hseg
      exact Or.inr (plan_ack_quietAt bR bM eR eM r plan (TcpEffect.segment_or_nothing_segment.mp hseg ▸ ho))
    | .cold (unsent := u) (cold_ok := hcold) .. =>
      rw [heq] at hcold
      exact plan_new_cold_una_le_or_quiet bR bM eR eM r u plan hle hcold
    | .warm_zero (not_cold := hot) (text_ok := htxt) .. =>
      rw [heq] at htxt
      exact plan_new_text_una_le_or_quiet bR bM eR eM r 0#u64 0#u64 plan (TcpLayerTopTimersPlan.cold_tx_clear hot) hle htxt
    | .warm_pos (unsent := u) (text := txt) (not_cold := hot) (text_ok := htxt) .. =>
      rw [heq] at htxt
      exact plan_new_text_una_le_or_quiet bR bM eR eM r u txt plan (TcpLayerTopTimersPlan.cold_tx_clear hot) hle htxt
  exact go _ ((TcpEffect.plan_no_resend_effect bR bM eR eM r _).mp h) rfl

theorem plan_open_una_le_or_quiet (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (h : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) :
    UnaLeHot row plan ∨ QuietAt row plan := by
  cases (TcpEffect.plan_open_effect bR bM eR eM row _).mp h with
  | syn _ ho h =>
    exact plan_syn_una_le_or_quiet bR bM eR eM row _ plan (by simp only [arrive.SYN_eq, arrive.ACK_eq]; decide) hIssUna hUnaNext (TcpEffect.segment_or_nothing_segment.mp h ▸ ho)
  | pathRetry _ _ _ retry _ =>
    obtain ⟨_, hu, _, _, _, _⟩ := TcpLayerFlight.plan_path_retry_some_pure retry
    rcases TcpLayerPathRetryPlan.occupies retry with pos | ⟨fin, occ⟩
    · exact Or.inl ⟨hu, Or.inr (Or.inl pos), Or.inl pos⟩
    · exact Or.inl ⟨hu, Or.inr (Or.inr fin), Or.inr occ⟩
  | pathRetryAck _ _ _ _ _ ho => exact Or.inr (plan_ack_quietAt bR bM eR eM _ _ ho)
  | fresh _ _ _ h => exact plan_no_resend_una_le_or_quiet bR bM eR eM row plan hUnaNext h
  | owed _ _ h =>
    have goOwed : ∀ out, TcpEffect.PlanOwedRun bR bM eR eM row out →
        out = .Segment plan → UnaLeHot row plan ∨ QuietAt row plan := by
      intro out run heq
      match run with
      | .none (new_ok := hn) .. =>
        rw [heq] at hn
        exact plan_no_resend_una_le_or_quiet bR bM eR eM row plan hUnaNext hn
      | .held .. => cases heq
      | .held_ack (ack_some := ho1) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact Or.inr (plan_ack_quietAt bR bM eR eM _ _ ho1)
      | .direct (resend_some := ho) .. =>
        have e := output.Planned.Segment.inj heq; rw [e] at ho
        left
        unfold UnaLeHot
        cases (TcpEffect.plan_resend_effect bR bM eR eM row (some plan)).mp ho with
        | lost _ hlost =>
          have goLost : ∀ o, TcpEffect.PlanLostRun bR bM eR eM row o →
              o = some plan →
              row.incarnation.send.una.val ≤ plan.seq.val ∧
              (row.incarnation.send.next.val ≤ plan.seq.val ∨ 0 < plan.text.val ∨
                (plan.flags &&& arrive.FIN) ≠ 0#u8) ∧
              (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
            intro o rLost heqL
            match rLost with
            | .no_hole .. | .blocked .. => cases heqL
            | .planned (frm := frm) (hStart := hs) (hEnd := he) (text := txt)
                (from_ok := hfrm) (hole_ok := hhole) (not_blocked := hg) (plan_ok := hp1) .. =>
              have e := Option.some.inj heqL; rw [e] at hp1
              have htxt := plan_again_text bR bM eR eM _ hs txt plan hp1
              rw [plan_again_seq bR bM eR eM _ hs txt plan hp1]
              have hfrm_ge : row.incarnation.send.una.val ≤ frm.val := by
                obtain ⟨v, hv, hvv⟩ := TcpEffect.max64_exists
                  row.incarnation.send.una row.incarnation.send_cold.rxt
                rw [hv] at hfrm; obtain rfl := ok_inj hfrm
                rw [hvv]; exact Nat.le_max_left _ _
              have hpos : 0 < plan.text.val := by
                rw [htxt]
                exact Nat.pos_of_ne_zero fun hz => by
                  have htrue : TcpEffect.planLostBlocked row hs txt = true := by
                    have hzero : txt = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
                    simp [TcpEffect.planLostBlocked, hzero]
                  rw [htrue] at hg; cases hg
              exact ⟨hfrm_ge.trans (first_hole_ge eR eM lwE _ frm _ hs he hhole),
                Or.inr (Or.inl hpos), Or.inl hpos⟩
          exact goLost _ ((TcpEffect.plan_lost_effect bR bM eR eM row _).mp hlost) rfl
        | first _ hfirst =>
          have goFirst : ∀ o, TcpEffect.PlanFirstRun bR bM eR eM row o →
              o = some plan →
              row.incarnation.send.una.val ≤ plan.seq.val ∧
              (row.incarnation.send.next.val ≤ plan.seq.val ∨ 0 < plan.text.val ∨
                (plan.flags &&& arrive.FIN) ≠ 0#u8) ∧
              (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
            intro o rFirst heqF
            match rFirst with
            | .probe .. =>
              have e := Option.some.inj heqF; subst e
              exact ⟨Nat.le_refl _, Or.inr (Or.inl (by dsimp only; simp)), Or.inl (by dsimp only; simp)⟩
            | .dropped .. => cases heqF
            | .planned (rxtClamped := i) (fromSeq := frm) (hStart := hs) (hEnd := he) (start := start)
                (text := txt) (from_ok := hfrm) (hole_ok := hhole) (span := hspan)
                (again_ok := hp1) (keep := hg) .. =>
              have e := Option.some.inj heqF; rw [e] at hp1 hg
              have hhot := @again_hot plan (fun hA => by
                have htrue : TcpEffect.planFirstDropped row start plan = true := by
                  simp only [TcpEffect.planFirstDropped, hA, Bool.true_or]
                rw [htrue] at hg; cases hg)
              rw [plan_again_seq bR bM eR eM _ start txt plan hp1]
              match hspan with
              | .hole .. =>
                have hfrm_ge : row.incarnation.send.una.val ≤ frm.val := by
                  obtain ⟨v, hv, hvv⟩ := TcpEffect.max64_exists row.incarnation.send.una i
                  rw [hv] at hfrm; obtain rfl := ok_inj hfrm
                  rw [hvv]; exact Nat.le_max_left _ _
                exact ⟨hfrm_ge.trans (first_hole_ge eR eM lwE _ frm _ hs he hhole),
                  Or.inr hhot, occ_of_hot hhot⟩
              | .no_hole .. =>
                exact ⟨Nat.le_refl _, Or.inr hhot, occ_of_hot hhot⟩
          exact goFirst _ ((TcpEffect.plan_first_effect bR bM eR eM row _).mp hfirst) rfl
    exact goOwed _ ((TcpEffect.plan_owed_effect bR bM eR eM row _).mp h) rfl

end Helpers
end TcpLayerTopTimersOfferRow

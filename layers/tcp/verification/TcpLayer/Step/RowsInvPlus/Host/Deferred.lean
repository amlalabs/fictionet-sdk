import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Reset.DroppedResetRel
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusHost: deferred, with the lowerDeferred first-handoff arming -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey}

/-! ## Section 4: `deferred` (including `.lowerDeferred` first-handoff arming) -/

section Deferred

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem deferred_mask_bits_or_owed_local (m : U8)
    (h : (m &&& (~~~(DEFERRED_ROWS ||| DEFERRED_OWED))) = 0#u8) :
    ((m ||| DEFERRED_OWED) &&& (~~~(DEFERRED_ROWS ||| DEFERRED_OWED))) = 0#u8 := by
  have h1 : DEFERRED_ROWS.bv = 1#8 := by simp [DEFERRED_ROWS_eq]
  have h2 : DEFERRED_OWED.bv = 2#8 := by simp [DEFERRED_OWED_eq]
  have hbv : m.bv &&& ~~~(1#8 ||| 2#8) = 0#8 := by
    have := congrArg UScalar.bv h
    simpa [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, h1, h2] using this
  have hres : (m.bv ||| 2#8) &&& ~~~(1#8 ||| 2#8) = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbi := congrArg (fun x : BitVec 8 => x.getLsbD i) hbv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and] at hbi ⊢
    cases h1 : (1#8 : BitVec 8).getLsbD i <;> cases h2 : (2#8 : BitVec 8).getLsbD i <;>
      simp only [h1, h2, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true] at hbi ⊢
    exact hbi
  apply UScalar.eq_of_val_eq
  change (((m ||| DEFERRED_OWED) &&& (~~~(DEFERRED_ROWS ||| DEFERRED_OWED))).bv).toNat = (0#8).toNat
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, DEFERRED_ROWS_eq, DEFERRED_OWED_eq]
  exact congrArg BitVec.toNat hres

private theorem or_deferred_owed_ne_zero_local (m : U8) : (m ||| DEFERRED_OWED) ≠ 0#u8 := by
  intro h
  have h2 : DEFERRED_OWED.bv = 2#8 := by simp [DEFERRED_OWED_eq]
  have := congrArg UScalar.bv h
  simp [UScalar.bv_or, h2] at this

private theorem or_deferred_owed_and_rows_ne_of_local (m : U8)
    (h : (m &&& DEFERRED_ROWS) ≠ 0#u8) :
    ((m ||| DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  apply h
  have h1 : DEFERRED_ROWS.bv = 1#8 := by simp [DEFERRED_ROWS_eq]
  have h2 : DEFERRED_OWED.bv = 2#8 := by simp [DEFERRED_OWED_eq]
  have hbv : (m.bv ||| 2#8) &&& 1#8 = 0#8 := by
    have := congrArg UScalar.bv h0
    simpa [UScalar.bv_and, UScalar.bv_or, h1, h2] using this
  have hres : m.bv &&& 1#8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hbi := congrArg (fun x : BitVec 8 => x.getLsbD i) hbv
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
    cases hm : m.bv.getLsbD i <;> cases h1 : (1#8 : BitVec 8).getLsbD i <;>
      simp only [hm, h1, Bool.false_and, Bool.and_false, Bool.true_and, Bool.true_or] at hbi ⊢
    exact hbi
  apply UScalar.eq_of_val_eq
  change ((m &&& DEFERRED_ROWS).bv).toNat = (0#8).toNat
  simp only [UScalar.bv_and, DEFERRED_ROWS_eq]
  exact congrArg BitVec.toNat hres

private theorem cold_mask_sound_deferRow {Bf Rn : Type} {r : conn.Conn Bf Rn}
    (h : ColdMaskSound r) : ColdMaskSound (TcpLayerTopTimersChosen.deferRow r) := by
  have hd : conn.COLD_DEFERRED.bv = 4#8 := by simp [conn.COLD_DEFERRED_eq]
  have ht0 : conn.COLD_TX.bv = 1#8 := by simp [conn.COLD_TX_eq]
  have hr0 : conn.COLD_RX.bv = 2#8 := by simp [conn.COLD_RX_eq]
  have htx : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX) =
      (r.cold_mask &&& conn.COLD_TX) := by
    apply UScalar.eq_of_val_eq
    change (((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX).bv).toNat =
      ((r.cold_mask &&& conn.COLD_TX).bv).toNat
    simp only [UScalar.bv_and, UScalar.bv_or, hd, ht0]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h41 : ((4#8 : BitVec 8).getLsbD i && (1#8 : BitVec 8).getLsbD i) = false := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    cases h4 : (4#8 : BitVec 8).getLsbD i <;> cases h1 : (1#8 : BitVec 8).getLsbD i <;>
      simp only [h4, h1, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_false, Bool.or_true] at h41 ⊢
    cases h41
  have hrx : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX) =
      (r.cold_mask &&& conn.COLD_RX) := by
    apply UScalar.eq_of_val_eq
    change (((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX).bv).toNat =
      ((r.cold_mask &&& conn.COLD_RX).bv).toNat
    simp only [UScalar.bv_and, UScalar.bv_or, hd, hr0]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have h42 : ((4#8 : BitVec 8).getLsbD i && (2#8 : BitVec 8).getLsbD i) = false := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    cases h4 : (4#8 : BitVec 8).getLsbD i <;> cases h2 : (2#8 : BitVec 8).getLsbD i <;>
      simp only [h4, h2, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_false, Bool.or_true] at h42 ⊢
    cases h42
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
    rw [← UScalar.val_and, htx, UScalar.val_and]; exact h.1 ht
  · change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
    rw [← UScalar.val_and, hrx, UScalar.val_and]; exact h.2 hr

private theorem deferRow_deferred_bit {Bf Rn : Type} (r : conn.Conn Bf Rn) :
    ((TcpLayerTopTimersChosen.deferRow r).cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  change ((r.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0
  rw [← UScalar.val_and]
  intro h0
  have hd : conn.COLD_DEFERRED.bv = 4#8 := by simp [conn.COLD_DEFERRED_eq]
  have hbv : (r.cold_mask.bv ||| 4#8) &&& 4#8 = 0#8 := by
    have : ((r.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED) = 0#u8 :=
      UScalar.eq_of_val_eq h0
    have := congrArg UScalar.bv this
    simpa [UScalar.bv_and, UScalar.bv_or, hd] using this
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD 2) hbv
  simp at hbit

/-- `Layer.deferred` when `s.prepared = Prepared.Nothing`. -/
theorem deferred_nothing_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey s l h) (hp : s.prepared = .Nothing) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) := by
  obtain ⟨hRel1, hAt, hOn⟩ := TcpLayerTopTimersReset.step_clock_rel (mem := mem) (laws := laws)
    (config := config) (key := key) now H.toRel
  let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  let s1 := TcpLayerStepClock.stepped s now
  have hdef : (tcpTakes mem).LayerInst.deferred s now = ok s1 := by
    show Tcp.deferred_chosen mem s now = ok s1
    simp only [TcpEffect.Tcp.deferred_chosen_eq]
    rw [TcpLayerStepClock.step_clock_eq mem s now]
    have hp1 : (TcpLayerStepClock.stepped s now).prepared = .Nothing := by
      unfold TcpLayerStepClock.stepped; split <;> exact hp
    simp [hp1, s1]
  have hs1_rows : s1.rows = s.rows := by unfold s1 TcpLayerStepClock.stepped; split <;> rfl
  have hclk : s.clock.val ≤ s1.clock.val := by
    rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val]
    exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ es) = toHostLog l := by
    dsimp only [es]; split <;> simp [toHostLog_append, toHostLog]
  have hrecBack : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest l) := by
    dsimp only [es]; split
    · have hneu : TcpLayerTopCloseLog.Neutral (.clockTick (TcpLayerStepClock.clockAt now).val) :=
        ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
      exact TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
        (fun _ _ h0 => nomatch h0) (by rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _)
    · intro hr; simpa using hr
  refine ⟨s1, es, hdef, ?_, hAt, hOn⟩
  exact tcpTopInvPlus_of_same_rows_same_hostLog (hs'_gen := TcpLayerStepClock.stepped_generation s now) H hRel1 (by rw [hs1_rows])
    (slotSome_iff_of_rows (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]))
    hsame hclk (fun _ _ hx => List.mem_append_left _ hx) hrecBack

/-- `Layer.deferred` when `s.prepared = Prepared.Reset`. -/
theorem deferred_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hp : s.prepared = .Reset) (howed_pos : 0 < s.owed_len.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = TcpLayerStepClock.effNow s now) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) := by
  by_cases hbelow : (TcpLayerStepClock.effNow s now).val < seq.FAR.val - 1
  swap
  · obtain ⟨s'', hdef, hRel'', hAt, hOn, hrows, hgen, hclk, hsame, hback⟩ :=
      TcpLayerTopTimersReset.dropped_reset_rel now H.toRel hp howed_pos (by omega)
    refine ⟨s'', _, hdef, ?_, hAt, hOn⟩
    exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' (by rw [hrows])
      (slotSome_iff_of_rows (by rw [hrows]) (fun _ => by rw [hrows]))
      hsame (by rw [hclk, TcpLayerStepClock.effNow_val]; exact Nat.le_max_right _ _)
      (fun _ _ hx => List.mem_append_left _ hx) hback hgen
  obtain ⟨hRel1, hAt, hOn⟩ := TcpLayerTopTimersReset.step_clock_rel (mem := mem) (laws := laws)
    (config := config) (key := key) now H.toRel
  let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  let s1 := TcpLayerStepClock.stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      prepared := .Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
      deferred_at := TcpLayerStepClock.effNow s now }
  have hdef_eq : (tcpTakes mem).LayerInst.deferred s now = ok s'' :=
    TcpLayerTopTimersChosen.deferred_chosen_reset mem s now hp hbelow
  have hs1_rows : s1.rows = s.rows := by unfold s1 TcpLayerStepClock.stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 TcpLayerStepClock.stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 TcpLayerStepClock.stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 TcpLayerStepClock.stepped; split <;> rfl
  have hs1_clk : s1.clock = TcpLayerStepClock.effNow s now :=
    TcpLayerStepClock.stepped_clock s now
  have hclk : s.clock.val ≤ s1.clock.val := by
    rw [hs1_clk, TcpLayerStepClock.effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ es) = toHostLog l := by
    dsimp only [es]; split <;> simp [toHostLog_append, toHostLog]
  have hrecBack : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest l) := by
    dsimp only [es]; split
    · have hneu : TcpLayerTopCloseLog.Neutral (.clockTick (TcpLayerStepClock.clockAt now).val) :=
        ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
      exact TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
        (fun _ _ h0 => nomatch h0) (by rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _)
    · intro hr; simpa using hr
  have hRel'' : TcpTopRel mem laws config key cookieKey s'' (l ++ es) h := by
    obtain ⟨cs1, hR1, hRows1, hnb1, hdue1⟩ := hRel1.witness
    have hci1 := hRel1.clock_inv
    have hq1 := hRel1.host_queue
    refine ⟨hRel1.kept,
      (by
        refine hci1.frame [.deferredMask, .deferredAt] ?_ ?_
        · clock_same
        · clock_rest
          case deferred_clock => intro _; change (TcpLayerStepClock.effNow s now).val ≤ s1.clock.val; rw [hs1_clk]),
      { owed_match := hq1.owed_match,
        deferred_rows_sync := fun hex => by
          have h1 := hq1.deferred_rows_sync hex
          rw [hs1_dm] at h1
          exact or_deferred_owed_and_rows_ne_of_local s.deferred_mask h1,
        deferred_row_logged := fun i row hs hst hbit => by
          have h1 := hq1.deferred_rows_sync ⟨i, row, hs, hst, hbit⟩
          rw [hs1_dm] at h1
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq1.deferred_row_logged i row hs hst hbit
          rw [hs1_da, hdef_at hdm_ne] at hlog
          exact hlog,
        deferred_tw_live := fun i row hs hst hbit => by
          have h1 := hq1.deferred_rows_sync ⟨i, row, hs, hst, hbit⟩
          rw [hs1_dm] at h1
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq1.deferred_tw_live i row hs hst hbit
          rw [hs1_da, hdef_at hdm_ne] at hlog
          exact hlog,
        deferred_owed_imp := fun _ => by change 0 < s1.owed_len.val; rw [hs1_ol]; exact howed_pos,
        deferred_mask_bits := deferred_mask_bits_or_owed_local s.deferred_mask
          (by rw [← hs1_dm]; exact hq1.deferred_mask_bits),
        deferred_at_far := fun h0 => absurd h0 (or_deferred_owed_ne_zero_local s.deferred_mask),
        reports_owed_sound := hq1.reports_owed_sound,
        advice_owed_sound := hq1.advice_owed_sound,
        pending_reports_match := hq1.pending_reports_match },
      ⟨cs1, hR1, { hRows1 with }, { hnb1 with }, { hdue1 with }⟩, hRel1.no_wire_close, hRel1.no_rtt_cleared, hRel1.open_first⟩
  exact ⟨s'', es, hdef_eq,
    tcpTopInvPlus_of_same_rows_same_hostLog (hs'_gen := TcpLayerStepClock.stepped_generation s now) H hRel'' (by rw [hs1_rows])
      (slotSome_iff_of_rows (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]))
      hsame hclk (fun _ _ hx => List.mem_append_left _ hx) hrecBack,
    hAt, hOn⟩

/-- Same-host-log lift for `Layer.deferred` when `s'.prepared` is `.Nothing` or `.Reset`
(or an unarmed `.Row`), for any host-log-neutral suffix `es'`. -/
theorem deferred_of_same_hostLog
    {s' s'' : Tcp M Bf Rn Rw Ow} {l' es' : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey s' l' h)
    (hdef : (tcpTakes mem).LayerInst.deferred s' now = ok s'')
    (hRel'' : TcpTopRel mem laws config key cookieKey s'' (l' ++ es') h)
    (hno_row_arm : s'.prepared = .Nothing ∨ s'.prepared = .Reset)
    (hsame : toHostLog (l' ++ es') = toHostLog l')
    (hrecBack : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable (l' ++ es')
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest (l' ++ es')) →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l'
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest l')) :
    TcpTopInvPlus mem laws config key cookieKey s'' (l' ++ es') h := by
  have hclk_le : s'.clock.val ≤ (TcpLayerStepClock.stepped s' now).clock.val := by
    rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val]
    exact Nat.le_max_right _ _
  have hs1_rows : (TcpLayerStepClock.stepped s' now).rows = s'.rows := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  rcases hno_row_arm with hp | hp
  · have hdef0 : (tcpTakes mem).LayerInst.deferred s' now = ok (TcpLayerStepClock.stepped s' now) := by
      show Tcp.deferred_chosen mem s' now = _
      simp only [TcpEffect.Tcp.deferred_chosen_eq]
      rw [TcpLayerStepClock.step_clock_eq mem s' now, bind_ok]
      have hp1 : (TcpLayerStepClock.stepped s' now).prepared = .Nothing := by
        unfold TcpLayerStepClock.stepped; split <;> exact hp
      simp [hp1]
    rw [hdef0] at hdef; obtain rfl := ok_inj hdef
    exact tcpTopInvPlus_of_same_rows_same_hostLog (hs'_gen := TcpLayerStepClock.stepped_generation s' now) H hRel'' (by rw [hs1_rows])
      (slotSome_iff_of_rows (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]))
      hsame hclk_le (fun _ _ hx => List.mem_append_left _ hx) hrecBack
  · change Tcp.deferred_chosen mem s' now = ok s'' at hdef
    obtain ⟨hrows, hgen, hclk⟩ := TcpLayerTopTimersChosen.deferred_chosen_reset_frame mem s' now hp hdef
    exact tcpTopInvPlus_of_same_rows_same_hostLog (hs'_gen := hgen) H hRel'' (by rw [hrows])
      (slotSome_iff_of_rows (by rw [hrows]) (fun _ => by rw [hrows]))
      hsame (by rw [hclk, ← TcpLayerStepClock.stepped_clock]; exact hclk_le)
      (fun _ _ hx => List.mem_append_left _ hx) hrecBack

end Deferred

#print axioms deferred_nothing_plus

#print axioms deferred_reset_plus

#print axioms deferred_of_same_hostLog

end TcpLayerTopRowsInvPlusHost

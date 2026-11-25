import TcpLayerTopTimersQuiet
import TcpLayerTopTimersBurstHost

/-! # Phase 4: `progress_step` Wrapper and `owes_prepare_of_owed_pos`

Exports:
* `choose_len_none_owed_zero`: `Tcp.choose_len mem s now = ok (none, s') → s.owed_len = 0#usize`.
* `owes_prepare_of_owed_pos_no_def_owed`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and either `(s.deferred_mask &&& DEFERRED_OWED) = 0#u8` or
  `s.deferred_at ≠ effNow s now` (prominently used by Phase 3 `#240`).
* `owes_prepare_of_owed_pos_of_prepare_total`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and `Layer.prepare` is total at `(s, now)`.
* `progress_step_of_prepare_step`: complete 6-clause assembly of `Phase4Timers.progress_step`
  from `rank`, `burst`, Clauses 1–3 (`TcpLayerTopTimersProgress`), Clause 4 (`progress_clause4_quiet`),
  and Clauses 5–6 (`prepare_emit_burst_lt` / `prepare_unsent_burst_lt`), parameterized only by
  the `Layer.prepare` step existence/preservation property from `prepare_step`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (effNow step_clock_eq effNow_val)
open TcpLayerTopTimersPlan (planOf_total)
open TcpLayerTopTimersProgress (rank choose_len_facts prepare_none_inv
  progress_clause1 progress_clause2 progress_clause3)
open TcpLayerTopTimersBurst (burst)
open TcpLayerTopTimersBurstHost (prepare_emit_burst_lt prepare_unsent_burst_lt)
open TcpLayerTopTimersQuiet (progress_clause4_quiet)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgressWrap

section OwedPrepare

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- If `Tcp.choose_len` returns `none`, then `s.owed_len = 0#usize` already held before the call. -/
theorem choose_len_none_owed_zero
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hcl : Tcp.choose_len mem s now = ok (none, s')) :
    s.owed_len = 0#usize := by
  unfold Tcp.choose_len at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [step_clock_eq, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_owed : s2.owed_len = s.owed_len := by
      have hst_owed : (TcpLayerTopTimersChosen.stepped s now).owed_len = s.owed_len := by
        unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
      have hst_rows : (TcpLayerTopTimersChosen.stepped s now).rows = s.rows := by
        unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
      split at hs2
      · unfold Tcp.maybe_clear_deferred at hs2
        split at hs2
        · obtain ⟨t', ht', _, _⟩ := clear_deferred_spec mem hRows _ (fun _ => ⟨count, by rw [hst_rows]; exact hcnt⟩)
          rw [ht'] at hs2; obtain rfl := ok_inj hs2; exact hst_owed
        · obtain rfl := ok_inj hs2; exact hst_owed
      · obtain rfl := ok_inj hs2; exact hst_owed
    by_cases how : s2.owed_len.val > 0
    · exfalso
      have how' : s2.owed_len > 0#usize := how
      simp only [how', ↓reduceIte, lift, bind_ok] at hcl
      split at hcl
      · obtain ⟨⟨o3, s3⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        cases o3 with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
          · cases (Prod.mk.inj (ok_inj hcl)).1
        | some p => cases (Prod.mk.inj (ok_inj hcl)).1
      · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        split at hcl
        · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
        · cases (Prod.mk.inj (ok_inj hcl)).1
    · exact UScalar.eq_of_val_eq (by rw [← hs2_owed]; change s2.owed_len.val = 0; omega)
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    have h1 : decide (s.owed_len > 0#usize) = false := (Bool.or_eq_false_iff.mp hcond_f).1
    rw [decide_eq_false_iff_not] at h1
    have : ¬ (0 < s.owed_len.val) := h1
    exact UScalar.eq_of_val_eq (by change s.owed_len.val = 0; omega)

/-- Whenever `0 < s.owed_len.val` in a `TcpTopRel` state and `DEFERRED_OWED` is not actively
blocking at `effNow s now`, `Layer.prepare` directly returns `some hd` (`OwesPrepare`) with
zero dependency on row planning or `choose_rows_cold`. -/
theorem owes_prepare_of_owed_pos_no_def_owed
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (hno_block : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now) :
    Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hpos' : s.owed_len > 0#usize := hpos
  let s1 := TcpLayerTopTimersChosen.stepped s now
  have hs1_owed : s1.owed = s.owed := by dsimp [s1]; unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_start : s1.owed_start = s.owed_start := by dsimp [s1]; unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_len : s1.owed_len = s.owed_len := by dsimp [s1]; unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_def : s1.deferred_mask = s.deferred_mask := by dsimp [s1]; unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by dsimp [s1]; unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hs1_rows : s1.rows = s.rows := by dsimp [s1]; unfold TcpLayerTopTimersChosen.stepped; split <;> rfl
  have hmc : ∃ s2,
      (if s1.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem s1 (effNow s now) else ok s1) = ok s2 ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      (s2.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
    by_cases hdm : (s1.deferred_mask != 0#u8) = true
    · simp only [hdm, ↓reduceIte]
      unfold Tcp.maybe_clear_deferred
      by_cases hda : (s1.deferred_at != effNow s now) = true
      · simp only [hda, ↓reduceIte]
        obtain ⟨t', ht', _, _⟩ := clear_deferred_spec mem laws.rows s1 (fun _ => ⟨count, by rw [hs1_rows]; exact hcnt⟩)
        have hzero_and : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by
          apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_OWED.val) = 0; simp
        refine ⟨{ s1 with rows := t', deferred_mask := 0#u8, deferred_at := seq.FAR }, ht',
          hs1_owed, hs1_start, hs1_len, hzero_and⟩
      · have hda_f : (s1.deferred_at != effNow s now) = false := Bool.eq_false_iff.mpr hda
        have hda_eq : s.deferred_at = effNow s now := by
          rw [← hs1_da]
          by_contra hne; exact hda (bne_iff_ne.mpr hne)
        have hzero_and : (s1.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
          rcases hno_block with h0 | hne
          · rw [hs1_def]; exact h0
          · exact absurd hda_eq hne
        exact ⟨s1, by simp only [hda_f, Bool.false_eq_true, ↓reduceIte],
          hs1_owed, hs1_start, hs1_len, hzero_and⟩
    · have hdm_f : (s1.deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
      have hdm0 : s1.deferred_mask = 0#u8 := by
        by_contra hne; exact hdm (bne_iff_ne.mpr hne)
      have hzero_and : (s1.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
        rw [hdm0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
        change (0 &&& DEFERRED_OWED.val) = 0; simp
      exact ⟨s1, by simp only [hdm_f, Bool.false_eq_true, ↓reduceIte],
        hs1_owed, hs1_start, hs1_len, hzero_and⟩
  obtain ⟨s2, hs2, hs2_owed, hs2_start, hs2_len, hs2_def⟩ := hmc
  have hlt_start : s.owed_start.val < ((owedLaw laws).view s.owed).length :=
    hRel.clock_inv.owed_start_lt
  obtain ⟨o, ho, _⟩ := ok_of_spec (Slice.index_usize_spec ((owedLaw laws).view s.owed) s.owed_start hlt_start)
  let hlen : Usize := if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN
  have hcl : Tcp.choose_len mem s now =
      ok (some hlen, { s2 with prepared := Prepared.Reset }) := by
    unfold Tcp.choose_len
    have hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true := by
      simp only [hpos', decide_true, Bool.true_or]
    have hs2_pos : s2.owed_len > 0#usize := by rw [hs2_len]; exact hpos'
    simp only [hcond, ↓reduceIte, step_clock_eq, bind_ok, uncurry_apply_pair]
    dsimp only [s1] at hs2
    rw [hs2, bind_ok]
    simp only [hs2_pos, ↓reduceIte, lift, bind_ok, hs2_def, bne_self_eq_false, Bool.false_eq_true]
    rw [hs2_owed, hs2_start, (owedLaw laws).as_ref, bind_ok, ho, bind_ok]
    dsimp only [hlen]
    cases hts : o.ts_present
    · simp
    · simp only [↓reduceIte]
      have hadd : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
        have h20 : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
          unfold fictionet_proto_tcp.segment.FIXED_LEN; rfl
        obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec
          (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize) (by rw [h20]; scalar_tac))
        rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq
        have h12 : (12#usize).val = 12 := rfl
        have h32 : (32#usize).val = 32 := rfl
        omega
      rw [hadd, bind_ok]
  obtain ⟨r, hr⟩ := TcpLayerHost.send_of_owed_ok o hlen
  refine ⟨{ len := hlen, requested := r, least := 0#usize },
    { s2 with prepared := Prepared.Reset }, ?_⟩
  show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [hcl, bind_ok]
  simp only [uncurry_apply_pair, hs2_owed, hs2_start, (owedLaw laws).as_ref, bind_ok, ho, hr]

/-- Whenever `0 < s.owed_len.val` in a `TcpTopRel` state and `Layer.prepare` is total at
`(s, now)`, `OwesPrepare (tcpTakes mem) s now` holds unconditionally (including when
`DEFERRED_OWED` is set). -/
theorem owes_prepare_of_owed_pos_of_prepare_total
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (htotal : ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) :
    Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  obtain ⟨o, s', hprep⟩ := htotal
  cases o with
  | some hd => exact ⟨hd, s', hprep⟩
  | none =>
    exfalso
    obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
    obtain ⟨count, hcnt, _⟩ := hRows.count_ok
    have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hprep
    have h0 := choose_len_none_owed_zero mem laws.rows s s' now count hcnt hcl
    have hv : s.owed_len.val = 0 := congrArg UScalar.val h0
    omega

end OwedPrepare

section ProgressStep

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)

/-- Complete 6-clause assembly of `Phase4Timers.progress_step`, parameterized only on the
existence and `TcpTopRel`-preservation of `Layer.prepare` (discharged in 1 line by
`Phase4Timers.prepare_step`). -/
theorem progress_step_of_prepare_step
    (hprep_rel : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopRel mem laws config key s l h →
      ∃ o s' es, (tcpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
        TcpTopRel mem laws config key s' (l ++ es) h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ (rk bs : Tcp M Bf Rn Rw Ow → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rk s' < rk s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rk s' ≤ rk s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rk s' ≤ rk s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rk s3 < rk s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        bs s'' < bs s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        bs s'' < bs s) := by
  refine ⟨rank, burst mem,
    fun now _ hRel hpull => progress_clause1 now hRel hpull,
    fun now _ hRel hpull => progress_clause2 now hRel hpull,
    fun now _ hRel hprep => progress_clause3 now hRel hprep,
    ?_,
    fun now hd _ out _ out' hRel hprep hlen hemit => prepare_emit_burst_lt now hd out out' hRel hprep hlen hemit,
    fun now hd _ f _ hRel hprep hunsent => prepare_unsent_burst_lt now hd f hRel hprep hunsent⟩
  intro s l h now s' _ w hRel hprep _ hwake hw_ne hclk_lt
  obtain ⟨o0, s0, es0, hprep0, hRel0⟩ := hprep_rel now hRel
  rw [hprep] at hprep0
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
  obtain ⟨_, _, hRows', _, _⟩ := hRel0.witness
  have hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, TcpLayerTopTimersWake.planOf mem row = ok p :=
    fun _ _ hslot => planOf_total mem laws config key hRows' hslot
  obtain ⟨hlt_w, hadv⟩ := progress_clause4_quiet now w hRel hprep hwake hw_ne hclk_lt hplan_s'
  obtain ⟨o'', s3, _, hprep3, _⟩ := hprep_rel w hRel0
  refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
  rcases hadv o'' s3 hprep3 with hsome | hrk
  · exact Or.inl hsome
  · exact Or.inr (Or.inr (Or.inr hrk))

#print axioms choose_len_none_owed_zero
#print axioms owes_prepare_of_owed_pos_no_def_owed
#print axioms owes_prepare_of_owed_pos_of_prepare_total
#print axioms progress_step_of_prepare_step

end ProgressStep

end TcpLayerTopTimersProgressWrap

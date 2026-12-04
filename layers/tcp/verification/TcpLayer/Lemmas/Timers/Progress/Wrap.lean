import TcpLayer.Lemmas.Timers.Quiet
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Data.General.Defs
/-! # Phase 4: `progress_step` Wrapper and `owes_prepare_of_owed_pos`

Exports:
* `choose_len_none_owed_zero`: `Tcp.choose_len mem s now = ok (none, s') → s.owed_len = 0#usize`.
* `prepare_owed_reset_spec`: on the queued-reset branch (`0 < s.owed_len.val`, `DEFERRED_OWED`
  not blocking), what `Layer.prepare` answers and the host it leaves.
* `prepare_owed_reset_step`: the `prepare_step` field of `Phase4Timers` on that branch, with
  its `emit`, `unsent` and `deferred` continuations.
* `owes_prepare_of_owed_pos_no_def_owed`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and either `(s.deferred_mask &&& DEFERRED_OWED) = 0#u8` or
  `s.deferred_at ≠ effNow s now` (prominently used by Phase 3 `#240`).
* `owes_prepare_of_owed_pos_of_prepare_total`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and `Layer.prepare` is total at `(s, now)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow step_clock_eq effNow_val)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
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
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_owed : s2.owed_len = s.owed_len := by
      have hst_owed : (TcpLayerStepClock.stepped s now).owed_len = s.owed_len := by
        unfold TcpLayerStepClock.stepped; split <;> rfl
      have hst_rows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
        unfold TcpLayerStepClock.stepped; split <;> rfl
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

/-- The queued-reset branch of `Layer.prepare`: when `0 < s.owed_len.val` in a `TcpTopRel`
state and `DEFERRED_OWED` is not blocking at `effNow s now`, `Tcp.choose_len` steps the clock,
clears the deferrals if `deferred_at` is past (`maybe_clear_deferred`), and chooses the head of
the owed queue (`Prepared.Reset`); `prepare` answers its header (`send_of_owed`). The host
`s2` it leaves is the clock-stepped host, or that host after `clear_deferred`. -/
theorem prepare_owed_reset_spec
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (hno_block : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now) :
    ∃ (s2 : Tcp M Bf Rn Rw Ow) (o : Owed) (r : fictionet_interface_datagrams.IpSend U32 Unit),
      (s2 = TcpLayerStepClock.stepped s now ∨
        Tcp.clear_deferred mem (TcpLayerStepClock.stepped s now) = ok s2) ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      s2.clock = effNow s now ∧
      (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) ∧
      o = ((owedLaw laws).view s.owed).val[s.owed_start.val]'hRel.clock_inv.owed_start_lt ∧
      send_of_owed o (if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok r ∧
      (tcpTakes mem).LayerInst.prepare s now =
        ok (some { len := if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN,
                   requested := r, least := 0#usize },
          { s2 with prepared := Prepared.Reset }) := by
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hpos' : s.owed_len > 0#usize := hpos
  let s1 := TcpLayerStepClock.stepped s now
  have hs1_owed : s1.owed = s.owed := by dsimp [s1]; unfold TcpLayerStepClock.stepped; split <;> rfl
  have hs1_start : s1.owed_start = s.owed_start := by dsimp [s1]; unfold TcpLayerStepClock.stepped; split <;> rfl
  have hs1_len : s1.owed_len = s.owed_len := by dsimp [s1]; unfold TcpLayerStepClock.stepped; split <;> rfl
  have hs1_def : s1.deferred_mask = s.deferred_mask := by dsimp [s1]; unfold TcpLayerStepClock.stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by dsimp [s1]; unfold TcpLayerStepClock.stepped; split <;> rfl
  have hs1_rows : s1.rows = s.rows := by dsimp [s1]; unfold TcpLayerStepClock.stepped; split <;> rfl
  have hmc : ∃ s2,
      (if s1.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem s1 (effNow s now) else ok s1) = ok s2 ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      (s2.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∧
      (s2 = s1 ∨ Tcp.clear_deferred mem s1 = ok s2) ∧ s2.clock = s1.clock ∧
      (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) := by
    by_cases hdm : (s1.deferred_mask != 0#u8) = true
    · simp only [hdm, ↓reduceIte]
      unfold Tcp.maybe_clear_deferred
      by_cases hda : (s1.deferred_at != effNow s now) = true
      · simp only [hda, ↓reduceIte]
        obtain ⟨t', ht', _, _⟩ := clear_deferred_spec mem laws.rows s1 (fun _ => ⟨count, by rw [hs1_rows]; exact hcnt⟩)
        have hzero_and : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by
          apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_OWED.val) = 0; simp
        refine ⟨{ s1 with rows := t', deferred_mask := 0#u8, deferred_at := seq.FAR }, ht',
          hs1_owed, hs1_start, hs1_len, hzero_and, Or.inr ht', rfl, fun h0 => absurd rfl h0⟩
      · have hda_f : (s1.deferred_at != effNow s now) = false := Bool.eq_false_iff.mpr hda
        have hda_eq : s.deferred_at = effNow s now := by
          rw [← hs1_da]
          by_contra hne; exact hda (bne_iff_ne.mpr hne)
        have hzero_and : (s1.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
          rcases hno_block with h0 | hne
          · rw [hs1_def]; exact h0
          · exact absurd hda_eq hne
        exact ⟨s1, by simp only [hda_f, Bool.false_eq_true, ↓reduceIte],
          hs1_owed, hs1_start, hs1_len, hzero_and, Or.inl rfl, rfl,
          fun _ => by rw [hs1_da]; exact hda_eq⟩
    · have hdm_f : (s1.deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
      have hdm0 : s1.deferred_mask = 0#u8 := by
        by_contra hne; exact hdm (bne_iff_ne.mpr hne)
      have hzero_and : (s1.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
        rw [hdm0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
        change (0 &&& DEFERRED_OWED.val) = 0; simp
      exact ⟨s1, by simp only [hdm_f, Bool.false_eq_true, ↓reduceIte],
        hs1_owed, hs1_start, hs1_len, hzero_and, Or.inl rfl, rfl, fun h0 => absurd hdm0 h0⟩
  obtain ⟨s2, hs2, hs2_owed, hs2_start, hs2_len, hs2_def, hs2_or, hs2_clk, hs2_da⟩ := hmc
  have hlt_start : s.owed_start.val < ((owedLaw laws).view s.owed).length :=
    hRel.clock_inv.owed_start_lt
  obtain ⟨o, ho, ho_eq⟩ := ok_of_spec (Slice.index_usize_spec ((owedLaw laws).view s.owed) s.owed_start hlt_start)
  let hlen : Usize := if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN
  have hcl : Tcp.choose_len mem s now =
      ok (some hlen, { s2 with prepared := Prepared.Reset }) := by
    unfold Tcp.choose_len
    rw [TcpLayerStepClock.clock_at_eq, bind_ok]
    have hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true := by
      simp only [hpos', decide_true, Bool.true_or]
    have hs2_pos : s2.owed_len > 0#usize := by rw [hs2_len]; exact hpos'
    simp only [hcond, ↓reduceIte, TcpLayerStepClock.step_clock_clockAt, bind_ok, uncurry_apply_pair]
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
  refine ⟨s2, o, r, hs2_or, hs2_owed, hs2_start, hs2_len,
    hs2_clk.trans (TcpLayerStepClock.stepped_clock s now), hs2_da, ho_eq, hr, ?_⟩
  show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [hcl, bind_ok]
  simp only [uncurry_apply_pair, hs2_owed, hs2_start, (owedLaw laws).as_ref, bind_ok, ho, hr]
  rfl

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
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, hprep⟩ := prepare_owed_reset_spec mem now hRel hpos hno_block
  exact ⟨_, _, hprep⟩

/-- Two reads of the owed queue's head agree when the queue and its start agree. -/
private theorem owed_head_congr {a b : Slice Owed} {i j : Usize} (hab : a = b) (hij : i = j)
    (p : i.val < a.val.length) (q : j.val < b.val.length) :
    a.val[i.val]'p = b.val[j.val]'q := by
  subst hab; subst hij; rfl

open TcpLayerTopTimersReset (owedHdrLen) in
private theorem prepare_reset_continuations
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (prepared : s.prepared = .Reset) (positive : 0 < s.owed_len.val)
    (deferral : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (head : Owed) (headEq : ((owedLaw laws).view s.owed).val[s.owed_start.val]'rel.clock_inv.owed_start_lt = head)
    (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (send : send_of_owed head (owedHdrLen head) = ok request) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    (owedHdrLen head).val ≤ TcpProtoSpec.maxIpPayload ∧
        (∀ out : Slice U8, out.length = (owedHdrLen head).val →
          ∃ s'' out' es', m.LayerInst.emit s now out = ok (s'', out') ∧ out'.length = (owedHdrLen head).val ∧
            Rel s'' (l ++ es') (h ++ [.down (.unit request out'.val)]) ∧
            r.At (r.clock l now) es' ∧
            OnTime r l es' (r.clock l now) (r.clock l now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s now f = ok s'' ∧
          Rel s'' (l ++ es') (h ++ [.down (.request request), .unsent f]) ∧
          r.At (r.clock l now) es' ∧
          OnTime r l es' (r.clock l now) (r.clock l now)) ∧
        (∃ s'' es', m.LayerInst.deferred s now = ok s'' ∧
          Rel s'' (l ++ es') h ∧
          r.At (r.clock l now) es' ∧
          OnTime r l es' (r.clock l now) (r.clock l now)) := by
  intro m r Rel
  have fixedLen : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    rfl
  have lenValue : (owedHdrLen head).val = if head.ts_present then 32 else 20 := by
    cases stamp : head.ts_present <;> simp [owedHdrLen, stamp, fixedLen]
  have sendHead : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'rel.clock_inv.owed_start_lt)
      (owedHdrLen (((owedLaw laws).view s.owed).val[s.owed_start.val]'rel.clock_inv.owed_start_lt)) =
      ok request := by
    rw [headEq]
    exact send
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lenValue]
    unfold TcpProtoSpec.maxIpPayload
    split <;> omega
  · intro out size
    have sizeHead : out.length =
        if (((owedLaw laws).view s.owed).val[s.owed_start.val]'rel.clock_inv.owed_start_lt).ts_present
        then 32 else 20 := by
      rw [headEq, ← lenValue]
      exact size
    obtain ⟨after, bytes, events, run, length, kept, timed, onTime⟩ :=
      TcpLayerTopTimersReset.emit_reset_rel now request out rel prepared positive sendHead sizeHead
    rw [headEq, ← lenValue] at length
    exact ⟨after, bytes, events, run, length, kept, timed, onTime⟩
  · intro refusal
    exact TcpLayerTopTimersReset.unsent_reset_rel now request refusal rel prepared positive sendHead
  · exact TcpLayerTopTimersReset.deferred_reset_rel now rel prepared positive deferral

/-- The `prepare_step` field of `TcpLayerTopAssembly.Phase4Timers` on the queued-reset branch
(`prepare_owed_reset_spec`): `prepare` answers the owed head's header, keeps `TcpTopRel` with the
clock step's events, and its `emit`, `unsent` and `deferred` keep it too
(`TcpLayerTopTimersReset.emit_reset_rel`, `unsent_reset_rel`, `deferred_reset_rel`). -/
theorem prepare_owed_reset_step
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (hno_block : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧ o.isSome = true ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))) := by
  intro m r Rel
  obtain ⟨s2, o, rq, hs2_or, hs2_owed, hs2_start, hs2_len, hs2_clk, hs2_da, ho_eq, hrq, hprep⟩ :=
    prepare_owed_reset_spec mem now hRel hpos hno_block
  obtain ⟨hRel1, hAt1, hOn1⟩ :=
    TcpLayerTopTimersReset.step_clock_rel (mem := mem) (laws := laws) (config := config) (key := key)
      now hRel
  set es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [] with hes
  have hRel2 : TcpTopRel mem laws config key s2 (l ++ es) h := by
    rcases hs2_or with rfl | hcl
    · exact hRel1
    · obtain ⟨s', hcl', hR'⟩ := TcpLayerTopTimersDeferred.clear_deferred_keeps (mem := mem) hRel1
      rw [hcl] at hcl'
      obtain rfl := ok_inj hcl'
      exact hR'
  let s3 : Tcp M Bf Rn Rw Ow := { s2 with prepared := Prepared.Reset }
  have hRel3 : TcpTopRel mem laws config key s3 (l ++ es) h := by
    obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel2.witness
    exact { kept := hRel2.kept
            clock_inv := { hRel2.clock_inv with }
            host_queue := { hRel2.host_queue with }
            witness := ⟨cs, hR, { hRows with }, { hnb with }, { hdue with }⟩
            no_wire_close := hRel2.no_wire_close
            no_rtt_cleared := hRel2.no_rtt_cleared
            open_first := hRel2.open_first }
  have hpos3 : 0 < s3.owed_len.val := by
    change 0 < s2.owed_len.val; rw [hs2_len]; exact hpos
  have hhead : ((owedLaw laws).view s3.owed).val[s3.owed_start.val]'hRel3.clock_inv.owed_start_lt = o := by
    rw [ho_eq]
    exact owed_head_congr (congrArg (owedLaw laws).view hs2_owed) hs2_start _ _
  have hdef_at3 : s3.deferred_mask ≠ 0#u8 → s3.deferred_at = effNow s3 now := by
    intro hne
    have hda : s2.deferred_at = effNow s now := hs2_da hne
    have heff : effNow s3 now = effNow s now := by
      have hclk3 : s3.clock = effNow s now := hs2_clk
      have hv := TcpLayerStepClock.effNow_val s now
      have hng : ¬ (TcpLayerStepClock.clockAt now > s3.clock) := by
        intro hgt
        have hgt' : s3.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
        rw [hclk3, TcpLayerStepClock.clockAt_val] at hgt'
        omega
      have hself : effNow s3 now = s3.clock := by
        unfold effNow
        simp only [hng, ↓reduceIte]
      rw [hself, hclk3]
    rw [heff]; exact hda
  refine ⟨_, s3, es, hprep, rfl, hRel3, hAt1, ?_, fun hnone => nomatch hnone⟩
  intro hd hhd
  obtain rfl := Option.some.inj hhd
  obtain ⟨limit, emit, unsent, deferred⟩ := prepare_reset_continuations mem now hRel3 rfl
    hpos3 hdef_at3 o hhead rq hrq
  exact ⟨limit, trivial, hOn1, emit, unsent, deferred⟩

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
    have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
    have h0 := choose_len_none_owed_zero mem laws.rows s s' now count hcnt hcl
    have hv : s.owed_len.val = 0 := congrArg UScalar.val h0
    omega

private theorem obs_replace_rows_trans {a b c : Tcp M Bf Rn Rw Ow}
    (first : TcpObsEq mem a b) (second : TcpObsEq mem b c) : TcpObsEq mem a c := by
  refine ⟨?_, first.2.1.trans second.2.1, fun j => (first.2.2 j).trans (second.2.2 j)⟩
  have step := congrArg (fun t : Tcp M Bf Rn Rw Ow =>
    ({ t with rows := c.rows } : Tcp M Bf Rn Rw Ow)) first.1
  change { a with rows := c.rows } = { b with rows := c.rows } at step
  exact step.trans second.1

private theorem same_row_writeback_obs (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (write : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back)) :
    TcpObsEq mem { s with rows := back (some row) } s := by
  obtain ⟨sameCount, sameRead⟩ := laws.rows.2.1 s.rows i row back write row
  refine ⟨rfl, sameCount, fun j => ?_⟩
  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
  rw [sameRead]
  split
  · rename_i same
    rw [same, read]
  · rfl

/-- A pending row reset with queue space is selected by the native offer.
The initial row writeback preserves the observations used by the host relation. -/
theorem offer_pending_reset_rel
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (i : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sequence : U32) (tos : U8) (hop : Option U8)
    (present : Bool) (value echo : U32)
    (rel : TcpTopRel mem laws config key s l h) (slot : SlotSome mem s i row)
    (future : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake)
    (owes : row.owes = true) (reset : row.reset = .Owed ends sequence tos hop present value echo)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    ∃ len after es, Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) ∧
      after.prepared = .Reset ∧ 0 < after.owed_len.val ∧ after.clock = effNow s now ∧
      after.deferred_mask = s.deferred_mask ∧ after.deferred_at = s.deferred_at ∧
      TcpTopRel mem laws config key after (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) ∧
      ∃ head, Slice.index_usize ((owedLaw laws).view after.owed) after.owed_start = ok head ∧
        len = TcpLayerTopTimersReset.owedHdrLen head := by
  obtain ⟨count, counted, bound, read⟩ := slot
  obtain ⟨found, back, actualRead, write⟩ := laws.rows.1 s.rows i
  rw [read] at actualRead
  obtain rfl := ok_inj actualRead
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  have observed := same_row_writeback_obs mem laws read write
  have writtenSlot : SlotSome mem written i row :=
    ⟨count, observed.2.1.trans counted, bound, (observed.2.2 i).trans read⟩
  obtain ⟨after, es, run, prepared, positive, clock, mask, atTime, afterRel, atEvents, onTime, headRead⟩ :=
    TcpLayerTopTimersReset.offer_reset_rel now i row ends sequence tos hop present value echo
      (TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq observed rel) writtenSlot reset room
  have offered : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = Tcp.offer_reset mem written i (TcpLayerStepClock.clockAt now) := by
    rw [TcpLayerTopTimersProgress.offer_of_not_due mem now write future]
    unfold TcpLayerTopTimersProgress.offerTail
    simp only [owes, reset, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
    have restored : ({ row with owes := true, reset := .Owed ends sequence tos hop present value echo } :
        conn.Conn Bf Rn) = row := by rw [← reset, ← owes]
    rw [restored]
  exact ⟨_, after, es, offered.trans run, prepared, positive, clock, mask, atTime, afterRel, atEvents,
    onTime, _, headRead, rfl⟩

#print axioms offer_pending_reset_rel

/-- At the current clock, an offer from a deferred due row owing no output
does not change the row table observations or the host fields. -/
theorem offer_deferred_due_quiet
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64)
    (row : conn.Conn Bf Rn)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (sameClock : effNow s now = s.clock)
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true)
    (deferred : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (quiet : row.owes = false) :
    ∃ after, Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (none, after) ∧ TcpObsEq mem after s := by
  have borrow {current : Tcp M Bf Rn Rw Ow}
      (present : mem.fictionet_corelayerRowsSelf_RowsConnInst.row current.rows i = ok (some row)) :
      ∃ back, mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut current.rows i =
        ok (some row, back) := by
    obtain ⟨found, back, actual, write⟩ := laws.rows.1 current.rows i
    rw [present] at actual
    obtain rfl := ok_inj actual
    exact ⟨back, write⟩
  obtain ⟨firstBack, firstWrite⟩ := borrow read
  have firstObs := same_row_writeback_obs mem laws read firstWrite
  have firstRead := (firstObs.2.2 i).trans read
  obtain ⟨tickBack, tickWrite⟩ := borrow firstRead
  have tickObs := same_row_writeback_obs mem laws firstRead tickWrite
  have tickRead := (tickObs.2.2 i).trans firstRead
  obtain ⟨planBack, planWrite⟩ := borrow tickRead
  have planObs := same_row_writeback_obs mem laws tickRead planWrite
  refine ⟨_, ?_, obs_replace_rows_trans mem planObs (obs_replace_rows_trans mem tickObs firstObs)⟩
  rw [TcpLayerTopTimersProgress.offer_of_active_wake mem now firstWrite due.1 due.2,
    TcpLayerTopTimersProgress.offer_after_tick_of_deferred_row mem tickWrite deferred planWrite, sameClock]
  simp only [TcpLayerTopTimersProgress.offerTail, quiet, Bool.false_eq_true, ↓reduceIte]

#print axioms offer_deferred_due_quiet

private theorem offer_reset_full_spec (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed)) :
    Tcp.offer_reset mem s i (TcpLayerStepClock.clockAt now) = ok (none, s) := by
  unfold Tcp.offer_reset
  rw [(owedLaw laws).as_ref, bind_ok]
  have enough : s.owed_len ≥ Slice.len ((owedLaw laws).view s.owed) := by
    rw [full]
  simp only [enough, ↓reduceIte]

/-- The native tail preserves the host history for a quiet row, or
records its reset when the queue has space. This applies to the row
written by a due tick as well as to a row that was already quiet. -/
theorem offer_tail_reset_or_quiet_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h) (slot : SlotSome mem s i row)
    (writer : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (quiet : row.owes = false ∨ row.reset ≠ .None) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
      TcpTopRel mem laws config key after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨count, counted, inside, read⟩ := slot
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  have observed := same_row_writeback_obs mem laws read writer
  have kept := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq observed rel
  have emptySuffix
      (run : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (none, written)) :
      ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
        TcpTopRel mem laws config key after (l ++ es) h ∧ r.At (r.clock l now) es ∧
        OnTime r l es (r.clock l now) (r.clock l now) := by
    refine ⟨none, written, [], run, by simpa only [List.append_nil] using kept, ?_, ?_⟩
    · intro e member
      exact (List.not_mem_nil member).elim
    · intro recoverable
      simpa only [List.append_nil] using recoverable
  cases owes : row.owes with
  | false =>
    apply emptySuffix
    simp only [TcpLayerTopTimersProgress.offerTail, owes, Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    have reset := quiet.resolve_left (by simp [owes])
    cases shape : row.reset with
    | None => exact (reset shape).elim
    | Owed ends sequence tos hop present value echo =>
      have native : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
          Tcp.offer_reset mem written i (TcpLayerStepClock.clockAt now) := by
        unfold TcpLayerTopTimersProgress.offerTail
        simp only [owes, shape, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
        have restored : ({ row with owes := true, reset := .Owed ends sequence tos hop present value echo } :
            conn.Conn Bf Rn) = row := by rw [← shape, ← owes]
        rw [restored]
      by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
      · have presentSlot : SlotSome mem written i row :=
          ⟨count, observed.2.1.trans counted, inside, (observed.2.2 i).trans read⟩
        obtain ⟨after, events, run, _, _, _, _, _, related, atNow, timely, _⟩ :=
          TcpLayerTopTimersReset.offer_reset_rel now i row ends sequence tos hop present value echo
            kept presentSlot shape room
        exact ⟨some _, after, events, native.trans run, related, atNow, timely⟩
      · have capacity := rel.clock_inv.owed_len_le
        have full : written.owed_len = Slice.len ((owedLaw laws).view written.owed) := by
          apply UScalar.eq_of_val_eq
          rw [Slice.len_val]
          change s.owed_len.val = ((owedLaw laws).view s.owed).length
          omega
        exact emptySuffix (native.trans (offer_reset_full_spec mem laws written i now full))

#print axioms offer_tail_reset_or_quiet_records

/-- A quiet offer keeps the same rows, including a deferred due row at the
current clock and a row-local reset blocked by the full host queue. -/
private theorem offer_quiet_full_spec (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (effNow s now = s.clock ∧ row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    ∃ after, Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (none, after) ∧ TcpObsEq mem after s := by
  obtain ⟨o, back, read, write⟩ := laws.rows.1 s.rows i
  cases o with
  | none =>
    refine ⟨s, ?_, TcpObsEq.refl mem s⟩
    unfold Tcp.offer
    simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
    rw [write, bind_ok, uncurry_apply_pair, laws.rows.2.2.2 s.rows i back write]
  | some row =>
    rcases quiet row read with ⟨wake, owed⟩ | ⟨clock, due, finite, deferred, noOutput⟩
    · let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
      refine ⟨after, ?_, same_row_writeback_obs mem laws read write⟩
      rw [TcpLayerTopTimersProgress.offer_of_not_due mem now write
        (fun finite => Nat.lt_of_not_ge fun reached => wake ⟨reached, finite⟩)]
      unfold TcpLayerTopTimersProgress.offerTail
      cases owes : row.owes
      · simp only [owes, Bool.false_eq_true, ↓reduceIte, after]
      · have reset := owed.resolve_left (by simp [owes])
        cases shape : row.reset with
        | None => exact (reset shape).elim
        | Owed ends sequence tos hop present value echo =>
          simp only [owes, shape, ↓reduceIte, bind_ok, uncurry_apply_pair,
            Bool.false_eq_true]
          have eta : ({ row with
              owes := true
              reset := .Owed ends sequence tos hop present value echo } :
              conn.Conn Bf Rn) = row := by rw [← shape, ← owes]
          rw [eta]
          exact offer_reset_full_spec mem laws after i now full
    · exact offer_deferred_due_quiet mem laws s i now row read clock ⟨due, finite⟩ deferred noOutput

/-- Both scans visit the same slots until an offer succeeds or the table
is exhausted. The ordinary scan keeps a reset selection, while the cold
scan returns only row selections and leaves the owed reset to its caller. -/
theorem choose_len_loop_and_rows_cold_of_offer
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (Admits : Option (Usize × Usize) → Prop)
    (ready : Ready none s) (noSelection : Admits none)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i now = ok (offered, next) ∧ Ready offered next ∧
        ∀ len row, offered = some len → next.prepared = .Row row → Admits (some (row, len))) :
    ∃ length choice after,
      Tcp.choose_len_loop0 mem s now count (if s.turn < count then s.turn else 0#usize) 0#usize =
        ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Tcp.choose_rows_cold mem s now = ok (choice, after) ∧ Ready length after ∧ Admits choice := by
  have loop (fuel : Nat) :
      ∀ (current : Tcp M Bf Rn Rw Ow) (i seen : Usize),
        Ready none current → count.val - seen.val ≤ fuel →
        (seen < count → i < count) →
        ∃ length choice after,
          Tcp.choose_len_loop0 mem current now count i seen =
            ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
          Tcp.choose_rows_cold_loop mem current now count i seen = ok (choice, after) ∧
          Ready length after ∧ Admits choice := by
    induction fuel with
    | zero =>
      intro current i seen sound bound _
      have done : ¬ (seen < count) := fun inside => by
        change seen.val < count.val at inside
        omega
      exact ⟨none, none, current,
        by rw [Tcp.choose_len_loop0]; simp only [done, ↓reduceIte, Option.isSome_none, Bool.false_eq_true],
        by rw [Tcp.choose_rows_cold_loop]; simp only [done, ↓reduceIte], sound, noSelection⟩
    | succ fuel ih =>
      intro current i seen sound bound index
      by_cases inside : seen < count
      · obtain ⟨offered, middle, read, middleReady, allowed⟩ := offer current i sound (index inside)
        rw [Tcp.choose_len_loop0, Tcp.choose_rows_cold_loop]
        simp only [inside, ↓reduceIte, read, bind_ok, uncurry_apply_pair]
        cases offered with
        | some len =>
          cases prepared : middle.prepared with
          | Nothing => exact ⟨some len, none, middle, rfl, rfl, middleReady, noSelection⟩
          | Reset => exact ⟨some len, none, middle, rfl, rfl, middleReady, noSelection⟩
          | Row row => exact ⟨some len, some (row, len), middle, rfl, rfl, middleReady, allowed len row rfl prepared⟩
        | none =>
          have hSeen : seen.val + (1#usize).val ≤ Usize.max := by scalar_tac
          have iInside := index inside
          have hIndex : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨nextSeen, stepSeen, nextSeenVal⟩ := ok_of_spec
            (Usize.add_spec (x := seen) (y := 1#usize) hSeen)
          obtain ⟨nextIndex, stepIndex, nextIndexVal⟩ := ok_of_spec
            (Usize.add_spec (x := i) (y := 1#usize) hIndex)
          have seenInside : seen.val < count.val := inside
          have indexInside : i.val < count.val := iInside
          have less : count.val - nextSeen.val ≤ fuel := by
            change nextSeen.val = seen.val + 1 at nextSeenVal
            omega
          let next := if nextIndex = count then 0#usize else nextIndex
          have nextInside : nextSeen < count → next < count := by
            intro _
            change next.val < count.val
            change nextIndex.val = i.val + 1 at nextIndexVal
            unfold next
            split
            · change 0 < count.val
              omega
            · rename_i different
              have vals : nextIndex.val ≠ count.val := fun eq => different (UScalar.eq_of_val_eq eq)
              omega
          obtain ⟨length, choice, after, warm, cold, kept, admissible⟩ :=
            ih middle next nextSeen middleReady less nextInside
          refine ⟨length, choice, after, ?_, ?_, kept, admissible⟩
          · simp only [stepSeen, stepIndex, bind_ok]
            unfold next at warm
            split <;> rename_i wrapped <;> simpa only [wrapped, ↓reduceIte] using warm
          · simp only [stepSeen, stepIndex, bind_ok]
            unfold next at cold
            split <;> rename_i wrapped <;> simpa only [wrapped, ↓reduceIte] using cold
      · exact ⟨none, none, current,
          by rw [Tcp.choose_len_loop0]; simp only [inside, ↓reduceIte, Option.isSome_none, Bool.false_eq_true],
          by rw [Tcp.choose_rows_cold_loop]; simp only [inside, ↓reduceIte],
          sound, noSelection⟩
  let first := if s.turn < count then s.turn else 0#usize
  have firstInside : (0#usize : Usize) < count → first < count := by
    intro nonempty
    unfold first
    split
    · assumption
    · exact nonempty
  obtain ⟨length, choice, after, warm, run, kept, admitted⟩ :=
    loop count.val s first 0#usize ready (by omega) firstInside
  refine ⟨length, choice, after, warm, ?_, kept, admitted⟩
  unfold Tcp.choose_rows_cold
  rw [counted, bind_ok]
  unfold first at run
  split <;> rename_i turn <;> simpa only [bind_ok, turn, ↓reduceIte] using run

#print axioms choose_len_loop_and_rows_cold_of_offer

/-- Complete the native cold scan from a verified offer at each visited slot. -/
theorem choose_rows_cold_of_offer
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (Ready : Tcp M Bf Rn Rw Ow → Prop) (Admits : Option (Usize × Usize) → Prop)
    (ready : Ready s) (noSelection : Admits none)
    (offer : ∀ current i, Ready current → i < count →
      ∃ offered next, Tcp.offer mem current i now = ok (offered, next) ∧ Ready next ∧
        ∀ len row, offered = some len → next.prepared = .Row row → Admits (some (row, len))) :
    ∃ choice after, Tcp.choose_rows_cold mem s now = ok (choice, after) ∧ Ready after ∧ Admits choice := by
  obtain ⟨_, choice, after, _, run, kept, admitted⟩ :=
    choose_len_loop_and_rows_cold_of_offer mem s now count counted (fun _ state => Ready state) Admits ready noSelection offer
  exact ⟨choice, after, run, kept, admitted⟩

#print axioms choose_rows_cold_of_offer

/-- A successful first offer ends the ordinary scan without visiting another slot. -/
theorem choose_len_of_first_row_offer
    {s after : Tcp M Bf Rn Rw Ow} {now : U64} {i count len : Usize}
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (nonempty : (0#usize : Usize) < count)
    (first : i = if s.turn < count then s.turn else 0#usize)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (offered : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after)) :
    Tcp.choose_len mem s now = ok (some len, after) := by
  have start : (if s.turn < count then ok s.turn else ok 0#usize) = ok i := by
    rw [first]
    split <;> rfl
  unfold Tcp.choose_len
  rw [TcpLayerStepClock.clock_at_eq, bind_ok]
  simp only [empty, clear, lt_irrefl, decide_false, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, counted, bind_ok, start]
  rw [Tcp.choose_len_loop1]
  simp only [nonempty, ↓reduceIte, offered, bind_ok, uncurry_apply_pair]

#print axioms choose_len_of_first_row_offer

/-- With no queued output and no deferrals, successful offers at every
visited slot complete the ordinary length selection. -/
theorem choose_len_of_row_offers_when_empty
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : Ready none s)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (offered, next) ∧ Ready offered next) :
    ∃ length after, Tcp.choose_len mem s now =
      ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Ready length after := by
  obtain ⟨length, _, after, warm, _, kept, _⟩ :=
    choose_len_loop_and_rows_cold_of_offer mem s (TcpLayerStepClock.clockAt now) count counted Ready (fun _ => True)
      ready trivial (by
        intro current i sound bound
        obtain ⟨length, next, actual, nextReady⟩ := offer current i sound bound
        exact ⟨length, next, actual, nextReady, fun _ _ _ _ => trivial⟩)
  refine ⟨length, after, ?_, kept⟩
  have start : (if s.turn < count then ok s.turn else ok 0#usize) =
      ok (if s.turn < count then s.turn else 0#usize) := by
    split <;> rfl
  unfold Tcp.choose_len
  rw [TcpLayerStepClock.clock_at_eq, bind_ok]
  simp only [empty, clear, lt_irrefl, decide_false, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, counted, bind_ok, start]
  rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0]
  exact warm

#print axioms choose_len_of_row_offers_when_empty

/-- An empty owed queue reaches the ordinary row scan after the actual
clock step and deferred-row clear, if any. -/
theorem choose_len_of_row_offers_empty_queue
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : Ready none s)
    (clockedReady : Ready none (TcpLayerStepClock.stepped s now))
    (clearedReady : ∀ next, Tcp.clear_deferred mem (TcpLayerStepClock.stepped s now) = ok next →
      Ready none next)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (offered, next) ∧ Ready offered next) :
    ∃ length after, Tcp.choose_len mem s now =
      ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Ready length after := by
  by_cases mask : s.deferred_mask = 0#u8
  · exact choose_len_of_row_offers_when_empty mem s now count counted empty mask Ready ready offer
  let clocked := TcpLayerStepClock.stepped s now
  have clockedEq : clocked = { s with clock := effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped effNow
    split <;> rfl
  have clockedMask : (clocked.deferred_mask != 0#u8) = true := by
    rw [clockedEq]
    exact bne_iff_ne.mpr mask
  have clockedEmpty : clocked.owed_len = 0#usize := by rw [clockedEq]; exact empty
  have clockedCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count clocked.rows = ok count := by
    rw [clockedEq]
    exact counted
  have startup :
      ∃ next, Tcp.maybe_clear_deferred mem clocked (effNow s now) = ok next ∧
        next.owed_len = 0#usize ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count next.rows = ok count ∧ Ready none next := by
    unfold Tcp.maybe_clear_deferred
    by_cases same : clocked.deferred_at = effNow s now
    · refine ⟨clocked, ?_, clockedEmpty, clockedCount, clockedReady⟩
      simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨table, cleared, sameCount, _⟩ :=
        clear_deferred_spec mem laws.rows clocked (fun _ => ⟨count, clockedCount⟩)
      refine ⟨TcpLayerTopTimersDeferred.cleared clocked table, ?_, clockedEmpty,
        sameCount.trans clockedCount, clearedReady _ cleared⟩
      have different : (clocked.deferred_at != effNow s now) = true := bne_iff_ne.mpr same
      simp only [different, ↓reduceIte, cleared]
  obtain ⟨start, started, startEmpty, startCount, startReady⟩ := startup
  obtain ⟨length, _, after, warm, _, kept, _⟩ :=
    choose_len_loop_and_rows_cold_of_offer mem start (TcpLayerStepClock.clockAt now) count startCount Ready
      (fun _ => True)
      startReady trivial (by
        intro current i sound bound
        obtain ⟨length, next, actual, nextReady⟩ := offer current i sound bound
        exact ⟨length, next, actual, nextReady, fun _ _ _ _ => trivial⟩)
  refine ⟨length, after, ?_, kept⟩
  have skipQueue : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true := by
    simp only [empty, lt_irrefl, decide_false, Bool.false_or, bne_iff_ne.mpr mask]
  have first : (if start.turn < count then ok start.turn else ok 0#usize) =
      ok (if start.turn < count then start.turn else 0#usize) := by
    split <;> rfl
  dsimp only [clocked] at clockedMask started
  unfold Tcp.choose_len
  rw [TcpLayerStepClock.clock_at_eq, bind_ok]
  simp only [skipQueue, ↓reduceIte, TcpLayerStepClock.step_clock_clockAt, bind_ok, uncurry_apply_pair, clockedMask, started,
    startEmpty, lt_irrefl, startCount, first]
  exact warm

#print axioms choose_len_of_row_offers_empty_queue

/-- The cold fallback scan completes without changing observed rows when
every slot is quiet and all its pending resets are blocked by the full queue. -/
theorem choose_rows_cold_quiet_full_spec (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (effNow s now = s.clock ∧ row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    ∃ after, Tcp.choose_rows_cold mem s (TcpLayerStepClock.clockAt now) = ok (none, after) ∧ TcpObsEq mem after s := by
  obtain ⟨choice, after, run, obs, noChoice⟩ :=
    choose_rows_cold_of_offer mem s (TcpLayerStepClock.clockAt now) count counted
    (fun current => TcpObsEq mem current s) (fun choice => choice = none) (TcpObsEq.refl mem s) rfl (by
      intro current i obs _
      have sameClock := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.clock) obs.1
      change current.clock = s.clock at sameClock
      have sameOwed := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.owed) obs.1
      change current.owed = s.owed at sameOwed
      have sameLen := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.owed_len) obs.1
      change current.owed_len = s.owed_len at sameLen
      have sameEff : effNow current now = effNow s now := by
        unfold effNow
        rw [sameClock]
      obtain ⟨middle, offered, step⟩ :=
        offer_quiet_full_spec mem laws current i now (by rw [sameOwed, sameLen]; exact full)
          (fun row read => by rw [sameEff, sameClock]; exact quiet i row ((obs.2.2 i).symm.trans read))
      exact ⟨none, middle, offered, obs_replace_rows_trans mem step obs, fun _ _ impossible => by cases impossible⟩)
  subst choice
  exact ⟨after, run, obs⟩

#print axioms choose_rows_cold_quiet_full_spec

/-- The public header reads the actual chosen row and its selected output. -/
theorem prepare_selected_row
    {s chosen : Tcp M Bf Rn Rw Ow} {now : U64} {len i : Usize} {row : conn.Conn Bf Rn}
    (choice : Tcp.choose_len mem s now = ok (some len, chosen))
    (slot : chosen.prepared = .Row i)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row chosen.rows i = ok (some row)) :
    ∃ hd, (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen) ∧ hd.len = len := by
  obtain ⟨tos, ipFields⟩ : ∃ tos, tx_ip_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row chosen.built.plan = ok (tos, row.hop_limit) := by
    unfold tx_ip_fields conn.Conn.tx_tos
    cases mode : row.incarnation.agreed.ecn with
    | Off => simp only [bind_ok, mode, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    | On =>
      simp only [mode, lift, bind_ok, ↓reduceIte]
      split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
  let cold := (row.cold_mask &&& conn.COLD_TX) != 0#u8
  let requestTos := if cold then tos else 0#u8
  let requestHop := if cold then row.hop_limit else none
  obtain ⟨payload, length⟩ := TcpLayerHost.length_ok len
  obtain ⟨request, send⟩ :
      ∃ request, send_of_with row.ends.network len requestTos requestHop = ok request := by
    unfold send_of_with
    cases row.ends.network <;>
      (simp only [TcpLayerTopTimersEmitRow.addresses_of_spec, bind_ok, length]
       exact ⟨_, rfl⟩)
  have same : ({ chosen with prepared := .Row i } : Tcp M Bf Rn Rw Ow) = chosen := by
    rw [← slot]
  refine ⟨{ len := len, requested := request, least := 0#usize }, ?_, rfl⟩
  show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [choice, bind_ok]
  simp only [uncurry_apply_pair, slot, read, bind_ok, lift]
  by_cases active : cold = true
  · have active' : ((row.cold_mask &&& conn.COLD_TX) != 0#u8) = true := active
    have actual : send_of_with row.ends.network len tos row.hop_limit = ok request :=
      by simpa only [requestTos, requestHop, active, ↓reduceIte] using send
    simp only [active', ↓reduceIte, ipFields, bind_ok, uncurry_apply_pair, actual]
    rw [same]
  · have inactive : ((row.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
      Bool.eq_false_iff.mpr active
    have actual : send_of_with row.ends.network len 0#u8 none = ok request :=
      by simpa only [requestTos, requestHop, cold, inactive, Bool.false_eq_true, ↓reduceIte] using send
    simp only [inactive, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, actual]
    rw [same]

#print axioms prepare_selected_row

/-- A concrete length selection is enough to produce the public header.
The real selection identifies either the owed-queue head or an occupied
row, and the corresponding header read completes in both cases. -/
theorem prepare_some_of_choose_len
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s chosen : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (len : Usize) (rel : TcpTopRel mem laws config key s l h)
    (choice : Tcp.choose_len mem s now = ok (some len, chosen)) :
    ∃ hd, (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen) ∧ hd.len = len := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  obtain ⟨_, _, selected, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows
    s chosen now (some len) count counted rel.clock_inv.clock_lt_far choice
  have oweQueue : TcpLayerQueue.HostOk (owedLaw laws) chosen :=
    TcpLayerQueue.choose_len_queue (owedLaw laws) s now (some len) chosen
      ⟨rel.clock_inv.owed_start_lt, rel.clock_inv.owed_len_le⟩ choice
  rcases selected len rfl with reset | ⟨i, row, slot, read⟩
  · obtain ⟨head, atHead, _⟩ := ok_of_spec
      (Slice.index_usize_spec ((owedLaw laws).view chosen.owed) chosen.owed_start oweQueue.1)
    obtain ⟨request, send⟩ := TcpLayerHost.send_of_owed_ok head len
    refine ⟨{ len := len, requested := request, least := 0#usize }, ?_, rfl⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [choice, bind_ok]
    simp only [uncurry_apply_pair, reset, (owedLaw laws).as_ref, bind_ok, atHead, send]
  · exact prepare_selected_row mem choice slot read

#print axioms prepare_some_of_choose_len

/-- A fresh output selected by the first native offer supplies the actual prepare header and preserves its event suffix. -/
theorem prepare_first_fresh_offer
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key s l h)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (first : i = if s.turn < count then s.turn else 0#usize)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (plan : output.Plan) (planned : TcpLayerTopTimersWake.planOf mem row = ok (.Segment plan))
    (noRestart : TcpLayerTopTimersProgress.NoIdlePlanRestart mem row (effNow s now) plan)
    (fresh : plan.seq < row.send.max →
      ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false)
    (built : output.Built) (len : Usize)
    (encoded : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := effNow s now } plan = ok (some built))
    (length : output.Built.length built = ok len) :
    let r := tcpHostForm config.receive_bytes key
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let nextRow : conn.Conn Bf Rn := { row with now := effNow s now }
    let after : Tcp M Bf Rn Rw Ow := { s with
      rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
    ∃ hd, (tcpTakes mem).LayerInst.prepare s now = ok (some hd, after) ∧ hd.len = len ∧
      TcpTopRel mem laws config key after (l ++ es) h ∧ SlotSome mem after i nextRow ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r es nextRow after
  obtain ⟨offered, kept, nextSlot, atEvents, timed⟩ :=
    TcpLayerTopTimersProgress.offer_fresh_records mem now relation slot mutable notDue owes noReset
      seated plan planned noRestart fresh built len encoded length
  obtain ⟨size, observed, inside, _⟩ := slot
  have sameCount := TcpLayerScoreboard.ok_inj (observed.symm.trans counted)
  subst size
  have nonempty : (0#usize : Usize) < count := Nat.lt_of_le_of_lt (Nat.zero_le i.val) inside
  have selected := choose_len_of_first_row_offer mem counted nonempty first empty clear offered
  have readBack : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows i = ok (some nextRow) := by
    obtain ⟨_, _, _, read⟩ := nextSlot
    exact read
  obtain ⟨hd, run, size⟩ := prepare_selected_row mem selected rfl readBack
  exact ⟨hd, run, size, kept, nextSlot, atEvents, timed⟩

#print axioms prepare_first_fresh_offer

/-- Successful row offers complete public prepare with an empty reset
queue after any deferred-row clear. When no offer is selected, prepare clears the
prepared slot and returns no header. -/
theorem prepare_of_row_offers_when_empty
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : Ready none s)
    (clockedReady : Ready none (TcpLayerStepClock.stepped s now))
    (clearedReady : ∀ next, Tcp.clear_deferred mem (TcpLayerStepClock.stepped s now) = ok next →
      Ready none next)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (offered, next) ∧ Ready offered next) :
    ∃ header after, (tcpTakes mem).LayerInst.prepare s now =
      ok (header, if header.isSome then after else { after with prepared := .Nothing }) ∧
      Ready (header.map (fun hd => hd.len)) after := by
  obtain ⟨length, after, chosen, kept⟩ :=
    choose_len_of_row_offers_empty_queue mem laws s now count counted empty Ready ready
      clockedReady clearedReady offer
  cases length with
  | none =>
    refine ⟨none, after, ?_, kept⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [chosen, bind_ok]
    rfl
  | some len =>
    obtain ⟨header, prepared, size⟩ := prepare_some_of_choose_len mem now len rel chosen
    refine ⟨some header, after, prepared, ?_⟩
    simpa only [Option.map_some, size] using kept

#print axioms prepare_of_row_offers_when_empty

/-- The native empty-queue scan carries the actual host log up to its first
selection or to exhaustion, forwarding `priorAt : r.At (r.clock l now) prior` to
each slot offer callback. The selected length keeps the evidence for completing
the corresponding output continuation. -/
theorem prepare_records_of_empty_queue_offers_at_prior
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Selected : Usize → Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Prop)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopRel mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
        ∀ len, length = some len → Selected len next ((l ++ prior) ++ events)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, m.LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) ∧
      ∀ hd, header = some hd → Selected hd.len after (l ++ events) := by
  intro m r
  let time := r.clock l now
  let Ready (length : Option Usize) (state : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopRel mem laws config key state (l ++ events) h ∧
      r.At time events ∧ OnTime r l events time time ∧
      ∀ len, length = some len → Selected len state (l ++ events)
  have initial : Ready none s := by
    refine ⟨[], by simpa only [List.append_nil] using rel, ?_, ?_, fun _ impossible => nomatch impossible⟩
    · intro _ member
      cases member
    · intro recoverable
      simpa only [List.append_nil] using recoverable
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨clockRel, clockAt, clockOnTime⟩ := TcpLayerTopTimersReset.step_clock_rel now rel
  have clocked : Ready none (TcpLayerStepClock.stepped s now) :=
    ⟨clockEvents, clockRel, clockAt, clockOnTime, fun _ impossible => nomatch impossible⟩
  have cleared (next : Tcp M Bf Rn Rw Ow)
      (run : Tcp.clear_deferred mem (TcpLayerStepClock.stepped s now) = ok next) :
      Ready none next := by
    obtain ⟨cleared, actual, kept⟩ := TcpLayerTopTimersDeferred.clear_deferred_keeps (mem := mem) clockRel
    have same := ok_inj (actual.symm.trans run)
    subst next
    exact ⟨clockEvents, kept, clockAt, clockOnTime, fun _ impossible => nomatch impossible⟩
  have advance (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (ready : Ready none current) (inside : i < count) :
      ∃ length next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧ Ready length next := by
    obtain ⟨prior, priorRel, priorAt, priorOnTime, _⟩ := ready
    obtain ⟨length, next, events, run, kept, timed, onTime, selected⟩ :=
      offer current prior i priorRel priorAt inside
    refine ⟨length, next, run, prior ++ events, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using kept
    · intro e member
      exact (List.mem_append.1 member).elim (priorAt e) (timed e)
    · intro recoverable
      simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
    · intro len chosen
      simpa only [List.append_assoc] using selected len chosen
  obtain ⟨header, after, run, events, kept, timed, onTime, selected⟩ :=
    prepare_of_row_offers_when_empty mem now rel count counted empty Ready initial clocked cleared advance
  cases header with
  | none =>
    have keptFinal : TcpTopRel mem laws config key { after with prepared := .Nothing } (l ++ events) h := by
      obtain ⟨cs, reads, rows, notBefore, due⟩ := kept.witness
      exact { kept := kept.kept
              clock_inv := { kept.clock_inv with }
              host_queue := { kept.host_queue with }
              witness := ⟨cs, reads, { rows with }, { notBefore with }, { due with }⟩
              no_wire_close := kept.no_wire_close
              no_rtt_cleared := kept.no_rtt_cleared
              open_first := kept.open_first }
    exact ⟨none, _, events, run, keptFinal, timed, onTime, fun _ impossible => nomatch impossible⟩
  | some hd =>
    exact ⟨some hd, after, events, run, kept, timed, onTime, fun _ same =>
      by cases (Option.some.inj same); exact selected hd.len rfl⟩

#print axioms prepare_records_of_empty_queue_offers_at_prior

/-- The native empty-queue scan carries the actual host log up to its first
selection or to exhaustion. The selected length keeps the evidence for
completing the corresponding output continuation. -/
theorem prepare_records_of_empty_queue_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Selected : Usize → Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Prop)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopRel mem laws config key current (l ++ prior) h → i < count →
      ∃ length next events, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
        ∀ len, length = some len → Selected len next ((l ++ prior) ++ events)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, m.LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) ∧
      ∀ hd, header = some hd → Selected hd.len after (l ++ events) :=
  prepare_records_of_empty_queue_offers_at_prior mem now rel count counted empty Selected
    (fun current prior i priorRel _ inside => offer current prior i priorRel inside)

#print axioms prepare_records_of_empty_queue_offers

/-- Finish a native length selection which has already chosen a reset.
Both the public header and its continuations use the same queue head. -/
theorem prepare_selected_reset
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (len : Usize)
    (selected : Tcp.choose_len mem s now = ok (some len, after))
    (afterRel : TcpTopRel mem laws config key after l h)
    (prepared : after.prepared = .Reset) (positive : 0 < after.owed_len.val)
    (deferral : after.deferred_mask ≠ 0#u8 → after.deferred_at = effNow after now)
    (head : Owed) (headAt : Slice.index_usize ((owedLaw laws).view after.owed) after.owed_start = ok head)
    (lenEq : len = TcpLayerTopTimersReset.owedHdrLen head) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ hd, m.LayerInst.prepare s now = ok (some hd, after) ∧
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock l now) es' ∧
            OnTime r l es' (r.clock l now) (r.clock l now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock l now) es' ∧
          OnTime r l es' (r.clock l now) (r.clock l now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es') h ∧
          r.At (r.clock l now) es' ∧
          OnTime r l es' (r.clock l now) (r.clock l now)) := by
  intro m r Rel
  obtain ⟨request, send⟩ := TcpLayerHost.send_of_owed_ok head len
  have run : m.LayerInst.prepare s now =
      ok (some { len := len, requested := request, least := 0#usize }, after) := by
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [selected, bind_ok]
    simp only [uncurry_apply_pair, prepared, (owedLaw laws).as_ref, bind_ok, headAt, send]
  obtain ⟨readHead, actualRead, indexed⟩ := ok_of_spec
    (Slice.index_usize_spec ((owedLaw laws).view after.owed) after.owed_start afterRel.clock_inv.owed_start_lt)
  rw [headAt] at actualRead
  have headEq : ((owedLaw laws).view after.owed).val[after.owed_start.val]'afterRel.clock_inv.owed_start_lt =
      head := indexed.symm.trans (ok_inj actualRead).symm
  rw [lenEq] at send
  obtain ⟨limit, emit, unsent, deferred⟩ :=
    prepare_reset_continuations mem now afterRel prepared positive deferral head headEq request send
  refine ⟨_, run, ?_, ?_, unsent, deferred⟩
  · simpa only [lenEq] using limit
  · simpa only [lenEq] using emit

#print axioms prepare_selected_reset

/-- With an empty owed queue and no deferrals, the first visited reset row
supplies the public header and all three prepare continuations. -/
theorem prepare_first_pending_reset_step
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (i count : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sequence : U32) (tos : U8) (hop : Option U8)
    (present : Bool) (value echo : U32)
    (rel : TcpTopRel mem laws config key s l h)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (first : i = if s.turn < count then s.turn else 0#usize)
    (slot : SlotSome mem s i row)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (future : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake)
    (owes : row.owes = true) (reset : row.reset = .Owed ends sequence tos hop present value echo) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ hd after es, m.LayerInst.prepare s now = ok (some hd, after) ∧
      Rel after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
      OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) := by
  intro m r Rel
  have room : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
    rw [empty]
    exact rel.clock_inv.owed_cap_pos
  obtain ⟨len, after, es, offered, prepared, positive, _, mask, _, afterRel, atEvents, onTime, head, headAt, lenEq⟩ :=
    offer_pending_reset_rel mem now i row ends sequence tos hop present value echo
      rel slot future owes reset room
  obtain ⟨size, sizeRead, bound, _⟩ := slot
  rw [counted] at sizeRead
  obtain rfl := ok_inj sizeRead
  have nonempty : (0#usize : Usize) < count := Nat.lt_of_le_of_lt (Nat.zero_le i.val) bound
  have selected := choose_len_of_first_row_offer mem counted nonempty first empty clear offered
  have deferral : after.deferred_mask ≠ 0#u8 → after.deferred_at = effNow after now := by
    rw [mask, clear]
    exact fun differs => (differs rfl).elim
  obtain ⟨hd, run, limit, emit, unsent, deferred⟩ :=
    prepare_selected_reset mem now len selected afterRel prepared positive deferral head headAt lenEq
  exact ⟨hd, after, es, run, afterRel, atEvents, limit, onTime, emit, unsent, deferred⟩

#print axioms prepare_first_pending_reset_step

/-- With no queued resets or deferrals, visit quiet slots until the first
pending reset or exhaustion. Both outcomes preserve the actual host log. -/
theorem prepare_mixed_quiet_reset_rows
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (rows : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      (TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake) ∧
      (row.owes = true → row.reset ≠ .None)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ o after es, m.LayerInst.prepare s now = ok (o, after) ∧
      Rel after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) := by
  intro m r Rel
  obtain ⟨_, _, rowInv, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rowInv.count_ok
  let Ready (length : Option Usize) (current : Tcp M Bf Rn Rw Ow) : Prop :=
    match length with
    | none => TcpObsEq mem current s
    | some len => ∃ es head, current.prepared = .Reset ∧ 0 < current.owed_len.val ∧
        current.deferred_mask = 0#u8 ∧ Rel current (l ++ es) h ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        Slice.index_usize ((owedLaw laws).view current.owed) current.owed_start = ok head ∧
        len = TcpLayerTopTimersReset.owedHdrLen head
  have visit (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (observed : Ready none current) (inside : i < count) :
      ∃ len next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (len, next) ∧ Ready len next := by
    change TcpObsEq mem current s at observed
    obtain ⟨present, back, read, write⟩ := laws.rows.1 current.rows i
    cases present with
    | none =>
      refine ⟨none, current, ?_, observed⟩
      unfold Tcp.offer
      simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
      rw [write, bind_ok, uncurry_apply_pair, laws.rows.2.2.2 current.rows i back write]
    | some row =>
      obtain ⟨future, pending⟩ := rows i row ((observed.2.2 i).symm.trans read)
      have clock := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.clock) observed.1
      change current.clock = s.clock at clock
      have time : effNow current now = effNow s now := by
        unfold effNow
        rw [clock]
      have currentFuture : TcpLayerTier1.offerWakeActive row = true → effNow current now < row.timers.wake := by
        rw [time]
        exact future
      cases owes : row.owes with
      | false =>
        have run : Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (none, { current with rows := back (some row) }) := by
          rw [TcpLayerTopTimersProgress.offer_of_not_due mem now write currentFuture]
          simp only [TcpLayerTopTimersProgress.offerTail, owes, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, _, run, obs_replace_rows_trans mem (same_row_writeback_obs mem laws read write) observed⟩
      | true =>
        cases reset : row.reset with
        | None => exact (pending owes reset).elim
        | Owed ends sequence tos hop present value echo =>
          have here : TcpTopRel mem laws config key current l h :=
            TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq observed rel
          have slot : SlotSome mem current i row := ⟨count, observed.2.1.trans counted, inside, read⟩
          have depth := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.owed_len) observed.1
          change current.owed_len = s.owed_len at depth
          have room : current.owed_len.val < ((owedLaw laws).view current.owed).length := by
            rw [depth, empty]
            exact here.clock_inv.owed_cap_pos
          have mask := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.deferred_mask) observed.1
          change current.deferred_mask = s.deferred_mask at mask
          obtain ⟨len, next, es, run, prepared, positive, _, keptMask, _, kept, atNow, onTime, head, headAt, size⟩ :=
            offer_pending_reset_rel mem now i row ends sequence tos hop present value echo
              here slot currentFuture owes reset room
          exact ⟨some len, next, run, es, head, prepared, positive, keptMask.trans (mask.trans clear),
            kept, atNow, onTime, headAt, size⟩
  obtain ⟨len, after, chosen, ready⟩ :=
    choose_len_of_row_offers_when_empty mem s now count counted empty clear Ready (TcpObsEq.refl mem s) visit
  cases len with
  | none =>
    change TcpObsEq mem after s at ready
    let final : Tcp M Bf Rn Rw Ow := { after with prepared := .Nothing }
    have run : m.LayerInst.prepare s now = ok (none, final) := by
      show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
      unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      rw [chosen, bind_ok]
      rfl
    have throughRows := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq ready rel
    have kept : Rel final l h := by
      obtain ⟨cs, reads, sameRows, notBefore, due⟩ := throughRows.witness
      exact { kept := throughRows.kept
              clock_inv := { throughRows.clock_inv with }
              host_queue := { throughRows.host_queue with }
              witness := ⟨cs, reads, { sameRows with }, { notBefore with }, { due with }⟩
              no_wire_close := throughRows.no_wire_close
              no_rtt_cleared := throughRows.no_rtt_cleared
              open_first := throughRows.open_first }
    refine ⟨none, final, [], run, by simpa only [List.append_nil] using kept, ?_, ?_,
      fun _ impossible => nomatch impossible⟩
    · intro _ member
      cases member
    · intro recoverable
      simpa only [List.append_nil] using recoverable
  | some len =>
    change Tcp.choose_len mem s now = ok (some len, after) at chosen
    obtain ⟨es, head, prepared, positive, mask, kept, atNow, onTime, headAt, size⟩ := ready
    obtain ⟨hd, run, limit, emit, unsent, deferred⟩ := prepare_selected_reset mem now len chosen kept
      prepared positive (fun impossible => (impossible mask).elim) head headAt size
    exact ⟨some hd, after, es, run, kept, atNow, onTime, fun _ same => by
      cases (Option.some.inj same)
      exact ⟨limit, emit, unsent, deferred⟩⟩

#print axioms prepare_mixed_quiet_reset_rows

/-- The actual cold scan either selects a row or reads the owed head
after the scan has finished. -/
theorem choose_len_of_deferred_owed_of_cold_walk
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {choice : Option (Usize × Usize)} {after : Tcp M Bf Rn Rw Ow} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (walked : Tcp.choose_rows_cold mem (TcpLayerStepClock.stepped s now) (effNow s now) =
      ok (choice, after)) :
    match choice with
    | some (i, len) => Tcp.choose_len mem s now = ok (some len, { after with prepared := .Row i })
    | none =>
      ∃ head, Slice.index_usize ((owedLaw laws).view after.owed) after.owed_start = ok head ∧
        Tcp.choose_len mem s now = ok (some (TcpLayerTopTimersReset.owedHdrLen head),
          { after with prepared := .Reset }) := by
  let clocked := TcpLayerStepClock.stepped s now
  have clockedEq : clocked = { s with clock := effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped effNow
    split <;> rfl
  have clockedQueue : TcpLayerQueue.HostOk (owedLaw laws) clocked := by
    rw [clockedEq]
    exact ⟨rel.clock_inv.owed_start_lt, rel.clock_inv.owed_len_le⟩
  have afterQueue := TcpLayerQueue.choose_rows_cold_queue (owedLaw laws)
    clocked (effNow s now) choice after clockedQueue walked
  let finish (choice : Option (Usize × Usize)) (after : Tcp M Bf Rn Rw Ow) :
      Result (Option Usize × Tcp M Bf Rn Rw Ow) := do
      match choice with
      | some (i, len) => ok (some len, { after with prepared := .Row i })
      | none =>
        let items ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref after.owed
        let head ← Slice.index_usize items after.owed_start
        if head.ts_present then
          let len ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
          ok (some len, { after with prepared := .Reset })
        else
          ok (some fictionet_proto_tcp.segment.FIXED_LEN, { after with prepared := .Reset })
  have native : Tcp.choose_len mem s now = finish choice after := by
    have pos : s.owed_len > 0#usize := positive
    unfold Tcp.choose_len
    rw [TcpLayerStepClock.clock_at_eq, bind_ok]
    simp only [pos, decide_true, Bool.true_or, ↓reduceIte, TcpLayerStepClock.step_clock_clockAt, bind_ok, uncurry_apply_pair]
    have deferStep : (if clocked.deferred_mask != 0#u8 then
        Tcp.maybe_clear_deferred mem clocked (effNow s now) else ok clocked) = ok clocked := by
      unfold Tcp.maybe_clear_deferred
      have same : clocked.deferred_at = effNow s now := by rw [clockedEq]; exact deferred
      simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    rw [deferStep, bind_ok]
    have clockedPos : clocked.owed_len > 0#usize := by rw [clockedEq]; exact pos
    have clockedMask : (clocked.deferred_mask &&& DEFERRED_OWED) != 0#u8 := by
      rw [clockedEq]
      exact bne_iff_ne.mpr mask
    simp only [clockedPos, ↓reduceIte, lift, bind_ok, clockedMask]
    rw [walked, bind_ok]
    cases choice with
    | none => rfl
    | some selected => cases selected; rfl
  cases choice with
  | some selected =>
    rcases selected with ⟨i, len⟩
    exact native
  | none =>
    obtain ⟨head, atHead, _⟩ := ok_of_spec
      (Slice.index_usize_spec ((owedLaw laws).view after.owed) after.owed_start afterQueue.1)
    simp only [finish, (owedLaw laws).as_ref, bind_ok, atHead] at native
    cases stamp : head.ts_present
    · exact ⟨head, atHead, by simpa only [stamp, Bool.false_eq_true, ↓reduceIte,
        TcpLayerTopTimersReset.owedHdrLen] using native⟩
    · have lengthEq : fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
        have length20 : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
          unfold fictionet_proto_tcp.segment.FIXED_LEN
          rfl
        obtain ⟨n, hn, val⟩ := ok_of_spec (Usize.add_spec
          (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize) (by rw [length20]; scalar_tac))
        rw [hn]
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        change n.val = 32
        have length12 : (12#usize).val = 12 := rfl
        rw [length20, length12] at val
        omega
      exact ⟨head, atHead, by simpa only [stamp, ↓reduceIte, lengthEq, bind_ok,
        TcpLayerTopTimersReset.owedHdrLen] using native⟩

#print axioms choose_len_of_deferred_owed_of_cold_walk

/-- The deferred owed head stays behind the cold row scan, forwarding
`priorAt : r.At (r.clock l now) prior` to each slot offer callback. The real
preparation keeps the events of that scan even when it falls back to the
reset queue. -/
theorem prepare_records_of_deferred_owed_offers_at_prior
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopRel mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i (effNow s now) = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (some header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  let time := r.clock l now
  let Ready (current : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopRel mem laws config key current (l ++ events) h ∧
      r.At time events ∧ OnTime r l events time time
  let clocked := TcpLayerStepClock.stepped s now
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨clockRel, clockAt, clockOnTime⟩ := TcpLayerTopTimersReset.step_clock_rel now rel
  have initial : Ready clocked := ⟨clockEvents, clockRel, clockAt, clockOnTime⟩
  have clockedCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count clocked.rows =
      ok count := by
    unfold clocked TcpLayerStepClock.stepped
    split <;> exact counted
  obtain ⟨choice, scanned, scan, ⟨events, scannedRel, atNow, timely⟩, _⟩ :=
    choose_rows_cold_of_offer mem clocked (effNow s now) count clockedCount Ready (fun _ => True)
      initial trivial (by
        intro current i sound inside
        obtain ⟨prior, priorRel, priorAt, priorOnTime⟩ := sound
        obtain ⟨length, next, events, actual, kept, timed, onTime⟩ :=
          offer current prior i priorRel priorAt inside
        refine ⟨length, next, actual, ⟨prior ++ events, ?_, ?_, ?_⟩, fun _ _ _ _ => trivial⟩
        · simpa only [List.append_assoc] using kept
        · intro e member
          exact (List.mem_append.1 member).elim (priorAt e) (timed e)
        · intro recoverable
          simpa only [List.append_assoc] using onTime (priorOnTime recoverable))
  have selected := choose_len_of_deferred_owed_of_cold_walk mem now rel positive mask deferred scan
  have finish (len : Usize) (prepared : Prepared)
      (chosen : Tcp.choose_len mem s now = ok (some len, { scanned with prepared := prepared })) :
      ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (some header, after) ∧
        TcpTopRel mem laws config key after (l ++ events) h ∧
        r.At time events ∧ OnTime r l events time time := by
    obtain ⟨header, run, _⟩ := prepare_some_of_choose_len mem now len rel chosen
    obtain ⟨cs, reads, rows, notBefore, due⟩ := scannedRel.witness
    exact ⟨header, _, events, run,
      { kept := scannedRel.kept
        clock_inv := { scannedRel.clock_inv with }
        host_queue := { scannedRel.host_queue with }
        witness := ⟨cs, reads, { rows with }, { notBefore with }, { due with }⟩
        no_wire_close := scannedRel.no_wire_close
        no_rtt_cleared := scannedRel.no_rtt_cleared
        open_first := scannedRel.open_first },
      atNow, timely⟩
  cases choice with
  | none =>
    obtain ⟨head, _, chosen⟩ := selected
    exact finish (TcpLayerTopTimersReset.owedHdrLen head) .Reset chosen
  | some row =>
    obtain ⟨i, len⟩ := row
    exact finish len (.Row i) selected

#print axioms prepare_records_of_deferred_owed_offers_at_prior

/-- The deferred owed head stays behind the cold row scan. The real
preparation keeps the events of that scan even when it falls back to the
reset queue. -/
theorem prepare_records_of_deferred_owed_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ current prior i, TcpTopRel mem laws config key current (l ++ prior) h →
      i < count →
      ∃ length next events, Tcp.offer mem current i (effNow s now) = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (some header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) :=
  prepare_records_of_deferred_owed_offers_at_prior mem now rel positive mask deferred count counted
    (fun current prior i priorRel _ inside => offer current prior i priorRel inside)

#print axioms prepare_records_of_deferred_owed_offers

/-- Preparation across the actual slot scan and the owed queue's native
priority, forwarding `priorAt : r.At (r.clock l now) prior` to each slot
offer callback (`TcpLayerTopTimersOfferRow.offer_row_records_at_prior`). -/
theorem prepare_records_of_offers_at_prior
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopRel mem laws config key current (l ++ prior) h →
      r.At (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  by_cases empty : s.owed_len = 0#usize
  · obtain ⟨header, after, events, run, kept, timed, onTime, _⟩ :=
      prepare_records_of_empty_queue_offers_at_prior mem now rel count counted empty (fun _ _ _ => True)
        (by
          intro _ current prior i sound priorAt inside
          obtain ⟨length, next, events, run, kept, timed, onTime⟩ :=
            offer (TcpLayerStepClock.clockAt now) current prior i (Or.inl rfl) sound priorAt inside
          exact ⟨length, next, events, run, kept, timed, onTime, fun _ _ => trivial⟩)
    exact ⟨header, after, events, run, kept, timed, onTime⟩
  · have positive : 0 < s.owed_len.val := by
      exact Nat.pos_of_ne_zero (fun zero => empty (UScalar.eq_of_val_eq zero))
    by_cases blocked : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
        s.deferred_at = effNow s now
    · obtain ⟨header, after, events, run, kept, timed, onTime⟩ :=
        prepare_records_of_deferred_owed_offers_at_prior mem now rel positive blocked.1 blocked.2 count counted
          (fun current prior i sound priorAt inside => offer _ current prior i (Or.inr rfl) sound priorAt inside)
      exact ⟨some header, after, events, run, kept, timed, onTime⟩
    · have immediate : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
          s.deferred_at ≠ effNow s now := by
        by_cases bit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact Or.inl bit
        · exact Or.inr (fun same => blocked ⟨bit, same⟩)
      obtain ⟨header, after, events, run, chosen, kept, timed, continues, _⟩ :=
        prepare_owed_reset_step mem now rel positive immediate
      cases header with
      | none => cases chosen
      | some hd => exact ⟨some hd, after, events, run, kept, timed, (continues hd rfl).2.2.1⟩

#print axioms prepare_records_of_offers_at_prior

/-- Preparation across the actual slot scan and the owed queue's native
priority. Each visited offer contributes its own checked event suffix. -/
theorem prepare_records_of_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopRel mem laws config key current (l ++ prior) h → i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) :=
  prepare_records_of_offers_at_prior mem now rel count counted
    (fun asked current prior i hAsked sound _ inside => offer asked current prior i hAsked sound inside)

#print axioms prepare_records_of_offers

/-- With the owed head deferred at this clock, any completed native cold
walk yields a public header: a selected row takes precedence, and a scan
without a row falls back to the current owed-queue head. -/
theorem owes_prepare_of_deferred_owed_of_cold_walk
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {choice : Option (Usize × Usize)} {after : Tcp M Bf Rn Rw Ow} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (walked : Tcp.choose_rows_cold mem (TcpLayerStepClock.stepped s now) (effNow s now) =
      ok (choice, after)) :
    OwesPrepare (tcpTakes mem) s now := by
  have selected := choose_len_of_deferred_owed_of_cold_walk mem now rel positive mask deferred walked
  cases choice with
  | some choice =>
    rcases choice with ⟨i, len⟩
    obtain ⟨hd, run, _⟩ := prepare_some_of_choose_len mem now len rel selected
    exact ⟨hd, _, run⟩
  | none =>
    obtain ⟨head, _, selected⟩ := selected
    obtain ⟨hd, run, _⟩ :=
      prepare_some_of_choose_len mem now (TcpLayerTopTimersReset.owedHdrLen head) rel selected
    exact ⟨hd, _, run⟩

#print axioms owes_prepare_of_deferred_owed_of_cold_walk

/-- Successful offers at each visited slot discharge the prepare obligation
of a nonempty owed queue, including when its head is deferred. -/
theorem owes_prepare_of_owed_pos_of_row_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h) (positive : 0 < s.owed_len.val)
    (count : Usize) (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (Ready : Tcp M Bf Rn Rw Ow → Prop)
    (start : Ready (TcpLayerStepClock.stepped s now))
    (offer : ∀ current i, Ready current → i < count →
      ∃ offered next, Tcp.offer mem current i (effNow s now) = ok (offered, next) ∧ Ready next) :
    OwesPrepare (tcpTakes mem) s now := by
  by_cases mask : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
  · exact owes_prepare_of_owed_pos_no_def_owed mem now rel positive (.inl mask)
  by_cases deferred : s.deferred_at = effNow s now
  · let clocked := TcpLayerStepClock.stepped s now
    have clockedRows : clocked.rows = s.rows := by
      unfold clocked TcpLayerStepClock.stepped
      split <;> rfl
    have clockedCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count clocked.rows = ok count := by
      rw [clockedRows, counted]
    obtain ⟨_, _, walked, _⟩ := choose_rows_cold_of_offer mem clocked (effNow s now) count clockedCount
      Ready (fun _ => True) start trivial (by
        intro current i ready bound
        obtain ⟨offered, next, offeredEq, nextReady⟩ := offer current i ready bound
        exact ⟨offered, next, offeredEq, nextReady, fun _ _ _ _ => trivial⟩)
    exact owes_prepare_of_deferred_owed_of_cold_walk mem now rel positive mask deferred walked
  · exact owes_prepare_of_owed_pos_no_def_owed mem now rel positive (.inr deferred)

#print axioms owes_prepare_of_owed_pos_of_row_offers

private theorem cold_scan_of_full_queue_on_quiet_rows
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    let clocked := TcpLayerStepClock.stepped s now
    ∃ after, Tcp.choose_rows_cold mem clocked (effNow s now) = ok (none, after) ∧
      TcpObsEq mem after clocked := by
  let clocked := TcpLayerStepClock.stepped s now
  have clockedEq : clocked = { s with clock := effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped effNow
    split <;> rfl
  have fixed : TcpLayerStepClock.clockAt (effNow s now) = effNow s now := by
    have hlt := TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
    have hmax : U64.max = 18446744073709551615 := U64.max_eq
    have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    exact TcpLayerStepClock.clockAt_of_lt _ (by omega)
  have clockedEff : effNow clocked (effNow s now) = effNow s now := by
    change (if TcpLayerStepClock.clockAt (effNow s now) > clocked.clock then
      TcpLayerStepClock.clockAt (effNow s now) else clocked.clock) = effNow s now
    rw [fixed, show clocked.clock = effNow s now from TcpLayerStepClock.stepped_clock s now]
    split <;> rfl
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have spec := choose_rows_cold_quiet_full_spec mem laws clocked (effNow s now) count
    (by rw [clockedEq]; exact counted) (by rw [clockedEq]; exact full)
    (fun i row read => by
      rw [clockedEff, TcpLayerStepClock.stepped_clock s now]
      rw [clockedEq] at read
      exact (quiet i row read).imp id (fun due => ⟨rfl, due⟩))
  rw [fixed] at spec
  exact spec

/-- The full deferred queue runs the native cold walk before preparing its
head. A quiet walk keeps the owed head and all three output continuations. -/
theorem prepare_full_deferred_owed_reset_step
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (quiet : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ hd after es, m.LayerInst.prepare s now = ok (some hd, after) ∧
      Rel after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
      OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) := by
  intro m r Rel
  let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  let clocked := TcpLayerStepClock.stepped s now
  have clockedEq : clocked = { s with clock := effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped effNow
    split <;> rfl
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  obtain ⟨walked, walkedRun, observed⟩ := cold_scan_of_full_queue_on_quiet_rows mem now rel full quiet
  obtain ⟨head, headAt, chosenRun⟩ :=
    choose_len_of_deferred_owed_of_cold_walk mem now rel positive mask deferred walkedRun
  obtain ⟨clockedRel, atClock, timed⟩ := TcpLayerTopTimersReset.step_clock_rel now rel
  have walkedRel : Rel walked (l ++ es) h :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq observed clockedRel
  let after : Tcp M Bf Rn Rw Ow := { walked with prepared := .Reset }
  have afterRel : Rel after (l ++ es) h := by
    obtain ⟨cs, reads, rows, notBefore, due⟩ := walkedRel.witness
    exact { kept := walkedRel.kept
            clock_inv := { walkedRel.clock_inv with }
            host_queue := { walkedRel.host_queue with }
            witness := ⟨cs, reads, { rows with }, { notBefore with }, { due with }⟩
            no_wire_close := walkedRel.no_wire_close
            no_rtt_cleared := walkedRel.no_rtt_cleared
            open_first := walkedRel.open_first }
  have length := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.owed_len) observed.1
  change after.owed_len = clocked.owed_len at length
  have positiveAfter : 0 < after.owed_len.val := by
    rw [length, clockedEq]
    exact positive
  have clock := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.clock) observed.1
  change after.clock = clocked.clock at clock
  rw [TcpLayerStepClock.stepped_clock s now] at clock
  have atTime := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.deferred_at) observed.1
  change after.deferred_at = clocked.deferred_at at atTime
  rw [clockedEq] at atTime
  have deferNow : after.deferred_mask ≠ 0#u8 → after.deferred_at = effNow after now := by
    intro _
    have notAhead : ¬ TcpLayerStepClock.clockAt now > after.clock := by
      change ¬ after.clock.val < (TcpLayerStepClock.clockAt now).val
      rw [clock, effNow_val, TcpLayerStepClock.clockAt_val]
      exact Nat.not_lt_of_ge (Nat.le_max_left _ _)
    change after.deferred_at = if TcpLayerStepClock.clockAt now > after.clock then TcpLayerStepClock.clockAt now else after.clock
    simp only [notAhead, ↓reduceIte]
    exact atTime.trans (deferred.trans clock.symm)
  obtain ⟨hd, run, limit, emit, unsent, skipped⟩ :=
    prepare_selected_reset mem now (TcpLayerTopTimersReset.owedHdrLen head) chosenRun afterRel
      rfl positiveAfter deferNow head headAt rfl
  exact ⟨hd, after, es, run, afterRel, atClock, limit, timed, emit, unsent, skipped⟩

#print axioms prepare_full_deferred_owed_reset_step

/-- A full reset queue can prepare its head even if deferred at the current
clock, when every row is quiet and any pending row reset is blocked by the
full queue. The cold scan is executed before the native reset fallback. -/
theorem owes_prepare_of_full_queue_on_quiet_rows
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    OwesPrepare (tcpTakes mem) s now := by
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  by_cases unblocked : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now
  · exact owes_prepare_of_owed_pos_no_def_owed mem now rel positive unblocked
  have deferred : s.deferred_at = effNow s now := by
    by_contra different
    exact unblocked (Or.inr different)
  have mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 := fun eq => unblocked (Or.inl eq)
  obtain ⟨_, walked, _⟩ := cold_scan_of_full_queue_on_quiet_rows mem now rel full quiet
  exact owes_prepare_of_deferred_owed_of_cold_walk mem now rel positive mask deferred walked

#print axioms owes_prepare_of_full_queue_on_quiet_rows

end OwedPrepare

#print axioms choose_len_none_owed_zero
#print axioms prepare_owed_reset_spec
#print axioms owes_prepare_of_owed_pos_no_def_owed
#print axioms prepare_owed_reset_step
#print axioms owes_prepare_of_owed_pos_of_prepare_total
end TcpLayerTopTimersProgressWrap

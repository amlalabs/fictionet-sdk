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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Reset.UnsentResetRel
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.ChooseLen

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
      simp only [TcpEffect.Tcp.maybe_clear_deferred_eq]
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
    simp only [TcpEffect.Tcp.choose_len_eq]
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
  simp only [TcpEffect.Tcp.layer_prepare_eq]
  rw [hcl, bind_ok]
  simp only [uncurry_apply_pair, hs2_owed, hs2_start, (owedLaw laws).as_ref, bind_ok, ho, hr]
  rfl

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

/-- The native empty-queue scan carries the actual host log up to its first
selection or to exhaustion, forwarding `priorAt : r.At (r.clock l now) prior` to
each slot offer callback. The selected length keeps the evidence for completing
the corresponding output continuation. -/
theorem prepare_records_of_empty_queue_offers_at_prior
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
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
    simp only [TcpEffect.Tcp.layer_prepare_eq]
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
    simp only [TcpEffect.Tcp.choose_len_eq]
    rw [TcpLayerStepClock.clock_at_eq, bind_ok]
    simp only [pos, decide_true, Bool.true_or, ↓reduceIte, TcpLayerStepClock.step_clock_clockAt, bind_ok, uncurry_apply_pair]
    have deferStep : (if clocked.deferred_mask != 0#u8 then
        Tcp.maybe_clear_deferred mem clocked (effNow s now) else ok clocked) = ok clocked := by
      simp only [TcpEffect.Tcp.maybe_clear_deferred_eq]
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
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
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
  have clockedCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows =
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

/-- The full deferred queue runs the native cold walk before preparing its
head. A quiet walk keeps the owed head and all three output continuations. -/
theorem prepare_full_deferred_owed_reset_step
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (quiet : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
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

end OwedPrepare

#print axioms prepare_owed_reset_spec
#print axioms prepare_owed_reset_step
end TcpLayerTopTimersProgressWrap

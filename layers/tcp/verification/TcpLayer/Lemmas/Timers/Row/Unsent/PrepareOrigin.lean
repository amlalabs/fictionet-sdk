import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Tick.Row
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Data.Ring
import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Data.Cong
import TcpLayer.Lemmas.Data.Kept
import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Lemmas.Recoverable.ConnLogs
/-! # TcpLayerTopTimersRowUnsent: the cold IP fields and the origin of prepare_row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section2_PrepareAndWrite

/-- `tx_ip_fields` with `COLD_TX = 0` matches `(0#u8, none)` under `ColdMaskSound`. -/
theorem cold_tx_zero_ip_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (pl : output.Plan)
    (hcm : ColdMaskSound row)
    (hzero : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
    tx_ip_fields bR bM eR eM row pl = ok (0#u8, none) := by
  have hct_false : coldTx row = false := by
    by_contra htrue
    have hnz := hcm.1 (Bool.eq_true_of_not_eq_false htrue)
    apply hnz
    exact congrArg UScalar.val hzero
  unfold coldTx at hct_false
  simp only [Bool.or_eq_false_iff] at hct_false
  have htos0 : row.settings.tos = 0#u8 := by
    have h1 := hct_false.1.1.1.1.1.1.1.1.1.1.1.1.1
    simpa [bne_eq_false_iff_eq] using h1
  have hhop : row.settings.hop_limit = none := by
    have h2 := hct_false.1.1.1.1.1.1.1.1.1.1.1.1.2
    cases hh : row.settings.hop_limit <;> simp_all
  have hecn : row.incarnation.agreed.ecn = .Off := by
    have h3 := hct_false.1.1.1.1.1.1.1.1.1.1.2
    cases he : row.incarnation.agreed.ecn <;> simp_all
  unfold tx_ip_fields conn.Conn.tx_tos
  simp only [hecn, htos0, hhop, bind_ok, Bool.false_eq_true, ↓reduceIte]
  congr 2

/-- Exact provenance of `s'.built`, `row`, and `hd.requested` when
`prepare` returns `some hd` with `s'.prepared = .Row at_`. -/
theorem prepare_row_origin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h) :
    ∃ (row : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
      SlotSome mem s' at_ row ∧
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len ∧
      tx_ip_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan = ok (tos, hop) ∧
      send_of_with row.incarnation.ends.network hd.len tos hop = ok hd.requested ∧
      hd.len.val = s'.built.header.val + (UScalar.cast UScalarTy.Usize s'.built.plan.text).val := by
  obtain ⟨_, hres | ⟨j, row, hj, hslot, hready⟩⟩ := prepare_some_spec now hd hRel hprep
  · rw [hsel] at hres; cases hres
  · have hj_eq : j = at_ := Prepared.Row.inj (hj.symm.trans hsel)
    subst j
    obtain ⟨n_slot, hn_cnt, hn_lt, hn_row⟩ := hslot
    have hslot_keep : SlotSome mem s' at_ row := ⟨n_slot, hn_cnt, hn_lt, hn_row⟩
    obtain ⟨_, _, rows', _, _⟩ := hRel'.witness
    have hcm := rows'.cold_mask_sound at_ row hslot_keep
    have hprep_eq := hprep
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some hd, s') at hprep_eq
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep_eq
    obtain ⟨⟨o, s1⟩, -, hprep_eq⟩ := bind_ok_inv hprep_eq
    simp only [uncurry_apply_pair] at hprep_eq
    cases o with
    | none => simp at hprep_eq
    | some len =>
      have hs1_prep : s1.prepared = Prepared.Row at_ := by
        cases hp1 : s1.prepared with
        | Nothing => simp only [hp1] at hprep_eq; simp at hprep_eq
        | Reset =>
          simp only [hp1] at hprep_eq
          obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep_eq)
          subst hs'; rw [hp1] at hsel; cases hsel
        | Row j' =>
          simp only [hp1] at hprep_eq
          obtain ⟨o1, _, hprep_eq⟩ := bind_ok_inv hprep_eq
          cases o1 with
          | none => simp at hprep_eq
          | some r1 =>
            obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
            obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
            obtain ⟨_, _, hprep_eq⟩ := bind_ok_inv hprep_eq
            obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep_eq)
            subst hs'
            exact hsel
      simp only [hs1_prep] at hprep_eq
      obtain ⟨o1, hr1, hprep_eq⟩ := bind_ok_inv hprep_eq
      cases o1 with
      | none => simp at hprep_eq
      | some r1 =>
        obtain ⟨i_mask, hi_mask, hprep_eq⟩ := bind_ok_inv hprep_eq
        simp only [lift] at hi_mask
        obtain rfl : i_mask = (r1.incarnation.cold_mask &&& conn.COLD_TX) := (ok_inj hi_mask).symm
        obtain ⟨⟨b, ⟨tos, hop⟩⟩, hpair, hprep_eq⟩ := bind_ok_inv hprep_eq
        simp only [uncurry_apply_pair] at hprep_eq
        obtain ⟨rq, hrq, hprep_eq⟩ := bind_ok_inv hprep_eq
        obtain ⟨hhd, hs'⟩ := Prod.mk.inj (ok_inj hprep_eq)
        have hhd' := Option.some.inj hhd
        have hs1_rows : s1.rows = s'.rows := by rw [← hs']
        have hs1_built : b = s'.built := by rw [← hs']
        have hlen_eq : len = hd.len := congrArg fictionet_core.layer.Header.len hhd'
        have hrq_eq : rq = hd.requested := congrArg fictionet_core.layer.Header.requested hhd'
        have hr1_eq : r1 = row := by
          rw [hs1_rows] at hr1
          have hslot_r := hn_row
          rw [hr1] at hslot_r
          exact Option.some.inj (ok_inj hslot_r)
        rw [hr1_eq] at hi_mask hpair hrq
        subst hs1_built hlen_eq hrq_eq
        have hbuilt_len : hd.len.val =
            s'.built.header.val + (UScalar.cast UScalarTy.Usize s'.built.plan.text).val :=
          hready.len_eq
        by_cases hnz : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
        · simp only [hnz, ↓reduceIte] at hpair
          obtain ⟨p, hp_ip, hpair⟩ := bind_ok_inv hpair
          obtain ⟨hb_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hpair)
          rw [hp_eq] at hp_ip
          rw [hb_eq] at hp_ip
          exact ⟨row, tos, hop, hslot_keep, hready, hp_ip, hrq, hbuilt_len⟩
        · have hzero : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
            apply UScalar.eq_of_val_eq
            simpa [bne_iff_ne] using hnz
          simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpair
          obtain ⟨hb_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hpair)
          obtain ⟨htos, hhop⟩ := Prod.mk.inj hp_eq
          subst htos hhop
          exact ⟨row, 0#u8, none, hslot_keep, hready,
            cold_tx_zero_ip_fields _ _ _ _ row s'.built.plan hcm hzero, hrq, hbuilt_len⟩

end Section2_PrepareAndWrite

#print axioms prepare_row_origin

end TcpLayerTopTimersRowUnsent

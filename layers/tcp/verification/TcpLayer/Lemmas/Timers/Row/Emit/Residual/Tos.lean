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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.TxIpFields
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersRowEmitResidual: the TOS and ECT bits prepare_row writes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PlanNoRst

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The IP TOS byte `prepare` puts in `hd.requested` for a selected row is the native
`conn.Conn.tx_tos` of that row's planned segment (the cold path through `tx_ip_fields`; with
`COLD_TX` clear the row's TOS setting is zero and ECN is off, so `tx_tos` is zero too). -/
theorem prepare_row_tx_tos {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    ∃ tos : U8,
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos ∧
      hd.requested.tos = tos := by
  have hcms := (hRows.cold_mask_sound at_ row hslot).1
  have ⟨_, _, _, hslot_row⟩ := hslot
  have hprep := prep
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, _, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp1 : s1.prepared with
    | Nothing => simp only [hp1] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp1] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rw [hp1] at selected; cases selected
    | Row ridx =>
      simp only [hp1] at hprep
      obtain ⟨o1, ho1, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some row1 =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, reqTos, reqHop⟩, hbo, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨rq, hsend, hprep⟩ := bind_ok_inv hprep
        obtain ⟨hhd, hs'_eq⟩ := Prod.mk.inj (ok_inj hprep)
        obtain rfl := Option.some.inj hhd
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        have hs1_eq : s1 = s' := (by rw [← hs'_eq, hb_eq, ← hp1] : s' = s1).symm
        subst s1
        have hridx : ridx = at_ := Prepared.Row.inj (hp1.symm.trans selected)
        subst ridx
        have hrow1_eq : row1 = row := Option.some.inj (ok_inj (ho1.symm.trans hslot_row))
        subst row1
        have hrq : rq.tos = reqTos := by
          simp only [TcpEffect.send_of_with_eq] at hsend
          obtain ⟨⟨_, _⟩, _, hsend⟩ := bind_ok_inv hsend
          simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := bind_ok_inv hsend
          obtain rfl := ok_inj hsend
          rfl
        have htos_hop : ∃ tos : U8, reqTos = tos ∧
            conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos := by
          by_cases hct : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
          · simp only [hct, ↓reduceIte] at hbo
            obtain ⟨⟨_, _⟩, htxf, hbo⟩ := bind_ok_inv hbo
            obtain ⟨_, hp_eq⟩ := Prod.mk.inj (ok_inj hbo)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            simp only [TcpEffect.tx_ip_fields_eq] at htxf
            obtain ⟨i_tos, hitos, htxf⟩ := bind_ok_inv htxf
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htxf)
            exact ⟨i_tos, rfl, hitos⟩
          · have hct_f : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
              Bool.eq_false_iff.mpr hct
            simp only [hct_f, Bool.false_eq_true, ↓reduceIte] at hbo
            obtain ⟨_, hp_eq⟩ := Prod.mk.inj (ok_inj hbo)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            have hzero : (row.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
              have heq0 : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 :=
                bne_eq_false_iff_eq.mp hct_f
              simpa [UScalar.val_and] using congrArg UScalar.val heq0
            have hnct : coldTx row = false := by
              cases hc : coldTx row
              · rfl
              · exact absurd hzero (hcms hc)
            have htos0 : row.settings.tos = 0#u8 := by
              by_contra hne_t
              have : coldTx row = true := by
                unfold coldTx
                have hb : (row.tos != 0#u8) = true := bne_iff_ne.mpr hne_t
                simp [hb]
              rw [hnct] at this; cases this
            have hecn0 : row.incarnation.agreed.ecn = .Off := by
              cases he : row.incarnation.agreed.ecn with
              | Off => rfl
              | On =>
                exfalso
                have : coldTx row = true := by
                  unfold coldTx
                  change (_ || _ || _ || (match row.incarnation.agreed.ecn with | .On => true | .Off => false) ||
                    _ || _ || _ || _ || _ || _ || _ || _ || _ || _) = true
                  simp [he]
                rw [hnct] at this; cases this
            refine ⟨0#u8, rfl, ?_⟩
            rewrite [conn.Conn.tx_tos_eq]
            simp only [hecn0, bind_ok, Bool.false_eq_true, ↓reduceIte, htos0]
            rfl
        obtain ⟨tos, hrt, htx⟩ := htos_hop
        exact ⟨tos, htx, hrq.trans hrt⟩

/-- The ECN field of a TOS byte `tx_tos` gave is ECT(0) or ECT(1) only with ECN agreed. With
ECN off `tx_tos` keeps the Diffserv bits only (`tx_tos_ecn_rfc`), so the ECN field is
Not-ECT. -/
theorem tx_ect_of_tx_tos {mem : memory.Memory M Bf Rn Rw Ow}
    (row : conn.Conn Bf Rn) (seq text : U64) (flags tos : U8)
    (htx : conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row seq text flags = ok tos) :
    ((tos.val % 4 == 2) || (tos.val % 4 == 1)) = true → row.agreed.ecn = .On := by
  intro hect
  change row.incarnation.agreed.ecn = .On
  cases hecn : row.incarnation.agreed.ecn with
  | On => rfl
  | Off =>
    exfalso
    have htos := (TcpLayerSackEcn.tx_tos_ecn_rfc _ _ _ _ row _ _ _ tos htx).1 hecn
    have key : ∀ n : Nat, n.testBit 0 = false → n.testBit 1 = false → n % 4 = 0 := by
      intro n h0 h1
      have e0 : n.testBit 0 = (n % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have e1 : n.testBit 1 = ((n / 2) % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rw [e0, beq_eq_false_iff_ne] at h0
      rw [e1, beq_eq_false_iff_ne] at h1
      omega
    have hmod : tos.val % 4 = 0 := by
      rw [htos, UScalar.val_and]
      have h252 : (252#u8 : U8).val = 252 := rfl
      rw [h252]
      apply key
      · rw [Nat.testBit_and]; have : (252 : Nat).testBit 0 = false := rfl; rw [this, Bool.and_false]
      · rw [Nat.testBit_and]; have : (252 : Nat).testBit 1 = false := rfl; rw [this, Bool.and_false]
    rw [hmod] at hect
    simp at hect

/-- `htx_ect` for the emitted segment: the `Tx.ect` bit `rowEmitStepResidual_of_minimal` builds
from `hd.requested.tos` (ECT(0) or ECT(1)) is set only with ECN agreed
(`tx_ect_of_tx_tos`). -/
theorem prepare_row_tx_ect {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)) = true →
      row.agreed.ecn = .On := by
  obtain ⟨tos, htx, heq⟩ := prepare_row_tx_tos now hd at_ row hRows prep selected hslot
  rw [heq]
  exact tx_ect_of_tx_tos row _ _ _ tos htx

end PlanNoRst

#print axioms prepare_row_tx_tos

#print axioms prepare_row_tx_ect

end TcpLayerTopTimersRowEmitResidual

import RttProofs
import Pool
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.ChooseLenRetryBurstLe

/-! # The prepared row's payload bound

`prepare_some_spec`: a `prepare` that returns a header has a reset or a prepared row;
`prepare_row_payload_bound`: a prepared row's segment fits `TcpProtoSpec.maxIpPayload`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem prepare_retry_flight_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {prepared : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (prepared, s')) :
    (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s') ∧
    retryBurst mem s' ≤ retryBurst mem s ∧
      (∀ hd, prepared = some hd → s'.prepared = .Reset ∨ ∃ at_ row, s'.prepared = .Row at_ ∧
        SlotSome mem s' at_ row ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len) := by
  obtain ⟨cs, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (prepared, s') at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  obtain ⟨flight1, hb1, -, hcnt1, hsome1⟩ := choose_len_retryBurst_le mem laws s s1 now n o
    hcnt hRel.clock_inv.deferred_clock
    (fun _ _ hi hr => TcpLayerTopTimersQuiet.quietRowWf_of_rel hRel ⟨n, hcnt, hi, hr⟩)
    hRel.clock_inv.clock_lt_far hcl
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hprep)
    exact ⟨flight1, hb1, fun _ impossible => by cases impossible⟩
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      simp only [hp] at hprep
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      exact ⟨flight1, hb1, fun _ impossible => by cases impossible⟩
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      exact ⟨flight1, hb1, fun _ _ => Or.inl hp⟩
    | Row at_ =>
      simp only [hp] at hprep
      rcases hsome1 len rfl with hres | ⟨ridx, c, hpr, hr_lt, hrow_c, hready⟩
      · rw [hp] at hres; cases hres
      · rw [hp] at hpr; obtain rfl := Prepared.Row.inj hpr
        rw [hrow_c, bind_ok] at hprep
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, _, _⟩, hbo, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨hhd, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        have hs'_eq : ({ s1 with prepared := Prepared.Row at_, built := b_out } : Tcp M Bf Rn Rw Ow) = s1 := by
          rw [← hp, hb_eq]
        rw [hs'_eq]
        refine ⟨flight1, hb1, fun hd preparedEq => ?_⟩
        have hd_len : hd.len = len :=
          (congrArg fictionet_core.layer.Header.len (Option.some.inj (hhd.trans preparedEq))).symm
        rw [hd_len]
        exact Or.inr ⟨at_, c, hp, ⟨n, hcnt1, hr_lt, hrow_c⟩, hready⟩

theorem prepare_some_retry_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) :
    retryBurst mem s' ≤ retryBurst mem s ∧
      (s'.prepared = .Reset ∨ ∃ at_ row, s'.prepared = .Row at_ ∧
        SlotSome mem s' at_ row ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len) := by
  obtain ⟨_, bound, ready⟩ := prepare_retry_flight_spec now hRel hprep
  exact ⟨bound, ready hd rfl⟩

theorem prepare_some_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) :
    burst mem s' ≤ burst mem s ∧
      (s'.prepared = .Reset ∨ ∃ at_ row, s'.prepared = .Row at_ ∧
        SlotSome mem s' at_ row ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len) := by
  obtain ⟨bound, ready⟩ := prepare_some_retry_spec now hd hRel hprep
  exact ⟨burst_le_of_retryBurst_le mem bound, ready⟩

theorem prepare_row_payload_bound {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {i : Usize}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row i) :
    hd.len.val ≤ TcpProtoSpec.maxIpPayload := by
  obtain ⟨_, reset | ⟨_, row, _, _, ready⟩⟩ := prepare_some_spec now hd rel prep
  · cases reset.symm.trans selected
  · obtain ⟨_, size, limit, _, _⟩ := build_header_and_len _ _ _ _ row s'.built.plan s'.built
      ready.cold_tx_sound ready.tx_ok ready.built_ok
    rw [ready.len_eq]
    exact size.trans limit

#print axioms prepare_some_spec
#print axioms prepare_row_payload_bound

end TcpLayerTopTimersBurstHost

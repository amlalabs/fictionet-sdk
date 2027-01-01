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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {prepared : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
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
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (prepared, s') at hprep
  have run := (TcpEffect.Tcp.prepare_effect mem s now _ _).mp hprep
  obtain ⟨_, hcl⟩ := run.chosen_len
  obtain ⟨flight1, hb1, -, hcnt1, hsome1⟩ := choose_len_retryBurst_le mem laws s s' now n _
    hcnt hRel.clock_inv.deferred_clock
    (fun _ _ hi hr => TcpLayerTopTimersQuiet.quietRowWf_of_rel hRel ⟨n, hcnt, hi, hr⟩)
    hRel.clock_inv.clock_lt_far hcl
  refine ⟨flight1, hb1, fun hd same => ?_⟩
  subst same
  rcases hsome1 hd.len (Prod.mk.inj (ok_inj (hcl.symm.trans run.offered))).1 with
    reset | ⟨slot, c, chosen, below, read, ready⟩
  · exact Or.inl reset
  · exact Or.inr ⟨slot, c, chosen, ⟨n, hcnt1, below, read⟩, ready⟩

theorem prepare_some_retry_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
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

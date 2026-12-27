import StackProofs.Top.Glue.PollUdpConfiguredStable
import StackProofs.Top.Glue.PollUdpRetainedBundleV6

/-! # Progress and the answers of IPv6 resolution on `UdpConfiguredStable` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredProgressAndResolution

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsPr (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Complete `MeetsRfc.progress` clause on `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_progress {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ (rank burst : UdpState → Nat),
      (∀ {s l h} (now : U64) s', UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (none, s') →
        (UdpTakes mem).pull s' now = ok (.Nothing, s'') →
        (UdpTakes mem).LayerInst.wake s' = ok w →
        w.val ≠ U64.max → (udpConfiguredForm facts₀ c₀).clock l now < U64.max / 2 →
        (udpConfiguredForm facts₀ c₀).clock l now < w.val ∧
          ∃ o'' s3, (UdpTakes mem).LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, (UdpTakes mem).pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, (UdpTakes mem).LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                (UdpTakes mem).pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val →
        (UdpTakes mem).LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (some hd, s') →
        (UdpTakes mem).LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  obtain ⟨rank, burst, taken, nothing, idle, woken, emitted, unsent⟩ :=
    retainedUdpBundleRel_progress hM hRows (n := n) hSendFacts
  refine ⟨rank, burst, fun now s' rel => taken now s' rel.toRetained,
    fun now s' rel => nothing now s' rel.toRetained, fun now s' rel => idle now s' rel.toRetained, ?_,
    fun now hd s' out s'' out' rel => emitted now hd s' out s'' out' rel.toRetained,
    fun now hd s' f s'' rel => unsent now hd s' f s'' rel.toRetained⟩
  intro s l h now s' s'' w rel
  rw [udpConfiguredForm_clock]
  exact woken now s' s'' w rel.toRetained

/-- Native `Layer.failed_v6` marks matching sockets failed and refills an empty
report slot on `UdpConfiguredStable`, preserving `q.live` and `ReportSlotSound`. -/
theorem UdpConfiguredStable.failed_v6 {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsPr mem)) (now : U64) (token : U128) :
    ∃ next after tagged' es,
      (UdpLayer mem).failed_v6 s now token = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es) (h ++ [.failed token.val]) after tagged' ∧
      after.live = q.live := by
  obtain ⟨next, after, tagged', es, run, kept, live, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).failed_v6 rows now token
  exact ⟨next, after, tagged', _, run, st.went_plain kept went, live⟩

/-- Resolution failure callback on `UdpConfiguredStableRel` (matching `UdpBundlePack.failedV6`). -/
theorem udpConfiguredStableRel_failed_v6 {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsPr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {h : List UdpPullHistoryItem} (now : U64) (token : U128)
    (related : ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ next, (UdpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n next l (h ++ [.failed token.val]) := by
  obtain ⟨l, q, tagged, st⟩ := related
  obtain ⟨next, after, tagged', es, run, kept, _⟩ := st.failed_v6 (udpRowsOkOfLawful hRows) now token
  exact ⟨next, run, l ++ es, after, tagged', kept⟩

/-- Resolution waiting + deferral callback on `UdpConfiguredStableRel`
(matching `UdpBundlePack.waitingV6`). -/
theorem udpConfiguredStableRel_waiting_v6 {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s₀ s : UdpState} {h₀ h : List UdpPullHistoryItem} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U128)
    (before : ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s₀ l h₀)
    (prepare : (UdpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    (ipv6 : ∃ a, hd.requested.destination = .V6 a)
    (related : ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ marked deferred,
      (UdpTakes mem).LayerInst.waiting_for_v6 s token = ok marked ∧
      (UdpTakes mem).LayerInst.deferred marked now = ok deferred ∧
      ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n deferred l
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨_, _, _, stBefore⟩ := before
  obtain ⟨_, _, _, st⟩ := related
  obtain ⟨_, family⟩ := ipv6
  obtain ⟨marked, deferred, after, tagged', waitRun, deferRun, kept, _, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).waiting_after_prepare (.of_configuredStable stBefore)
      (UdpLayerRfc.Lawful.of_chain hM) (udpRowsOkOfLawful hRows) prepare family token
  exact ⟨marked, deferred, waitRun, deferRun, _, after, tagged', st.went_plain kept went⟩

end ConfiguredProgressAndResolution

#print axioms udpConfiguredStableRel_progress
#print axioms UdpConfiguredStable.failed_v6
#print axioms udpConfiguredStableRel_failed_v6
#print axioms udpConfiguredStableRel_waiting_v6

end StackGlue.Poll

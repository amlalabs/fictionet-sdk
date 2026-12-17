import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmit

/-! # One ordinary UDP send, `prepare` then `emit`, next to queued cold wildcards -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinarySend

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Native `prepare` chose a row with no wildcard at index 0, and native `emit`
wrote that send in a buffer of the header's length. -/
theorem coldWildcardMany_send_ordinary_of_runs {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s1 s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now later : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {out wire : Slice U8}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (prepared : udpPrepare mem s now = ok (some header, s1))
    (ordinary : coldWildcardAt tracked s1.chosen 0 = false)
    (size : out.length = header.len.val) (emitted : udpEmit mem s1 later out = ok (s', wire)) :
    refusal = none ∧ (∀ t ∈ tracked, t.Kept mem s.rows s1.rows) ∧
    ∃ q tagged before packet behind src addrs sent,
      ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked none wcLog ∧
      ColdWildcardOrdinarySelected mem c₀ s1 q tagged before behind packet src addrs sent header ∧
      UdpHeadEmitted mem s1 s' (udpDatagramOf packet) addrs wire ∧
      downRel (.unit header.requested wire.val) (.send sent) ∧
      ColdWildcardManyTableState mem c₀ facts₀ n s'
        (l ++ [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent])
        (h ++ [.down (.unit header.requested wire.val)])
        (udpRunSent q (before ++ behind)) (before ++ behind)
        (tracked.map fun t => t.settled.behindHead s1.chosen) none wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨rfl, ⟨_, head⟩, kept, _, next, _⟩ :=
    coldWildcardMany_prepare_ordinary_state storage st prepared ordinary
  have same_ := coldWildcardAt_map (f := (·.settled)) ColdWildcardTracked.settled_same tracked
  obtain ⟨_, _, before, packet, behind, src, addrs, sent, sel, wrote, down, last⟩ :=
    coldWildcardMany_emit_ordinary_state storage next sendFacts head.ready
      (by rw [same_]; exact ordinary) size emitted
  rw [List.map_map] at last
  exact ⟨rfl, kept, q, tagged, before, packet, behind, src, addrs, sent, st, sel, wrote, down, last⟩

/-- With nothing tracked: the ordinary retained relation, before and after. -/
theorem retained_send_ordinary_of_runs {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s1 s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {now later : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {out wire : Slice U8}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (prepared : udpPrepare mem s now = ok (some header, s1))
    (size : out.length = header.len.val) (emitted : udpEmit mem s1 later out = ok (s', wire)) :
    ∃ facts request src sent, downRel (.unit header.requested wire.val) (.send sent) ∧
      RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ [.retainedSend facts request src sent])
        (h ++ [.down (.unit header.requested wire.val)]) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, down, last⟩ := coldWildcardMany_send_ordinary_of_runs
    storage (coldWildcardMany_nil_iff (wcLog := []).mpr rel) sendFacts prepared rfl size emitted
  exact ⟨_, _, _, _, down, coldWildcardMany_nil_iff.mp ⟨_, _, last⟩⟩

end ColdWildcardOrdinarySend

#print axioms coldWildcardMany_send_ordinary_of_runs
#print axioms retained_send_ordinary_of_runs

end StackGlue.Poll

import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollUdpRetainedBundleBind
import StackProofs.Top.Glue.PollUdpRetainedBundleBoot
import StackProofs.Top.Glue.PollUdpRetainedBundleSendCore
import StackProofs.Top.Glue.PollUdpRetainedBundleReportPull

open StackEffect.StorageSliceVec
open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSendAndCalls

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Complete addressed `MeetsRfc.call` clause for `RetainedUdpBundleRel` under
`udpApiWithPull` (`Bind`, `Close`, `Send`, `Receive`, `Query`,
`PermitBootstrap`, `EndBootstrap`, and addressed `reportPull`). -/
theorem retainedUdpBundleRel_call {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (lf : LayerFactsOf c₀ facts₀) {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (now : U64) (call : UdpPullCall)
    (_ : (udpApiWithPull mem (StackDriven.udpApi mem)).admits s call)
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    ∃ x s' es,
      (udpApiWithPull mem (StackDriven.udpApi mem)).call s now call = ok (x, s') ∧
      RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (retainedUdpForm facts₀ c₀).At ((retainedUdpForm facts₀ c₀).clock l now) es ∧
      OnTime (retainedUdpForm facts₀ c₀) l es ((retainedUdpForm facts₀ c₀).clock l now)
        ((retainedUdpForm facts₀ c₀).clock l now) := by
  have hM := UdpLayerRfc.Lawful.of_chain storage.metas
  have hP := UdpLayerRfc.Lawful.of_chain storage.payload
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨q, tagged, st⟩ := rel
  cases call with
  | inr u =>
    cases u
    obtain ⟨ans, next, es, q', tagged', hCall, st', _⟩ := st.reportPull hM rows lf.send_facts now
    refine ⟨.inr ans, next, es, ?_, ⟨q', tagged', st'⟩,
      retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩
    change (do
      let (report, state) ← (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem).pull s now
      ok (Sum.inr report, state)) = ok (.inr ans, next)
    rw [hCall, bind_ok]
    rfl
  | inl p =>
    rcases p with ⟨req, out⟩
    cases req with
    | Bind breq =>
      obtain ⟨ans, next, q', es, hCall, st', _⟩ := st.bind hM rows lf now breq out
      exact ⟨.inl (ans, out), next, es, by simp [StackDriven.udpApi, hCall],
        ⟨q', tagged, st'⟩, retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩
    | Close handle =>
      obtain ⟨ans, next, q', es, hCall, st', _⟩ := st.close rows now handle out
      exact ⟨.inl (ans, out), next, es, by simp [StackDriven.udpApi, hCall],
        ⟨q', tagged, st'⟩, retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩
    | Send sreq =>
      obtain ⟨ans, next, q', tagged', es, hCall, st', _⟩ :=
        st.send hM hP rows lf.send_facts lf.max_ports now sreq out
      exact ⟨.inl (ans, out), next, es, by simp [StackDriven.udpApi, hCall],
        ⟨q', tagged', st'⟩, retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩
    | Receive handle =>
      obtain ⟨ans, next, out', q', es, hCall, st', _⟩ := st.receive rows now handle out
      exact ⟨.inl (ans, out'), next, es, by simp [StackDriven.udpApi, hCall],
        ⟨q', tagged, st'⟩, retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩
    | Query handle =>
      obtain ⟨ans, next, q', es, hCall, st', _⟩ := st.query rows lf now handle out
      exact ⟨.inl (ans, out), next, es, by simp [StackDriven.udpApi, hCall],
        ⟨q', tagged, st'⟩, retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩
    | PermitBootstrap handle =>
      obtain ⟨ans, next, q', es, tagged', hCall, st', _⟩ := st.permit_bootstrap hM rows now handle out
      exact ⟨.inl (ans, out), next, es, by simp [StackDriven.udpApi, hCall],
        ⟨q', tagged', st'⟩, retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩
    | EndBootstrap handle =>
      obtain ⟨ans, next, q', es, hCall, st', _⟩ := st.end_bootstrap rows now handle out
      exact ⟨.inl (ans, out), next, es, by simp [StackDriven.udpApi, hCall],
        ⟨q', tagged, st'⟩, retainedUdpForm_at facts₀ c₀ _ es, st'.onTime lf.send_facts _ _⟩

end RetainedSendAndCalls

#print axioms retainedUdpBundleRel_call

end StackGlue.Poll

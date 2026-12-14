import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Sim.ResolutionFailure

/-! Apply a failure notice to the socket-indexed UDP call history. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

private theorem pendingAtRow_map (i : Usize) (f : PendingSend → PendingSend)
    (tagged : List (Usize × PendingSend)) :
    pendingAtRow i (tagged.map (fun entry => (entry.1, f entry.2))) =
      (pendingAtRow i tagged).map f := by
  unfold pendingAtRow
  induction tagged with
  | nil => rfl
  | cons entry rest ih =>
    by_cases selected : entry.1 = i
    · simpa [selected] using congrArg (List.cons (f entry.2)) ih
    · simpa [selected] using ih

/-- The notice itself marks every matching head. The native scan runs
after this step and may move one debt into the report slot. -/
theorem ResolutionCallRel.mark_failure {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now token : U64) :
    ∃ marked after tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token =
        Udp.queue_failed_v6 mem marked ∧
      ResolutionCallRel mem c facts n marked (l ++ [.notice (.failed token.val)])
        (h ++ [.failed token.val]) after tagged' := by
  let mark (packet : PendingSend) :=
    { packet with resolution := packet.resolution.recordFailure token.val }
  let tagged' := tagged.map fun entry => (entry.1, mark entry.2)
  let after := { q with pending := recordResolutionFailure token.val q.pending }
  obtain ⟨marked, read, count, run⟩ :=
    failed_resolution_effect mem rows s now token n related.sim.count
  have step := ResolutionStep.failed q.pending token.val
  have markedAgrees : after.agrees := step.keeps_requests.trans related.agrees
  have committed : ResolutionEvent.step (Message := Msg) facts q (.notice (.failed token.val)) after :=
    ⟨related.agrees, markedAgrees, rfl, step⟩
  have history := Rfc.Runs.snoc related.run committed
  have kept := extend_kept related.kept (es := [.notice (.failed token.val)])
    (xs := [.failed token.val]) ⟨after, history⟩ rfl rfl .nil .nil
  have sameUp : ups (h ++ [.failed token.val]) = ups h := by
    rw [ups_append]
    exact List.append_nil _
  have sim := mark_failed_rows_sim mem rows.law related.sim count read
  refine ⟨{ s with rows := marked }, after, tagged', run,
    ⟨history, kept, ?_, markedAgrees, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [sameUp]
    exact sim
  · simp only [tagged', after, List.map_map, Function.comp_def, recordResolutionFailure,
      ← related.queueMap, mark]
  · intro i sock inside slot nonempty
    change ∃ packet, (pendingAtRow i tagged').head? = some packet ∧
      HeadResolution sock.wait_v6 packet.resolution
    rw [show pendingAtRow i tagged' = (pendingAtRow i tagged).map mark from
      pendingAtRow_map i mark tagged, List.head?_map]
    exact related.heads.record_failure mem token rows.law read i sock inside slot nonempty
  · intro i sock inside slot
    rw [sameUp]
    change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row marked i = ok (some sock) at slot
    obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
    rw [read i inside, access.row, bind_ok] at slot
    cases old with
    | none => cases Library.ok_inj slot
    | some value =>
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      change Row _ _ c q.udp (ups h) i (markResolutionFailed token value)
        ((pendingAtRow i tagged').map PendingSend.requestAndSource)
      rw [pendingAtRow_map]
      change Row _ _ c q.udp (ups h) i (markResolutionFailed token value)
        ((recordResolutionFailure token.val (pendingAtRow i tagged)).map PendingSend.requestAndSource)
      rw [recordResolutionFailure_keeps_sends]
      have original := related.fifo i value inside access.row
      exact ⟨original.handle, RxQueue.socket original.rx rfl rfl rfl rfl, original.tx⟩
  · intro i packet member
    rw [pendingAtRow_map, ← List.map_drop, List.mem_map] at member
    obtain ⟨old, oldMember, rfl⟩ := member
    have ready := related.tailsReady i old oldMember
    simp only [mark, ready, SendResolution.recordFailure]
  · intro entry member
    obtain ⟨old, actual, rfl⟩ := List.mem_map.mp member
    obtain ⟨inside, socket, slot⟩ := related.tagPresent old actual
    refine ⟨inside, markResolutionFailed token socket, ?_⟩
    change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row marked old.1 = _
    rw [read old.1 inside, slot, bind_ok, Option.map_some]

#print axioms ResolutionCallRel.mark_failure

end UdpLayerTop

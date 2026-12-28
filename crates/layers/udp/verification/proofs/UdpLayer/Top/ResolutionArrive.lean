import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Lemmas.Bridge
import UdpLayer.Top.ResolutionSameSends
import UdpLayer.Step.Arrive

/-! Receiving a datagram or IP notice retains each socket's SEND ledger. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem ResolutionCallRel.arrive {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c)
    (settings : facts.settings = { receiveBuffer := some c.cap })
    (addresses : facts.hostAddresses = hostAddressesOf c) (noPorts : facts.sendTunnelPorts = Udp.noTunnelPorts)
    (now : U64) (b : Bl) (evidence : udpArrivalEvidence b) :
    ∃ a next after events,
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).arrive s now b = ok (a, next) ∧
      a ≠ .Held ∧ Hands udpBack b a ∧
      ResolutionCallRel mem c facts n next (l ++ events) (h ++ .below b :: answer a) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨a, next, native⟩ :=
    arrive_sim mem metaLaw payload rows cfg related.sim now b facts settings addresses noPorts evidence
  obtain ⟨ev, udp, result⟩ := native.event
  let after : RunWithResolution := { q with udp }
  have agrees : after.agrees := related.agrees.trans result.sending.symm
  have step : ResolutionEvent.step facts q (.ordinary ev) after :=
    ⟨related.agrees, agrees, result.factual, result.step, result.pending _⟩
  have run := Rfc.Runs.snoc related.run step
  let xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) :=
    .below b :: answer a
  have kept := extend_kept related.kept ⟨after, run⟩ (xs := xs)
    (by
      have rest : tookBelow udpResolutionReading (h ++ [.below b]) (answer a) = [] := by cases a <;> rfl
      change ev.below.map Sum.inl ++ [] = _
      rw [result.below]
      change [Sum.inl (belowOf (.record b))] ++ [] =
        [Sum.inl (udpReading.below (downs h) (.record b))] ++
          tookBelow udpResolutionReading (h ++ [.below b]) (answer a)
      rw [rest, udpReading_below_eq])
    (by
      have rest : tookAbove udpResolutionReading (h ++ [.below b]) (answer a) = [] := by cases a <;> rfl
      change ev.above ++ [] = _
      rw [result.above]
      simp only [xs, tookAbove, rest, List.append_nil])
    (by
      have records : ups xs = match (generalizing := false) a with | .Up x => [.record x] | _ => [] := by
        cases a <;> rfl
      change List.Forall₂ udpResolutionReading.up (ups xs) (ev.up ++ [])
      rw [records, List.append_nil]
      exact result.up.imp (fun x y read => (udpReading_up_iff x y).2 read))
    (by
      have refusals : downs xs =
          match (generalizing := false) a with | .Refused reason => [.refusal reason] | _ => [] := by
        cases a <;> rfl
      change List.Forall₂ udpResolutionReading.down (downs xs) (ev.down ++ [])
      rw [refusals, List.append_nil]
      exact result.down.imp (fun x y read => (udpReading_down_iff x y).2 read))
  refine ⟨a, next, after, [.ordinary ev], native.arrive, native.not_held, native.hands,
    related.same_send_queues native.sendQueues run kept ?_ agrees rfl,
    fun sound => sound.ordinary step result.noDelivery⟩
  rw [ups_append]
  cases a <;> exact result.sim

theorem ResolutionCallRel.upper_refusal {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (reason : Ur) :
    ResolutionCallRel mem c facts n s
      (l ++ [.ordinary .upperRefusal]) (h ++ [.above (.refusal reason)]) q tagged := by
  have step : ResolutionEvent.step (Message := Msg) facts q (.ordinary .upperRefusal) q :=
    ⟨related.agrees, related.agrees, trivial, rfl, rfl⟩
  have run := Rfc.Runs.snoc related.run step
  have kept := extend_kept related.kept ⟨q, run⟩ (xs := [.above (.refusal reason)])
    rfl rfl .nil .nil
  exact related.same_send_queues (SameSendQueues.refl rows s.rows) run kept
    (by rw [ups_append, show ups [.above (.refusal reason)] = [] from rfl, List.append_nil]; exact related.sim) related.agrees rfl

#print axioms ResolutionCallRel.arrive
#print axioms ResolutionCallRel.upper_refusal

end UdpLayerTop

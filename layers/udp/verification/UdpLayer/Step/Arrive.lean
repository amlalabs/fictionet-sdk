import UdpLayer.Lemmas.Sim.Rel
import UdpLayer.Lemmas.Sim.Report
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Sim.Take
import UdpLayer.Lemmas.Sim.TakeAcquiring
import UdpLayer.Lemmas.Rfc.ReceiveQueue

/-! # `arrive` keeps `Sim`

`arrive_sim`: any arrival from below (`Takes.arrive`) is one `rfc/udp` step,
keeps `Sim`, and hands back its datagram on refusal. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-- A refusal from UDP holds the datagram IP handed it. -/
def backRel (pu : Rf) (b : Bl) : Prop :=
  ∃ proto, b = .Upward (.Transport proto pu.datagram)

/-- Any arrival from below (`Takes.arrive`) is one `rfc/udp` step, preserves
`Sim`, and hands back its datagram on refusal. -/
theorem arrive_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI refA BOOT c s q ups n) (now : U64) (b : Bl)
    (facts : Udp.Host.Facts) (hset : facts.settings = { receiveBuffer := some c.cap })
    (hhosts : facts.hostAddresses = hostAddressesOf c)
    (htp : facts.sendTunnelPorts = Udp.noTunnelPorts) :
    ∃ a s',
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        ⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩).arrive s now b = ok (a, s') ∧
      a ≠ .Held ∧
      Hands backRel b a ∧
      ∃ ev q', ev.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q ev q' ∧
        ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧
        List.Forall₂ upRel (match a with | .Up x => [.record x] | _ => []) ev.up ∧
        List.Forall₂ downRel (match a with | .Refused f => [.refusal f] | _ => []) ev.down ∧
        Sim refM refP rowsI refA BOOT c s' q' (ups ++ (match a with | .Up x => [.record x] | _ => [])) n := by
  cases b with
  | Upward u =>
    cases u with
    | Transport proto dg =>
      by_cases hsp : dg.specific = .Acquiring
      · obtain ⟨s', htake, r, host', hstep, hsim⟩ :=
          take_acquiring_sim refM mutM refP mutP rowsI refA BOOT hM hP hRows hcfg.1 hs dg hsp
        refine ⟨.Done, s', htake, (fun h => by cases h), trivial,
          .step (.acquiredArrival { receiveBuffer := some c.cap } (arrivalOf dg)) (.arrival r),
          { q with host := host' }, hset.symm,
          ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩,
          by simp [belowOf, hsp, Udp.Host.Ev.below], rfl, .nil, .nil, by simpa using hsim⟩
      obtain ⟨a, s', htake, hpu, r, host', hstep, hd8, hmatch, hsim⟩ :=
        take_sim refM mutM refP mutP rowsI refA BOOT hM hP hRows hcfg.1 hs dg hsp
      refine ⟨a, s', htake, (fun h => by subst h; exact hmatch), ?_,
        .step (.arrival { receiveBuffer := some c.cap } (arrivalOf dg)) (.arrival r),
        { q with host := host' }, hset.symm,
        ⟨(fun _ h => by cases h),
          (fun _ _ pu hev hr ctx hctx hnf => by
            cases hev; cases hr; exact hd8 pu ctx rfl hctx hnf),
          hstep, rfl, rfl, rfl⟩,
        by rcases hh : dg.specific <;> simp [belowOf, hh, Udp.Host.Ev.below] at hsp ⊢,
        rfl, ?_, ?_, ?_⟩
      · cases a with
        | Refused pu => exact ⟨proto, by rw [hpu pu rfl]⟩
        | _ => trivial
      · cases a <;> first | exact .nil | exact False.elim hmatch
      · cases a with
        | Done =>
          cases r with
          | unclaimed b => cases b with
            | true => exact absurd rfl hmatch
            | false => exact .nil
          | _ => exact .nil
        | Refused pu =>
          rw [hmatch]
          exact .cons (show arrivalOf dg = arrivalOf pu.datagram by rw [hpu pu rfl]) .nil
        | Up _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
      · cases a with
        | Done => simpa using hsim
        | Refused _ => simpa using hsim
        | Up _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
    | Error proto te =>
      obtain ⟨a, hrep, r, hstep, hmatch⟩ := report_sim refM mutM refP mutP rowsI refA BOOT hRows hcfg hs te
      refine ⟨a, s, by dsimp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple, Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive]; simp [hrep],
        (fun h => by subst h; exact hmatch),
        ?_, .step (.icmp (hostAddressesOf c) Udp.noTunnelPorts (erroredOf te)) (.icmp r), q,
        ⟨hhosts.symm, htp.symm⟩,
        ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), hstep, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_⟩
      · cases a with
        | Done => trivial
        | Up x => trivial
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => rw [hmatch]; exact .nil
        | Up x =>
          cases x with
          | Icmp _ rp e' =>
            obtain ⟨heq, rfl⟩ := hmatch
            exact .cons (by simp [upRel, heq]) .nil
          | _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => rw [hmatch]; exact .nil
        | Up x =>
          cases x with
          | Icmp _ rp e' => obtain ⟨-, rfl⟩ := hmatch; exact .nil
          | _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => simpa using hs
        | Up x => exact sim_ups hs (fun hd => by rw [handlePort_append])
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
  | ProbeDue _ pn =>
    refine ⟨.Done, s, rfl, (fun h => by cases h), trivial,
      .step (.probeDue (pathNoticeOf pn)) (.probe .declined), q,
      trivial, ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h), rfl, rfl, rfl, rfl⟩,
      rfl, rfl, .nil, .nil, by simpa using hs⟩

end UdpLayerSim

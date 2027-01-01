import RfcFormUdp.ResolutionForm
import UdpLayer.Lemmas.Rfc.Ended
import IpLayer.Lemmas.SpecFields.Coherent
import UdpLayer.Lemmas.Sim.Rel
import UdpLayer.Lemmas.Sim.Report
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Sim.Take
import UdpLayer.Lemmas.Sim.TakeAcquiring
import UdpLayer.Lemmas.Rfc.ReceiveQueue
import UdpLayer.Effect.Arrive

/-! # `arrive` keeps `Sim`

`arrive_sim`: any arrival from below (`Takes.arrive`) is one `rfc/udp` step,
keeps `Sim`, and hands back its datagram on refusal. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A refusal from UDP holds the datagram IP handed it. -/
def backRel (pu : Rf) (b : Bl) : Prop :=
  ∃ proto, b = .Upward (.Transport proto pu.datagram)

/-- The event `ev` an arrival `b` answered with `a` is, from run `q` to `q'`:
a factual `rfc/udp` event and its run step, `b` taken from below, nothing
from above, `a` handed up or refused, and `Sim` after it. -/
structure ArriveStep (facts : Udp.Host.Facts) (q : Udp.Host.Run) (b : Bl)
    (a : fictionet_core.layer.Arrival Ab Rf) (c : Cfg) (s' : Udp X M P R AD) (ups : List Up')
    (n : Usize) (ev : Udp.Host.Ev Msg) (q' : Udp.Host.Run) : Prop where
  /-- The event is factual under `facts`. -/
  factual : ev.Factual facts q
  sending : q'.sending = q.sending
  pending : ∀ pending, Udp.Host.pendingSendsStep q.host ev pending pending
  noDelivery : ∀ reason, ev ≠ .deliverError reason
  /-- The run steps on the event. -/
  step : Udp.Host.RunStep (Message := Msg) q ev q'
  /-- The event takes `b` from below. -/
  below : ev.below = [belowOf (.record b)]
  /-- The event takes nothing from above. -/
  above : ev.above = []
  /-- What `a` hands up is the event's up. -/
  up : List.Forall₂ upRel (match (generalizing := false) a with | .Up x => [.record x] | _ => []) ev.up
  /-- What `a` refuses is the event's down. -/
  down : List.Forall₂ downRel (match (generalizing := false) a with | .Refused f => [.refusal f] | _ => []) ev.down
  /-- `Sim` after the arrival, what `a` hands up handed up. -/
  sim : Sim mem c s' q' (ups ++ (match (generalizing := false) a with | .Up x => [.record x] | _ => [])) n

/-- `Takes.arrive` of `b` from `s` at `now` answers `a` with state `s'`: not
held, its refusal holding `b`, and `event` holds of it: the `rfc/udp` event it
is. -/
structure ArriveOut (s : Udp X M P R AD) (now : U64) (b : Bl)
    (a : fictionet_core.layer.Arrival Ab Rf) (s' : Udp X M P R AD) (event : Prop) : Prop where
  /-- What `arrive` returns. -/
  arrive : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
    mem).arrive s now b = ok (a, s')
  /-- The arrival is not held. -/
  not_held : a ≠ .Held
  /-- A refusal hands back the datagram IP handed up. -/
  hands : Hands backRel b a
  /-- The `rfc/udp` event the arrival is. -/
  event : event
  sendQueues : SameSendQueues mem s.rows s'.rows

/-- Any arrival from below (`Takes.arrive`) is one `rfc/udp` step, preserves
`Sim`, and hands back its datagram on refusal. -/
theorem arrive_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (b : Bl)
    (facts : Udp.Host.Facts) (rules : UdpLayerTop.LayerFactsOf c facts)
    (received : Udp.Host.udpArrivalEvidence b) :
    ∃ a s', ArriveOut mem s now b a s' (∃ ev q', ArriveStep mem facts q b a c s' ups n ev q') := by
  unfold Udp.Host.udpArrivalEvidence at received
  cases b with
  | Upward u =>
    cases u with
    | Transport proto dg =>
      by_cases hsp : dg.specific = .Acquiring
      · obtain ⟨s', hta⟩ :=
          take_acquiring_sim mem hM hP hRows hs dg hsp
        have htake := hta.take
        obtain ⟨r, host', hrun⟩ := hta.run
        have hstep := hrun.step
        have hsim := hrun.sim
        refine ⟨.Done, s',
            { arrive := UdpEffect.arrive_of_run (now := now) (.transport (proto := proto) (UdpEffect.take_to_run htake)),
              not_held := (fun h => by cases h),
              hands := trivial,
              event := ⟨.step (.acquiredArrival (receiveSettings q) (arrivalOf dg)) (.arrival r),
                { q with host := host' },
                      { sending := rfl, pending := fun _ => (Udp.Host.pending_after_eq_self (fun _ h _ => by cases h) _).symm, noDelivery := (fun _ h => by cases h), factual := by rw [Udp.Host.Ev.Factual, rules.settings],
                        step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), not_bound := nofun, step := hstep, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl, sockets := rfl }),
                        below := by simp [belowOf, hsp, Udp.Host.Ev.below],
                        above := rfl,
                        up := .nil,
                        down := .nil,
                        sim := by simpa using hsim }⟩,
              sendQueues := hta.sendQueues }⟩
      obtain ⟨a, s', hto⟩ :=
        take_sim mem hM hP hRows hs dg hsp (received hsp).1 (received hsp).2
      have htake := hto.take
      have hpu := hto.refused
      obtain ⟨r, host', htr⟩ := hto.run
      have hstep := htr.step
      have hd8 := htr.unclaimed
      have hmatch := htr.outcome
      have hsim := htr.sim
      refine ⟨a, s',
          { arrive := UdpEffect.arrive_of_run (now := now) (.transport (proto := proto) (UdpEffect.take_to_run htake)),
            not_held := (fun h => by subst h; exact hmatch),
            hands := ?_,
            event := ⟨.step (.arrival (receiveSettings q) (arrivalOf dg)) (.arrival r),
              { q with host := host' },
                    { sending := rfl, pending := fun _ => (Udp.Host.pending_after_eq_self (fun _ h _ => by cases h) _).symm, noDelivery := (fun _ h => by cases h), factual := by rw [Udp.Host.Ev.Factual, rules.settings],
                      step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ pu hev hr ctx hctx hnf => by
                          cases hev; cases hr; exact hd8 pu ctx rfl hctx hnf), not_bound := nofun, step := hstep, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl, sockets := rfl }),
                      below := by rcases hh : dg.specific <;> simp [belowOf, hh, Udp.Host.Ev.below] at hsp ⊢,
                      above := rfl,
                      up := ?_,
                      down := ?_,
                      sim := ?_ }⟩,
            sendQueues := hto.sendQueues }⟩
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
      obtain ⟨a, hro⟩ := report_sim mem hRows hcfg hs te (IpLayerCoherent.coherent_of_reading received)
      have hrep := hro.report
      obtain ⟨r, hrun⟩ := hro.run
      have hstep := hrun.step
      have hmatch := hrun.answer
      obtain ⟨slot,read⟩ := UdpEffect.reportSlot_total s.too_big te a
      have placed : Sim mem c {s with too_big := slot} q ups n := by
        cases hs
        constructor <;> assumption
      refine ⟨a, {s with too_big := slot},
          { arrive := UdpEffect.arrive_of_run (now := now) (.error (proto := proto) hrep read),
            not_held := (fun h => by subst h; exact hmatch),
            hands := ?_,
            event := ⟨.step (.icmp (hostAddressesOf c) Udp.noTunnelPorts (erroredOf te)) (.icmp r), q,
              { sending := rfl, pending := fun _ => (Udp.Host.pending_after_eq_self (fun _ h _ => by cases h) _).symm, noDelivery := (fun _ h => by cases h), factual := ⟨rules.host_addresses.symm, rules.send_tunnel_ports.symm⟩,
                step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), not_bound := nofun, step := hstep, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl, sockets := rfl }),
                below := rfl,
                above := rfl,
                up := ?_,
                down := ?_,
                sim := ?_ }⟩,
            sendQueues := SameSendQueues.refl hRows s.rows }⟩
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
        | Done => simpa using placed
        | Up x => exact sim_ups placed (fun hd => by rw [handlePort_append])
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
  | ProbeDue proto pn =>
    refine ⟨.Done, s,
        { arrive := UdpEffect.arrive_of_run (mem := mem) (now := now)
            (.probe_due (proto := proto) (pn := pn)),
          not_held := (fun h => by cases h),
          hands := trivial,
          event := ⟨.step (.probeDue (pathNoticeOf pn)) (.probe .declined), q,
                  { sending := rfl, pending := fun _ => (Udp.Host.pending_after_eq_self (fun _ h _ => by cases h) _).symm, noDelivery := (fun _ h => by cases h), factual := trivial,
                    step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), not_bound := nofun, step := rfl, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl, sockets := rfl }),
                    below := rfl,
                    above := rfl,
                    up := .nil,
                    down := .nil,
                    sim := by simpa using hs }⟩,
          sendQueues := SameSendQueues.refl hRows s.rows }⟩

#print axioms arrive_sim

end UdpLayerSim

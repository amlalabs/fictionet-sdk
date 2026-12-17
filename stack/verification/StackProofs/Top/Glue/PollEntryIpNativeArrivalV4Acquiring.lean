import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu
import StackProofs.Top.Glue.PollEntryIpNativeRefusedV4Unaddressed
import IpLayer.Lemmas.SpecFields.Read4

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An unaddressed IPv4 packet at low MTU can reach the acquisition
receiver. Its actual result and any subsequent refusal refine the same
native histories as a regular receive. -/
theorem ipNativeEvolvedAt_arrive_v4_acquiring_or_drop
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (unaddressed : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeEvolvedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    obtain ⟨wellFormed, _, _, _, _, _, _, _, _, _, _, _, _, src, dst⟩ := info.left
    have classification := ipNative_v4_unaddressed_classification (plain4 := plain4) atSt.inv
      (show c.mtu.val < 576 by rwa [mtu]) wellFormed.1 src dst link unaddressed
    obtain ⟨addresses, read, bound, same⟩ := atSt.inv.addr4
    obtain ⟨a, out, arrival⟩ := unaddressed4_arrive_spec (ipMem R MB) s header st.q c e4 e6 st.groups4 st.groups6
      addresses read bound same (by rw [atSt.inv.cfgEq]) atSt.inv.acquiring4
      (callNow now) link p taken classification unaddressed
    have ran : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s) := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]; exact arrival.run
    let ev : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) out)
    have runs := atSt.snoc_normal arrival.step (by intro invalid; cases invalid)
    have runsInit : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
    have upRead : List.Forall₂ RfcFormIpReading.ipReading.up
        (ups ((.below (.Packet (.Ipv4 p link)) :: answer a) : List IpEv)) ([ev].flatMap (ipEvolvedUp c₀)) := by
      rcases arrival.outcome with ⟨rfl, rfl⟩ | ⟨u, rfl, readUp, _⟩
      · exact .nil
      · cases out with
        | none => cases u with | Upward up => cases up <;> exact False.elim readUp | _ => exact False.elim readUp
        | transport _ _ => exact .cons (readUp4_to_reading _ _ readUp) .nil
        | error _ _ => exact .cons (readUp4_to_reading _ _ readUp) .nil
    have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev])
        (h ++ .below (.Packet (.Ipv4 p link)) :: answer a) :=
      kept_native_evolved_append runsInit atSt.kept
        (by cases a <;> simp [ipEvolvedBelow, ev, tookBelow, answer, RfcFormIpReading.ipReading,
          Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
        (by cases a <;> simp [ipEvolvedAbove, ev, tookAbove, answer, Whole.whole, Machines.Rfc.ofSteps])
        upRead
        (by rcases arrival.outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipEvolvedDown, ev, downs, answer, Whole.whole, Machines.Rfc.ofSteps])
    have arrived : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [ev])
        (h ++ .below (.Packet (.Ipv4 p link)) :: answer a) st :=
      { atSt with
        runs := runs
        kept := kept
        now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }
    have atTime : r.At (r.clock l now) [ev] := fun x mem _ time => by
      rw [List.mem_singleton] at mem
      rw [mem] at time
      cases time
    have onTime := ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      runsInit atSt.inv.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.owedWire f hf) atTime
    have noHeld : a ≠ .Held := by
      rcases arrival.outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> intro impossible <;> cases impossible
    refine ⟨a, s, ran, by cases a <;> trivial,
      Or.inl ⟨[ev], fun _ => ⟨c, e4, e6, r4, r6, st, arrived⟩, atTime, onTime, ?_, ?_⟩⟩
    · exact fun held => False.elim (noHeld held)
    · intro u up why back
      rcases arrival.outcome with ⟨done, _⟩ | ⟨native, eq, readUp, packet⟩
      · rw [done] at up
        cases up
      have sameUp : native = u := by injection eq.symm.trans up
      subst native
      cases out with
      | none =>
        cases u with | Upward out => cases out <;> exact False.elim readUp | _ => exact False.elim readUp
      | error _ _ =>
        rcases (step_recv4_facts arrival.step).receive with accepted | rejected
        · exact False.elim accepted.2.1
        · cases rejected.2
      | transport protocol record =>
        cases u with
        | ProbeDue _ _ => exact False.elim readUp
        | Upward upValue =>
          cases upValue with
          | Error _ _ => exact False.elim readUp
          | Transport proto dg =>
            have recordRead : ReadDatagram4 dg record := readUp.2
            have recordEq : ∃ interfaces, record =
                { received4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) none interfaces with
                    replyAllowed := false } := by
              rcases (step_recv4_facts arrival.step).receive with accepted | rejected
              · rcases accepted.2.1 with ordinary | ⟨_, _, interfaces, _, received⟩
                · exact False.elim (unaddressed ordinary.1.2.2.1)
                · exact ⟨interfaces, received⟩
              · cases rejected.2
            have stillUnaddressed : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire dg.packet.val) (castOf dg.link) := by
              obtain ⟨interfaces, received⟩ := recordEq
              have fields := recordRead.fields
              unfold Addressed4
              rw [← fields.source_eq, ← fields.destination_eq, ← fields.link_eq, received]
              exact unaddressed
            obtain ⟨nonempty, version⟩ := packet proto dg rfl
            subst a
            rcases back with rfl | ⟨pr, d, same, rfl⟩
            · exact ipNativeEvolvedAt_refused_v4_unaddressed (plain4 := plain4) now dg .Protocol
                (.Neither (.Upward (.Transport proto dg))) arrived low nonempty version stillUnaddressed rfl
                (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            · have datagram : dg = d := by
                injection same with transport
                injection transport
              subst d
              exact ipNativeEvolvedAt_refused_v4_unaddressed (plain4 := plain4) now dg .Port (.Refused ⟨dg⟩)
                arrived low nonempty version stillUnaddressed rfl
                (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

#print axioms ipNativeEvolvedAt_arrive_v4_acquiring_or_drop

end StackGlue.Poll

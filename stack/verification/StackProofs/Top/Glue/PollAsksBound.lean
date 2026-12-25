import StackProofs.Top.Glue.PollAnsweringLoop
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderLoop
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderModel
import StackProofs.Top.Glue.PollReturnsWhole

/-! # The egress loop asks for no more than the longest frame of the interface

`InEgress.loop` keeps what holds of a device that answers. The recording device, made to answer
always (`answering`), is one, and "no ask in its list is for more than `frameMost` octets" holds of
it. The run of the caller's device is the run of that one, so its list has the bound too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- No ask for room in the list is for more than `most` octets. -/
def AskedAtMost {D : Type} (most : Nat) (entries : List (PublicDeviceEntry D)) : Prop :=
  ∀ ask ∈ PublicDeviceEntry.asks entries, ask.2.val ≤ most

section Entries

variable {D : Type} {driver : device.Device D} {most : Nat}

theorem AskedAtMost.nil : AskedAtMost (D := D) most [] := fun _ here => nomatch here

theorem AskedAtMost.append {one two : List (PublicDeviceEntry D)} (first : AskedAtMost most one)
    (second : AskedAtMost most two) : AskedAtMost most (one ++ two) := fun ask here => by
  unfold PublicDeviceEntry.asks at here
  rw [List.filterMap_append] at here
  exact (List.mem_append.mp here).elim (first ask) (second ask)

/-- Read from the list, the lengths refused are lengths asked for. -/
theorem AskedAtMost.noRoom {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)} {before after : D}
    (bound : AskedAtMost most entries) (order : PublicDeviceOrder driver before entries calls after) {now : time.Instant}
    {len : Usize} (here : .noRoom now len ∈ calls) : len.val ≤ most :=
  bound (now, len) (by rw [order.asks]; exact List.mem_filterMap.mpr ⟨_, here, rfl⟩)

/-- The recording device, made to answer always, keeps the bound for what it is asked within it. -/
theorem answering_recording_sends (driver : device.Device D) (most : Nat) :
    DeviceSends (answering (recordingDevice driver)) (fun dev => AskedAtMost most dev.2) most where
  transmit := by
    intro dev now len holds fits
    by_cases asked : ∃ answer, (recordingDevice driver).transmit dev now len = ok answer
    · obtain ⟨⟨lent, back⟩, asked⟩ := asked
      have kept : ∀ given, AskedAtMost most (back given).2 := by
        unfold recordingDevice at asked
        obtain ⟨⟨_, _⟩, _, asked⟩ := Library.bind_ok_inv asked
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj asked
        exact fun given => holds.append fun ask here => by
          obtain rfl : ask = (now, len) := List.mem_singleton.mp here
          exact fits
      refine ⟨lent, back, congrArg ok (answered_ok asked _), fun _ => kept _, fun _ _ _ written _ => ?_⟩
      by_cases sent : ∃ next, (recordingDevice driver).send (back (some written)) = ok next
      · obtain ⟨next, sent⟩ := sent
        refine ⟨next, congrArg ok (answered_ok sent _), ?_⟩
        unfold recordingDevice at sent
        obtain ⟨_, _, sent⟩ := Library.bind_ok_inv sent
        cases Library.ok_inj sent
        exact (kept _).append fun _ here => nomatch here
      · exact ⟨_, congrArg ok (answered_none sent _), kept _⟩
    · exact ⟨none, fun _ => dev, congrArg ok (answered_none asked _), fun _ => holds, nofun⟩

end Entries

variable {p : PublicProfile}

/-- The same network on a device that always answers. No part of the model reads the device. -/
private noncomputable abbrev PublicProfile.answers (p : PublicProfile) : PublicProfile := { p with driver := answering p.driver }

private def PublicModel.answers (m : PublicModel p) : PublicModel p.answers := { m with base := { m.base with } }

private theorem PublicReached.answers {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    PublicReached p.answers state m.answers where
  lower := { reached.lower with owed := { reached.lower.owed with } }
  tcp := reached.tcp
  udp := { reached.udp with }
  crossed := { reached.crossed with }
  synced := reached.synced
  linkLeft := reached.linkLeft

/-- **The asks of an egress loop**, from any reached state TCP has the device MTU in. -/
theorem PublicReached.loop_asks {entry mid : p.State} {m : PublicModel p} (reached : PublicReached p entry m)
    (synced : PublicSynced p entry m) {now : time.Instant} {isIp udpEmpty received changed : Bool}
    (medium : isIp = isIpMediumBool entry.ifaceState.stack.link.medium)
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty entry mid received changed) :
    ∃ entries calls, PublicDeviceOrder p.driver entry.dev entries calls mid.dev ∧ AskedAtMost m.base.frameMost entries ∧
      ∀ l, EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp isIp udpEmpty (entry.recorded l)
        (mid.recorded (l ++ entries)) received changed := by
  obtain ⟨entries, calls, order, _, all⟩ := egress_loop_recorded loop
  refine ⟨entries, calls, order, ?_, all⟩
  obtain rfl : isIp = isIpMediumBool m.base.medium := medium.trans (congrArg _ reached.lower.medium)
  have own := egress_loop_iff.mpr (egress_loop_answering (all []))
  obtain ⟨_, out, ran, last, stands⟩ := InEgress.loop (p := p.recording.answers) (b := m.recording.answers.base)
    (Holds := fun dev => AskedAtMost m.base.frameMost dev.2) (transport_steps _)
    (answering_recording_sends p.driver m.base.frameMost) now udpEmpty received (s := entry.recorded [])
    (tick := entry.ifaceState.stack.last_now)
    ⟨m.recording.answers, rfl, (reached.recording []).answers, synced, .nil, rfl⟩
  have same : out.dev = (mid.dev, [] ++ entries) :=
    (congrArg (fun r => r.2.2.1) (Library.ok_inj (own.symm.trans ran))).symm
  have holds := stands.holds
  rw [same] at holds
  exact holds

#print axioms AskedAtMost.noRoom
#print axioms answering_recording_sends
#print axioms PublicReached.loop_asks

end StackGlue.Poll

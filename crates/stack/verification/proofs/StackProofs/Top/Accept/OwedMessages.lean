import StackProofs.Top.Accept.OwedDrained
import IpLayer.Lemmas.Queue.FramesOwed

/-! # The messages IP owes when a poll starts to write are the ICMPv4 packets it writes

This is of a state inside a poll on bare IP, where the egress loop starts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip IpLayerTop IpLayerWire LinkLayerForm StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {mid out : p.State} {m : PublicModel p} {owed : List StackBoundary.Frame}

/-- **The egress loop on bare IP** writes the ICMPv4 messages IP owed when it started, in order: all of them, or
those before the first one whose length the device refused. -/
theorem owed_messages_written {now : fictionet_core.Time} {udpEmpty before changed : Bool} {c e4 e6 r4 r6 st}
    (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty mid out before changed)
    (reached : PublicPollAt p mid m) (synced : PublicSynced p mid m) (bare : mid.ifaceState.stack.link.medium = .Ip)
    (ip : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 mid.ifaceState.stack.ip
      m.ipLog m.ipEvents st)
    (closed : ∀ k r, (k, r) ∈ st.q.reasm → ¬ ∃ s d pr i, k = .v4 s d pr i)
    (waits : NoWait mid.ifaceState.stack.ip) (silent : mid.ifaceState.stack.link.owed_up_len = 0#usize)
    (owes : IpLayerQueue.Owes (StackEffect.Tx.ipMem p.ip) mid.ifaceState.stack.ip.host.icmp owed)
    (quiet : mid.ifaceState.stack.ip.host.reports.len = 0#usize)
    (icmp : ∀ f ∈ owed, byteAt f.bytes 0 / 16 = 4 ∧ byteAt f.bytes 9 = 1 ∧ f.nextHop.length = 4)
    (goes : ∀ f ∈ owed, ToNeighbour mid.ifaceState.stack.ip.host f) :
    ∃ entries calls, PublicDeviceOrder p.driver mid.dev entries calls out.dev ∧
      (∀ l, EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp true udpEmpty (mid.recorded l)
        (out.recorded (l ++ entries)) before changed) ∧
      ∃ k ≤ owed.length, ((wroteIn calls).filter isIcmp4).map wire = (owed.take k).map (·.bytes) ∧
        (k = owed.length ∨ ∃ f, owed[k]? = some f ∧ f.bytes.length ∈ refusedIn calls) := by
  have gathers : GathersSix mid.ifaceState.stack.ip := fun j inside ⟨slot, ⟨slots, read, at_⟩, busy, version⟩ => by
    obtain ⟨_, reasm⟩ := ip.inv.reasm
    obtain ⟨_, _, rows⟩ := reasm.wf.memSlices
    cases Library.ok_inj (rows.slots_ref.symm.trans read)
    obtain ⟨long, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    have active : slots.val[j].phase.isActive = true := by
      cases phase : slots.val[j].phase with
      | Free => exact (busy phase).elim
      | Held => exact absurd ((rows.held_iff j inside).mp phase) (ip.inv.holdNone ▸ inside.ne)
      | _ => rfl
    obtain ⟨_, held, -⟩ := (reasm.matchSlices _ _ read rows.memory_ref).2.1 j inside long active
    exact (closed _ _ held ⟨_, _, _, _, by unfold IpLayerReassemble.keyOf; rw [version]⟩).elim
  have start : BareOwes owed mid.ifaceState.stack :=
    .of_reached reached bare silent gathers waits quiet ⟨_, owes, [], (List.append_nil _).symm, nofun⟩ icmp
  obtain ⟨entries, calls, order, again, left, ⟨sent, rfl, wrote⟩, refused⟩ := owed_loop run reached synced start goes
  refine ⟨entries, calls, order, again, sent.length, by simp, by simpa using wrote, ?_⟩
  rcases refused with rfl | ⟨f, first, here⟩
  · exact .inl (by simp)
  · exact .inr ⟨f, by simpa [List.getElem?_append_right, List.head?_eq_getElem?] using first, here⟩

end StackAccept

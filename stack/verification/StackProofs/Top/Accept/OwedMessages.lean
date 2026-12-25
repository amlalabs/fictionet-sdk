import IpLayer.Top.ReasmKept
import StackProofs.Top.Accept.OwedDrained
import StackProofs.Top.Glue.PollNativeIpRingUnique
import StackProofs.Top.Glue.PollNetTraceLinkStage

/-! # The messages IP owes when a poll starts to write are the ICMPv4 packets it writes

This is of a state inside a poll on bare IP, where the egress loop starts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip IpLayerTop IpLayerWire LinkLayerForm StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {mid out : p.State} {m : PublicModel p} {owed : List StackBoundary.Frame}

/-- **The egress loop on bare IP** writes the ICMPv4 messages IP owed when it started, in order: all of them, or
those before the first one whose length the device refused. -/
theorem owed_messages_written {now : time.Instant} {udpEmpty before changed : Bool} {c e4 e6 r4 r6 st}
    (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty mid out before changed)
    (reached : PublicPollAt p mid m) (bare : mid.ifaceState.stack.link.medium = .Ip)
    (ip : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 mid.ifaceState.stack.ip
      m.ipLog m.ipEvents st)
    (slots : ∀ i, ¬ IpLayerMoves.SlotOf (StackEffect.Tx.ipMem p.R p.MB) mid.ifaceState.stack.ip.reasm.slots i .V4)
    (waits : IpNoWait mid.ifaceState.stack.ip) (silent : mid.ifaceState.stack.link.owed_up_len = 0#usize)
    (owes : IpLayerQueue.Owes (StackEffect.Tx.ipMem p.R p.MB) mid.ifaceState.stack.ip.host.icmp owed)
    (icmp : ∀ f ∈ owed, byteAt f.bytes 0 / 16 = 4 ∧ byteAt f.bytes 9 = 1 ∧ f.nextHop.length = 4) :
    ∃ entries calls, PublicDeviceOrder p.driver mid.dev entries calls out.dev ∧
      (∀ l, EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp true udpEmpty (mid.recorded l)
        (out.recorded (l ++ entries)) before changed) ∧
      ∃ k ≤ owed.length, ((wroteIn calls).filter isIcmp4).map wire = (owed.take k).map (·.bytes) ∧
        (k = owed.length ∨ ∃ f, owed[k]? = some f ∧ f.bytes.length ∈ refusedIn calls) := by
  have inv := ip.inv.shadowRouted
  have link := PublicLowerReached.bare_link reached.lower bare
  obtain ⟨_, deviceMtu, -⟩ := link.outgoing_mtus
  have mtu : c.mtu.val = mid.ifaceState.stack.link.device_mtu.val := by
    rw [ip.mtu_eq_base, m.base.ipMtu, ← m.base.linkMtu]; exact deviceMtu.symm
  have start : BareOwes owed mid.ifaceState.stack :=
    { link := link.quiet, silent
      ip :=
        { owes := .same owes
          gathers := fun j here _ phase => by
            cases version : mid.ifaceState.stack.ip.reasm.slots.val[j].key.version with
            | V4 => exact (slots j ⟨_, ⟨_, rfl, by simp⟩, by rw [phase]; nofun, version⟩).elim
            | V6 => rfl
          waits
          clock := inv.nowBelowMax
          payload := by
            have four := inv.pmax.payload4
            have six := inv.pmax.payload6
            have most := inv.cfgOk.mtu_le
            change mid.ifaceState.stack.ip.host.payload_max.1.val = _ at four
            change mid.ifaceState.stack.ip.host.payload_max.2.val = _ at six
            omega }
      fits := fun f here =>
        have ⟨version, protocol, hop⟩ := icmp f here
        ⟨version, protocol, hop, mtu ▸ (inv.owedWire f (Owes.unique owes inv.owed ▸ here)).1⟩ }
  obtain ⟨entries, calls, order, again, left, ⟨sent, rfl, wrote⟩, refused⟩ := owed_loop run start
  refine ⟨entries, calls, order, again, sent.length, by simp, by simpa using wrote, ?_⟩
  rcases refused with rfl | ⟨f, first, here⟩
  · exact .inl (by simp)
  · exact .inr ⟨f, by simpa [List.getElem?_append_right, List.head?_eq_getElem?] using first, here⟩

#print axioms owed_messages_written

end StackAccept

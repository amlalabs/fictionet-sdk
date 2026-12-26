import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.DialUnsent
import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.FinalOpenSyns
import StackProofs.Top.Accept.HeldBack
import StackProofs.Top.Accept.LostHop
import StackProofs.Top.Accept.StoppedLate
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Calls.SynAcked
import TcpLayer.Top.Calls.UnheardOver
import TcpLayer.Top.Wake.SynTimer

/-! # At rest, a dial whose SYNs were all held back has a cause

`lost_unsent`: the SYN was lost for a hop that did not answer, and it waits for its timer, or an answer came that
acknowledges it; or it is put off now; or R2 stopped it.

NOT PROVED: `held_syn6` of `FinalOpenSyns`, and what `put_off_unsent` rests on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {clock : Int}

theorem lost_unsent (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (lost : ConnectionNow codeOffsets s r d.nm fun c log =>
      ended (proj (entries log)) = false ∧ c.pair = d.toFlow.pair ∧ ourSyns (proj (entries log)) ≠ [] ∧
        ∀ tx ∈ txs (proj (entries log)), tx.seg.isSyn = true →
          Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog) :
    NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  obtain ⟨cs, c, log, named, reads, now, took, live, ends, some_, held⟩ := lost
  have current {P : Inc fictionet_interface_datagrams.IcmpMessage →
      List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop} (is : P c log) :
      ConnectionNow codeOffsets s r d.nm P := ⟨cs, c, log, named, reads, now, took, is⟩
  have cause {tx : Tx} (among : tx ∈ txs (proj (entries log))) (syn : tx.seg.isSyn = true) :
      (∃ hop, (∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop) ∧ Unanswered s r 0 hop ∧ RefusedFor s r d hop tx) ∨
        NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
    cases remote : d.remote.address with
    | V4 =>
      obtain ⟨_, lost⟩ := held_syn4 stood dialled remote syn (current ⟨live, among, held _ among syn⟩)
      exact .inl (lost_hop stood rest remote lost)
    | V6 => exact .inr (FinalOpen.held_syn6 stood rest dialled remote syn (current ⟨live, among, held⟩))
  by_cases acked : (sndState c.agreed (proj (entries log))).synAcked = true
  · obtain ⟨_, ours⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨among, syn⟩ := List.mem_filter.mp ours
    obtain ⟨tx, sent, rfl⟩ := List.mem_map.mp among
    refine (cause sent syn).elim (fun ⟨hop, went, no, lost⟩ => ?_) id
    obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now
    refine .acknowledged hop went no tx (by simpa [Segment.isSyn] using syn) lost (fun same => ?_)
      (current (TcpTop.established_of_acked reads named member acked))
    have few := stood.with_.heard d dialled
    obtain ⟨_, place⟩ := List.mem_iff_getElem?.mp member
    have none_ : (recordOf r (tcpNameId d.nm)).countP (fun x => TcpTop.Heard x.ev) = 0 := by omega
    exact absurd acked (Bool.eq_false_iff.mp (TcpTop.window_of_unheard (TcpTop.proto_unheard
      (tcpHost_code s ▸ reads) named (by simpa [recordOf] using List.countP_eq_zero.mp none_) place)).2.2.1)
  have young := Bool.eq_false_iff.mpr acked
  obtain ⟨w, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
  obtain ⟨named', reads', now'⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  rcases TcpTop.wake_by_syn stood.with_.reached.tcp.1 run reads' named' now' live young some_
      (option := codeOffsets.option) (fun _ _ => rfl) (fun syn others came => (took syn others came).2)
      (stood.tcp_clock.trans rest.clock) with
    ⟨before, x, more, after, split, syn, _, quiet, by_⟩ | zero | put | ⟨y, first, waits, stopped⟩
  · refine (cause (by simp [split, proj, Entry.event?, txs, Event.tx?]) syn).elim (fun ⟨hop, went, no, lost⟩ => ?_) id
    have past : (msOf clock : Rat) < w.val := by exact_mod_cast later
    have full : 0 < x.seg.segLen := by
      simp [Segment.segLen, show x.seg.header.flags.syn = true by simpa [Segment.isSyn] using syn]
    exact .unsent (.lost hop went no
      (current ⟨x, more, ⟨before, after, split, full, quiet, by rw [wholeRto_eq]; linarith⟩, lost⟩))
  · omega
  · exact .unsent (put_off_unsent stood rest ends (current rfl) put)
  · exact .stopped ⟨stopped_late stood dialled (current ⟨y, stopped⟩),
      current ⟨y, waits, stopped⟩⟩

end StackAccept

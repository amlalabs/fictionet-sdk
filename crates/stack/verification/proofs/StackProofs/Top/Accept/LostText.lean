import StackProofs.Top.Accept.DialUnsent
import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.HeldBack
import StackProofs.Top.Accept.LostHop
import StackProofs.Top.Accept.StoppedLate
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Join.SynOnRecord
import TcpLayer.Top.Wake.TextTimer

/-! # At rest, an answered dial whose first text is in no frame has a cause

`lost_text`: the text was lost for a hop that did not answer, and it waits for its timer; or it is put off now; or R2 stopped
it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {clock : Int} {iss : UInt32} {window : Nat}

theorem lost_text (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    {a : Std.Array U8 4#usize} (four : d.remote.address = .V4 a)
    (text : ConnectionNow codeOffsets s r d.nm fun c log => ended (proj (entries log)) = false ∧ c.pair = d.toFlow.pair ∧
      TcpTop.Answers c.agreed (proj (entries log)) iss window ∧ sentNew c.agreed (entries log) ≠ 0 ∧
        sendStream (entries log) = tcpOcts (g.gave d.handle))
    (lost : ∀ data ∈ g.sent.drop d.sent,
      ¬ CarriesFirst s.medium data.2 d.toFlow ((iss.toNat + 1) % 2 ^ 32) (g.gave d.handle))
    (outside : ¬ WentInside s r d fun packet =>
      CarriesFirst .Ip packet d.toFlow ((iss.toNat + 1) % 2 ^ 32) (g.gave d.handle)) :
    Stopped codeOffsets s r clock d ∨ Unsent codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  obtain ⟨cs, c, log, named, reads, now, took, live, ends, answers, some_, given⟩ := text
  have current {P : Inc fictionet_interface_datagrams.IcmpMessage →
      List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop} (is : P c log) :
      ConnectionNow codeOffsets s r d.nm P := ⟨cs, c, log, named, reads, now, took, is⟩
  obtain ⟨w, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
  obtain ⟨named', reads', now'⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  rcases TcpTop.wake_by_text stood.with_.reached.tcp.1 run reads' named' now' live (option := codeOffsets.option)
      (fun _ _ => rfl) (fun syn others came => (took syn others came).2) answers some_
      (stood.tcp_clock.trans rest.clock) with
    ⟨before, x, more, after, split, ⟨seq, ack, rst, full, first⟩, quiet, by_⟩ | zero | put | ⟨y, waits, stopped⟩
  · rw [given] at first
    have among : x ∈ txs (proj (entries log)) := by simp [split, proj, Entry.event?, txs, Event.tx?]
    have next : x.seg.header.seq.toNat = (iss.toNat + 1) % 2 ^ 32 := by rw [seq, UInt32.toNat_add]; rfl
    have held : HeldNow s r d x := by
      obtain ⟨y, entry, _, is⟩ := stood.dial_sent dialled named reads now among
      refine current ⟨live, among, ?_⟩
      have went := stood.frameClocks.sent d dialled y entry x _ is
      have entry := Uniq.mem_subLog entry
      obtain ⟨_, net, pair, encodes, source, destination⟩ := TcpLayerTopJoin.sent_between reads entry is
      obtain rfl := Option.some.inj (pair.symm.trans (stood.sent_pair dialled entry is))
      have shows {medium request octets frame} (carries : CarriesUnit medium request octets frame)
          (unit : UnitOf d.toFlow.pair request octets x.bytes) :
          CarriesFirst medium frame d.toFlow ((iss.toNat + 1) % 2 ^ 32) (g.gave d.handle) :=
        next ▸ carries.shows_first unit encodes source destination (congrArg isV6 four) ack rst full first
      refine went.resolve_left ?_ |>.resolve_left ?_
      · rintro ⟨_, went, _, _, unit, carries, -⟩
        exact lost _ went (shows carries unit)
      · rintro ⟨_, _, _, packet, ⟨_, _, _, among, sends⟩, unit, carries, at_, late⟩
        rcases sends with ⟨_, rfl⟩ | rfl <;>
          exact outside ⟨_, among, _, _, _, _, packet, rfl, at_ ▸ late, rfl, rfl, shows carries unit⟩
    obtain ⟨_, refused⟩ := held_back stood dialled rst (text_fits stood four) held
    obtain ⟨hop, went, no, lost⟩ := lost_hop stood rest refused
    have past : (msOf clock : Rat) < w.val := by exact_mod_cast later
    have long : 0 < x.seg.segLen := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr full) (by unfold Segment.segLen; omega)
    exact .inr (.lost hop went no
      (current ⟨x, more, ⟨before, after, split, long, quiet, by rw [wholeRto_eq]; linarith⟩, lost⟩))
  · omega
  · exact .inr (put_off_unsent stood rest ends (current rfl) put)
  · exact .inl ⟨stopped_late stood dialled (current ⟨y, stopped⟩), current ⟨y, waits, stopped⟩⟩

end StackAccept

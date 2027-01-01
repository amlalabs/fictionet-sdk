import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Effect.Unsent

/-! # Unsent keeps `Sim`

`unsent_sim`: `Layer.unsent` drops the prepared datagram, records IP's SEND
refusal for `pull`, logs `.send` (handing the SEND request down) followed by
`.takeError` (taking IP's SEND error), and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The events `es` an unsent of the prepared datagram `hd`, refused with
`f`, is, from run `q` to `q2`: factual run steps, `f` taken from below,
nothing from above or up, the SEND request given down, `Sim` after them, and
one send fewer taken. -/
structure UnsentSteps (facts : Udp.Host.Facts) (q : Udp.Host.Run) (f : Nr)
    (hd : fictionet_core.layer.Header Rd) (c : Cfg) (s2 : Udp X M P R AD) (ups : List Up')
    (n : Usize) (es : List (Udp.Host.Ev Msg)) (q2 : Udp.Host.Run) : Prop where
  /-- The events are factual run steps. -/
  steps : RunSteps facts q es q2
  /-- The events take `f` from below. -/
  below : es.flatMap Udp.Host.Ev.below = [belowOf (.never f)]
  /-- The events take nothing from above. -/
  above : es.flatMap Udp.Host.Ev.above = []
  /-- The events hand nothing up. -/
  up : es.flatMap Udp.Host.Ev.up = []
  /-- The events give the SEND request down. -/
  down : List.Forall₂ downRel [.request hd.requested] (es.flatMap Udp.Host.Ev.down)
  /-- `Sim` after the unsent. -/
  sim : Sim mem c s2 q2 ups n
  /-- One send fewer is taken. -/
  shrinks : q2.sending.length < q.sending.length
  /-- IP's error waits for `pull`. -/
  error : ∃ options, s2.send_error = some (behindOptions options f)

/-- `Layer.unsent` drops the prepared datagram, records IP's SEND refusal for
`pull`, logs `.send` (handing the SEND request down) followed by `.takeError`
(taking IP's SEND error), and preserves `Sim`; `g` are the sends of each row
before it. -/
theorem unsent_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s1 q ups n g)
    (now : U64) (f : Nr)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2, Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s1 now f) s2
      (∃ request source slot packet at_ old new q2,
        UnsentSteps mem facts q f hd c s2 ups n
          [.send (sendFactsOf c q.host.ports q.host.bootstrap request) request source packet,
            .takeError (ipSendRefusalOf f)] q2 ∧
        ConsumedSend mem c s1 s2 q q2 ups n g ⟨request, source, slot, false⟩ at_ old.waiting.val old new) := by
  obtain ⟨sock, _, _, _, m, req, rep, slot, _, _, A, _, next, _, _, out⟩ := hready.sends hs rowView
  obtain ⟨turn, after, _⟩ := ok_of_spec (Usize.add_spec (x := s1.chosen) (y := 1#usize) (by
    have := next.within
    have := n.hBounds
    scalar_tac))
  obtain ⟨back, tx, sending, write, drop, consumed, sim⟩ := next.removed hM hP hRows hs rowView turn core.num.Usize.MAX
    (some (behindOptions (UdpQueue.optionsOf m) f)) s1.chosen (q.host.sent + 1) [ipSendRefusalOf f]
    (by cases f <;> rfl) (by simp)
  obtain ⟨earlier, later, split, rfl⟩ := consumed.split
  obtain ⟨packet, allowed, down, _⟩ := out.sends _ rfl
  have errors : q.errors = [] := by rw [hs.errs, hready.1]
  let sent : Udp.Host.Run := { q with host := { q.host with sent := q.host.sent + 1 }, sending := earlier ++ later }
  let refused : Udp.Host.Run := { sent with errors := [ipSendRefusalOf f] }
  refine ⟨_, ?_, req, rep, slot, packet, s1.chosen, sock, _, refused, {
    steps := .cons (q1 := sent)
      (by show _ = facts.sendFacts _ _ _; rw [hsendFacts])
      (Udp.Host.runStep_send_iff.mpr
        { held := ⟨earlier, slot, later, split, rfl⟩, step := ⟨allowed, rfl⟩, errors := rfl, ephemeral_binds := rfl
          sockets := rfl })
      (.cons (q1 := refused) trivial (Udp.Host.runStep_takeError_iff.mpr
        { room := by simp [sent, errors], host := rfl, sending := rfl, errors := by simp [sent, refused, errors]
          ephemeral_binds := rfl, sockets := rfl }) .nil)
    below := rfl, above := rfl, up := rfl, down := .cons down .nil, sim, shrinks := by simp [refused, sent, split], error := ⟨_, rfl⟩ },
    consumed⟩
  exact (unsent_effect ..).2 ⟨some m, _, turn, next.first,
    (refuse_effect mem { s1 with chosen := core.num.Usize.MAX } s1.chosen _).2 (.dropped write drop), after, rfl⟩

/-- `Layer.unsent` returns, and does what `UnsentSteps` says. -/
theorem unsent_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    (now : U64) (f : Nr)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2, Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s1 now f) s2
      (∃ es q2, UnsentSteps mem facts q f hd c s2 ups n es q2) := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨next, result⟩ :=
    unsent_sim_from_rows mem hM hP hRows hs hready view now f facts hsendFacts
  obtain ⟨request, source, _, packet, _, _, _, after, unsent, _⟩ := result.after
  exact ⟨next, result.returns, [.send _ request source packet, .takeError (ipSendRefusalOf f)], after, unsent⟩

end UdpLayerSim

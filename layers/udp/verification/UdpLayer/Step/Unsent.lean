import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.HeldRefusal
import UdpLayer.Lemmas.Rfc.OtherAddr

/-! # Unsent keeps `Sim`

`unsent_sim`: `Layer.unsent` drops the prepared datagram, records IP's SEND
refusal for `pull`, logs `.send` (handing the SEND request down) followed by
`.takeError` (taking IP's SEND error), and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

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
  error : s2.send_error = some f

/-- `Layer.unsent` drops the prepared datagram, records IP's SEND refusal for
`pull`, logs `.send` (handing the SEND request down) followed by `.takeError`
(taking IP's SEND error), and preserves `Sim`. -/
theorem unsent_sim_from_rows
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s1 q ups n g)
    (now : U64) (f : Nr)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2, Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s1 now f) s2
      (∃ request source packet q2,
        UnsentSteps mem facts q f hd c s2 ups n
          [.send (sendFactsOf c q.host.ports q.host.bootstrap request) request source packet,
            .takeError (ipSendRefusalOf f)] q2 ∧
        ConsumedSend mem c s1 s2 q q2 ups n g request source false (fun _ => .None)) := by
  obtain ⟨hse, at', sock, met, pay, m, rest, addrR, initializing, hch, hatn, hsock, hv, hfam, hadd, hrq,
    -, hcase⟩ := hready
  have hs4 := hs.config.source4
  have hs6 := hs.config.source6
  have hz4 := hs.config.size4_max
  have hz6 := hs.config.size6_max
  have hsA := hs.config.addresses
  have herrs0 : q.errors = [] := by rw [hs.errs, hse]
  obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s1.rows at'
  have hr' := hrowAt.row
  have hrm := hrowAt.row_mut
  rw [hsock, Result.ok.injEq] at hr'; subst hr'
  obtain ⟨q', hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
  obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
    have := n.hBounds; scalar_tac))
  obtain ⟨tpop, remaining, head, htpop, afterRows⟩ :=
    sim_tx_pop_from_rows mem hRows hs rowView hatn hsock hrm hv hv' t1 core.num.Usize.MAX
      (some f) at' (q.host.sent + 1) [ipSendRefusalOf f] rfl (by simp) (Or.inr (ne_unfit hatn))
  have hsendOf := htpop.send
  have hsplit := htpop.split
  have hsim2 := htpop.sim
  generalize tpop.req = req at *
  generalize tpop.rep = rep at *
  generalize tpop.ended = ended at *
  generalize tpop.pre = pre at *
  generalize tpop.post = post at *
  dsimp only at hsendOf hsplit hsim2
  have hend : ended = false := by
    rcases hcase with ⟨-, h2, -⟩ | ⟨-, -, h3, -, -⟩
    · exact hsendOf.not_ended (h2 c.boot hs.boot.mode)
    · exact hsendOf.not_ended_of_boot h3
  subst hend
  have hfit : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hcase' : ResolvedSend c m addrR initializing ∨ InitSend c q.host req m addrR initializing := by
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl { not_init := h1, not_boot := h2 c.boot hs.boot.mode,
                     resolved := by rw [← hs4, ← hs6]; exact h3 }
    · exact Or.inr { init := h1, source := h2, unspec := unspecOf_of_bootOf_eq h3,
                     permitted := bootstrap_of_bootsNow hs h4 h5 hsendOf _ }
  obtain ⟨A, sp, hsd⟩ :=
    sendable_ipSend (st := q.host) hz4 hz6 hs.config.cfg_ok hfam hadd hrq hsendOf hfit hcase'
  have hmk := hsd.sends
  set outBytes : Udp.Bytes := Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
    (Udp.transmittedChecksum (Udp.computedChecksum A
      (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) with houtBytes
  obtain ⟨ipO, hallow, hdown, -⟩ := hmk outBytes rfl
  set s2 : Udp X M P R AD :=
    { s1 with rows := back (some { sock with tx := q', wait_v6 := .None }), turn := t1, chosen := core.num.Usize.MAX,
              send_error := some f, send_error_at := at' }
  have href := refuse_spec mem
    ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' sock back hrm q' hpop
  have hunsent : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      mem s1 now f = ok s2 := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    rw [hch]
    simp [s2, href, ht1]
  set q1 : Udp.Host.Run :=
    { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post }
  set q2 : Udp.Host.Run :=
    { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post,
             errors := [ipSendRefusalOf f] }
  refine ⟨_,
      { returns := hunsent,
        after := ⟨req, rep, ipO, q2,
              { steps := RunSteps.cons (q1 := q1)
                  (by show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts])
                  (Udp.Host.runStep_send_iff.mpr { held := ⟨pre, post, hsplit, rfl⟩, step := ⟨hallow, rfl⟩, errors := rfl, ephemeral_binds := rfl })
                  (RunSteps.cons (q1 := q2) trivial
                    (Udp.Host.runStep_takeError_iff.mpr { room := (by simp [q1, herrs0]), host := rfl, sending := rfl, errors := (by simp [q1, q2, herrs0]), ephemeral_binds := rfl }) .nil),
                below := rfl,
                above := rfl,
                up := rfl,
                down := .cons hdown .nil,
                sim := hsim2,
                shrinks := by simp only [q2]; rw [hsplit]; simp,
                error := rfl },
          ⟨at', sock, { sock with tx := q', wait_v6 := .None }, remaining, pre, post,
            hatn, hsock, (hRows.law.write s1.rows at' sock back hrm _).rows, rfl, head, hsplit, rfl, afterRows⟩⟩ }⟩

theorem unsent_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    (now : U64) (f : Nr)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2, Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s1 now f) s2
      (∃ es q2, UnsentSteps mem facts q f hd c s2 ups n es q2) := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨next, result⟩ :=
    unsent_sim_from_rows mem hRows hs hready view now f facts hsendFacts
  obtain ⟨request, source, packet, after, unsent, _⟩ := result.after
  exact ⟨next, result.returns, [.send _ request source packet, .takeError (ipSendRefusalOf f)], after, unsent⟩

end UdpLayerSim

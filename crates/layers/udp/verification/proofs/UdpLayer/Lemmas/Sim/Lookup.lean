import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_waiting_for_v6
import UdpLayer.Lemmas.Sim.RowSends
import UdpLayer.Top.LookupFailed

/-! # IPv6 neighbour lookups

`waiting_for_v6_spec`: the datagram just offered waits for a lookup.
`failed_v6_spec`: a lookup failed, and every datagram that waits for it is
marked, before one of them is reported (`Udp::queue_failed_v6`). Both keep
`Sim` and every send. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The run of `waiting_for_v6` when a socket is chosen. -/
theorem waiting_for_v6_at {s : Udp X M P R AD} {sock : Socket M P} {put : Option (Socket M P) → R} {tx : Queue M P}
    {token : U128} (chosen : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (some sock, put))
    (marked : Queue.set_wait mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting
      (.Resolving token) = ok tx) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token =
      ok { s with rows := put (some { sock with tx }) } := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
  simp only [chosen, bind_ok, uncurry_apply_pair, marked]

/-- Every run of `waiting_for_v6` changes nothing, or writes the lookup to the next datagram of the chosen socket. -/
theorem waiting_for_v6_run (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {token : U128} (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token = ok s') :
    s' = s ∨ ∃ sock put tx, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (some sock, put) ∧
      Queue.set_wait mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting
        (.Resolving token) = ok tx ∧ s' = { s with rows := put (some { sock with tx }) } := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 at run
  obtain ⟨⟨slot, put⟩, row, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none => exact .inl (by rw [← Library.ok_inj run, rows.none_back _ _ _ row])
  | some sock =>
    obtain ⟨tx, marked, run⟩ := Library.bind_ok_inv run
    exact .inr ⟨sock, put, tx, row, marked, (Library.ok_inj run).symm⟩

/-- `Layer::waiting_for_v6`: the datagram the chosen socket sends next waits
for the lookup `token`. With no socket there nothing changes. -/
theorem waiting_for_v6_spec
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g) (token : U128) :
    ∃ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token = ok next ∧
      ((mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok none ∧ next = s) ∨
        ∃ old new, KeptSends mem c s next q ups n g s.chosen old new
          (List.modify · old.waiting.val fun packet => { packet with resolution := .waiting token.val })) := by
  obtain ⟨slot, back, access⟩ := rows.law.agree s.rows s.chosen
  cases slot with
  | none =>
    refine ⟨s, ?_, .inl ⟨access.row, rfl⟩⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
    simp only [access.row_mut, bind_ok, uncurry_apply_pair, rows.none_back s.rows s.chosen back access.row_mut]
  | some sock =>
    have inside : s.chosen.val < n.val := by
      by_contra outside
      cases Library.ok_inj (access.row.symm.trans (rows.past s.rows n s.chosen sim.count (Nat.le_of_not_lt outside)))
    obtain ⟨es, met, pay, held⟩ := (view.1 s.chosen sock inside access.row).tx
    obtain ⟨tx, met', run, _, waits⟩ := set_wait_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM held.view sock.waiting (.Resolving token)
    have tx' := held.rewaited waits (List.forall₂_iff_get.2 ⟨by simp, fun k _ _ => by
      simp only [List.get_eq_getElem, List.getElem_mapIdx]
      split <;> exact ⟨_, rfl⟩⟩)
    exact ⟨_, waiting_for_v6_at mem access.row_mut run, .inr ⟨sock, { sock with tx },
      sim_keep rows sim view inside access.row access.row_mut ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, UdpQueue.set_wait_sizes hM _ run⟩ ⟨_, _, _, tx'⟩ rfl
        fun _ matched => matched.wait hM run⟩⟩

/-- The marks keep `Sim` and every send. -/
theorem failed_v6_spec
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g) (now : U64) (token : U128) :
    ∃ after, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token =
        Udp.queue_failed_v6 mem { s with rows := after } ∧
      EachSocket mem (LookupFailed mem token) s.rows after n ∧ Sim mem c { s with rows := after } q ups n ∧
      RowsWithSends mem c { s with rows := after } q ups n g := by
  obtain ⟨after, run, each⟩ := failed_v6_marks mem hM rows sim.count (fun i sock inside read =>
    let ⟨_, _, _, held⟩ := (view.1 i sock inside read).tx; ⟨_, _, _, held.view⟩) now token
  have keeps (new old : Socket M P) (h : LookupFailed mem token new old) : SameButSends mem new old := by
    have sizes := UdpQueue.fail_v6_sizes hM _ h.marked
    rw [h.others]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, sizes⟩
  have sends : RowsWithSends mem c { s with rows := after } q ups n g := each.sends keeps
    (fun new old sends h ⟨es, met, pay, held⟩ => by
      obtain ⟨_, queue⟩ := h.view hM held.view
      exact ⟨_, _, _, held.rewaited queue
        (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ => ⟨_, rfl⟩))⟩) view
  exact ⟨after, run, each, sim_sockets rows sim (each.mono keeps) sends (sim.waits.congr fun i new inside read =>
    let ⟨old, was, h⟩ := each.back inside read
    ⟨old, was, fun quiet => by rw [h.others]; exact quiet⟩) sim.errs sim.sentBound, sends⟩

/-- The loop marks the send queue of each socket. -/
theorem failed_v6_each (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {E : Socket M P → Socket M P → Prop}
    (same_ : ∀ sock, E sock sock) (joins : ∀ {x y z}, E x y → E y z → E x z) {hop : U128}
    (edit : ∀ old new, LookupFailed mem hop new old → E old new) {n : Usize} {table after : R}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop mem table hop n 0#usize = ok after) :
    EachRow mem E table after := by
  refine .of_loop same_ joins (n := n)
    (loop := fun table at_ => Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop mem table hop n at_)
    (fun table at_ stop => ?_) (fun table at_ after inside run => ?_) run
  · rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop, ite_eq_right stop]
  · rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop, ite_eq_left inside] at run
    obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, wrote, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
    refine ⟨mid, next, ?_, advance, run⟩
    cases slot with
    | none => cases Library.ok_inj wrote; exact .write laws same_ row .none
    | some old =>
      obtain ⟨_, marked, wrote⟩ := Library.bind_ok_inv wrote
      cases Library.ok_inj wrote
      exact .write laws same_ row (.some (edit _ _ ⟨rfl, marked⟩))

/-- `failed_v6` ends in `queue_failed_v6`, after its loop over the rows. -/
theorem failed_v6_run {s s' : Udp X M P R AD} {now : U64} {hop : U128}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now hop = ok s') :
    ∃ n rows, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop mem s.rows hop n 0#usize = ok rows ∧
      Udp.queue_failed_v6 mem { s with rows } = ok s' := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 at run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨rows, marks, run⟩ := Library.bind_ok_inv run
  exact ⟨n, rows, marks, run⟩

end UdpLayerSim

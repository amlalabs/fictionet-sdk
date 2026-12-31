import RouterProofs.Contained.Top.PollInTime
import RouterProofs.Contained.Top.Poll
import RouterProofs.Contained.Top.PassEnvFailProofs
import RouterProofs.Contained.Link.PlacesBridge
import RouterProofs.Contained.Link.PlacesEthPendingPres
import LinkLayer.Effect.Header
import LinkLayer.Effect.Wrap
import CoreProofs.Clock
import StackProofs.Effect.Time.TotalMicros

/-! # Unified post-`serve` and `poll_loop2` slot classification

Factorizes the shared queue/refusal/slot-preservation proofs for
`send_from_loop`, `send_from`, `send_waiting_for_loop`, `send_own`, `serve`,
and `poll_loop2` over a single `LinkServePolicy`, instantiated once for bare-IP
ports (`NoWaitingFor`) and once for Ethernet ports (`EthSlotOk`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## 1. Queue chain helpers and `LinkServePolicy` -/

theorem queue_chain_unique {MTU : Usize} {slots : List (memory.Slot MTU)}
    {head : Usize} {xs ys : List Nat}
    (hx : Queue.Chain slots head xs) (hy : Queue.Chain slots head ys) : xs = ys := by
  induction hx generalizing ys with
  | nil _ => cases hy with | nil _ => rfl | cons _ _ => omega
  | cons _ _ ih => cases hy with | nil _ => omega | cons _ tail' => exact congrArg _ (ih tail')

theorem chain_suffix_local {MTU : Usize} {slots : List (memory.Slot MTU)}
    {a : Nat} {suf : List Nat} (hat : a < slots.length) :
    ∀ {head : Usize} {p : List Nat},
      Queue.Chain slots head (p ++ a :: suf) → Queue.Chain slots (slots[a]'hat).next suf
  | _, [], hc => by simp only [List.nil_append] at hc; cases hc with | cons _ tail => exact tail
  | _, _ :: _, hc => by simp only [List.cons_append] at hc; cases hc with | cons _ tail => exact chain_suffix_local hat tail

private theorem micros_to_ms_eq_msOf (t : Instant) {i4 : U64}
    (h : fictionet_core.clock.micros_to_ms t.micros = ok i4) :
    i4.val = msOf t := by
  obtain ⟨m, hm, hmv⟩ := CoreClock.micros_to_ms_spec t.micros
  obtain rfl := Library.ok_inj (h.symm.trans hm)
  unfold msOf; rw [hmv]; omega

/-- Policy describing a per-port link invariant and waiting-slot postcondition
preserved across `Router.serve` and `Router.poll_loop2` at millisecond `ms`. -/
structure LinkServePolicy (ms : Nat) where
  Ready : PLink → Prop
  Pres : PLink → PLink → Prop
  WaitOk : PLink → fictionet_core.addresses.Address → Bool → Instant → Prop
  pres_refl : ∀ l, Pres l l
  pres_trans : ∀ {l1 l2 l3}, Pres l1 l2 → Pres l2 l3 → Pres l1 l3
  waitOk_mono : ∀ {l1 l2 addr asked t}, Pres l1 l2 → WaitOk l1 addr asked t → WaitOk l2 addr asked t
  unblocked : ∀ {l l'}, Ready l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
      placesMem l = ok l' → Ready l'
  advance : ∀ {l l'} {msU : U64}, Ready l → msU.val = ms →
    fictionet_layer_link.Link.advance placesMem l msU = ok l' → Ready l' ∧ Pres l l'
  header : ∀ {l l' req ans}, Ready l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      placesMem l req = ok (ans, l') → Ready l' ∧ Pres l l'
  deferred : ∀ {l l'} {msU : U64}, Ready l → msU.val = ms →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
      placesMem l msU = ok l' → Ready l' ∧ Pres l l'
  wrap : ∀ {l l'} {msU : U64} {req out out'}, Ready l → msU.val = ms →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      placesMem l msU req out = ok (l', out') → Ready l' ∧ Pres l l'
  later_resolving : ∀ {l l1 req}, Ready l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      placesMem l req = ok (.Later, l1) →
    (fictionet_layer_link.Link.resolving placesMem l1 req.next_hop = ok true →
      ∀ t, WaitOk l1 req.next_hop true t) ∧
    (∀ {lw msU}, msU.val = ms →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        placesMem l1 msU req = ok lw →
      Ready lw ∧ Pres l1 lw ∧
      (fictionet_layer_link.Link.resolving placesMem lw req.next_hop = ok true →
        ∀ t, WaitOk lw req.next_hop true t))
  never_failed : ∀ {l l1 req why t}, Ready l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      placesMem l req = ok (.Never why, l1) →
    ms < msOf t + 1000 →
    fictionet_layer_link.Link.resolution_failed placesMem l1 req.next_hop = ok true →
    WaitOk l1 req.next_hop false t
  prepare_emit : (∀ l l', Pres l l') ∨
    (∀ {l l1 o} {msU : U64}, Ready l → msU.val = ms →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        placesMem l msU = ok (o, l1) →
      Ready l1 ∧ Pres l l1 ∧
      (∀ own, o = some own → ∀ (sub sub' : Slice U8) {l2}, sub.length = own.len.val →
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
          placesMem l1 msU sub = ok (l2, sub') →
        Ready l2 ∧ Pres l1 l2))

def PolicySlotOk {MTU : Usize} {ms : Nat} (pol : LinkServePolicy ms) (l_cur : PLink)
    (sl : memory.Slot MTU) (port : Usize) : Prop :=
  ∀ ip, sl.held.hop = .Port port ip → pol.WaitOk l_cur ip sl.held.is_asked sl.time

def AllPolicySlotsOk {MTU : Usize} {ms : Nat} (pol : LinkServePolicy ms) (l_cur : PLink)
    (slots : List (memory.Slot MTU)) (waiting : List Nat) (port : Usize) : Prop :=
  ∀ i ∈ waiting, ∀ (hi : i < slots.length), PolicySlotOk pol l_cur (slots[i]'hi) port

private def AllPolicySlotsOkWhen {MTU : Usize} {ms : Nat} (pol : LinkServePolicy ms)
    (P : Bool → Prop) (l_cur : PLink) (slots : List (memory.Slot MTU))
    (waiting : List Nat) (port : Usize) : Prop :=
  ∀ i ∈ waiting, ∀ (hi : i < slots.length), P (slots[i]'hi).held.is_asked →
    PolicySlotOk pol l_cur (slots[i]'hi) port

private theorem allPolicySlotsOk_mono {MTU : Usize} {ms : Nat} {pol : LinkServePolicy ms}
    {l1 l2 : PLink} {slots : List (memory.Slot MTU)} {waiting : List Nat} {port : Usize}
    (hpres : pol.Pres l1 l2) (h : AllPolicySlotsOk pol l1 slots waiting port) :
    AllPolicySlotsOk pol l2 slots waiting port :=
  fun i hi hilt ip hhop => pol.waitOk_mono hpres (h i hi hilt ip hhop)

/-! ## 2. Unified `drop_for`, `send_from`, `send_waiting_for`, `send_own`, `serve`, `poll_loop2` -/

section GenericServe

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)

include hPorts hSlots

theorem drop_for_valid_hop {s s' : router.Router Ports Routes Slots R}
    {place : queue.Place} {end_ : table.End} {next' : Option queue.Place}
    {pre suf free : List Nat} {a : Nat}
    (hv : Queue.Valid slotsIn s.queue s.read_by_net (pre ++ a :: suf) free)
    (hw : WalkCursor (slotsIn s.queue.slots) pre (a :: suf) (some place))
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (next', s')) :
    Queue.Valid slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) ∧
    WalkCursor (slotsIn s'.queue.slots) pre suf next' ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    s'.table.now = s.table.now ∧
    (∀ i ∈ pre ++ suf, ∀ (hi1 : i < (slotsIn s'.queue.slots).length) (hi0 : i < (slotsIn s.queue.slots).length),
      ((slotsIn s'.queue.slots)[i]'hi1).held = ((slotsIn s.queue.slots)[i]'hi0).held ∧
      ((slotsIn s'.queue.slots)[i]'hi1).time = ((slotsIn s.queue.slots)[i]'hi0).time) ∧
    Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn s'.table.ports) := by
  have hcursor_step : ∀ {slots' : List (memory.Slot MTU)} {nxt : Usize} {suf' : List Nat}
      (hlen' : slots'.length = (slotsIn s.queue.slots).length),
      (∀ (hb : place.before.val < (slotsIn s.queue.slots).length),
        place.before.val ∈ pre → (slots'[place.before.val]'(hlen'.symm ▸ hb)).next = nxt) →
      WalkCursor slots' pre (nxt.val :: suf') (some ⟨place.before, nxt⟩) := by
    intro slots' nxt suf' hlen' hupd
    cases hw with
    | head hbef => exact .head (by rw [hlen']; exact hbef)
    | @mid _ _ b _ hb _ => exact .mid (hlen'.symm ▸ hb) (hupd hb (by simp))
  obtain ⟨rfl, hpin⟩ := walkCursor_placeIn hw
  have hat := Queue.chain_lt hv.wait_chain place.at.val (by simp)
  have hslot := Queue.slot_spec hSlots s.queue place.at hat
  obtain ⟨out, q1, q2, hrem, hgb, hlen2, hv2⟩ := Queue.valid_remove_give_back hSlots s.queue s.read_by_net hv place (pre ++ suf) hpin
  obtain ⟨out1, q11, hrem1, hout_eq, _, _, _, hlt_b, hge_b⟩ := Queue.remove_spec hSlots s.queue place hat
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrem.symm.trans hrem1)
  have hlen1 : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
    by_cases hbef : place.before.val < (slotsIn s.queue.slots).length
    · rw [(hlt_b hbef).2, List.length_set]
    · rw [(hge_b (by omega)).2]
  obtain ⟨q20, hgb0, hslots2, _, _, _, _⟩ := Queue.give_back_spec hSlots q1 place.at (hlen1.symm ▸ hat)
  obtain rfl := Library.ok_inj (hgb.symm.trans hgb0)
  have hnd := List.nodup_append.mp hv.wait_nodup
  have hne_rem : ∀ i ∈ pre ++ suf, i ≠ place.at.val := fun i hi eq => by
    subst eq; simp only [List.mem_append] at hi
    exact hi.elim (fun hp => hnd.2.2 _ hp _ (List.mem_cons_self ..) rfl) (List.nodup_cons.mp hnd.2.1).1
  have hrem_hop : ∀ i ∈ pre ++ suf, (slotsIn q1.slots)[i]? = (slotsIn s.queue.slots)[i]? ∨
      ∃ s0, (slotsIn s.queue.slots)[i]? = some s0 ∧ (slotsIn q1.slots)[i]? = some { s0 with next := ((slotsIn s.queue.slots)[place.at.val]'hat).next } := by
    intro i _
    by_cases hb : place.before.val < (slotsIn s.queue.slots).length
    · obtain ⟨_, hsl1⟩ := hlt_b hb
      by_cases hib : i = place.before.val
      · subst hib; right; exact ⟨_, List.getElem?_eq_getElem hb, by rw [hsl1, List.getElem?_set_self hb]⟩
      · left; rw [hsl1, List.getElem?_set_ne (Ne.symm hib)]
    · obtain ⟨_, hsl1⟩ := hge_b (by omega); left; rw [hsl1]
  have hgb_ne : ∀ i, i ≠ place.at.val → (slotsIn q2.slots)[i]? = (slotsIn q1.slots)[i]? := fun i hne => by
    rw [hslots2, List.getElem?_set_ne (Ne.symm hne)]
  have hwc2 : WalkCursor (slotsIn q2.slots) pre suf out := by
    cases htail : chain_suffix_local hat hv.wait_chain with
    | nil _ => rw [ite_eq_right (by omega)] at hout_eq; rw [hout_eq]; exact .done
    | cons lt _ =>
      rw [ite_eq_left lt] at hout_eq; rw [hout_eq]
      exact hcursor_step hlen2 fun hb hmem => by
        have h1 := hgb_ne place.before.val (hne_rem _ (List.mem_append_left _ hmem))
        obtain ⟨_, hsl1⟩ := hlt_b hb
        rw [hsl1, List.getElem?_set_self hb, List.getElem?_eq_getElem (hlen2.symm ▸ hb)] at h1
        exact congrArg (·.next) (Option.some.inj h1)
  obtain ⟨hmeta, hnow_df⟩ := drop_for_onlyMeta portRoom routeRoom slotRoom hPorts rule driver hrun
  unfold router.Router.drop_for at hrun; rw [hslot, bind_ok] at hrun
  obtain ⟨t0, _, hdp⟩ := Library.bind_ok_inv hrun
  obtain ⟨t1, hgoes, _, _, _, _, _, _, _⟩ :=
    Table.one_goes_frame hPorts routeRoom t0 ((slotsIn s.queue.slots)[place.at.val]'hat).origin
      (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩)
      (fun ps p => interface_at_mut_frame ps p)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hdp.symm.trans (Effect.Router.drop_packet_ok
    portRoom routeRoom slotRoom rule (recording driver) { s with table := t0 } place hslot hgoes hrem hgb))
  refine ⟨hv2, hwc2, hlen2, hnow_df, fun i hi hi1 hi0 => ?_, hmeta⟩
  have h1 := hgb_ne i (hne_rem i hi); rw [List.getElem?_eq_getElem hi1] at h1
  rcases hrem_hop i hi with heq | ⟨s0, hs0, hq1_i⟩
  · rw [heq, List.getElem?_eq_getElem hi0] at h1; rw [Option.some.inj h1]; exact ⟨rfl, rfl⟩
  · rw [hq1_i] at h1; rw [List.getElem?_eq_getElem hi0] at hs0
    obtain rfl := Option.some.inj hs0; rw [Option.some.inj h1]; exact ⟨rfl, rfl⟩

private abbrev SendFromLoopPostPolicy {Ports Routes Slots D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port (Recorded D)))
    (slotsIn : Slots → List (memory.Slot MTU))
    {ms : Nat} (pol : LinkServePolicy ms) (at_ port : Usize) (b allowFresh : Bool)
    (next_hop : fictionet_core.addresses.Address)
    (t : table.Table Ports Routes) (q : queue.Queue Slots)
    (out : router.Sent × table.Table Ports Routes × queue.Queue Slots) : Prop :=
  ∀ (read : Option Usize) (waiting free : List Nat),
    Queue.Valid slotsIn q read waiting free → ∀ (hat : at_.val < (slotsIn q.slots).length),
    ((slotsIn q.slots)[at_.val]'hat).held.is_asked = b →
    Queue.Valid slotsIn out.2.2 read waiting free ∧
    (slotsIn out.2.2.slots).length = (slotsIn q.slots).length ∧
    (∀ i (hi1 : i < (slotsIn out.2.2.slots).length) (hi0 : i < (slotsIn q.slots).length),
      ((slotsIn out.2.2.slots)[i]'hi1).next = ((slotsIn q.slots)[i]'hi0).next ∧
      ((slotsIn out.2.2.slots)[i]'hi1).time = ((slotsIn q.slots)[i]'hi0).time ∧
      ((slotsIn out.2.2.slots)[i]'hi1).held.hop = ((slotsIn q.slots)[i]'hi0).held.hop ∧
      (i ≠ at_.val → ((slotsIn out.2.2.slots)[i]'hi1).held.is_asked = ((slotsIn q.slots)[i]'hi0).held.is_asked)) ∧
    ∀ u0 : interface.Used (Recorded D),
      ((portsIn t.ports)[port.val]?).bind (·.used) = some u0 →
      pol.Ready u0.link →
      (b = true ∨ allowFresh = true → out.1 ≠ .Ask) ∧
      (out.1 = .Blocked → refusalsAt (portsIn t.ports) port.val < refusalsAt (portsIn out.2.1.ports) port.val) ∧
      ∃ u1, ((portsIn out.2.1.ports)[port.val]?).bind (·.used) = some u1 ∧
        pol.Ready u1.link ∧ pol.Pres u0.link u1.link ∧
        (out.1 = .Waits → ∀ (hat' : at_.val < (slotsIn out.2.2.slots).length),
          pol.WaitOk u1.link next_hop
            ((slotsIn out.2.2.slots)[at_.val]'hat').held.is_asked
            ((slotsIn out.2.2.slots)[at_.val]'hat').time)

private theorem send_from_loop_policy {ms : Nat} (pol : LinkServePolicy ms)
    (at_ : Usize) (b allowFresh : Bool) (now : Instant) (msU : U64) (hmsU : msU.val = ms)
    (port : Usize) (next_hop : fictionet_core.addresses.Address) :
    ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize)
      (out : router.Sent × table.Table Ports Routes × queue.Queue Slots),
      router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
        t q at_ b allowFresh now msU port next_hop sent = ok out →
      SendFromLoopPostPolicy portsIn slotsIn pol at_ port b allowFresh next_hop t q out := by
  apply router.Router.send_from_loop.fixpoint_induct
    (motive := fun f => ∀ t q sent out, f t q sent = ok out →
      SendFromLoopPostPolicy portsIn slotsIn pol at_ port b allowFresh next_hop t q out)
  · exact Loop.answers_admissible3 _
  · intro _ ih t q sent out hrun read waiting free hv hat hb_eq
    obtain ⟨sl, hsl, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    have hsl_eq : sl = (slotsIn q.slots)[at_.val]'hat :=
      Library.ok_inj (hsl.symm.trans (Queue.slot_spec hSlots q at_ hat))
    obtain ⟨all_back, o, at_back, ho, hpm, _, hat_port⟩ := portsServeRel_of_portMut hPorts routeRoom t port
    rw [hpm, bind_ok] at h2; simp only [uncurry_apply_pair] at h2
    have hq_same : Queue.Valid slotsIn q read waiting free ∧
        (slotsIn q.slots).length = (slotsIn q.slots).length ∧
        (∀ i (hi1 : i < (slotsIn q.slots).length) (hi0 : i < (slotsIn q.slots).length),
          ((slotsIn q.slots)[i]'hi1).next = ((slotsIn q.slots)[i]'hi0).next ∧
          ((slotsIn q.slots)[i]'hi1).time = ((slotsIn q.slots)[i]'hi0).time ∧
          ((slotsIn q.slots)[i]'hi1).held.hop = ((slotsIn q.slots)[i]'hi0).held.hop ∧
          (i ≠ at_.val → ((slotsIn q.slots)[i]'hi1).held.is_asked = ((slotsIn q.slots)[i]'hi0).held.is_asked)) :=
      ⟨hv, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h2
      exact ⟨hq_same.1, hq_same.2.1, hq_same.2.2, fun u0 hu0 => by rw [hu0] at ho; cases ho⟩
    | some used =>
      dsimp only at h2
      obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨piece, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨i1, _, h5⟩ := Library.bind_ok_inv h4; simp only [lift, bind_ok] at h5
      obtain ⟨l0, hadv, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨⟨s1, l1⟩, hhdr, h7⟩ := Library.bind_ok_inv h6; simp only [uncurry_apply_pair] at h7
      have hget_u : ∀ u' : interface.Used (Recorded D),
          ((portsIn (all_back (at_back (some u'))))[port.val]?).bind (·.used) = some u' ∧
          refusalsAt (portsIn t.ports) port.val = used.device.refusals ∧
          refusalsAt (portsIn (all_back (at_back (some u')))) port.val = u'.device.refusals := fun u' =>
        let ⟨hg, hr0, hr1⟩ := hat_port used u' rfl
        ⟨by rw [hg]; rfl, hr0, hr1⟩
      have hl1_ready : pol.Ready used.link → pol.Ready l1 ∧ pol.Pres used.link l1 := fun hru => by
        obtain ⟨hr0, hp0⟩ := pol.advance hru hmsU hadv
        obtain ⟨hr1, hp1⟩ := pol.header hr0 hhdr
        exact ⟨hr1, pol.pres_trans hp0 hp1⟩
      cases s1 with
      | Now link =>
        dsimp only at h7; obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨end_, _, h9⟩ := Library.bind_ok_inv h8
        set len := core.cmp.impls.OrdUsize.max end_ link.least
        obtain ⟨⟨o1, tback⟩, htr, h10⟩ := Library.bind_ok_inv h9; simp only [uncurry_apply_pair] at h10
        have htrInv := recording_transmit_inv driver used.device now len htr
        have hblocked : ∀ (filled : Option (Slice U8)) (l2 : PLink),
            o1.any (len.val ≤ ·.length) = false →
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
              placesMem l1 msU = ok l2 →
            SendFromLoopPostPolicy portsIn slotsIn pol at_ port b allowFresh next_hop t q
              (router.Sent.Blocked, { t with ports := all_back (at_back (some { used with device := tback filled, link := l2, wake := core.num.U64.saturating_add msU 1#u64, is_blocked := true })) }, q) := by
          intro filled l2 hany hdef _ _ _ hv' _ _
          refine ⟨hv', rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun u0 hu0 hru0 => ?_⟩
          rw [hu0] at ho; obtain rfl := Option.some.inj ho
          obtain ⟨hr1, hp1⟩ := hl1_ready hru0
          obtain ⟨hr2, hp2⟩ := pol.deferred hr1 hmsU hdef
          obtain ⟨hg, hr0, hr1_ref⟩ := hget_u { used with device := tback filled, link := l2, wake := core.num.U64.saturating_add msU 1#u64, is_blocked := true }
          have href := (htrInv filled).2.2.2; rw [hany] at href; simp only [Bool.false_eq_true, ↓reduceIte] at href
          exact ⟨(fun _ h => by cases h), (fun _ => by rw [hr0, hr1_ref]; dsimp only; omega), _, hg, hr2, pol.pres_trans hp1 hp2, (fun hc _ => by cases hc)⟩
        cases o1 with
        | none =>
          dsimp only at h10; obtain ⟨l2, hdef, h11⟩ := Library.bind_ok_inv h10; obtain rfl := Library.ok_inj h11
          exact hblocked none l2 rfl hdef read waiting free hv hat hb_eq
        | some outBuf =>
          dsimp only at h10
          by_cases hge : Slice.len outBuf >= len
          · rw [ite_eq_left hge] at h10
            obtain ⟨⟨l2, _⟩, hwrap, h11⟩ := Library.bind_ok_inv h10; simp only [uncurry_apply_pair] at h11
            obtain ⟨⟨_, _⟩, _, h12⟩ := Library.bind_ok_inv h11; simp only [uncurry_apply_pair] at h12
            obtain ⟨_, _, h13⟩ := Library.bind_ok_inv h12; obtain ⟨⟨_, ib1⟩, _, h14⟩ := Library.bind_ok_inv h13
            simp only [uncurry_apply_pair] at h14; obtain ⟨s5, _, h15⟩ := Library.bind_ok_inv h14
            obtain ⟨t2, hsend, h16⟩ := Library.bind_ok_inv h15
            have hle_out : len.val ≤ outBuf.length := by have := Slice.len_val outBuf; scalar_tac
            have hany_t : (some outBuf).any (len.val ≤ ·.length) = true := by simp [Option.any, hle_out]
            have href2 : used.device.refusals ≤ t2.refusals := by
              have h1' := (recording_send_inv driver (tback (some (ib1 s5))) t2 hsend).2.2
              have h2' := (htrInv (some (ib1 s5))).2.2.2; rw [hany_t] at h2'; simp only [↓reduceIte, Nat.add_zero] at h2'; omega
            cases hm : piece.more with
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at h16; obtain rfl := Library.ok_inj h16
              refine ⟨hq_same.1, hq_same.2.1, hq_same.2.2, fun u0 hu0 hru0 => ?_⟩
              rw [hu0] at ho; obtain rfl := Option.some.inj ho
              obtain ⟨hr1, hp1⟩ := hl1_ready hru0; obtain ⟨hr2, hp2⟩ := pol.wrap hr1 hmsU hwrap
              obtain ⟨hg, _, _⟩ := hget_u { used with device := t2, link := l2 }
              exact ⟨(fun _ h => by cases h), (fun hc => by cases hc), _, hg, hr2, pol.pres_trans hp1 hp2, (fun hc _ => by cases hc)⟩
            | true =>
              simp only [hm, ↓reduceIte] at h16
              obtain ⟨sent1, _, h17⟩ := Library.bind_ok_inv h16
              obtain ⟨q1, hq1, h18⟩ := Library.bind_ok_inv h17
              obtain ⟨q1', hq1', hq1_len, hv1⟩ := Queue.valid_has_sent hSlots q read hv at_ sent1 hat
              obtain rfl := Library.ok_inj (hq1.symm.trans hq1')
              obtain ⟨q1'', hq1'', hslots1, _, _, _, _⟩ := Queue.has_sent_spec hSlots q at_ sent1 hat
              obtain rfl := Library.ok_inj (hq1.symm.trans hq1'')
              have hb1_eq : ((slotsIn q1.slots)[at_.val]'(hq1_len.symm ▸ hat)).held.is_asked = b := by
                simp only [hslots1, List.getElem_set_self (by simpa [List.length_set] using hat)]; exact hb_eq
              obtain ⟨hv2, hlen2, hnh2, hih_u⟩ := ih _ q1 sent1 out h18 read waiting free hv1 (hq1_len.symm ▸ hat) hb1_eq
              refine ⟨hv2, hlen2.trans hq1_len, fun i hi1 hi0 => ?_, fun u0 hu0 hru0 => ?_⟩
              · have hi_mid : i < (slotsIn q1.slots).length := hlen2 ▸ hi1
                obtain ⟨hn2, ht2, hh2, ha2⟩ := hnh2 i hi1 hi_mid
                by_cases heq : at_.val = i
                · subst heq
                  have hget1 : (slotsIn q1.slots)[at_.val]'hi_mid =
                      { (slotsIn q.slots)[at_.val]'hi0 with held := { ((slotsIn q.slots)[at_.val]'hi0).held with sent := sent1 } } := by
                    simp only [hslots1, List.getElem_set_self (by simpa [List.length_set] using hi0)]
                  rw [hget1] at hn2 ht2 hh2; exact ⟨hn2, ht2, hh2, fun hne => absurd rfl hne⟩
                · have hget1 : (slotsIn q1.slots)[i]'hi_mid = (slotsIn q.slots)[i]'hi0 := by
                    simp only [hslots1, List.getElem_set_ne heq]
                  rw [hget1] at hn2 ht2 hh2 ha2; exact ⟨hn2, ht2, hh2, ha2⟩
              · rw [hu0] at ho; obtain rfl := Option.some.inj ho
                obtain ⟨hr1, hp1⟩ := hl1_ready hru0; obtain ⟨hr2, hp2⟩ := pol.wrap hr1 hmsU hwrap
                obtain ⟨hg, hr0, hr1_ref⟩ := hget_u { used with device := t2, link := l2 }
                obtain ⟨hna, hblk, u1, hu1, hr_u1, hp_u1, hwait1⟩ := hih_u _ hg hr2
                exact ⟨hna, fun hb => by have hlt := hblk hb; rw [hr0]; rw [hr1_ref] at hlt; dsimp only at hlt; omega,
                  u1, hu1, hr_u1, pol.pres_trans (pol.pres_trans hp1 hp2) hp_u1, hwait1⟩
          · rw [ite_eq_right hge] at h10
            obtain ⟨l2, hdef, h11⟩ := Library.bind_ok_inv h10; obtain rfl := Library.ok_inj h11
            have hnotle : ¬ (len.val ≤ outBuf.length) := by have := Slice.len_val outBuf; scalar_tac
            exact hblocked (some outBuf) l2 (by simp [Option.any, hnotle]) hdef read waiting free hv hat hb_eq
      | Later =>
        dsimp only at h7
        have htail_res : ∀ (l2 : PLink),
            (pol.Ready used.link → pol.Ready l2 ∧ pol.Pres used.link l2 ∧
              (fictionet_layer_link.Link.resolving placesMem l2 next_hop = ok true →
                ∀ t, pol.WaitOk l2 next_hop true t)) →
            (do
              let b1 ← fictionet_layer_link.Link.resolving placesMem l2 next_hop
              if b1 then
                let q1 ← queue.Queue.is_asked slotRoom q at_
                let t1 := { t with ports := all_back (at_back (some { used with link := l2 })) }
                ok (router.Sent.Waits, t1, q1)
              else
                let t1 := { t with ports := all_back (at_back (some { used with link := l2 })) }
                ok (router.Sent.Ended table.End.Full, t1, q)) = ok out →
            SendFromLoopPostPolicy portsIn slotsIn pol at_ port b allowFresh next_hop t q out := by
          intro l2 hl2_ready hrem read' waiting' free' hv' hat' _
          obtain ⟨b1, hres, h9⟩ := Library.bind_ok_inv hrem
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h9; obtain rfl := Library.ok_inj h9
            refine ⟨hv', rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun u0 hu0 hru0 => ?_⟩
            rw [hu0] at ho; obtain rfl := Option.some.inj ho
            obtain ⟨hr2, hp2, _⟩ := hl2_ready hru0; obtain ⟨hg, _, _⟩ := hget_u { used with link := l2 }
            exact ⟨(fun _ hc => by cases hc), (fun hc => by cases hc), _, hg, hr2, hp2, (fun hc _ => by cases hc)⟩
          | true =>
            simp only [↓reduceIte] at h9; obtain ⟨q1, hq1, h10⟩ := Library.bind_ok_inv h9; obtain rfl := Library.ok_inj h10
            obtain ⟨q1', hq1', hq1_len, hv1⟩ := Queue.valid_is_asked hSlots q read' hv' at_ hat'
            obtain rfl := Library.ok_inj (hq1.symm.trans hq1')
            obtain ⟨q1'', hq1'', hslots1, _, _, _, _⟩ := Queue.is_asked_spec hSlots q at_ hat'
            obtain rfl := Library.ok_inj (hq1.symm.trans hq1'')
            refine ⟨hv1, hq1_len, fun i hi1 hi0 => ?_, fun u0 hu0 hru0 => ?_⟩
            · by_cases heq : at_.val = i
              · subst heq; simp [hslots1, List.getElem_set_self (by simpa [List.length_set] using hi0)]
              · simp [hslots1, List.getElem_set_ne heq]
            · rw [hu0] at ho; obtain rfl := Option.some.inj ho
              obtain ⟨hr2, hp2, hok2⟩ := hl2_ready hru0; obtain ⟨hg, _, _⟩ := hget_u { used with link := l2 }
              refine ⟨(fun _ hc => by cases hc), (fun hc => by cases hc), _, hg, hr2, hp2, fun _ hat1 => ?_⟩
              have hask_t : ((slotsIn q1.slots)[at_.val]'hat1).held.is_asked = true := by
                simp only [hslots1, List.getElem_set_self (by simpa [List.length_set] using hat')]
              rw [hask_t]; exact hok2 hres _
        have hready_l1 : pol.Ready used.link → pol.Ready l1 ∧ pol.Pres used.link l1 ∧
            (fictionet_layer_link.Link.resolving placesMem l1 next_hop = ok true →
              ∀ t, pol.WaitOk l1 next_hop true t) := fun hru => by
          obtain ⟨hr0, hp0⟩ := pol.advance hru hmsU hadv
          obtain ⟨hr1, hp1⟩ := pol.header hr0 hhdr
          exact ⟨hr1, pol.pres_trans hp0 hp1, (pol.later_resolving hr0 hhdr).1⟩
        have hready_want : ∀ {l2 : PLink},
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
              placesMem l1 msU { next_hop := next_hop, bytes := UScalar.cast UScalarTy.U32 i1, tos := 0#u8 } = ok l2 →
            pol.Ready used.link → pol.Ready l2 ∧ pol.Pres used.link l2 ∧
            (fictionet_layer_link.Link.resolving placesMem l2 next_hop = ok true →
              ∀ t, pol.WaitOk l2 next_hop true t) := fun hwant hru => by
          obtain ⟨hr0, hp0⟩ := pol.advance hru hmsU hadv
          obtain ⟨_, hp1⟩ := pol.header hr0 hhdr
          obtain ⟨hr2, hp2, hok2⟩ := (pol.later_resolving hr0 hhdr).2 hmsU hwant
          exact ⟨hr2, pol.pres_trans (pol.pres_trans hp0 hp1) hp2, hok2⟩
        cases b with
        | true => simp only [↓reduceIte] at h7; exact htail_res l1 hready_l1 h7 read waiting free hv hat hb_eq
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h7
          cases allowFresh with
          | true =>
            simp only [↓reduceIte] at h7; obtain ⟨l2, hwant, h8⟩ := Library.bind_ok_inv h7
            exact htail_res l2 (hready_want hwant) h8 read waiting free hv hat hb_eq
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h7
            by_cases hsent0 : sent = 0#usize
            · rw [ite_eq_left hsent0] at h7; obtain ⟨b1, _, h8⟩ := Library.bind_ok_inv h7
              cases b1 with
              | true =>
                simp only [↓reduceIte] at h8; obtain ⟨l2, hwant, h9⟩ := Library.bind_ok_inv h8
                exact htail_res l2 (hready_want hwant) h9 read waiting free hv hat hb_eq
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h8; obtain rfl := Library.ok_inj h8
                refine ⟨hq_same.1, hq_same.2.1, hq_same.2.2, fun u0 hu0 hru0 => ?_⟩
                rw [hu0] at ho; obtain rfl := Option.some.inj ho
                obtain ⟨hr1, hp1⟩ := hl1_ready hru0; obtain ⟨hg, _, _⟩ := hget_u { used with link := l1 }
                exact ⟨(fun hor => by rcases hor with hc | hc <;> cases hc), (fun hc => by cases hc), _, hg, hr1, hp1, (fun hc _ => by cases hc)⟩
            · rw [ite_eq_right hsent0] at h7; obtain ⟨l2, hwant, h8⟩ := Library.bind_ok_inv h7
              exact htail_res l2 (hready_want hwant) h8 read waiting free hv hat hb_eq
      | Never _ =>
        dsimp only at h7
        have hret_noans : SendFromLoopPostPolicy portsIn slotsIn pol at_ port b allowFresh next_hop t q
            (router.Sent.Ended table.End.NoAnswer, { t with ports := all_back (at_back (some { used with link := l1 })) }, q) := by
          intro _ _ _ hv' _ _
          refine ⟨hv', rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun u0 hu0 hru0 => ?_⟩
          rw [hu0] at ho; obtain rfl := Option.some.inj ho
          obtain ⟨hr1, hp1⟩ := hl1_ready hru0; obtain ⟨hg, _, _⟩ := hget_u { used with link := l1 }
          exact ⟨(fun _ hc => by cases hc), (fun hc => by cases hc), _, hg, hr1, hp1, (fun hc _ => by cases hc)⟩
        cases b with
        | true => simp only [↓reduceIte] at h7; obtain rfl := Library.ok_inj h7; exact hret_noans read waiting free hv hat hb_eq
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h7
          obtain ⟨i3, hi3, h7⟩ := Library.bind_ok_inv h7; obtain ⟨i4, hi4, h7⟩ := Library.bind_ok_inv h7
          by_cases hlt : msU < core.num.U64.saturating_add i4 1000#u64
          · rw [ite_eq_left hlt] at h7; obtain ⟨b1, hrf, h8⟩ := Library.bind_ok_inv h7
            cases b1 with
            | true =>
              simp only [↓reduceIte] at h8; obtain rfl := Library.ok_inj h8
              have hi3_eq : i3 = sl.time.micros := Library.ok_inj (hi3.symm.trans (StackTime.total_micros_eq sl.time))
              have hi4_eq : i4.val = msOf sl.time := micros_to_ms_eq_msOf sl.time (hi3_eq ▸ hi4)
              have hms_lt_sl : ms < msOf sl.time + 1000 := by
                have hltv : msU.val < (core.num.U64.saturating_add i4 1000#u64).val := hlt
                have hsat : (core.num.U64.saturating_add i4 1000#u64).val ≤ i4.val + 1000 := by
                  rw [core.num.U64.saturating_add_val_eq]; exact Nat.min_le_right _ _
                omega
              refine ⟨hq_same.1, hq_same.2.1, hq_same.2.2, fun u0 hu0 hru0 => ?_⟩
              rw [hu0] at ho; obtain rfl := Option.some.inj ho
              obtain ⟨hr0, hp0⟩ := pol.advance hru0 hmsU hadv
              obtain ⟨hr1, hp1⟩ := pol.header hr0 hhdr
              obtain ⟨hg, _, _⟩ := hget_u { used with link := l1, wake := core.num.U64.saturating_add msU 1#u64 }
              exact ⟨(fun _ hc => by cases hc), (fun hc => by cases hc), _, hg, hr1, pol.pres_trans hp0 hp1,
                fun _ _ => by rw [hb_eq, ← hsl_eq]; exact pol.never_failed hr0 hhdr hms_lt_sl hrf⟩
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h8; obtain rfl := Library.ok_inj h8; exact hret_noans read waiting free hv hat hb_eq
          · rw [ite_eq_right hlt] at h7; obtain rfl := Library.ok_inj h7; exact hret_noans read waiting free hv hat hb_eq

private theorem send_from_policy {ms : Nat} (pol : LinkServePolicy ms)
    {s s' : router.Router Ports Routes Slots R} {at_ : Usize} {held : memory.Held}
    {allowFresh : Bool} {res : router.Sent}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms) (_ : 0 ≤ s.table.now.micros.val)
    (hrun : router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) s at_ held allowFresh = ok (res, s')) :
    s'.read_by_net = s.read_by_net ∧ s'.table.now = s.table.now ∧
    (∀ (waiting free : List Nat),
      Queue.Valid slotsIn s.queue s.read_by_net waiting free → ∀ (hat : at_.val < (slotsIn s.queue.slots).length),
      ((slotsIn s.queue.slots)[at_.val]'hat).held.is_asked = held.is_asked →
      Queue.Valid slotsIn s'.queue s'.read_by_net waiting free ∧
      (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
      (∀ i (hi1 : i < (slotsIn s'.queue.slots).length) (hi0 : i < (slotsIn s.queue.slots).length),
        ((slotsIn s'.queue.slots)[i]'hi1).next = ((slotsIn s.queue.slots)[i]'hi0).next ∧
        ((slotsIn s'.queue.slots)[i]'hi1).time = ((slotsIn s.queue.slots)[i]'hi0).time ∧
        ((slotsIn s'.queue.slots)[i]'hi1).held.hop = ((slotsIn s.queue.slots)[i]'hi0).held.hop ∧
        (i ≠ at_.val → ((slotsIn s'.queue.slots)[i]'hi1).held.is_asked = ((slotsIn s.queue.slots)[i]'hi0).held.is_asked)) ∧
      ∀ port addr u0, held.hop = .Port port addr →
        ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u0 → pol.Ready u0.link →
        (held.is_asked = true ∨ allowFresh = true → res ≠ .Ask) ∧
        (res = .Blocked → refusalsAt (portsIn s.table.ports) port.val < refusalsAt (portsIn s'.table.ports) port.val) ∧
        ∃ u1, ((portsIn s'.table.ports)[port.val]?).bind (·.used) = some u1 ∧
          pol.Ready u1.link ∧ pol.Pres u0.link u1.link ∧
          (res = .Waits → ∀ (hat' : at_.val < (slotsIn s'.queue.slots).length),
            pol.WaitOk u1.link addr
              ((slotsIn s'.queue.slots)[at_.val]'hat').held.is_asked
              ((slotsIn s'.queue.slots)[at_.val]'hat').time)) := by
  have hnow_eq : s'.table.now = s.table.now := by
    cases hh : held.hop with
    | Host => exact (send_from_serveRel portRoom routeRoom slotRoom hPorts rule driver (port := 0#usize) (fun _ _ h => by rw [hh] at h; cases h) hrun).2.1
    | Port q _ => exact (send_from_serveRel portRoom routeRoom slotRoom hPorts rule driver (port := q) (fun _ _ h => by rw [hh] at h; exact (rules.Hop.Port.inj h).1.symm) hrun).2.1
  unfold router.Router.send_from at hrun; obtain ⟨msU, hmsU, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨ms0, hms0, hms0v⟩ := Table.now_ms_spec portRoom routeRoom s.table
  obtain rfl := Library.ok_inj (hmsU.symm.trans hms0)
  have hmsU_val : msU.val = ms := hms0v.trans hnow
  cases hh : held.hop with
  | Host =>
    rw [hh] at h1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1
    exact ⟨rfl, rfl, fun _ _ hv _ _ => ⟨hv, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ _ _ hc => by cases hc⟩⟩
  | Port port addr =>
    rw [hh] at h1; obtain ⟨⟨_, _, _⟩, hloop, hok⟩ := Library.bind_ok_inv h1
    simp only [uncurry_apply_pair] at hok; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    have htnow := send_from_loop_policy portRoom routeRoom slotRoom hPorts hSlots driver pol
      at_ held.is_asked allowFresh s.table.now msU hmsU_val port addr s.table s.queue held.sent _ hloop
    refine ⟨rfl, hnow_eq, fun waiting free hv hat hb_eq => ?_⟩
    obtain ⟨hv', hlen', hnh', hu_fn⟩ := htnow s.read_by_net waiting free hv hat hb_eq
    refine ⟨hv', hlen', hnh', fun p' a' u0 heq hu0 hru0 => ?_⟩
    obtain ⟨rfl, rfl⟩ := rules.Hop.Port.inj heq; exact hu_fn u0 hu0 hru0

private theorem send_waiting_for_loop_policy {ms : Nat} (pol : LinkServePolicy ms)
    (qport target : Usize) (asked : Bool) :
    ∀ (k : Nat) (next : Option queue.Place) (s after : router.Router Ports Routes Slots R)
      (steps : Usize) (bOut : Bool) (pre suf free : List Nat),
      suf.length = k → s.table.now.micros.val.toNat / 1000 = ms → 0 ≤ s.table.now.micros.val →
      Queue.Valid slotsIn s.queue s.read_by_net (pre ++ suf) free →
      WalkCursor (slotsIn s.queue.slots) pre suf next →
      router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule (recording driver)
        next s qport asked steps = ok (bOut, after) →
      PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) ∧
      after.table.now = s.table.now ∧
      ∃ waiting' free',
        Queue.Valid slotsIn after.queue after.read_by_net waiting' free' ∧
        (qport ≠ target → ∀ l_cur,
          AllPolicySlotsOk pol l_cur (slotsIn s.queue.slots) (pre ++ suf) target →
          AllPolicySlotsOk pol l_cur (slotsIn after.queue.slots) waiting' target) ∧
        (qport = target →
          steps.val + suf.length < (slotsIn s.queue.slots).length →
          refusalsAt (portsIn after.table.ports) target.val = refusalsAt (portsIn s.table.ports) target.val →
          ∀ u0 : interface.Used (Recorded D),
            ((portsIn s.table.ports)[target.val]?).bind (·.used) = some u0 → pol.Ready u0.link →
            bOut = true ∧
            ∃ u1, ((portsIn after.table.ports)[target.val]?).bind (·.used) = some u1 ∧
              pol.Ready u1.link ∧ pol.Pres u0.link u1.link ∧
              ∀ (P : Bool → Prop),
                AllPolicySlotsOkWhen pol (fun a => P a ∨ a = asked) u0.link (slotsIn s.queue.slots) pre target →
                AllPolicySlotsOkWhen pol (fun a => P a ∧ a ≠ asked) u0.link (slotsIn s.queue.slots) suf target →
                AllPolicySlotsOkWhen pol (fun a => P a ∨ a = asked) u1.link (slotsIn after.queue.slots) waiting' target) := by
  intro k; induction k with
  | zero =>
    intro next s after steps bOut pre suf free hk _ _ hv hw hrun
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hk; subst hsuf
    cases hw with
    | done =>
      rw [router.Router.send_waiting_for_loop.eq_def] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
      exact ⟨portsRefusalsMono_refl _, rfl, pre ++ [], free, hv, fun _ _ h => h,
        fun _ _ _ u0 hu0 hr0 => ⟨rfl, u0, hu0, hr0, pol.pres_refl u0.link,
          fun _ hpre _ => by simpa only [List.append_nil] using hpre⟩⟩
  | succ k ih =>
    intro next s after steps bOut pre suf free hk hnow hnn hv hw hrun
    cases suf with
    | nil => cases hk
    | cons a suf' =>
      obtain ⟨place, rfl⟩ : ∃ p, next = some p := by cases hw <;> exact ⟨_, rfl⟩
      obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
      rw [router.Router.send_waiting_for_loop.eq_def] at hrun; dsimp only at hrun
      obtain ⟨n, hlenQ, _⟩ := Queue.len_spec hSlots s.queue; rw [hlenQ, bind_ok] at hrun
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt] at hrun
        obtain ⟨steps1, hsteps1, _⟩ := Loop.loopIndex_next steps n hlt
        have hat := Queue.chain_lt hv.wait_chain place.at.val (by simp)
        have hslot := Queue.slot_spec hSlots s.queue place.at hat
        rw [hsteps1, bind_ok, hslot, bind_ok] at hrun
        have hassoc : pre ++ place.at.val :: suf' = (pre ++ [place.at.val]) ++ suf' := by
          simp only [List.append_assoc, List.singleton_append]
        by_cases hneq : (((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked != asked) = true
        · rw [ite_eq_left hneq] at hrun
          obtain ⟨next1, haft, hw1⟩ := walkCursor_after hSlots s.queue s.read_by_net hv hw
          rw [haft, bind_ok] at hrun
          obtain ⟨hmono, hnow', w', f', hv', hpres', hpol'⟩ :=
            ih next1 s after steps1 bOut (pre ++ [place.at.val]) suf' free
              (by simpa only [List.length_cons, Nat.succ.injEq] using hk) hnow hnn (hassoc ▸ hv) hw1 hrun
          refine ⟨hmono, hnow', w', f', hv', fun hne l_cur hall => hpres' hne l_cur (hassoc ▸ hall),
            fun hqt hbound href u0 hu0 hr0 => ?_⟩
          subst hqt
          obtain ⟨hb1, u1, hu1, hr1, hsp1, hok1⟩ :=
            hpol' rfl (by simp only [List.length_cons] at hbound; omega) href u0 hu0 hr0
          have ha_ne : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked ≠ asked := fun heq => by rw [heq] at hneq; simp at hneq
          refine ⟨hb1, u1, hu1, hr1, hsp1, fun P hpre hsuf => hok1 P (fun i hi hi0 hP => ?_) (fun i hi => hsuf i (List.mem_cons_of_mem _ hi))⟩
          simp only [List.mem_append, List.mem_singleton] at hi
          exact hi.elim (fun hm => hpre i hm hi0 hP) (fun heq => by subst heq; exact hsuf place.at.val (List.mem_cons_self ..) hi0 ⟨hP.elim id (fun h => absurd h ha_ne), ha_ne⟩)
        · rw [ite_eq_right hneq] at hrun
          have ha_eq : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_asked = asked :=
            by_contra fun hne => hneq (bne_iff_ne.mpr hne)
          obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨next1, haft, hw1⟩ := walkCursor_after hSlots s.queue s.read_by_net hv hw
            rw [haft, bind_ok] at hrun
            obtain ⟨hmono, hnow', w', f', hv', hpres', hpol'⟩ :=
              ih next1 s after steps1 bOut (pre ++ [place.at.val]) suf' free
                (by simpa only [List.length_cons, Nat.succ.injEq] using hk) hnow hnn (hassoc ▸ hv) hw1 hrun
            refine ⟨hmono, hnow', w', f', hv', fun hne l_cur hall => hpres' hne l_cur (hassoc ▸ hall),
              fun hqt hbound href u0 hu0 hr0 => ?_⟩
            subst hqt
            have hnot_p : ∀ ip, ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop ≠ .Port qport ip := by
              intro ip hhop; rw [hhop, Effect.Router.leaves_by_ok] at hb
              have : decide (qport = qport) = false := Library.ok_inj hb; simp at this
            obtain ⟨hb1, u1, hu1, hr1, hsp1, hok1⟩ :=
              hpol' rfl (by simp only [List.length_cons] at hbound; omega) href u0 hu0 hr0
            refine ⟨hb1, u1, hu1, hr1, hsp1, fun P hpre hsuf => hok1 P (fun i hi hi0 hP ip hhop => ?_) (fun i hi => hsuf i (List.mem_cons_of_mem _ hi))⟩
            simp only [List.mem_append, List.mem_singleton] at hi
            exact hi.elim (fun hm => hpre i hm hi0 hP ip hhop) (fun heq => by subst heq; exact absurd hhop (hnot_p ip))
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨⟨res, s1⟩, hsf, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
            obtain ⟨hrb1, hnow1, hsf_fn⟩ := send_from_policy portRoom routeRoom slotRoom hPorts hSlots rule driver pol hnow hnn hsf
            obtain ⟨hv1, hlen1, hnh1, hu1_fn⟩ := hsf_fn (pre ++ place.at.val :: suf') free hv hat rfl
            have hw1 : WalkCursor (slotsIn s1.queue.slots) pre (place.at.val :: suf') (some place) :=
              walkCursor_of_next_eq hlen1 (fun i hi1 hi0 => (hnh1 i hi1 hi0).1) hw
            have hhop_q : ∃ addr, ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop = .Port qport addr := by
              cases hh : ((slotsIn s.queue.slots)[place.at.val]'hat).held.hop with
              | Host => rw [hh] at hb; unfold router.leaves_by at hb; cases Library.ok_inj hb
              | Port q a => rw [hh, Effect.Router.leaves_by_ok] at hb; exact ⟨a, by rw [of_decide_eq_true (Library.ok_inj hb)]⟩
            have hm1 := send_from_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hsf
            have hpres_ne : qport ≠ target → ∀ l_cur,
                AllPolicySlotsOk pol l_cur (slotsIn s.queue.slots) (pre ++ place.at.val :: suf') target →
                AllPolicySlotsOk pol l_cur (slotsIn s1.queue.slots) (pre ++ place.at.val :: suf') target := by
              intro hne l_cur hall i hi hi1 ip hhop
              have hi0 : i < (slotsIn s.queue.slots).length := hlen1 ▸ hi1
              have hhop0 : ((slotsIn s.queue.slots)[i]'hi0).held.hop = .Port target ip := by rw [← (hnh1 i hi1 hi0).2.2.1]; exact hhop
              have hine : i ≠ place.at.val := fun heq => by
                subst heq; obtain ⟨_, hha⟩ := hhop_q; rw [hha] at hhop0; exact hne (rules.Hop.Port.inj hhop0).1
              rw [(hnh1 i hi1 hi0).2.2.2 hine, (hnh1 i hi1 hi0).2.1]
              exact hall i hi hi0 ip hhop0
            cases res with
            | Blocked =>
              dsimp only at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
              refine ⟨hm1, hnow1, pre ++ place.at.val :: suf', free, hv1, hpres_ne, fun hqt _ href u0 hu0 hr0 => ?_⟩
              subst hqt; obtain ⟨addr, haddr⟩ := hhop_q
              have hlt_ref := (hu1_fn qport addr u0 haddr hu0 hr0).2.1 rfl; omega
            | Ask =>
              dsimp only at hrun
              obtain ⟨next1, haft, hw2⟩ := walkCursor_after hSlots s1.queue s1.read_by_net hv1 hw1
              rw [haft, bind_ok] at hrun
              obtain ⟨hm2, hnow2, w', f', hv', hpres2, _⟩ :=
                ih next1 s1 after steps1 bOut (pre ++ [place.at.val]) suf' free
                  (by simpa only [List.length_cons, Nat.succ.injEq] using hk) (hnow1.symm ▸ hnow) (hnow1.symm ▸ hnn)
                  (hassoc ▸ hv1) hw2 hrun
              refine ⟨portsRefusalsMono_trans hm1 hm2, hnow2.trans hnow1, w', f', hv',
                fun hne l_cur hall => hpres2 hne l_cur (hassoc ▸ hpres_ne hne l_cur hall),
                fun hqt _ _ u0 hu0 hr0 => ?_⟩
              subst hqt; obtain ⟨addr, haddr⟩ := hhop_q
              exact absurd rfl ((hu1_fn qport addr u0 haddr hu0 hr0).1 (by rw [ha_eq]; cases asked <;> simp))
            | Waits =>
              dsimp only at hrun
              obtain ⟨next1, haft, hw2⟩ := walkCursor_after hSlots s1.queue s1.read_by_net hv1 hw1
              rw [haft, bind_ok] at hrun
              obtain ⟨hm2, hnow2, w', f', hv', hpres2, hpol2⟩ :=
                ih next1 s1 after steps1 bOut (pre ++ [place.at.val]) suf' free
                  (by simpa only [List.length_cons, Nat.succ.injEq] using hk) (hnow1.symm ▸ hnow) (hnow1.symm ▸ hnn)
                  (hassoc ▸ hv1) hw2 hrun
              refine ⟨portsRefusalsMono_trans hm1 hm2, hnow2.trans hnow1, w', f', hv',
                fun hne l_cur hall => hpres2 hne l_cur (hassoc ▸ hpres_ne hne l_cur hall),
                fun hqt hbound href u0 hu0 hr0 => ?_⟩
              subst hqt; obtain ⟨addr, haddr⟩ := hhop_q
              obtain ⟨_, _, u1, hu1, hr1, hsp1, hwait1⟩ := hu1_fn qport addr u0 haddr hu0 hr0
              have hle1 := refusalsAt_le_of_mono hm1 qport.val; have hle2 := refusalsAt_le_of_mono hm2 qport.val
              have hnd := List.nodup_append.mp hv.wait_nodup
              obtain ⟨hb2, uf, huf, hrf, hspf, hok2⟩ :=
                hpol2 rfl (by rw [hlen1]; simp only [List.length_cons] at hbound; omega) (by omega) u1 hu1 hr1
              refine ⟨hb2, uf, huf, hrf, pol.pres_trans hsp1 hspf, fun P hpre hsuf => hok2 P (fun i hi hi1 hP ip hhop => ?_) (fun i hi hi1 hP ip hhop => ?_)⟩
              · simp only [List.mem_append, List.mem_singleton] at hi
                rcases hi with hm_pre | rfl
                · have hi0 : i < (slotsIn s.queue.slots).length := hlen1 ▸ hi1
                  have hine : i ≠ place.at.val := fun heq => hnd.2.2 i hm_pre place.at.val (List.mem_cons_self ..) heq
                  rw [(hnh1 i hi1 hi0).2.2.2 hine, (hnh1 i hi1 hi0).2.1]
                  exact pol.waitOk_mono hsp1 (hpre i hm_pre hi0 ((hnh1 i hi1 hi0).2.2.2 hine ▸ hP) ip ((hnh1 i hi1 hi0).2.2.1 ▸ hhop))
                · have hi0 : place.at.val < (slotsIn s.queue.slots).length := hlen1 ▸ hi1
                  have hhop0 : ((slotsIn s.queue.slots)[place.at.val]'hi0).held.hop = .Port qport ip := by rw [← (hnh1 place.at.val hi1 hi0).2.2.1]; exact hhop
                  rw [haddr] at hhop0; obtain ⟨_, rfl⟩ := rules.Hop.Port.inj hhop0; exact hwait1 rfl hi1
              · have hi0 : i < (slotsIn s.queue.slots).length := hlen1 ▸ hi1
                have hine : i ≠ place.at.val := fun heq => (List.nodup_cons.mp hnd.2.1).1 (heq ▸ hi)
                rw [(hnh1 i hi1 hi0).2.2.2 hine, (hnh1 i hi1 hi0).2.1]
                exact pol.waitOk_mono hsp1 (hsuf i (List.mem_cons_of_mem _ hi) hi0 ((hnh1 i hi1 hi0).2.2.2 hine ▸ hP) ip ((hnh1 i hi1 hi0).2.2.1 ▸ hhop))
            | Ended end_ =>
              dsimp only at hrun
              obtain ⟨⟨next1, s2⟩, hdf, hrun⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
              obtain ⟨hv2, hw2, hlen2, hnow2, hheld2, hmeta2⟩ :=
                drop_for_valid_hop portRoom routeRoom slotRoom hPorts hSlots rule driver hv1 hw1 hdf
              obtain ⟨hm3, hnow3, w', f', hv', hpres3, hpol3⟩ :=
                ih next1 s2 after steps1 bOut pre suf' (place.at.val :: free)
                  (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
                  (by rw [hnow2, hnow1]; exact hnow) (by rw [hnow2, hnow1]; exact hnn) hv2 hw2 hrun
              have hm12 := portsRefusalsMono_trans hm1 (portsRefusalsMono_of_onlyMeta hmeta2)
              refine ⟨portsRefusalsMono_trans hm12 hm3, hnow3.trans (hnow2.trans hnow1), w', f', hv',
                fun hne l_cur hall => hpres3 hne l_cur (fun i hi hi2 ip hhop => ?_),
                fun hqt hbound href u0 hu0 hr0 => ?_⟩
              · have hi1 : i < (slotsIn s1.queue.slots).length := hlen2 ▸ hi2
                obtain ⟨heq_h, heq_t⟩ := hheld2 i hi hi2 hi1
                have hmem1 : i ∈ pre ++ place.at.val :: suf' := by
                  simp only [List.mem_append] at hi ⊢; exact hi.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))
                rw [heq_h, heq_t]; exact hpres_ne hne l_cur hall i hmem1 hi1 ip (heq_h ▸ hhop)
              · subst hqt; obtain ⟨addr, haddr⟩ := hhop_q
                obtain ⟨_, _, u1, hu1, hr1, hsp1, _⟩ := hu1_fn qport addr u0 haddr hu0 hr0
                obtain ⟨u2, hu2, hlink2⟩ := used_of_portsOnlyMeta hmeta2 hu1
                have hle12 := refusalsAt_le_of_mono hm12 qport.val; have hle3 := refusalsAt_le_of_mono hm3 qport.val
                have hnd := List.nodup_append.mp hv.wait_nodup
                obtain ⟨hb3, uf, huf, hrf, hspf, hok3⟩ :=
                  hpol3 rfl (by rw [hlen2, hlen1]; simp only [List.length_cons] at hbound; omega) (by omega)
                    u2 hu2 (hlink2 ▸ hr1)
                have hslot_step : ∀ i ∈ pre ++ suf', ∀ (hi2 : i < (slotsIn s2.queue.slots).length) (hi0 : i < (slotsIn s.queue.slots).length),
                    ((slotsIn s2.queue.slots)[i]'hi2).held.hop = ((slotsIn s.queue.slots)[i]'hi0).held.hop ∧
                    ((slotsIn s2.queue.slots)[i]'hi2).time = ((slotsIn s.queue.slots)[i]'hi0).time ∧
                    ((slotsIn s2.queue.slots)[i]'hi2).held.is_asked = ((slotsIn s.queue.slots)[i]'hi0).held.is_asked := by
                  intro i hi hi2 hi0
                  have hi1 : i < (slotsIn s1.queue.slots).length := hlen2 ▸ hi2
                  obtain ⟨heq_h, heq_t⟩ := hheld2 i hi hi2 hi1
                  have hine : i ≠ place.at.val := fun heq => by
                    subst heq; simp only [List.mem_append] at hi
                    exact hi.elim (fun hp => hnd.2.2 _ hp _ (List.mem_cons_self ..) rfl) (List.nodup_cons.mp hnd.2.1).1
                  exact ⟨(congrArg memory.Held.hop heq_h).trans (hnh1 i hi1 hi0).2.2.1,
                    heq_t.trans (hnh1 i hi1 hi0).2.1,
                    (congrArg memory.Held.is_asked heq_h).trans ((hnh1 i hi1 hi0).2.2.2 hine)⟩
                refine ⟨hb3, uf, huf, hrf, pol.pres_trans hsp1 (hlink2 ▸ hspf), fun P hpre hsuf => hok3 P (fun i hi hi2 hP ip hhop => ?_) (fun i hi hi2 hP ip hhop => ?_)⟩
                · have hi0 : i < (slotsIn s.queue.slots).length := hlen1 ▸ hlen2 ▸ hi2
                  obtain ⟨hh, ht, ha⟩ := hslot_step i (List.mem_append_left _ hi) hi2 hi0
                  rw [hlink2, ha, ht]; exact pol.waitOk_mono hsp1 (hpre i hi hi0 (ha ▸ hP) ip (hh.symm.trans hhop))
                · have hi0 : i < (slotsIn s.queue.slots).length := hlen1 ▸ hlen2 ▸ hi2
                  obtain ⟨hh, ht, ha⟩ := hslot_step i (List.mem_append_right _ hi) hi2 hi0
                  rw [hlink2, ha, ht]; exact pol.waitOk_mono hsp1 (hsuf i (List.mem_cons_of_mem _ hi) hi0 (ha ▸ hP) ip (hh.symm.trans hhop))
      · rw [ite_eq_right hlt] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
        exact ⟨portsRefusalsMono_refl _, rfl, pre ++ place.at.val :: suf', free, hv, fun _ _ h => h,
          fun _ hbound => by simp only [List.length_cons] at hbound; scalar_tac⟩

omit hSlots in
private theorem send_own_policy {ms : Nat} (pol : LinkServePolicy ms)
    {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms) (_ : 0 ≤ s.table.now.micros.val)
    (hrun : router.Router.send_own portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    after.queue = s.queue ∧ after.read_by_net = s.read_by_net ∧ after.table.now = s.table.now ∧
    ∀ u0 : interface.Used (Recorded D),
      ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u0 → pol.Ready u0.link →
      ∃ u1, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u1 ∧
        pol.Pres u0.link u1.link := by
  rcases pol.prepare_emit with htriv | hpe
  · obtain ⟨hsr, hnow_eq, _⟩ := send_own_serveRel_and_prepare portRoom routeRoom slotRoom hPorts rule driver hrun
    unfold router.Router.send_own at hrun
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, o, _, _, hpm, _, _⟩ := portsServeRel_of_portMut hPorts routeRoom s.table port
    rw [hpm, bind_ok] at h1; simp only [uncurry_apply_pair] at h1
    have hq : after.queue = s.queue ∧ after.read_by_net = s.read_by_net := by
      cases o with
      | none => obtain rfl := Library.ok_inj h1; exact ⟨rfl, rfl⟩
      | some _ => obtain ⟨_, _, hok⟩ := Library.bind_ok_inv h1; obtain rfl := Library.ok_inj hok; exact ⟨rfl, rfl⟩
    refine ⟨hq.1, hq.2, hnow_eq, fun u0 hu0 _ => ?_⟩
    have hm := hsr.1.2 port.val
    cases a1 : (portsIn s.table.ports)[port.val]? <;> cases a2 : (portsIn after.table.ports)[port.val]? <;>
      simp only [a1, a2] at hm hu0
    · cases hu0
    · cases hm
    · cases hm
    · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
      cases o1 <;> cases o2 <;> simp only [Option.bind_some] at hm hu0
      · cases hu0
      · cases hu0
      · cases hm
      · exact ⟨_, rfl, htriv _ _⟩
  · unfold router.Router.send_own at hrun
    obtain ⟨msU, hmsU, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨ms0, hms0, hms0v⟩ := Table.now_ms_spec portRoom routeRoom s.table
    obtain rfl := Library.ok_inj (hmsU.symm.trans hms0)
    have hmsU_val : msU.val = ms := hms0v.trans hnow
    obtain ⟨all_back, o, at_back, ho, hpm, _, hat_port⟩ := portsServeRel_of_portMut hPorts routeRoom s.table port
    rw [hpm, bind_ok] at h1; simp only [uncurry_apply_pair] at h1
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h1
      exact ⟨rfl, rfl, rfl, fun u0 hu0 => by rw [hu0] at ho; cases ho⟩
    | some used =>
      obtain ⟨t', hloop, hok⟩ := Library.bind_ok_inv h1; obtain rfl := Library.ok_inj hok
      have hsol : ∀ (u : interface.Used (Recorded D)) (tOut : table.Table Ports Routes),
          router.Router.send_own_loop (recording driver)
            (fun x => { s.table with ports := all_back (at_back x) }) msU s.table.now u = ok tOut →
          tOut.now = s.table.now ∧
          (pol.Ready u.link →
            ∃ u1, ((portsIn tOut.ports)[port.val]?).bind (·.used) = some u1 ∧
              pol.Ready u1.link ∧ pol.Pres u.link u1.link) := by
        apply router.Router.send_own_loop.fixpoint_induct
          (motive := fun f => ∀ u tOut, f u = ok tOut → tOut.now = s.table.now ∧
            (pol.Ready u.link →
              ∃ u1, ((portsIn tOut.ports)[port.val]?).bind (·.used) = some u1 ∧
                pol.Ready u1.link ∧ pol.Pres u.link u1.link))
        · exact Loop.answers_admissible1 _
        · intro _ ih u tOut hr
          obtain ⟨⟨o1, l1⟩, hprep, hr⟩ := Library.bind_ok_inv hr; simp only [uncurry_apply_pair] at hr
          cases o1 with
          | none =>
            obtain rfl := Library.ok_inj hr
            refine ⟨rfl, fun hru => ?_⟩
            obtain ⟨hr1, hp1, _⟩ := hpe hru hmsU_val hprep
            exact ⟨{ u with link := l1 }, by rw [(hat_port used _ rfl).1]; rfl, hr1, hp1⟩
          | some own =>
            obtain ⟨⟨o2, _⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [uncurry_apply_pair] at hr
            cases o2 with
            | none =>
              obtain ⟨l2, hdef, hr⟩ := Library.bind_ok_inv hr; obtain rfl := Library.ok_inj hr
              refine ⟨rfl, fun hru => ?_⟩
              obtain ⟨hr1, hp1, _⟩ := hpe hru hmsU_val hprep
              obtain ⟨hr2, hp2⟩ := pol.deferred hr1 hmsU_val hdef
              exact ⟨_, by rw [(hat_port used _ rfl).1]; rfl, hr2, pol.pres_trans hp1 hp2⟩
            | some outBuf =>
              dsimp only at hr
              by_cases hge : Slice.len outBuf >= own.len
              · rw [ite_eq_left hge] at hr
                obtain ⟨⟨sub, _⟩, hidx, hr⟩ := Library.bind_ok_inv hr; simp only [uncurry_apply_pair] at hr
                obtain ⟨⟨l2, _⟩, hemit, hr⟩ := Library.bind_ok_inv hr; simp only [uncurry_apply_pair] at hr
                obtain ⟨t1, _, hr⟩ := Library.bind_ok_inv hr
                obtain ⟨hn', hih⟩ := ih { u with device := t1, link := l2 } tOut hr
                refine ⟨hn', fun hru => ?_⟩
                have hsub_len : sub.length = own.len.val := by
                  have hle : own.len.val ≤ outBuf.length := by have := Slice.len_val outBuf; scalar_tac
                  simp only [core.slice.index.Slice.index_mut,
                    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, hle, ↓reduceIte] at hidx
                  obtain ⟨rfl, _⟩ := Library.ok_pair_inj hidx
                  simp only [Slice.length, List.slice, Slice.from_val, List.length_take, List.length_drop, Nat.sub_zero]
                  simpa only [Slice.length] using Nat.min_eq_left hle
                obtain ⟨hr1, hp1, hemit_fn⟩ := hpe hru hmsU_val hprep
                obtain ⟨hr2, hp2⟩ := hemit_fn own rfl sub _ hsub_len hemit
                obtain ⟨uf, huf, hrf, hpf⟩ := hih hr2
                exact ⟨uf, huf, hrf, pol.pres_trans (pol.pres_trans hp1 hp2) hpf⟩
              · rw [ite_eq_right hge] at hr
                obtain ⟨l2, hdef, hr⟩ := Library.bind_ok_inv hr; obtain rfl := Library.ok_inj hr
                refine ⟨rfl, fun hru => ?_⟩
                obtain ⟨hr1, hp1, _⟩ := hpe hru hmsU_val hprep
                obtain ⟨hr2, hp2⟩ := pol.deferred hr1 hmsU_val hdef
                exact ⟨_, by rw [(hat_port used _ rfl).1]; rfl, hr2, pol.pres_trans hp1 hp2⟩
      obtain ⟨hn', hu'⟩ := hsol used t' hloop
      exact ⟨rfl, rfl, hn', fun u0 hu0 hru0 => by
        rw [hu0] at ho; obtain rfl := Option.some.inj ho
        obtain ⟨u1, hu1, _, hp1⟩ := hu' hru0; exact ⟨u1, hu1, hp1⟩⟩

theorem serve_policy {ms : Nat} (pol : LinkServePolicy ms)
    {s after : router.Router Ports Routes Slots R} {qport target : Usize}
    {waiting free : List Nat}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms) (hnn : 0 ≤ s.table.now.micros.val)
    (hv : Queue.Valid slotsIn s.queue s.read_by_net waiting free)
    (hrun : router.Router.serve portRoom routeRoom slotRoom rule (recording driver) s qport = ok after) :
    PortsServeRel qport.val (portsIn s.table.ports) (portsIn after.table.ports) ∧
    after.table.now = s.table.now ∧
    ∃ waiting' free',
      Queue.Valid slotsIn after.queue after.read_by_net waiting' free' ∧
      (qport ≠ target → ∀ l_cur,
        AllPolicySlotsOk pol l_cur (slotsIn s.queue.slots) waiting target →
        AllPolicySlotsOk pol l_cur (slotsIn after.queue.slots) waiting' target) ∧
      (qport = target →
        refusalsAt (portsIn after.table.ports) target.val = refusalsAt (portsIn s.table.ports) target.val →
        ∀ u0 : interface.Used (Recorded D),
          ((portsIn s.table.ports)[target.val]?).bind (·.used) = some u0 → pol.Ready u0.link →
          ∃ u1, ((portsIn after.table.ports)[target.val]?).bind (·.used) = some u1 ∧
            AllPolicySlotsOk pol u1.link (slotsIn after.queue.slots) waiting' target) := by
  obtain ⟨hsr_all, hnow_all, _⟩ := serve_serveRel_and_prepare portRoom routeRoom slotRoom hPorts rule driver hrun
  unfold router.Router.serve at hrun
  obtain ⟨all_back, o, at_back, ho, hpm, _, hat_port⟩ := portsServeRel_of_portMut hPorts routeRoom s.table qport
  rw [hpm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  cases o with
  | none =>
    obtain rfl := Library.ok_inj hrun
    exact ⟨hsr_all, rfl, waiting, free, hv, fun _ _ h => h,
      fun hqt _ u0 hu0 => by subst hqt; rw [hu0] at ho; cases ho⟩
  | some used =>
    obtain ⟨l', hunb, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨s1, hsw, hso⟩ := Library.bind_ok_inv h1
    obtain ⟨hsr_sw, _⟩ := send_waiting_serveRel portRoom routeRoom slotRoom hPorts rule driver hsw
    obtain ⟨hsr_so, _, _⟩ := send_own_serveRel_and_prepare portRoom routeRoom slotRoom hPorts rule driver hso
    unfold router.Router.send_waiting at hsw
    let t0 : table.Table Ports Routes := { s.table with ports := all_back (at_back (some { used with link := l' })) }
    obtain ⟨all_back1, o1, at_back1, ho1, hpm1, _, hat1⟩ := portsServeRel_of_portMut hPorts routeRoom t0 qport
    rw [hpm1, bind_ok] at hsw; simp only [uncurry_apply_pair] at hsw
    obtain ⟨t1, ht1, hsw1⟩ := Library.bind_ok_inv hsw
    obtain ⟨⟨b1, s_mid⟩, hswf1, hsw2⟩ := Library.bind_ok_inv hsw1; simp only [uncurry_apply_pair] at hsw2
    obtain ⟨hg0, hr0_s, _⟩ := hat_port used { used with link := l' } rfl
    have ho1_eq : o1 = some { used with link := l' } := by rw [ho1]; dsimp only [t0]; rw [hg0]; rfl
    rw [ho1_eq] at ht1; obtain rfl := Library.ok_inj ht1
    obtain ⟨hg1, _, hr1_t1⟩ := hat1 { used with link := l' }
      { used with link := l', wake := core.num.U64.MAX, is_blocked := false } ho1_eq
    unfold router.Router.send_waiting_for at hswf1
    obtain ⟨first1, hfirst1, hwc1⟩ := walkCursor_first hSlots s.queue s.read_by_net hv
    rw [hfirst1, bind_ok] at hswf1
    obtain ⟨hm_loop1, hnow_sw1, w1, f1, hv1, hpres_sw1, hpol_sw1⟩ :=
      send_waiting_for_loop_policy portRoom routeRoom slotRoom hPorts hSlots rule driver pol qport target true
        waiting.length first1
        { s with table := { t0 with ports := all_back1 (at_back1 (some { used with link := l', wake := core.num.U64.MAX, is_blocked := false })) } }
        s_mid 0#usize b1 [] waiting free rfl hnow hnn hv hwc1 hswf1
    have hle_loop1 := refusalsAt_le_of_mono hm_loop1 qport.val
    have hle_so := refusalsAt_le_of_mono hsr_so.1 qport.val
    have hlt_len1 : 0 + waiting.length < (slotsIn s.queue.slots).length := by
      simpa only [Nat.zero_add] using hv.waiting_length_lt
    dsimp only at hle_loop1 hr1_t1
    have href_t1 : refusalsAt (portsIn (all_back1 (at_back1 (some { used with link := l', wake := core.num.U64.MAX, is_blocked := false })))) qport.val =
        refusalsAt (portsIn s.table.ports) qport.val := by rw [hr1_t1, hr0_s]
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsw2; obtain rfl := Library.ok_inj hsw2
      obtain ⟨hq_eq, hrb_eq, _, _⟩ :=
        send_own_policy portRoom routeRoom slotRoom hPorts rule driver pol (hnow_sw1.symm ▸ hnow) (hnow_sw1.symm ▸ hnn) hso
      refine ⟨hsr_all, hnow_all, w1, f1, hq_eq.symm ▸ hrb_eq.symm ▸ hv1,
        fun hne l_cur hall => hq_eq.symm ▸ hpres_sw1 hne l_cur hall, fun hqt href u0 hu0 hru0 => ?_⟩
      subst hqt; rw [hu0] at ho; obtain rfl := Option.some.inj ho
      obtain ⟨hbf, _⟩ := hpol_sw1 rfl hlt_len1 (by rw [href_t1]; omega)
        { used with link := l', wake := core.num.U64.MAX, is_blocked := false } (by rw [hg1]; rfl) (pol.unblocked hru0 hunb)
      cases hbf
    | true =>
      simp only [↓reduceIte] at hsw2
      obtain ⟨⟨b2, s2⟩, hswf2, hok2⟩ := Library.bind_ok_inv hsw2; simp only [uncurry_apply_pair] at hok2
      obtain rfl := Library.ok_inj hok2
      unfold router.Router.send_waiting_for at hswf2
      obtain ⟨first2, hfirst2, hwc2⟩ := walkCursor_first hSlots s_mid.queue s_mid.read_by_net hv1
      rw [hfirst2, bind_ok] at hswf2
      obtain ⟨hm_loop2, hnow_sw2, w2, f2, hv2, hpres_sw2, hpol_sw2⟩ :=
        send_waiting_for_loop_policy portRoom routeRoom slotRoom hPorts hSlots rule driver pol qport target false
          w1.length first2 s_mid s2 0#usize b2 [] w1 f1 rfl (hnow_sw1.symm ▸ hnow) (hnow_sw1.symm ▸ hnn) hv1 hwc2 hswf2
      have hle_loop2 := refusalsAt_le_of_mono hm_loop2 qport.val
      obtain ⟨hq_eq, hrb_eq, _, hso_u⟩ :=
        send_own_policy portRoom routeRoom slotRoom hPorts rule driver pol
          ((hnow_sw2.trans hnow_sw1).symm ▸ hnow) ((hnow_sw2.trans hnow_sw1).symm ▸ hnn) hso
      refine ⟨hsr_all, hnow_all, w2, f2, hq_eq.symm ▸ hrb_eq.symm ▸ hv2,
        fun hne l_cur hall => hq_eq.symm ▸ hpres_sw2 hne l_cur (hpres_sw1 hne l_cur hall),
        fun hqt href u0 hu0 hru0 => ?_⟩
      subst hqt; rw [hu0] at ho; obtain rfl := Option.some.inj ho
      obtain ⟨_, u1, hu1, hr1, _, hok1⟩ := hpol_sw1 rfl hlt_len1 (by rw [href_t1]; omega)
        { used with link := l', wake := core.num.U64.MAX, is_blocked := false } (by rw [hg1]; rfl) (pol.unblocked hru0 hunb)
      have hok_t : AllPolicySlotsOkWhen pol (fun a => a = true) u1.link (slotsIn s_mid.queue.slots) w1 qport :=
        fun i hi hi0 ha => hok1 (fun _ => False) (fun _ h => by cases h) (fun _ _ _ h => h.1.elim) i hi hi0 (Or.inr ha)
      obtain ⟨_, u2, hu2, hr2, _, hok2⟩ := hpol_sw2 rfl (by have := hv1.waiting_length_lt; scalar_tac) (by omega) u1 hu1 hr1
      have hall2 : AllPolicySlotsOk pol u2.link (slotsIn s2.queue.slots) w2 qport :=
        fun i hi hi2 => hok2 (fun a => a = true) (fun _ h => by cases h) (fun j hj hj0 hP => hok_t j hj hj0 hP.1) i hi hi2
          (by cases ((slotsIn s2.queue.slots)[i]'hi2).held.is_asked <;> simp)
      obtain ⟨u3, hu3, hp3⟩ := hso_u u2 hu2 hr2
      exact ⟨u3, hu3, hq_eq.symm ▸ allPolicySlotsOk_mono hp3 hall2⟩

end GenericServe

end RouterProofs.Contained.Top

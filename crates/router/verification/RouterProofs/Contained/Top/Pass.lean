import RouterAcceptance.Native
import RouterProofs.Contained.Flows.MaySay
import RouterProofs.Contained.Packets.Header
import RouterProofs.Contained.Packets.Leaves
import RouterProofs.Contained.Ways.Find
import RouterProofs.Contained.Ways.TableReport
import RouterProofs.Contained.Top.Moves
import RouterProofs.Contained.Top.QueueRel
import RouterProofs.Contained.Top.TableValid
import RouterProofs.Effect.Options.Record
import RouterProofs.Effect.Table.Busiest
import RouterProofs.Effect.Table.WhyNotOut
import RouterProofs.Effect.Memory.Slot
import FictionetRouter.Groups.router_Router_judge
import FictionetRouter.Groups.router_Router_go_a_hop
import FictionetRouter.Groups.router_Router_report
import FictionetRouter.Groups.router_Router_enter

/-! # Packet judging and local-step containment lemmas

Defines `AtHandRel` and `TableViewRel`, then proves local-step `Moves` and
state-preservation lemmas for `router.Router.{change, ask_received, ask_routed,
judge, go_a_hop, report, make_room, enter}`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## `AtHandRel`, `TableViewRel`, and flow-write success -/

/-- Relation between the `at_hand` slot and the active packet `k` during `Router.pass`. -/
structure AtHandRel {MTU : Usize} (sl : memory.Slot MTU) (k : Kept) : Prop where
  len_le : sl.len.val ≤ MTU.val
  octets : slotOctets sl = k.octets
  origin : sl.origin = k.source
  time : sl.time = k.time
  silent_imp : k.silent → sl.is_silent = true

/-- Table-level invariants tying a `table.Table` to a `View` for judging and reporting. -/
structure TableViewRel {Ports Routes R D : Type}
    (portsIn : Ports → List (interface.Port D)) (routesIn : Routes → List RouteBy)
    (t : table.Table Ports Routes) (v : View R) : Prop where
  ports : Ways.PortsAddrsRel (portsIn t.ports) v
  routes : RouterProofs.Routes.RoutesIndexed v.routes (routesIn t.routes) t.index
  now : t.now = v.now
  link_mtu : Ways.LinkMtuSpec (portsIn t.ports) v

private theorem usize_gt_zero_iff (x : Usize) : (x > 0#usize) ↔ 0 < x.val := by scalar_tac

private theorem walkCursor_suf_nil {MTU : Usize} {slots : List (memory.Slot MTU)}
    {pre : List Nat} {next : Option queue.Place} (hw : WalkCursor slots pre [] next) : next = none := by
  cases hw; rfl

private theorem atHandRel_became_same {MTU : Usize} {R : Type} {v : View R}
    {sl : memory.Slot MTU} {k : Kept} (hah : AtHandRel sl k) (stage : Stage) :
    AtHandRel sl (v.became k (slotOctets sl) stage) :=
  ⟨hah.len_le, rfl, hah.origin, hah.time, fun hs => by
    rcases hs with h1 | ⟨hne, _⟩; exact hah.silent_imp h1; exact (hne hah.octets).elim⟩

private theorem read_at_hand_spec {MTU : Usize} {sl : memory.Slot MTU} {k : Kept}
    (hah : AtHandRel sl k) (hwhole : Whole k.octets) :
    ∃ (octs : Slice U8) (o : Option header.Seen),
      memory.Slot.impl.octets sl = ok octs ∧ octs.val = k.octets ∧ header.read octs = ok o ∧
      ∀ seen, o = some seen → Packets.SeenSpec octs seen ∧ k.octets = seen.octets.val := by
  obtain ⟨octs, hocts, hoctsv, _⟩ := Effect.Memory.slot_octets_ok sl hah.len_le
  obtain ⟨o, ho, hread⟩ := Library.ok_of_spec (Packets.read_semantic octs)
  have hok : octs.val = k.octets := hoctsv.trans hah.octets
  refine ⟨octs, o, hocts, hok, ho, fun seen hs => ?_⟩
  subst hs; exact ⟨hread, ((Packets.seenSpec_octets_eq_of_whole hread (hok.symm ▸ hwhole)).trans hok).symm⟩

private theorem packet_of_at_hand {MTU : Usize} {sl : memory.Slot MTU} {k : Kept} (hah : AtHandRel sl k) :
    ∃ pkt : view.Packet, view.Packet.of sl = ok pkt ∧ Shown k pkt := by
  obtain ⟨octs, hocts, hoctsv, _⟩ := Effect.Memory.slot_octets_ok sl hah.len_le
  exact ⟨{ octets := octs, origin := sl.origin, time := sl.time, changed := none },
    by unfold view.Packet.of; rw [hocts, bind_ok], ⟨hoctsv.trans hah.octets, hah.origin, hah.time, rfl⟩⟩

/-- When `flows.may_say p flow = ok (.Ok ())`, `flows.write p flow` always returns `.Ok ()`
with a valid `RouterAccept.Rewrites` output of unchanged length. -/
theorem flows_write_ok_of_may_say {p : Slice U8} {flow : flows.Flow}
    (hmay : flows.may_say p flow = ok (.Ok ())) (hmax : p.length + 18 ≤ Usize.max) :
    ∃ out : Slice U8, flows.write p flow = ok (.Ok (), out) ∧ out.length = p.length ∧ Rewrites p.val (some flow) out.val := by
  obtain ⟨⟨r, out⟩, hwr, hlen, hrew, _⟩ := Library.ok_of_spec (Flows.write_rewrites_spec p flow hmax)
  obtain ⟨rm, hrm_ok, hrm⟩ := Library.ok_of_spec (Flows.may_say_exact_spec p flow); obtain rfl := Library.ok_inj (hrm_ok.symm.trans hmay)
  obtain ⟨at_, pr, qat, ports, hms⟩ := hrm rfl; obtain ⟨new, hnew_ok, hnew_eq⟩ := RouterProofs.Flows.as_said_ok at_ flow
  have hr_ok : r = .Ok () := by
    have hw := hwr; unfold flows.write at hw
    rw [hmay, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hw; dsimp only at hw
    rw [hms.speaker_eq, bind_ok] at hw; simp only [uncurry_apply_pair] at hw; rw [hnew_ok, bind_ok] at hw
    by_cases hat0 : at_ = 0#usize
    · rw [ite_eq_left hat0] at hw
      have hfl : (if at_ > 0#usize then turned flow else flow) = flow := ite_eq_right (by rw [hat0, usize_gt_zero_iff]; scalar_tac)
      rw [hnew_eq.trans hfl] at hw
      have hdrop0 : p.val = p.val.drop at_.val := by rw [hat0, show (0#usize).val = 0 by scalar_tac]; rfl
      have hfs := hms.fam_s p hdrop0; rw [hfl] at hfs; have hfd := hms.fam_d p hdrop0; rw [hfl] at hfd
      obtain ⟨_, hwd0, hr0, _⟩ := Library.ok_of_spec (Flows.write_direct_says_spec Flows.headerLenSpec p pr qat ports flow
        ((Flows.speaker_here_spec Flows.headerLenSpec hms.speaker_eq).direct hat0) (hms.ports_eq p hdrop0) hmax hfs hfd
        (by have hs := hms.side; cases ports with | Both _ => trivial | Source _ => dsimp only at hs; rw [hfl] at hs; exact hs | Destination _ => dsimp only at hs; rw [hfl] at hs; exact hs))
      exact (congrArg Prod.fst (Library.ok_inj (hw.symm.trans hwd0))).trans hr0
    · rw [ite_eq_right hat0] at hw
      have hgt : at_ > 0#usize := by have hne : at_.val ≠ 0 := fun h => hat0 (UScalar.eq_of_val_eq h); exact (usize_gt_zero_iff at_).mpr (by omega)
      have hfl : (if at_ > 0#usize then turned flow else flow) = turned flow := ite_eq_left hgt
      rw [(by rw [hnew_eq, ite_eq_left hgt]; rfl : new = turned flow)] at hw
      obtain ⟨_, _, _, hqh, _, hup_q⟩ := (Flows.speaker_here_spec Flows.headerLenSpec hms.speaker_eq).quoted hat0
      obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hw; simp only [uncurry_apply_pair] at h1
      obtain ⟨⟨quoted, _⟩, hidx, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2; simp only [core.slice.index.Slice.index_mut] at hidx
      obtain ⟨⟨q0, _⟩, hidx0, hq0v, hq0l, _⟩ := Library.ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := at_ } p (Nat.le_of_lt hqh.q_lt))
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj (hidx.symm.trans hidx0); obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨⟨r1, _⟩, hwd, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
      have hfs := hms.fam_s quoted hq0v; rw [hfl] at hfs; have hfd := hms.fam_d quoted hq0v; rw [hfl] at hfd
      obtain ⟨_, hwd1, hr1, _⟩ := Library.ok_of_spec (Flows.write_direct_says_spec Flows.headerLenSpec quoted pr qat ports (turned flow)
        (hup_q quoted hq0v) (hms.ports_eq quoted hq0v) (by omega) hfs hfd
        (by have hs := hms.side; cases ports with | Both _ => trivial | Source _ => dsimp only at hs; rw [hfl] at hs; exact hs | Destination _ => dsimp only at hs; rw [hfl] at hs; exact hs))
      have hr1_eq : r1 = .Ok () := (congrArg Prod.fst (Library.ok_inj (hwd.symm.trans hwd1))).trans hr1
      rw [hr1_eq, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h4; dsimp only at h4
      obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨⟨⟨_, _⟩, _⟩, _, h8⟩ := Library.bind_ok_inv h7; simp only [uncurry_apply_pair] at h8
      obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8; obtain ⟨i1, _, h10⟩ := Library.bind_ok_inv h9
      by_cases h6v : i1 = 6#u8
      · rw [ite_eq_left h6v] at h10; obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; exact (Library.ok_pair_inj h11).1.symm
      · rw [ite_eq_right h6v] at h10; exact (Library.ok_pair_inj h10).1.symm
  subst hr_ok; exact ⟨out, hwr, hlen, hrew rfl⟩

/-! ## Packet judging: `change`, `ask_received`, `ask_routed`, `judge` -/

section PassOps

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port D)}
  {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

private theorem whole_len_add_18_le_usize_max {p : Octets} (hw : Whole p) : p.length + 18 ≤ Usize.max := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by
    have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
    have hd : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
    omega
  have hpair : ∀ i, pair p i < 65536 := fun i => by
    unfold pair byte; have := Wire.val_lt (p.getD i 0#u8); have := Wire.val_lt (p.getD (i + 1) 0#u8); omega
  unfold Whole at hw
  by_cases hv4 : IsV4 p
  · rw [ite_eq_left hv4] at hw; have := hpair 2; omega
  · rw [ite_eq_right hv4] at hw; have := hpair 4; omega

/-- `Router.change` either rewrites the `at_hand` slot via `Rewrites` (`.Ok ()`),
or returns `.Err .Drop` when `¬ CanRewrite k.octets (some flow)`, preserving
`QueueViewRel` on all waiting slots in both cases. -/
theorem change_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (s after : router.Router Ports Routes Slots R) (v : View R) (k : Kept) (flow : flows.Flow)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept} {res : core.result.Result Unit rules.Refusal}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets) (hrel : Ways.PortsAddrsRel (portsIn s.table.ports) v)
    (hrun : router.Router.change portRoom routeRoom slotRoom rule dev s flow = ok (res, after)) :
    after.table = s.table ∧ after.rule = s.rule ∧
    after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net ∧
    after.queue.at_hand = s.queue.at_hand ∧ (slotsIn after.queue.slots).length = (slotsIn s.queue.slots).length ∧
    ∃ hq' : QueueViewRel slotsIn after.queue after.read_by_net waiting free silents held_q,
      match res with
      | .Ok () =>
        let sl' := (slotsIn after.queue.slots)[after.queue.at_hand.val]'hq'.valid.at_hand_lt
        Rewrites k.octets (some flow) (slotOctets sl') ∧ ∀ stage, AtHandRel sl' (v.became k (slotOctets sl') stage)
      | .Err refusal => refusal = .Drop ∧ ¬ CanRewrite k.octets (some flow) := by
  set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt
  unfold router.Router.change at hrun; rw [Queue.at_hand_spec hSlots s.queue hq.valid.at_hand_lt, bind_ok] at hrun
  obtain ⟨_, o, hocts0, _, ho, hread⟩ := read_at_hand_spec hah hwhole; rw [hocts0, bind_ok, ho, bind_ok] at hrun
  obtain ⟨bm, hbm_eq, hrun⟩ := Library.bind_ok_inv hrun
  have hbm_imp : bm = true → v.MayReport k.octets := by
    cases o with
    | none => dsimp only at hbm_eq; rw [← Library.ok_inj hbm_eq]; intro h; cases h
    | some seen =>
      dsimp only at hbm_eq
      obtain ⟨hss, hseen_oct⟩ := hread seen rfl
      intro hbt
      exact hseen_oct.symm ▸ Messages.table_may_be_told_implies_mayReport v s.table seen
        (fun a hba => by
          obtain ⟨_, hbo, _, hnone⟩ := Ways.table_broadcast_port_spec Ways.kindsSpec hPorts routeRoom s.table hrel a
          rw [hbo] at hba; exact hnone.mp (Library.ok_inj hba))
        hss.valid hss.whole hss.source_eq.symm hss.dest_eq.symm (hbt ▸ hbm_eq)
  obtain ⟨qback, hqmut, hqback⟩ := queueViewRel_at_hand_mut hSlots s.queue s.read_by_net hq
  obtain ⟨_, hqmut1, hqback1⟩ := Queue.at_hand_mut_spec hSlots s.queue hq.valid.at_hand_lt
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hqmut.symm.trans hqmut1)
  rw [hqmut, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  let sl_sil : memory.Slot MTU := { sl with is_silent := sl.is_silent || decide (¬ bm = true) }
  obtain ⟨s_mut, oback, homut, hsmv, hsml, hoback⟩ := Effect.Memory.slot_octets_mut_ok sl_sil hah.len_le
  have hsm_k : s_mut.val = k.octets := hsmv.trans hah.octets
  obtain ⟨rm, hrm_ok, _⟩ := Library.ok_of_spec (Flows.may_say_exact_spec s_mut flow)
  cases rm with
  | Err refusal =>
    have hwr : flows.write s_mut flow = ok (.Err refusal, s_mut) := by
      unfold flows.write; rw [hrm_ok, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    have hsf : memory.Slot.set_flow sl_sil flow = ok (.Err refusal, oback s_mut) := by
      unfold memory.Slot.set_flow; simp only [homut, bind_ok, uncurry_apply_pair, hwr]
    dsimp only [sl_sil, sl] at hsf
    rw [hsf, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    obtain ⟨hslots', hq'⟩ := hqback (oback s_mut)
    have hah_eq : (qback (oback s_mut)).at_hand = s.queue.at_hand := (hqback1 (oback s_mut)).2.2.2.2
    obtain ⟨hdrop, hncw⟩ := Flows.may_say_err_not_canRewrite s_mut flow refusal (hsm_k.symm ▸ hwhole) hrm_ok
    exact ⟨rfl, rfl, rfl, rfl, hah_eq, by rw [hslots', List.length_set], hq', hdrop, hsm_k ▸ hncw⟩
  | Ok u =>
    cases u
    obtain ⟨out, hwr, hout_len, hrew⟩ := flows_write_ok_of_may_say hrm_ok
      (by show s_mut.val.length + 18 ≤ Usize.max; rw [hsm_k]; exact whole_len_add_18_le_usize_max hwhole)
    have hsf : memory.Slot.set_flow sl_sil flow = ok (.Ok (), oback out) := by
      unfold memory.Slot.set_flow; simp only [homut, bind_ok, uncurry_apply_pair, hwr]
    dsimp only [sl_sil, sl] at hsf
    rw [hsf, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    obtain ⟨hslots', hq'⟩ := hqback (oback out)
    have hah_eq : (qback (oback out)).at_hand = s.queue.at_hand := (hqback1 (oback out)).2.2.2.2
    obtain ⟨hoct', hlen', horig', htime', hsil', _, _⟩ := hoback out (hout_len.trans hsml)
    have hget : (slotsIn (qback (oback out)).slots)[(qback (oback out)).at_hand.val]'hq'.valid.at_hand_lt = oback out := by
      simp only [hslots', hah_eq, List.getElem_set_self (by simpa only [List.length_set] using hq.valid.at_hand_lt)]
    have hoct_sl' : slotOctets (oback out) = out.val := by unfold slotOctets; rw [hlen']; exact hoct'
    refine ⟨rfl, rfl, rfl, rfl, hah_eq, by rw [hslots', List.length_set], hq',
      by rw [hget, hoct_sl']; exact hsm_k ▸ hrew, fun stage => ?_⟩
    rw [hget]; refine ⟨hlen' ▸ hah.len_le, rfl, horig'.trans hah.origin, htime'.trans hah.time, fun hsil_new => ?_⟩
    rw [hsil']; rcases hsil_new with hs | ⟨_, hnot_rep⟩
    · simp only [sl_sil, hah.silent_imp hs, Bool.true_or]
    · have hbm_f : bm = false := by cases hb : bm with | false => rfl | true => exact (hnot_rep (hbm_imp hb)).elim
      simp only [sl_sil, hbm_f, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true]

/-- `Router.ask_received` performs `Step.received` (`.Ok ()`), `Step.notReceived`
(`.Err`), or `Step.cantReceive` (`.Err .Drop` on an unwritable flow change). -/
theorem ask_received_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (s after : router.Router Ports Routes Slots R) (v : View R) (k : Kept)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q pre suf : List Kept} {res : core.result.Result Unit rules.Refusal}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets) (hrel : Ways.PortsAddrsRel (portsIn s.table.ports) v)
    (hrule_eq : s.rule = v.rule) (hv_held : v.held = pre ++ k :: suf) (hstage : k.stage = .came)
    (hrun : router.Router.ask_received portRoom routeRoom slotRoom rule dev s = ok (res, after)) :
    after.table = s.table ∧ after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net ∧
    ∃ hq' : QueueViewRel slotsIn after.queue after.read_by_net waiting free silents held_q,
      match res with
      | .Ok () =>
        let sl' := (slotsIn after.queue.slots)[after.queue.at_hand.val]'hq'.valid.at_hand_lt
        let k' := v.became k (slotOctets sl') .seen
        Move rule v [] { v with rule := after.rule, held := pre ++ k' :: suf } ∧ AtHandRel sl' k' ∧ Whole k'.octets
      | .Err refusal =>
        (refusal = .Reject → after.queue = s.queue) ∧
        Move rule v [] { v with rule := after.rule, held := pre ++ k.refused refusal ++ suf } := by
  set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt
  have hrun0 := hrun; unfold router.Router.ask_received at hrun0
  rw [Queue.at_hand_spec hSlots s.queue hq.valid.at_hand_lt, bind_ok] at hrun0
  obtain ⟨pkt, hof, hshown⟩ := packet_of_at_hand hah; rw [hof, bind_ok] at hrun0
  obtain ⟨⟨r, next, shown⟩, hrule, h1⟩ := Library.bind_ok_inv hrun0; simp only [uncurry_apply_pair] at h1
  cases r with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h1
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
    exact ⟨rfl, rfl, rfl, hq, fun _ => rfl, Move.packet hv_held (Step.notReceived hstage hshown (hrule_eq ▸ hrule))⟩
  | Ok u =>
    cases u; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, view.Packet.impl.changed] at h1
    cases hchg : shown.changed with
    | none =>
      rw [hchg] at h1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
      exact ⟨rfl, rfl, rfl, hq,
        by simpa only [List.append_assoc, List.singleton_append] using
          Move.packet hv_held (Step.received (octets := slotOctets sl) hstage hshown (hrule_eq ▸ hrule) (by rw [hchg]; exact hah.octets)),
        atHandRel_became_same hah .seen, hah.octets ▸ hwhole⟩
    | some flow =>
      rw [hchg] at h1
      obtain ⟨htab, hru, hlent, hrb, _, _, hq', hpost⟩ :=
        change_rel portRoom routeRoom slotRoom rule dev hPorts hSlots
          { s with rule := next } after v k flow hq hah hwhole hrel h1
      cases res with
      | Ok u1 =>
        cases u1; obtain ⟨hrew, hah'⟩ := hpost
        exact ⟨htab, hlent, hrb, hq',
          by rw [hru]; simpa only [List.append_assoc, List.singleton_append] using
            Move.packet hv_held (Step.received hstage hshown (hrule_eq ▸ hrule) (by rw [hchg]; exact hrew)),
          hah' .seen, (Flows.rewrites_preserves_framing hwhole hrew).2.2.2.1⟩
      | Err refusal =>
        obtain ⟨rfl, hncw⟩ := hpost
        exact ⟨htab, hlent, hrb, hq', (fun hc => by cases hc),
          by rw [hru]; exact Move.packet hv_held (Step.cantReceive hstage hshown (hrule_eq ▸ hrule) (by rw [hchg]; exact hncw))⟩

/-- `Router.ask_routed` performs `Step.routed` (`.Ok ()`), `Step.notRouted`
(`.Err`), or `Step.cantRoute` (`.Err .Drop` on an unwritable flow change). -/
theorem ask_routed_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (s after : router.Router Ports Routes Slots R) (v : View R) (k : Kept) (stop : Octets) (found hop : rules.Hop)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q pre suf : List Kept} {res : core.result.Result Unit rules.Refusal}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets) (hrel : Ways.PortsAddrsRel (portsIn s.table.ports) v)
    (hrule_eq : s.rule = v.rule) (hv_held : v.held = pre ++ k :: suf) (hstage : k.stage = .seen)
    (hnext : v.Next k stop) (hway : v.Way k.source k.made stop found)
    (hrun : router.Router.ask_routed portRoom routeRoom slotRoom rule dev s found = ok (res, after, hop)) :
    after.table = s.table ∧ after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net ∧
    ∃ hq' : QueueViewRel slotsIn after.queue after.read_by_net waiting free silents held_q,
      match res with
      | .Ok () =>
        let sl' := (slotsIn after.queue.slots)[after.queue.at_hand.val]'hq'.valid.at_hand_lt
        let k' := v.became k (slotOctets sl') (.goes stop found hop)
        Move rule v [] { v with rule := after.rule, held := pre ++ k' :: suf } ∧ AtHandRel sl' k' ∧ Whole k'.octets ∧
          (IsV4 k.octets ↔ IsV4 k'.octets) ∧ headerLength k'.octets = headerLength k.octets ∧
          (IsV4 k.octets → part k'.octets 20 (headerLength k'.octets - 20) = part k.octets 20 (headerLength k.octets - 20))
      | .Err refusal =>
        (refusal = .Reject → after.queue = s.queue) ∧
        Move rule v [] { v with rule := after.rule, held := pre ++ k.refused refusal ++ suf } := by
  set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt
  have hrun0 := hrun; unfold router.Router.ask_routed at hrun0
  rw [Queue.at_hand_spec hSlots s.queue hq.valid.at_hand_lt, bind_ok] at hrun0
  obtain ⟨pkt, hof, hshown⟩ := packet_of_at_hand hah; rw [hof, bind_ok] at hrun0
  obtain ⟨⟨r, next, shown, hop1⟩, hrule, h1⟩ := Library.bind_ok_inv hrun0; simp only [uncurry_apply_pair] at h1
  cases r with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h1
    have h3 := Library.ok_inj h1; simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
    exact ⟨rfl, rfl, rfl, hq, fun _ => rfl, Move.packet hv_held (Step.notRouted hstage hshown hnext hway (hrule_eq ▸ hrule))⟩
  | Ok u =>
    cases u; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, view.Packet.impl.changed] at h1
    cases hchg : shown.changed with
    | none =>
      rw [hchg] at h1; have h3 := Library.ok_inj h1; simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨rfl, rfl, rfl, hq,
        by simpa only [List.append_assoc, List.singleton_append] using
          Move.packet hv_held (Step.routed (octets := slotOctets sl) hstage hshown hnext hway (hrule_eq ▸ hrule) (by rw [hchg]; exact hah.octets)),
        atHandRel_became_same hah (.goes stop found hop1), hah.octets ▸ hwhole,
        (by rw [hah.octets]), hah.octets ▸ rfl, fun _ => hah.octets ▸ rfl⟩
    | some flow =>
      rw [hchg] at h1
      obtain ⟨⟨r1, self1⟩, hch, hok⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at hok
      have h3 := Library.ok_inj hok; simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨htab, hru, hlent, hrb, _, _, hq', hpost⟩ :=
        change_rel portRoom routeRoom slotRoom rule dev hPorts hSlots
          { s with rule := next } self1 v k flow hq hah hwhole hrel hch
      cases r1 with
      | Ok u1 =>
        cases u1; obtain ⟨hrew, hah'⟩ := hpost
        have hrf := Flows.rewrites_preserves_framing hwhole hrew
        exact ⟨htab, hlent, hrb, hq',
          by rw [hru]; simpa only [List.append_assoc, List.singleton_append] using
            Move.packet hv_held (Step.routed hstage hshown hnext hway (hrule_eq ▸ hrule) (by rw [hchg]; exact hrew)),
          hah' (.goes stop found hop1), hrf.2.2.2.1, hrf.2.1.symm, hrf.2.2.1, fun hv4 => (hrf.2.2.2.2.2.1 hv4).2.2.1⟩
      | Err refusal =>
        obtain ⟨rfl, hncw⟩ := hpost
        exact ⟨htab, hlent, hrb, hq', (fun hc => by cases hc),
          by rw [hru]; exact Move.packet hv_held (Step.cantRoute hstage hshown hnext hway (hrule_eq ▸ hrule) (by rw [hchg]; exact hncw))⟩

private theorem seenSpec_of_val_eq_p {bytes1 bytes2 : Slice U8} {seen : header.Seen}
    (hs : Packets.SeenSpec bytes1 seen) (heq : bytes1.val = bytes2.val) :
    Packets.SeenSpec bytes2 seen :=
  ⟨hs.valid, heq ▸ hs.prefix_of, hs.whole, hs.source_eq, hs.dest_eq, hs.hops_eq,
   hs.is_v4_iff, hs.v4_checksum, hs.is_plain_eq, hs.v4_fault_eq, hs.v6_fault_none⟩

private theorem packets_addrOctets_eq_octetsOf_p (a : fictionet_core.addresses.Address) :
    Packets.addrOctets a = octetsOf a := by cases a <;> rfl

private theorem seenSpec_dest_len_p {bytes : Slice U8} {seen : header.Seen}
    (hs : Packets.SeenSpec bytes seen) :
    (Packets.addrOctets seen.destination).length = (Packets.addrOctets seen.source).length := by
  rcases hs.valid with ⟨a, b, hsa, hsb, _⟩ | ⟨a, b, hsa, hsb, _⟩
  · rw [hsa, hsb, Packets.addrOctets_len_v4, Packets.addrOctets_len_v4]
  · rw [hsa, hsb, Packets.addrOctets_len_v6, Packets.addrOctets_len_v6]

private theorem why_not_out_ne_pass_p (t : table.Table Ports Routes) (arrival : Option Usize)
    (seen : header.Seen) (port : Usize) (ip : fictionet_core.addresses.Address) (held : memory.Held)
    (h : table.Table.why_not_out portRoom routeRoom t arrival seen port ip = ok (some (.Pass held))) : False := by
  rcases Table.why_not_out_says h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

private theorem why_not_out_hop_family_p (t : table.Table Ports Routes) (arrival : Option Usize)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    (port : Usize) (ip : fictionet_core.addresses.Address)
    (hrun : table.Table.why_not_out portRoom routeRoom t arrival seen port ip = ok none) :
    (octetsOf ip).length = (source seen.octets.val).length := by
  rcases Table.why_not_out_says hrun with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, hsame⟩
  · cases h
  · cases h
  · rw [Packets.same_family_spec ip seen.destination] at hsame
    have hfl := of_decide_eq_true (Library.ok_inj hsame)
    rw [← packets_addrOctets_eq_octetsOf_p, hfl, seenSpec_dest_len_p hs, hs.source_eq]

private theorem settle_port_pass_hop_family_p (t : table.Table Ports Routes) {from_ : rules.Origin} {is_made : Bool}
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} (hoct : k.octets = seen.octets.val) (found : table.Found)
    (port : Usize) (ip : fictionet_core.addresses.Address) {held : memory.Held}
    (hset : table.Table.settle portRoom routeRoom t from_ is_made seen found (.Port port ip) = ok (.Pass held)) :
    (octetsOf ip).length = (source k.octets).length := by
  have hbranch : ∀ arr,
      (do
        let why ← table.Table.why_not_out portRoom routeRoom t arr seen port ip
        match why with
        | none => ok (table.Fate.Pass { is_made, stop := found.stop, found := found.hop, hop := .Port port ip, sent := 0#usize, is_asked := false })
        | some fate => ok fate) = ok (.Pass held) →
      (octetsOf ip).length = (source k.octets).length := fun arr hdo => by
    obtain ⟨why, hwhy, hok⟩ := Library.bind_ok_inv hdo
    cases why with
    | some _ => obtain rfl := Library.ok_inj hok; exact (why_not_out_ne_pass_p portRoom routeRoom t arr seen port ip held hwhy).elim
    | none => rw [hoct]; exact why_not_out_hop_family_p portRoom routeRoom t arr hs port ip hwhy
  unfold table.Table.settle at hset; dsimp only at hset
  cases from_ with
  | Host => exact hbranch none hset
  | Port arr =>
    cases is_made with
    | true => simp only [↓reduceIte] at hset; exact hbranch none hset
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hset; exact hbranch (some arr) hset

private theorem table_find_ok_fault_none {t : table.Table Ports Routes} {from_ : rules.Origin} {is_made : Bool} {seen : header.Seen} {f : table.Found}
    (h : table.Table.find portRoom routeRoom t from_ is_made seen = ok (.Ok f)) : seen.fault = none := by
  unfold table.Table.find at h
  cases from_ with
  | Host => cases hf : seen.fault with | none => rfl | some _ => rw [hf] at h; cases Library.ok_inj h
  | Port _ =>
    cases is_made with
    | true => simp only [↓reduceIte] at h; cases hf : seen.fault with | none => rfl | some _ => rw [hf] at h; cases Library.ok_inj h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
      cases b with
      | true => simp only [↓reduceIte] at h2; cases Library.ok_inj h2
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; cases hf : seen.fault with | none => rfl | some _ => rw [hf] at h2; cases Library.ok_inj h2

private theorem table_find_any_spec (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (t : table.Table Ports Routes) {v : View R}
    (hrel : Ways.PortsAddrsRel (portsIn t.ports) v) (hroutes : RouterProofs.Routes.RoutesIndexed v.routes (routesIn t.routes) t.index) (htime : t.now = v.now)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen) {k : Kept} {from_ : rules.Origin} {is_made : Bool}
    (hsrc : k.source = from_) (hmade : k.made = is_made) (hoct : k.octets = seen.octets.val) (hstage : k.stage = .seen) :
    ∃ res : core.result.Result table.Found table.Fate, table.Table.find portRoom routeRoom t from_ is_made seen = ok res ∧
      match res with
      | .Ok f => seen.fault = none ∧ v.Next k (Ways.addrOctets f.stop) ∧ v.Way k.source k.made (Ways.addrOctets f.stop) f.hop
      | .Err (.Drop _) => True | .Err (.Tell _ r) => Ways.ReportError v k r | .Err _ => False := by
  by_cases hc : IsV4 k.octets ∧ k.Passes
  · obtain ⟨res, hfind, hpost⟩ := Ways.table_find_spec hPorts hRoutes t hrel hroutes htime hs hsrc hmade hoct hstage (sourceRouteSpec_of_seenSpec_passing hs hoct hc.1 hc.2)
    refine ⟨res, hfind, ?_⟩; cases res with | Ok f => exact ⟨table_find_ok_fault_none portRoom routeRoom hfind, hpost⟩ | Err e => cases e <;> exact hpost
  · have hdst_eq : Ways.addrOctets seen.destination = destination k.octets := by
      rw [hoct]; exact (by cases seen.destination <;> rfl : Ways.addrOctets seen.destination = Packets.addrOctets seen.destination).trans hs.dest_eq
    have hnext_d : ∀ a, v.Next k a ↔ a = Ways.addrOctets seen.destination := fun a => by rw [hdst_eq]; unfold View.Next; rw [ite_eq_right (fun ⟨hp, h4⟩ => hc ⟨h4, hp⟩)]
    have hwrong : ∀ octet, seen.fault = some octet → Ways.ReportError v k (.Wrong octet) := fun octet hf => by
      by_cases hv4 : IsV4 k.octets
      · exact ⟨hv4, .wrongOption hstage (fault_wrong_of_seenSpec hs hoct octet hf hv4)⟩
      · have hn := hs.v6_fault_none (hoct ▸ hv4); rw [hn] at hf; cases hf
    have hfrom_stop : ∀ (orig : rules.Origin) (m : Bool), k.source = orig → k.made = m → seen.fault = none →
        ∃ res : core.result.Result table.Found table.Fate,
          (do let w ← table.Table.way portRoom routeRoom t orig m seen.destination
              match w with
              | table.Way.Hop hop =>
                let b ← table.leads_to hop seen.destination
                if (false && false) && (¬ b) then let f ← table.Stop.unreached { address := seen.destination, is_strict := false, is_followed := false }; ok (.Err f)
                else ok (.Ok { stop := seen.destination, hop })
              | table.Way.NoRoute => let f ← table.Stop.unreached { address := seen.destination, is_strict := false, is_followed := false }; ok (.Err f)
              | table.Way.Never => ok (.Err (.Drop .Unrouted))) = ok res ∧
          match res with
          | .Ok f => seen.fault = none ∧ v.Next k (Ways.addrOctets f.stop) ∧ v.Way k.source k.made (Ways.addrOctets f.stop) f.hop
          | .Err (.Drop _) => True | .Err (.Tell _ r) => Ways.ReportError v k r | .Err _ => False := by
      intro orig m ho hm hfn; obtain ⟨w, hw, hhop, hnr⟩ := Ways.table_way_spec hPorts hRoutes t hrel hroutes htime orig m seen.destination
      rw [hw, bind_ok]; cases w with
      | Hop hop =>
        obtain ⟨b, hb, _⟩ := Ways.Way.table_leads_to_spec hop seen.destination
        dsimp only; rw [hb, bind_ok]; simp only [Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨.Ok { stop := seen.destination, hop }, rfl, hfn, (hnext_d _).mpr rfl, ho ▸ hm ▸ hhop hop rfl⟩
      | NoRoute =>
        dsimp only; rw [Table.stop_unreached_eq, bind_ok]
        have hlost : v.Lost k := ⟨hstage, fun a hop hna => by rw [(hnext_d a).mp hna]; exact ho ▸ hm ▸ hnr rfl hop⟩
        refine ⟨.Err (.Tell .Unrouted .NoRoute), rfl, ?_⟩; dsimp only [Ways.ReportError]; split <;> exact .noRoute hlost
      | Never => exact ⟨.Err (.Drop .Unrouted), rfl, trivial⟩
    unfold table.Table.find; cases from_ with
    | Host => cases hf : seen.fault with | some o => exact ⟨.Err (.Tell .Malformed (.Wrong o)), rfl, hwrong o hf⟩ | none => rw [Table.stop_at_eq, bind_ok]; dsimp only; have h := hfrom_stop .Host is_made hsrc hmade hf; rw [hf] at h; exact h
    | Port p =>
      cases is_made with
      | true =>
        simp only [↓reduceIte]; cases hf : seen.fault with
        | some o => exact ⟨.Err (.Tell .Malformed (.Wrong o)), rfl, hwrong o hf⟩
        | none => rw [Table.stop_at_eq, bind_ok]; dsimp only; have h := hfrom_stop (.Port p) true hsrc hmade hf; rw [hf] at h; exact h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; obtain ⟨ports, hall, hsp, _, _⟩ := Room.all_spec hPorts t.ports
        obtain ⟨owns, howns, _⟩ := Ways.interface_owns_spec Ways.kindsSpec (hsp.symm ▸ hrel) (.Port p) seen.source
        rw [hall, bind_ok, howns, bind_ok]; cases owns with
        | true => exact ⟨.Err (.Drop .Unrouted), rfl, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; cases hf : seen.fault with
          | some o => exact ⟨.Err (.Tell .Malformed (.Wrong o)), rfl, hwrong o hf⟩
          | none =>
            have hnv4 : ¬ IsV4 k.octets := fun h4 => hc ⟨h4, hmade, (fun h => by rw [hsrc] at h; cases h)⟩
            have hpl : seen.is_plain = true := by have hp' := hs.is_plain_eq; rw [ite_eq_right (hoct ▸ hnv4)] at hp'; exact hp'
            have hstp : table.Table.stop portRoom routeRoom t (.Port p) seen = ok (.Ok { address := seen.destination, is_strict := false, is_followed := false }) := by
              unfold table.Table.stop; rw [hall, bind_ok, hpl]; simp only [↓reduceIte, Table.stop_at_eq, bind_ok]
            rw [hstp, bind_ok, Library.result_branch_ok, bind_ok]; dsimp only; have h := hfrom_stop (.Port p) false hsrc hmade hf; rw [hf] at h; exact h

private theorem options_ok_after_rewrite {bytes : Slice U8} {seen : header.Seen} {k1 k2 : Kept} (hs : Packets.SeenSpec bytes seen)
    (hwhole1 : Whole k1.octets) (hwhole2 : Whole k2.octets) (hoct1 : k1.octets = seen.octets.val) (hf : seen.fault = none)
    (hiff : IsV4 k1.octets ↔ IsV4 k2.octets) (hhl : headerLength k2.octets = headerLength k1.octets)
    (hpart : IsV4 k1.octets → part k2.octets 20 (headerLength k2.octets - 20) = part k1.octets 20 (headerLength k1.octets - 20)) (hv4 : IsV4 k2.octets) :
    (∀ hdr : Slice U8, hdr.val = k2.octets.take (headerLength k2.octets) → Effect.Options.OptionsOk hdr) ∧ Packets.NoDupOnce (part k2.octets 20 (headerLength k2.octets - 20)) := by
  have hv4_1 : IsV4 k1.octets := hiff.mpr hv4
  have hw1 : 20 ≤ headerLength k1.octets ∧ headerLength k1.octets ≤ k1.octets.length := by have h := hwhole1; unfold Whole at h; rw [ite_eq_left hv4_1] at h; exact ⟨h.1, h.2.1⟩
  obtain ⟨hdr1, hhdr1, hlen1, _, hval1⟩ := Library.ok_of_spec (Packets.header4_eq seen.octets (by show 0 < seen.octets.val.length; rw [← hoct1]; omega) (hoct1 ▸ hv4_1) (by show _ ≤ seen.octets.val.length; rw [← hoct1]; exact hw1.2))
  obtain ⟨hok1, hnd1⟩ := options_ok_of_fault_none hwhole1 hv4_1 hdr1 (by rw [hval1, ← hoct1]) (hf ▸ hs.v4_fault_eq (hoct1 ▸ hv4_1) hdr1 hhdr1)
  have hpeq := hpart hv4_1; refine ⟨fun hdr2 hhdr2 => ?_, by rw [hpeq]; exact hnd1⟩
  have hw2 : headerLength k2.octets ≤ k2.octets.length := by have h := hwhole2; unfold Whole at h; rw [ite_eq_left hv4] at h; exact h.2.1
  have hlen2 : hdr2.length = headerLength k2.octets := by show hdr2.val.length = _; rw [hhdr2, List.length_take, Nat.min_eq_left hw2]
  have hlen12 : hdr1.length = hdr2.length := by rw [hlen1, ← hoct1, hlen2, hhl]
  have hdrop12 : hdr1.val.drop 20 = hdr2.val.drop 20 := by rw [hval1, ← hoct1, hhdr2, List.drop_take, List.drop_take]; exact hpeq.symm
  have h20_1 := hok1.1; have h60_1 := hok1.2.1
  refine ⟨by omega, by omega, Effect.Options.optionsOkFrom_congr hdr1 hdr2 20 hlen12 (fun idx h20 _ => ?_) hok1.2.2⟩
  have hidx := congrArg (fun l => l[idx - 20]?) hdrop12
  rw [List.getElem?_drop, List.getElem?_drop, Nat.add_sub_cancel' h20] at hidx; simp only [List.getElem!_eq_getElem?_getD, hidx]

/-- Postcondition of `Router.judge` by resulting `table.Fate`. -/
def JudgeFatePost (s : router.Router Ports Routes Slots R) (v' : View R) (k : Kept)
    (sl' : memory.Slot MTU) (pre suf : List Kept) (fate : table.Fate) : Prop :=
  match fate with
  | .Drop _ => v'.held = pre ++ suf
  | .Tell _ rep =>
    ∃ k', v'.held = pre ++ k' :: suf ∧ AtHandRel sl' k' ∧ Whole k'.octets ∧
      k'.source = k.source ∧ k'.made = k.made ∧ Ways.ReportError v' k' rep
  | .Answer me =>
    ∃ k' stop found, v'.held = pre ++ k' :: suf ∧ AtHandRel sl' k' ∧ Whole k'.octets ∧
      k'.source = k.source ∧ k'.made = false ∧ k'.stage = .goes stop found .Host ∧
      v'.AnswersEcho k' (Ways.addrOctets me) ∧ (Ways.addrOctets me).length = (source k'.octets).length ∧
      (∀ octs : Slice U8, octs.val = k'.octets → ∃ seen, Packets.SeenSpec octs seen ∧ header.is_echo_request seen = ok true)
  | .Pass held =>
    ∃ (k' : Kept) (found : table.Found), v'.held = pre ++ k' :: suf ∧ AtHandRel sl' k' ∧ Whole k'.octets ∧
      k'.source = k.source ∧ k'.made = k.made ∧
      k'.stage = .goes (Ways.addrOctets found.stop) found.hop held.hop ∧
      held = { is_made := k.made, stop := found.stop, found := found.hop, hop := held.hop, sent := 0#usize, is_asked := false } ∧
      (held.hop = .Host → s.table.has_net = true) ∧
      (∀ port ip, held.hop = .Port port ip →
        (∃ mtu, v'.GoesBy k' port.val mtu ∧
          (k'.octets.length ≤ mtu ∨ (IsV4 k'.octets ∧ pair k'.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k'.octets mtu))) ∧
        (k'.Passes → StaysOnLink k' held.hop ∧
          if IsV4 k'.octets then 2 ≤ byte k'.octets 8 else 2 ≤ byte k'.octets 7) ∧
        (octetsOf ip).length = (source k'.octets).length) ∧
      (IsV4 k'.octets →
        (∀ hdr : Slice U8, hdr.val = k'.octets.take (headerLength k'.octets) → Effect.Options.OptionsOk hdr) ∧
        Packets.NoDupOnce (part k'.octets 20 (headerLength k'.octets - 20)))

/-- `Router.judge` executes `ask_received`, `Table.find`, `ask_routed`, and `Table.settle`
as zero-output `Moves`, producing `JudgeFatePost` for the resulting `table.Fate`. -/
theorem judge_rel
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (s after : router.Router Ports Routes Slots R) (v : View R) (k : Kept)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q pre suf : List Kept} {fate : table.Fate}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets)
    (htv : TableViewRel portsIn routesIn s.table v)
    (hrule_eq : s.rule = v.rule) (hv_held : v.held = pre ++ k :: suf) (hstage : k.stage = .came)
    (hrun : router.Router.judge portRoom routeRoom slotRoom rule dev s k.made = ok (fate, after)) :
    after.table = s.table ∧ after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net ∧
    ∃ (hq' : QueueViewRel slotsIn after.queue after.read_by_net waiting free silents held_q) (held' : List Kept),
      let v' : View R := { v with rule := after.rule, held := held' }
      Moves rule v [] v' ∧
      JudgeFatePost s v' k ((slotsIn after.queue.slots)[after.queue.at_hand.val]'hq'.valid.at_hand_lt) pre suf fate := by
  have href_err : ∀ (vr : View R) (kr : Kept), Ways.ReportError vr { kr with stage := .rejected } .Refused := fun _ _ => by
    dsimp only [Ways.ReportError]; split <;> exact .rejected rfl
  unfold router.Router.judge at hrun; rw [Queue.at_hand_spec hSlots s.queue hq.valid.at_hand_lt, bind_ok] at hrun
  obtain ⟨⟨r1, s1⟩, hask1, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨htab1, hlent1, hrb1, hq1, hpost1⟩ := ask_received_rel portRoom routeRoom slotRoom rule dev hPorts hSlots
    s s1 v k hq hah hwhole htv.ports hrule_eq hv_held hstage hask1
  cases r1 with
  | Err refusal =>
    dsimp only at h1; cases refusal with
    | Drop =>
      simp only [router.refused, bind_ok] at h1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
      exact ⟨htab1, hlent1, hrb1, hq1, pre ++ suf, by simpa only [Kept.refused, List.append_nil] using moves_single rule hpost1.2, by unfold JudgeFatePost; rfl⟩
    | Reject =>
      simp only [router.refused, bind_ok] at h1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
      have hsl_eq : (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hq1.valid.at_hand_lt =
          (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt := by simp only [hpost1.1 rfl]
      exact ⟨htab1, hlent1, hrb1, hq1, pre ++ { k with stage := .rejected } :: suf,
        by simpa only [Kept.refused, List.append_assoc, List.singleton_append] using moves_single rule hpost1.2,
        { k with stage := .rejected }, rfl, hsl_eq.symm ▸ ⟨hah.len_le, hah.octets, hah.origin, hah.time, hah.silent_imp⟩, hwhole, rfl, rfl, href_err _ k⟩
  | Ok u =>
    cases u; dsimp only at h1
    set sl1 := (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hq1.valid.at_hand_lt
    set k1 := v.became k (slotOctets sl1) .seen; obtain ⟨hmv1, hah1, hwhole1⟩ := hpost1
    let v1 : View R := { v with rule := s1.rule, held := pre ++ k1 :: suf }
    rw [Queue.at_hand_spec hSlots s1.queue hq1.valid.at_hand_lt, bind_ok] at h1
    obtain ⟨_, o1, hocts1, _, ho1, hread1⟩ := read_at_hand_spec hah1 hwhole1; rw [hocts1, bind_ok, ho1, bind_ok] at h1
    cases o1 with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
      exact ⟨htab1, hlent1, hrb1, hq1, pre ++ suf, moves_trans rule (moves_single rule hmv1) (moves_drop_packet rule (v := v1) rfl), by unfold JudgeFatePost; rfl⟩
    | some seen1 =>
      obtain ⟨hss1, hseen1_oct⟩ := hread1 seen1 rfl
      have hrel1 : Ways.PortsAddrsRel (portsIn s1.table.ports) v1 := htab1.symm ▸ htv.ports
      obtain ⟨res_f, hfind, hfind_post⟩ := table_find_any_spec (v := v1) (k := k1) portRoom routeRoom hPorts hRoutes s1.table hrel1
        (htab1.symm ▸ htv.routes) (htab1.symm ▸ htv.now) hss1 hah.origin.symm rfl hseen1_oct rfl
      obtain ⟨res_f', hfind', h1⟩ := Library.bind_ok_inv h1
      obtain rfl := Library.ok_inj (hfind.symm.trans hfind')
      cases res_f with
      | Err fate_e =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
        cases fate_e with
        | Drop _ => exact ⟨htab1, hlent1, hrb1, hq1, pre ++ suf, moves_trans rule (moves_single rule hmv1) (moves_drop_packet rule (v := v1) rfl), by unfold JudgeFatePost; rfl⟩
        | Tell _ rep => exact ⟨htab1, hlent1, hrb1, hq1, pre ++ k1 :: suf, moves_single rule hmv1, k1, rfl, hah1, hwhole1, rfl, rfl, hfind_post⟩
        | Answer _ => cases hfind_post
        | Pass _ => cases hfind_post
      | Ok found =>
        obtain ⟨hfault1, hnext1, hway1⟩ := hfind_post
        obtain ⟨⟨r2, s2, hop⟩, hask2, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
        obtain ⟨htab2, hlent2, hrb2, hq2, hpost2⟩ := ask_routed_rel portRoom routeRoom slotRoom rule dev hPorts hSlots
          s1 s2 v1 k1 (Ways.addrOctets found.stop) found.hop hop hq1 hah1 hwhole1 hrel1 rfl rfl rfl hnext1 hway1 hask2
        cases r2 with
        | Err refusal =>
          dsimp only at h2; cases refusal with
          | Drop =>
            simp only [router.refused, bind_ok] at h2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2
            exact ⟨htab2.trans htab1, hlent2.trans hlent1, hrb2.trans hrb1, hq2, pre ++ suf,
              moves_trans rule (moves_single rule hmv1) (by simpa only [Kept.refused, List.append_nil] using moves_single rule hpost2.2), by unfold JudgeFatePost; rfl⟩
          | Reject =>
            simp only [router.refused, bind_ok] at h2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2
            have hsl_eq : (slotsIn s2.queue.slots)[s2.queue.at_hand.val]'hq2.valid.at_hand_lt =
                (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hq1.valid.at_hand_lt := by simp only [hpost2.1 rfl]
            exact ⟨htab2.trans htab1, hlent2.trans hlent1, hrb2.trans hrb1, hq2, pre ++ { k1 with stage := .rejected } :: suf,
              moves_trans rule (moves_single rule hmv1) (by simpa only [Kept.refused, List.append_assoc, List.singleton_append] using moves_single rule hpost2.2),
              { k1 with stage := .rejected }, rfl, hsl_eq.symm ▸ ⟨hah1.len_le, hah1.octets, hah1.origin, hah1.time, hah1.silent_imp⟩, hwhole1, rfl, rfl, href_err _ k1⟩
        | Ok u2 =>
          cases u2; dsimp only at h2
          set sl2 := (slotsIn s2.queue.slots)[s2.queue.at_hand.val]'hq2.valid.at_hand_lt
          set k2 := v1.became k1 (slotOctets sl2) (.goes (Ways.addrOctets found.stop) found.hop hop)
          obtain ⟨hmv2, hah2, hwhole2, hopts2⟩ := hpost2
          let v2 : View R := { v with rule := s2.rule, held := pre ++ k2 :: suf }
          have hmv12 : Moves rule v [] v2 := moves_trans rule (moves_single rule hmv1) (moves_single rule hmv2)
          rw [Queue.at_hand_spec hSlots s2.queue hq2.valid.at_hand_lt, bind_ok] at h2
          obtain ⟨_, o2, hocts2, hocts2_eq, ho2, hread2⟩ := read_at_hand_spec hah2 hwhole2; rw [hocts2, bind_ok, ho2, bind_ok] at h2
          cases o2 with
          | none =>
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2
            exact ⟨htab2.trans htab1, hlent2.trans hlent1, hrb2.trans hrb1, hq2, pre ++ suf,
              moves_trans rule hmv12 (moves_drop_packet rule (v := v2) rfl), by unfold JudgeFatePost; rfl⟩
          | some seen2 =>
            obtain ⟨hss2, hseen2_oct⟩ := hread2 seen2 rfl
            have hlm2 : Ways.LinkMtuSpec (portsIn s2.table.ports) v2 :=
              (htab2.trans htab1).symm ▸ ⟨htv.link_mtu.supports_family, htv.link_mtu.mtu⟩
            obtain ⟨fate0, hset, hset_post⟩ := Ways.table_settle_spec (v := v2) (k := k2) hPorts s2.table
              ((htab2.trans htab1).symm ▸ htv.ports) hlm2
              hss2 hah.origin.symm rfl hseen2_oct found hop rfl
            obtain ⟨fate', hset', hok⟩ := Library.bind_ok_inv h2
            obtain rfl := Library.ok_inj (hset.symm.trans hset'); obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
            cases fate0 with
            | Drop _ => exact ⟨htab2.trans htab1, hlent2.trans hlent1, hrb2.trans hrb1, hq2, pre ++ suf,
                moves_trans rule hmv12 (moves_drop_packet rule (v := v2) rfl), by unfold JudgeFatePost; rfl⟩
            | Tell _ rep => exact ⟨htab2.trans htab1, hlent2.trans hlent1, hrb2.trans hrb1, hq2, pre ++ k2 :: suf,
                hmv12, k2, rfl, hah2, hwhole2, rfl, rfl, hset_post⟩
            | Answer me =>
              obtain ⟨hhop, hmade_f, hec, hans, hmlen⟩ := hset_post
              exact ⟨htab2.trans htab1, hlent2.trans hlent1, hrb2.trans hrb1, hq2, pre ++ k2 :: suf,
                hmv12, k2, Ways.addrOctets found.stop, found.hop, rfl, hah2, hwhole2, rfl, hmade_f, by simp only [k2, hhop], hans, hmlen,
                fun octs ho => ⟨seen2, seenSpec_of_val_eq_p hss2 (hocts2_eq.trans ho.symm), hec⟩⟩
            | Pass held =>
              obtain ⟨hheld_eq, hhost, hport⟩ := hset_post
              refine ⟨htab2.trans htab1, hlent2.trans hlent1, hrb2.trans hrb1, hq2, pre ++ k2 :: suf,
                hmv12, k2, found, rfl, hah2, hwhole2, rfl, rfl, by simp only [k2, hheld_eq], by rw [hheld_eq],
                fun hh => by rw [← htab1, ← htab2]; exact hhost (by rw [hheld_eq] at hh; exact hh), fun port ip hpi => ?_,
                fun hv4 => options_ok_after_rewrite hss1 hwhole1 hwhole2 hseen1_oct hfault1 hopts2.1 hopts2.2.1 hopts2.2.2 hv4⟩
              have hhop_eq : hop = .Port port ip := by rw [hheld_eq] at hpi; exact hpi
              obtain ⟨hgb, hpass⟩ := hport port ip hhop_eq
              refine ⟨hgb, fun hp => ?_, settle_port_pass_hop_family_p portRoom routeRoom s2.table hss2 hseen2_oct found port ip (hhop_eq ▸ hset)⟩
              obtain ⟨hstay, hhops⟩ := hpass hp
              refine ⟨by rw [hheld_eq]; exact hstay, ?_⟩
              have hseen2_oct' : k2.octets = seen2.octets.val := hseen2_oct
              have heq_h := hss2.hops_eq; rw [← hseen2_oct'] at heq_h
              by_cases hv4 : IsV4 k2.octets <;> simp only [hv4, ↓reduceIte] at heq_h ⊢ <;> omega

/-! ## Hop update: `go_a_hop` -/

private theorem go_a_hop_at_hand_mut (hSlots : Keeps slotRoom slotsIn) (s after : router.Router Ports Routes Slots R) (from_ : rules.Origin) (hop : rules.Hop)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept} (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hrun : router.Router.go_a_hop portRoom routeRoom slotRoom rule dev s from_ hop = ok after) :
    after.table = s.table ∧ after.rule = s.rule ∧ after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net ∧
    QueueViewRel slotsIn after.queue after.read_by_net waiting free silents held_q := by
  obtain ⟨qback, hqmut, hqback⟩ := queueViewRel_at_hand_mut hSlots s.queue s.read_by_net hq
  unfold router.Router.go_a_hop at hrun; rw [hqmut, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  obtain ⟨⟨_, oback⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨i1, _, h3⟩ := Library.bind_ok_inv h2
  cases hne4 : (i1 != 4#u8) with
  | true =>
    simp only [hne4, ↓reduceIte] at h3; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨oct1, _, h6⟩ := Library.bind_ok_inv h5; obtain rfl := Library.ok_inj h6; exact ⟨rfl, rfl, rfl, rfl, (hqback (oback oct1)).2⟩
  | false =>
    simp only [hne4, Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6; obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨⟨_, iback⟩, _, h9⟩ := Library.bind_ok_inv h8; simp only [uncurry_apply_pair] at h9
    obtain ⟨s2, _, h10⟩ := Library.bind_ok_inv h9; obtain rfl := Library.ok_inj h10; exact ⟨rfl, rfl, rfl, rfl, (hqback (oback (iback s2))).2⟩

/-- `Router.go_a_hop` updates the `at_hand` slot to `out` satisfying `v.Leaves k hop out`
while preserving `QueueViewRel` on all waiting slots. -/
theorem go_a_hop_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (s after : router.Router Ports Routes Slots R) (v : View R) (k : Kept) (hop : rules.Hop)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets) (hpass : k.Passes) (hne : hop ≠ .Host) (hstay : StaysOnLink k hop)
    (hhops : if IsV4 k.octets then 2 ≤ byte k.octets 8 else 2 ≤ byte k.octets 7)
    (hNow : s.table.now = v.now) (hNonneg : 0 ≤ v.now.micros.val)
    (hSrc : Packets.SourceTowardsV4Spec portRoom routeRoom s.table v)
    (hOwns : ∀ ports : Slice (interface.Port D), ports.val = portsIn s.table.ports →
      Packets.OwnsV4Spec ports k.source (v.Mine k.source))
    (hhop4 : IsV4 k.octets → ∃ (port : Usize) (addr : Array U8 4#usize), hop = .Port port (.V4 addr))
    (hok : IsV4 k.octets → ∀ hdr : Slice U8, hdr.val = k.octets.take (headerLength k.octets) →
      Effect.Options.OptionsOk hdr)
    (hnd : IsV4 k.octets → Packets.NoDupOnce (part k.octets 20 (headerLength k.octets - 20)))
    (hrun : router.Router.go_a_hop portRoom routeRoom slotRoom rule dev s k.source hop = ok after) :
    after.table = s.table ∧ after.rule = s.rule ∧ after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net ∧
    ∃ hq' : QueueViewRel slotsIn after.queue after.read_by_net waiting free silents held_q,
      let sl' := (slotsIn after.queue.slots)[after.queue.at_hand.val]'hq'.valid.at_hand_lt
      AtHandRel sl' { k with octets := slotOctets sl' } ∧ v.Leaves k hop (slotOctets sl') := by
  obtain ⟨htab, hru, hlent, hrb, hq'⟩ := go_a_hop_at_hand_mut portRoom routeRoom slotRoom rule dev hSlots s after k.source hop hq hrun
  obtain ⟨_, hgo0, slot', last, out, _, _, hslots', _, _, _, hah_eq, hlen', horig', htime', hsil', _, _, hoct', hhl⟩ :=
    Library.ok_of_spec (Packets.go_a_hop_hopLess_spec hPorts hSlots s v k hop hq.valid.at_hand_lt
      hah.len_le hah.octets hwhole hhops hNow hNonneg hSrc hOwns hhop4 hok hnd)
  obtain rfl := Library.ok_inj (hrun.symm.trans hgo0)
  have hget : (slotsIn after.queue.slots)[after.queue.at_hand.val]'hq'.valid.at_hand_lt = slot' := by
    simp only [hslots', hah_eq, List.getElem_set_self (by simpa only [List.length_set] using hq.valid.at_hand_lt)]
  refine ⟨htab, hru, hlent, hrb, hq', ?_, ?_⟩
  · rw [hget]; exact ⟨hlen' ▸ hah.len_le, rfl, horig'.trans hah.origin, htime'.trans hah.time, fun hs => hsil'.trans (hah.silent_imp hs)⟩
  · rw [hget]; have hso : slotOctets slot' = out := hoct'; rw [hso]
    exact Packets.view_leaves_of_hopLess v k hop last out hpass hne hstay hhl

/-! ## ICMP error and redirect reporting: `report` -/

/-- Shared postcondition of `Router.report` for an emitted message predicate `P`. -/
def ReportPost (portsIn : Ports → List (interface.Port D)) (s after : router.Router Ports Routes Slots R)
    (v : View R) (k : Kept) (res : Option Usize) (out' : Array U8 1280#usize) (P : Octets → Prop) : Prop :=
  after.queue = s.queue ∧ after.rule = s.rule ∧ after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net ∧
  TableReportFrame portsIn s.table after.table ∧
  ReportGhostOutcome portsIn s.table after.table v k MTU res out' P

private theorem report_core (hSlots : Keeps slotRoom slotsIn) (s after : router.Router Ports Routes Slots R)
    (v : View R) (k : Kept) (rep : message.Report) (out out' : Array U8 1280#usize) (P : Octets → Prop)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept} {res : Option Usize}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets) (hlim : Ways.TableLimitsInv (portsIn s.table.ports) s.table.limit v.now v.told)
    (hhost : IpLayerQueue.LimitInv s.table.limit (Messages.pastTimes .Host v.told))
    (hrun : router.Router.report portRoom routeRoom slotRoom rule dev s k.source rep out = ok (res, after, out'))
    (htable : ∀ (octs : Slice U8) (seen : header.Seen), Packets.SeenSpec octs seen → ¬ k.silent → k.octets = seen.octets.val →
      ∃ res0 t' out0, table.Table.report portRoom routeRoom s.table k.source seen rep MTU out = ok (res0, t', out0) ∧
        ReportPost (MTU := MTU) portsIn s { s with table := t' } v k res0 out0 P) :
    ReportPost (MTU := MTU) portsIn s after v k res out' P := by
  have hnoop : ReportPost (MTU := MTU) portsIn s s v k none out P :=
    ⟨rfl, rfl, rfl, rfl, ⟨Table.portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, .unchanged rfl rfl hhost hlim⟩
  set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt
  unfold router.Router.report at hrun; rw [Queue.at_hand_spec hSlots s.queue hq.valid.at_hand_lt, bind_ok] at hrun
  cases hsil : sl.is_silent with
  | true =>
    have hsil' : ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt).is_silent = true := hsil
    simp only [hsil', ↓reduceIte] at hrun; have h3 := Library.ok_inj hrun; simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3; exact hnoop
  | false =>
    have hsil' : ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt).is_silent = false := hsil
    simp only [hsil', Bool.false_eq_true, ↓reduceIte] at hrun
    have hnot_sil : ¬ k.silent := fun hs => by have := hah.silent_imp hs; rw [hsil] at this; cases this
    obtain ⟨octs, o, hocts, _, ho, hread⟩ := read_at_hand_spec hah hwhole; rw [hocts, bind_ok, ho, bind_ok] at hrun
    cases o with
    | none =>
      have h3 := Library.ok_inj hrun; simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3; exact hnoop
    | some seen =>
      obtain ⟨hss, hseen_oct⟩ := hread seen rfl
      obtain ⟨_, _, _, htr, hpost⟩ := htable octs seen hss hnot_sil hseen_oct
      obtain ⟨⟨o1, t, out1⟩, htr', hok⟩ := Library.bind_ok_inv hrun
      simp only [uncurry_apply_pair] at hok
      have h3 := Library.ok_inj (htr'.symm.trans htr); simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      have h4 := Library.ok_inj hok; simp only [Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, rfl⟩ := h4; exact hpost

/-- `Router.report` for any non-redirect error emits `v.TellsError k` (or an unconditional ghost witness on aborted writes). -/
theorem report_error_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (s after : router.Router Ports Routes Slots R) (v : View R) (k : Kept) (rep : message.Report) (out out' : Array U8 1280#usize)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept} {res : Option Usize}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets) (hfirst : k.made = false) (htv : TableViewRel portsIn routesIn s.table v)
    (hlim : Ways.TableLimitsInv (portsIn s.table.ports) s.table.limit v.now v.told)
    (hhost : IpLayerQueue.LimitInv s.table.limit (Messages.pastTimes .Host v.told))
    (hnot_redir : ∀ n, rep ≠ .Redirect n) (herr : Ways.ReportError v k rep)
    (hid : IsV4 k.octets → (core.num.U16.wrapping_add s.table.identification 1#u16).val = (v.numbered + 1) % 65536)
    (hrun : router.Router.report portRoom routeRoom slotRoom rule dev s k.source rep out = ok (res, after, out')) :
    ReportPost (MTU := MTU) portsIn s after v k res out' (v.TellsError k) :=
  report_core portRoom routeRoom slotRoom rule dev hSlots s after v k rep out out' (v.TellsError k)
    hq hah hwhole hlim hhost hrun fun _ _ hread hnot_sil hseen_oct =>
      let ⟨res0, t', out0, htr, hfr, houtc⟩ :=
        table_report_ghost_error_spec hPorts hRoutes ⟨htv.ports, htv.routes, htv.now, htv.link_mtu, hlim, hhost⟩
          hread rfl hfirst hnot_sil hseen_oct rep hnot_redir herr hid MTU out
      ⟨res0, t', out0, htr, rfl, rfl, rfl, rfl, hfr, houtc⟩

/-- `Router.report` for `.Redirect better` emits `v.TellsRedirect k hop` (or an unconditional ghost witness on aborted writes). -/
theorem report_redirect_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (s after : router.Router Ports Routes Slots R) (v : View R) (k : Kept) (hop : rules.Hop) (port : Usize)
    (better : message.Neighbor) (out out' : Array U8 1280#usize)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept} {res : Option Usize}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hah : AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hq.valid.at_hand_lt) k)
    (hwhole : Whole k.octets) (hfirst : k.made = false) (htv : TableViewRel portsIn routesIn s.table v)
    (hlim : Ways.TableLimitsInv (portsIn s.table.ports) s.table.limit v.now v.told)
    (hhost : IpLayerQueue.LimitInv s.table.limit (Messages.pastTimes .Host v.told))
    (hsrc_port : k.source = .Port port) (hout_hop : Out hop port.val (Ways.addrOctets better.address))
    (hbet_len : (Ways.addrOctets better.address).length = (source k.octets).length)
    (hmac6 : ¬ IsV4 k.octets → ∀ mac, better.hardware = some mac → v.Reaches port.val (Ways.addrOctets better.address) mac.val)
    (hid : IsV4 k.octets → (core.num.U16.wrapping_add s.table.identification 1#u16).val = (v.numbered + 1) % 65536)
    (hrun : router.Router.report portRoom routeRoom slotRoom rule dev s k.source (.Redirect better) out = ok (res, after, out')) :
    ReportPost (MTU := MTU) portsIn s after v k res out' (v.TellsRedirect k hop) :=
  report_core portRoom routeRoom slotRoom rule dev hSlots s after v k (.Redirect better) out out'
    (v.TellsRedirect k hop) hq hah hwhole hlim hhost hrun fun _ _ hread hnot_sil hseen_oct =>
      let ⟨res0, t', out0, htr, hfr, houtc⟩ :=
        table_report_ghost_redirect_spec hPorts hRoutes ⟨htv.ports, htv.routes, htv.now, htv.link_mtu, hlim, hhost⟩
          hread rfl hfirst hnot_sil hseen_oct hop port better hsrc_port hout_hop hbet_len hmac6 hid MTU out
      ⟨res0, t', out0, htr, rfl, rfl, rfl, rfl, hfr, houtc⟩

/-! ## Queue insertion: `make_room` and `enter` -/

/-- Shared postcondition for `make_room_loop` and `make_room`. -/
def MakeRoomPost (portsIn : Ports → List (interface.Port D)) (slotsIn : Slots → List (memory.Slot MTU))
    (s after : router.Router Ports Routes Slots R) (silents : Nat → Prop) (held_q : List Kept) (res : Option Usize) : Prop :=
  ∃ (q_pre : queue.Queue Slots) (waiting' free' : List Nat) (held_q' : List Kept),
    RouterDropFrame portsIn slotsIn s { after with queue := q_pre } ∧
    QueueViewRel slotsIn q_pre after.read_by_net waiting' free' silents held_q' ∧
    held_q'.Sublist held_q ∧ (res = none → after.queue = q_pre) ∧
    (∀ at_, res = some at_ → queue.Queue.take_free slotRoom q_pre = ok (some at_, after.queue))

private theorem take_free_none_eq (hSlots : Keeps slotRoom slotsIn) {q q1 : queue.Queue Slots}
    (htf : queue.Queue.take_free slotRoom q = ok (none, q1)) : q1 = q := by
  obtain ⟨_, _, htf0, hge0, hlt0⟩ := Queue.take_free_spec hSlots q
  obtain ⟨ho_eq, hq_eq⟩ := Library.ok_pair_inj (htf.symm.trans htf0)
  have hge : q.free.val ≥ (slotsIn q.slots).length := by
    by_contra hlt; obtain ⟨hs, _⟩ := hlt0 (by omega); rw [← ho_eq] at hs; cases hs
  exact hq_eq.trans (hge0 hge).2

private theorem make_room_unchanged {s after : router.Router Ports Routes Slots R}
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept} {res : Option Usize}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q)
    (hok : ok (none, s.table, s.queue, s.rule, s.is_lent, s.read_by_net) =
      ok (res, after.table, after.queue, after.rule, after.is_lent, after.read_by_net)) :
    MakeRoomPost slotRoom portsIn slotsIn s after silents held_q res := by
  have h6 := Library.ok_inj hok; simp only [Prod.mk.injEq] at h6; obtain ⟨hres, ht, hq, hru, hl, hrb⟩ := h6
  have hsame : { after with queue := s.queue } = s := by
    cases s; cases after; dsimp only at ht hru hl hrb; rw [ht, hru, hl, hrb]
  exact ⟨s.queue, waiting, free, held_q, hsame ▸ routerDropFrame_refl portsIn slotsIn s,
    hrb ▸ hr, List.Sublist.refl _, fun _ => hq.symm, fun _ h => by rw [← hres] at h; cases h⟩

private theorem make_room_loop_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn) :
    ∀ (k : Nat) (next : Option queue.Place) (s after : router.Router Ports Routes Slots R) (busiest : rules.Origin) (steps : Usize) (v : View R) (pre suf free : List Nat) (silents : Nat → Prop) (res : Option Usize),
      suf.length = k → QueueViewRel slotsIn s.queue s.read_by_net (pre ++ suf) free silents v.held → WalkCursor (slotsIn s.queue.slots) pre suf next →
      router.Router.make_room_loop portRoom routeRoom slotRoom rule dev next s.table s.queue s.rule s.is_lent s.read_by_net busiest steps = ok (res, after.table, after.queue, after.rule, after.is_lent, after.read_by_net) →
      MakeRoomPost slotRoom portsIn slotsIn s after silents v.held res := by
  intro k; induction k with
  | zero =>
    intro next s after _ _ _ pre suf free silents res hk hr hw hrun
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hk; subst hsuf; have hnext : next = none := walkCursor_suf_nil hw; subst hnext
    rw [router.Router.make_room_loop.eq_def] at hrun; exact make_room_unchanged slotRoom hr hrun
  | succ k ih =>
    intro next s after busiest steps v pre suf free silents res hk hr hw hrun
    cases suf with
    | nil => cases hk
    | cons a suf' =>
      obtain ⟨place, hnext⟩ : ∃ p, next = some p := by cases hw <;> exact ⟨_, rfl⟩
      subst hnext; obtain ⟨rfl, _⟩ := walkCursor_placeIn hw; rw [router.Router.make_room_loop.eq_def] at hrun; dsimp only at hrun
      obtain ⟨n, hlenQ, _⟩ := Queue.len_spec hSlots s.queue; rw [hlenQ, bind_ok] at hrun
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt] at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨b1, _, h2⟩ := Library.bind_ok_inv h1
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h2; obtain ⟨⟨next_d, s_drop⟩, hdrop, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
          obtain ⟨⟨o1, q1⟩, htf, hok⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at hok
          have h6 := Library.ok_inj hok; simp only [Prod.mk.injEq] at h6; obtain ⟨hres, ht, hq1, hru, hl, hrb⟩ := h6
          have hdrop' : router.Router.drop_for portRoom routeRoom slotRoom rule dev s place .Full = ok (next_d, s_drop) := by
            have hs_eta : ({ table := s.table, queue := s.queue, rule := s.rule, is_lent := s.is_lent, read_by_net := s.read_by_net } : router.Router Ports Routes Slots R) = s := by cases s; rfl
            rw [hs_eta] at hdrop; exact hdrop
          obtain ⟨hf, held1, hr1, _, hsub1, _⟩ := drop_for_rel portRoom routeRoom slotRoom hPorts hSlots rule dev s v hr hw .Full hdrop'
          have hs_eq : { after with queue := s_drop.queue } = s_drop := by cases after; cases s_drop; dsimp only at ht hru hl hrb; rw [ht, hru, hl, hrb]
          exact ⟨s_drop.queue, pre ++ suf', place.at.val :: free, held1, hs_eq ▸ hf, hrb ▸ hr1, hsub1,
            fun hnone => hq1.symm.trans (take_free_none_eq slotRoom hSlots (by rw [hres, hnone] at htf; exact htf)),
            fun at_ hsome => by rw [hq1, hres, hsome] at htf; exact htf⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h2; obtain ⟨next2, haft, hwc2⟩ := walkCursor_after hSlots s.queue s.read_by_net hr.valid hw
          obtain ⟨steps1, hsteps1, _⟩ := Loop.loopIndex_next steps n hlt; rw [haft, bind_ok, hsteps1, bind_ok] at h2
          exact ih next2 s after busiest steps1 v (pre ++ [place.at.val]) suf' free silents res
            (by simpa only [List.length_cons, Nat.succ.injEq] using hk) (by simpa only [List.append_assoc, List.singleton_append] using hr) hwc2 h2
      · rw [ite_eq_right hlt] at hrun; exact make_room_unchanged slotRoom hr hrun

/-- `Router.make_room` drops at most one waiting packet (preserving `RouterDropFrame` and a
sublist of waiting `held`), returning either `none` or a free slot taken from `q_pre`. -/
theorem make_room_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn) (s after : router.Router Ports Routes Slots R) (v : View R) (from_ : rules.Origin)
    {waiting free : List Nat} {silents : Nat → Prop} {held_q : List Kept} {res : Option Usize}
    (hq : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents held_q) (hrun : router.Router.make_room portRoom routeRoom slotRoom rule dev s from_ = ok (res, after)) :
    MakeRoomPost slotRoom portsIn slotsIn s after silents held_q res := by
  unfold router.Router.make_room at hrun; obtain ⟨⟨o, q1⟩, htf, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  cases o with
  | some _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1; have hsame : { { s with queue := q1 } with queue := s.queue } = s := by cases s; rfl
    exact ⟨s.queue, waiting, free, held_q, hsame ▸ routerDropFrame_refl portsIn slotsIn s, hq, List.Sublist.refl _, (fun h => by cases h), fun _ heq => by rw [← Option.some.inj heq]; exact htf⟩
  | none =>
    have hq1_eq : q1 = s.queue := take_free_none_eq slotRoom hSlots htf; subst hq1_eq; obtain ⟨busiest, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨first, hfirst, hwc⟩ := walkCursor_first hSlots s.queue s.read_by_net hq.valid; rw [hfirst, bind_ok] at h2
    obtain ⟨⟨o1, t, q2, r2, b2, rbn2⟩, hloop, hok⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at hok; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    exact make_room_loop_rel portRoom routeRoom slotRoom rule dev hPorts hSlots waiting.length first s { table := t, queue := q2, rule := r2, is_lent := b2, read_by_net := rbn2 } busiest 0#usize { v with held := held_q } [] waiting free silents o1 rfl hq hwc hloop

end PassOps

end RouterProofs.Contained.Top

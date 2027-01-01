import RouterProofs.Top.GluePollTable

/-! # Family-aware and outcome-aware work bounds for `change`, `ask_*`, and `judge`

Proves byte-0 and length preservation (`AtHandMeta`) across `Slot::set_flow`,
`Router::change`, `Router::ask_received`, `Router::ask_routed`, and
`Router::judge`, together with tight family-aware and outcome-aware step bounds
for both `isMade = true` (plain IPv4 `69#u8` and non-IPv4) and `isMade = false`
(IPv4 and non-IPv4, separating `Port`-hop / `Tell` outcomes from `Host`-hop /
`Answer` / `Drop` outcomes). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

set_option autoImplicit false

namespace RouterProofs.Top

section GlueJudge

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (slots : Slots)
  (rule : rules.Rule R)

/-- `at_hand` slot has exact length `len` and first byte `b0`. -/
def AtHandMeta (s : router.Router Ports Routes Slots R) (len : Nat) (b0 : U8) : Prop :=
  ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl →
    sl.len.val = len ∧ sl.octets.val[0]! = b0

theorem slot_octets_meta {sl : memory.Slot MTU} {oct : Slice U8} {len : Nat} {b0 : U8}
    (hlen : sl.len.val = len) (hb0 : sl.octets.val[0]! = b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val)
    (hoct : memory.Slot.impl.octets sl = ok oct) :
    oct.length = len ∧ oct.val[0]! = b0 := by
  obtain ⟨oct', hoct', hv, hl⟩ := Effect.Memory.slot_octets_ok sl (by omega)
  obtain rfl := Library.ok_inj (hoct.symm.trans hoct')
  refine ⟨hl.trans hlen, ?_⟩
  rw [hv, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
    ← List.getElem!_eq_getElem?_getD, hb0]

theorem slot_octets_mut_meta {sl : memory.Slot MTU} {oct : Slice U8}
    {bk : Slice U8 → memory.Slot MTU} {len : Nat} {b0 : U8}
    (hlen : sl.len.val = len) (hb0 : sl.octets.val[0]! = b0)
    (hpos : 0 < len) (_hmtu : len ≤ MTU.val)
    (hmut : memory.Slot.octets_mut sl = ok (oct, bk)) :
    oct.length = len ∧ oct.val[0]! = b0 ∧
    ∀ oct' : Slice U8, oct'.length = len →
      (bk oct').len = sl.len ∧ (bk oct').octets.val[0]! = oct'.val[0]! ∧
      (bk oct').origin = sl.origin ∧ (bk oct').held = sl.held ∧ (bk oct').is_silent = sl.is_silent := by
  unfold memory.Slot.octets_mut at hmut
  obtain ⟨⟨s, abk⟩, ham, heq⟩ := Library.bind_ok_inv hmut
  simp only [Std.uncurry_apply_pair] at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj heq)
  obtain ⟨_, hsv, hsl, habk⟩ := glue_array_index_mut_range_to sl.octets sl.len s abk ham
  refine ⟨hsl.trans hlen, ?_, fun oct' hoct' => ?_⟩
  · rw [hsv, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
      ← List.getElem!_eq_getElem?_getD, hb0]
  · refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    have htake := habk oct' (by omega)
    simp only [List.getElem!_eq_getElem?_getD]
    rw [← List.getElem?_take_of_lt (by omega : 0 < sl.len.val), htake]

private theorem glue_slot_set_flow_step {sl sl1 : memory.Slot MTU} {flow : flows.Flow}
    {res : core.result.Result Unit rules.Refusal} {c len Kflow : Nat} {b0 : U8}
    (hlen : sl.len.val = len) (hb0 : sl.octets.val[0]! = b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hflow : ∀ oct : Slice U8, oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.flows.write oct flow) Kflow)
    (hrun : (Counted.memory.Slot.set_flow sl flow).run = ok ((res, sl1), c)) :
    sl1.len.val = len ∧ sl1.octets.val[0]! = b0 ∧ c ≤ 1 + Counted.memory.Slot.octets_mut.cost + Kflow := by
  unfold Counted.memory.Slot.set_flow at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨oct, bk⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.memory.Slot.octets_mut.bounded sl).run_le h2
  have hmutNat := (Counted.memory.Slot.octets_mut.erase sl (oct, bk)).mpr ⟨c2, h2⟩
  obtain ⟨hol, hob0, hbk⟩ := slot_octets_mut_meta hlen hb0 hpos hmtu hmutNat
  obtain ⟨⟨r1, oct1⟩, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (hflow oct hol hob0).run_le h4
  have hfwNat := (Counted.flows.write.erase oct flow (r1, oct1)).mpr ⟨c4, h4⟩
  obtain ⟨ho1l, ho1b0⟩ := flows_write_len_b0 oct flow r1 oct1 (by omega) hfwNat
  obtain ⟨heq, hc5⟩ := pollRunPureInv h5
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨hl1, hb1, _, _, _⟩ := hbk oct1 (ho1l.trans hol)
  exact ⟨hl1 ▸ hlen, hb1.trans (ho1b0.trans hob0), by omega⟩

private theorem glue_change_step (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {flow : flows.Flow}
    {res : core.result.Result Unit rules.Refusal} {c len Kread Ktold Kflow : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hread : ∀ oct : Slice U8, oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.header.read oct) Kread)
    (htold : ∀ seen, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 → ((∃ a, seen.source = .V4 a) ↔ b0.val / 16 = 4) →
      Bounded (Counted.table.Table.may_be_told portRoom routeRoom s.table seen) Ktold)
    (hflow : ∀ oct : Slice U8, oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.flows.write oct flow) Kflow)
    (hrun : (Counted.router.Router.change portRoom routeRoom slotRoom rule (recording driver) s flow).run =
      ok ((res, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ f, waitingSum slotsIn f s' = waitingSum slotsIn f s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    c ≤ 50 + Kread + Ktold + Kflow := by
  have hfix : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.memory.Slot.impl.octets.cost +
      Counted.queue.Queue.at_hand_mut.cost + (1 + Counted.memory.Slot.octets_mut.cost) ≤ 50 := by
    cost_norm; omega
  unfold Counted.router.Router.change at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  have hahNat := (Counted.queue.Queue.impl.at_hand.erase slotRoom s.queue sl).mpr ⟨c2, h2⟩
  obtain ⟨hslL, hslB0⟩ := hmeta sl hahNat
  obtain ⟨oct, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (Counted.memory.Slot.impl.octets.bounded sl).run_le h4
  have hoctNat := (Counted.memory.Slot.impl.octets.erase sl oct).mpr ⟨c4, h4⟩
  obtain ⟨hol, hob0⟩ := slot_octets_meta hslL hslB0 hpos hmtu hoctNat
  obtain ⟨o, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have hc6 := (hread oct hol hob0).run_le h6
  have hrNat := (Counted.header.read.erase oct o).mpr ⟨c6, h6⟩
  obtain ⟨_, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
  have hc8 : c8 ≤ Ktold := by
    cases o with
    | none => have := (pollRunPureInv h8).2; omega
    | some seen =>
      obtain ⟨o0, ho0, hspec0⟩ := header_read_total oct
      obtain ⟨hvs, hle, _, hsb0, hv4iff, _⟩ := hspec0 seen (Library.ok_inj (ho0.symm.trans hrNat))
      exact (htold seen hvs (hle.trans (le_of_eq hol)) (hsb0.trans hob0) (hob0 ▸ hv4iff)).run_le h8
  obtain ⟨⟨slot, back⟩, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
  have hc10 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue).run_le h10
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (slot, back)).mpr ⟨c10, h10⟩
  have hslotEq : slot = sl := by
    have h1' := Queue.at_hand_spec hSlots s.queue hv.at_hand_lt
    obtain ⟨_, h2', _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
    exact ((Library.ok_pair_inj (hmutNat.symm.trans h2')).1).trans (Library.ok_inj (h1'.symm.trans hahNat))
  obtain ⟨⟨r1, sl2⟩, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
  obtain ⟨hl2, hb2, hc12⟩ := glue_slot_set_flow_step (hslotEq ▸ hslL) (hslotEq ▸ hslB0)
    hpos hmtu hmax hflow h12
  obtain ⟨heq, hc13⟩ := pollRunPureInv h13
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨back0, hmut0, hback0⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hmut0)
  obtain ⟨hset, hv'⟩ := hback0 sl2
  have hmeta' : AtHandMeta slotRoom { s with queue := back sl2 } len b0 := by
    intro sl' hsl'
    have h1' := Queue.at_hand_spec hSlots (back sl2) hv'.at_hand_lt
    obtain rfl := Library.ok_inj (hsl'.symm.trans h1')
    obtain ⟨bM, hbM, hspecM⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
    obtain ⟨_, hbackEq⟩ := Library.ok_pair_inj (hmutNat.symm.trans hbM)
    have hget : (slotsIn (back sl2).slots)[(back sl2).at_hand.val]'hv'.at_hand_lt = sl2 := by
      have hahEq : (back sl2).at_hand = s.queue.at_hand := by
        rw [hbackEq]; exact (hspecM sl2).2.2.2.2
      simp only [hahEq, hset]
      exact List.getElem_set_self (by rw [List.length_set]; exact hv.at_hand_lt)
    rw [hget]; exact ⟨hl2, hb2⟩
  exact ⟨rfl, rfl, rfl, by rw [hset, List.length_set], hv',
    fun f => waitingSum_at_hand_mut hSlots f hv hmutNat sl2, hmeta', by omega⟩

private theorem glue_ask_received_step (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {res : core.result.Result Unit rules.Refusal}
    {c len Kread Ktold Kflow : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hread : ∀ oct : Slice U8, oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.header.read oct) Kread)
    (htold : ∀ seen, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 → ((∃ a, seen.source = .V4 a) ↔ b0.val / 16 = 4) →
      Bounded (Counted.table.Table.may_be_told portRoom routeRoom s.table seen) Ktold)
    (hflow : ∀ flow (oct : Slice U8), oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.flows.write oct flow) Kflow)
    (hrun : (Counted.router.Router.ask_received portRoom routeRoom slotRoom rule (recording driver) s).run =
      ok ((res, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ f, waitingSum slotsIn f s' = waitingSum slotsIn f s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    c ≤ 80 + Kread + Ktold + Kflow := by
  have hfix : 2 + Counted.queue.Queue.impl.at_hand.cost + Counted.view.Packet.of.cost +
      Counted.view.Packet.impl.changed.cost ≤ 30 := by cost_norm; omega
  unfold Counted.router.Router.ask_received at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨pkt, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (Counted.view.Packet.of.bounded sl).run_le h4
  obtain ⟨⟨_, t1, pkt1⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have hc6 := (pollRunStorageInv h6).2
  obtain ⟨cf, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
  have hc8 := (pollRunLiftInv h8).2
  cases cf with
  | Break _ =>
    obtain ⟨_, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (pollRunLiftInv h10).2
    obtain ⟨heq, hc11⟩ := pollRunPureInv h11
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    exact ⟨rfl, rfl, rfl, rfl, hv, fun f => waitingSum_rule_eq slotsIn f s t1, hmeta, by omega⟩
  | Continue _ =>
    obtain ⟨o, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (Counted.view.Packet.impl.changed.bounded pkt1).run_le h10
    cases o with
    | none =>
      obtain ⟨heq, hc11⟩ := pollRunPureInv h11
      obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, rfl, rfl, rfl, hv, fun f => waitingSum_rule_eq slotsIn f s t1, hmeta, by omega⟩
    | some flow =>
      obtain ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', hc11⟩ :=
        glue_change_step driver portRoom routeRoom slotRoom slotsIn rule hSlots
          (s := { s with rule := t1 }) hv hmeta hpos hmtu hmax hread htold (hflow flow) h11
      exact ⟨ht, hl, hrbn, hslen, hv', fun f => (hws f).trans (waitingSum_rule_eq slotsIn f s t1), hmeta', by omega⟩

private theorem glue_ask_routed_step (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {hop hop' : rules.Hop}
    {res : core.result.Result Unit rules.Refusal}
    {c len Kread Ktold Kflow : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hread : ∀ oct : Slice U8, oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.header.read oct) Kread)
    (htold : ∀ seen, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 → ((∃ a, seen.source = .V4 a) ↔ b0.val / 16 = 4) →
      Bounded (Counted.table.Table.may_be_told portRoom routeRoom s.table seen) Ktold)
    (hflow : ∀ flow (oct : Slice U8), oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.flows.write oct flow) Kflow)
    (hrun : (Counted.router.Router.ask_routed portRoom routeRoom slotRoom rule (recording driver) s hop).run =
      ok ((res, s', hop'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ f, waitingSum slotsIn f s' = waitingSum slotsIn f s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    c ≤ 80 + Kread + Ktold + Kflow := by
  have hfix : 2 + Counted.queue.Queue.impl.at_hand.cost + Counted.view.Packet.of.cost +
      Counted.view.Packet.impl.changed.cost ≤ 30 := by cost_norm; omega
  unfold Counted.router.Router.ask_routed at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨pkt, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (Counted.view.Packet.of.bounded sl).run_le h4
  obtain ⟨⟨_, t1, pkt1, _⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have hc6 := (pollRunStorageInv h6).2
  obtain ⟨cf, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
  have hc8 := (pollRunLiftInv h8).2
  cases cf with
  | Break _ =>
    obtain ⟨_, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (pollRunLiftInv h10).2
    obtain ⟨heq, hc11⟩ := pollRunPureInv h11
    obtain ⟨_, heq2⟩ := Prod.mk.inj heq
    obtain ⟨rfl, _⟩ := Prod.mk.inj heq2
    exact ⟨rfl, rfl, rfl, rfl, hv, fun f => waitingSum_rule_eq slotsIn f s t1, hmeta, by omega⟩
  | Continue _ =>
    obtain ⟨o, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (Counted.view.Packet.impl.changed.bounded pkt1).run_le h10
    cases o with
    | none =>
      obtain ⟨heq, hc11⟩ := pollRunPureInv h11
      obtain ⟨_, heq2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, _⟩ := Prod.mk.inj heq2
      exact ⟨rfl, rfl, rfl, rfl, hv, fun f => waitingSum_rule_eq slotsIn f s t1, hmeta, by omega⟩
    | some flow =>
      obtain ⟨⟨_, s2⟩, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
      obtain ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', hc12⟩ :=
        glue_change_step driver portRoom routeRoom slotRoom slotsIn rule hSlots
          (s := { s with rule := t1 }) hv hmeta hpos hmtu hmax hread htold (hflow flow) h12
      obtain ⟨heq, hc13⟩ := pollRunPureInv h13
      obtain ⟨_, heq2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, _⟩ := Prod.mk.inj heq2
      exact ⟨ht, hl, hrbn, hslen, hv', fun f => (hws f).trans (waitingSum_rule_eq slotsIn f s t1), hmeta', by omega⟩

private theorem settle_host_not_tell_or_port {t : table.Table Ports Routes}
    {from_ : rules.Origin} {isMade : Bool} {seen : header.Seen} {found : table.Found} {f : table.Fate}
    (hs : table.Table.settle portRoom routeRoom t from_ isMade seen found .Host = ok f) :
    (∀ e r, f ≠ .Tell e r) ∧ (∀ held p a, f = .Pass held → held.hop ≠ .Port p a) := by
  unfold table.Table.settle at hs
  obtain ⟨ow, hwhy, hs1⟩ := Library.bind_ok_inv hs
  cases ow with
  | none =>
    obtain rfl := Library.ok_inj hs1
    exact ⟨(fun _ _ hc => by cases hc), (fun _ _ _ heq hhp => by cases heq; cases hhp)⟩
  | some wf =>
    obtain rfl := Library.ok_inj hs1
    rcases Table.why_not_for_host_says hwhy with h | ⟨_, h⟩ | ⟨_, h, _⟩
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ _ heq => by cases heq)⟩
    · obtain rfl := Option.some.inj h
      exact ⟨(fun _ _ hc => by cases hc), (fun _ _ _ heq => by cases heq)⟩

private theorem glue_judge_step_aux (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {isMade : Bool} {f : table.Fate}
    {c len Kread Ktold Kflow Kfind KsetPort KsetHost : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hread : ∀ oct : Slice U8, oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.header.read oct) Kread)
    (htold : ∀ seen, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 → ((∃ a, seen.source = .V4 a) ↔ b0.val / 16 = 4) →
      Bounded (Counted.table.Table.may_be_told portRoom routeRoom s.table seen) Ktold)
    (hflow : ∀ flow (oct : Slice U8), oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.flows.write oct flow) Kflow)
    (hfind : ∀ orig seen, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 → ((∃ a, seen.source = .V4 a) ↔ b0.val / 16 = 4) →
      Bounded (Counted.table.Table.find portRoom routeRoom s.table orig isMade seen) Kfind)
    (hsetPort : ∀ orig seen found p a, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 → ((∃ a4, seen.source = .V4 a4) ↔ b0.val / 16 = 4) →
      Bounded (Counted.table.Table.settle portRoom routeRoom s.table orig isMade seen found (.Port p a)) KsetPort)
    (hsetHost : ∀ orig seen found, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 → ((∃ a4, seen.source = .V4 a4) ↔ b0.val / 16 = 4) →
      Bounded (Counted.table.Table.settle portRoom routeRoom s.table orig isMade seen found .Host) KsetHost)
    (hrun : (Counted.router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s isMade).run =
      ok ((f, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ g, waitingSum slotsIn g s' = waitingSum slotsIn g s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    (∀ held, f = .Pass held → 20 ≤ len) ∧
    (∀ me, f = .Answer me → (b0.val / 16 = 4 → ∃ a4, me = .V4 a4) ∧ (b0.val / 16 ≠ 4 → ∃ a6, me = .V6 a6)) ∧
    c ≤ 220 + 4 * Kread + 2 * Ktold + 2 * Kflow + Kfind +
      (match f with
        | .Tell _ _ => KsetPort
        | .Pass held => match held.hop with | .Port _ _ => KsetPort | .Host => max KsetPort KsetHost
        | .Answer _ | .Drop _ => max KsetPort KsetHost) := by
  have hfix : 1 + 3 * Counted.queue.Queue.impl.at_hand.cost + 2 * Counted.memory.Slot.impl.octets.cost +
      Counted.router.refused.cost ≤ 60 := by cost_norm; omega
  have hrefNotPA : ∀ ref f0 c', (Counted.router.refused ref).run = ok (f0, c') →
      (∀ held, f0 ≠ .Pass held) ∧ (∀ me, f0 ≠ .Answer me) := by
    intro ref f0 c' hr
    have hnat := (Counted.router.refused.erase ref f0).mpr ⟨c', hr⟩
    unfold router.refused at hnat
    cases ref <;> (obtain rfl := Library.ok_inj hnat; exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩)
  unfold Counted.router.Router.judge at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨⟨r1, s1⟩, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  obtain ⟨ht1, hl1, hrbn1, hslen1, hv1, hws1, hmeta1, hc4⟩ :=
    glue_ask_received_step driver portRoom routeRoom slotRoom slotsIn rule hSlots
      hv hmeta hpos hmtu hmax hread htold hflow h4
  cases r1 with
  | Err ref =>
    obtain ⟨f0, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hc6 := (Counted.router.refused.bounded ref).run_le h6
    obtain ⟨heq, hc7⟩ := pollRunPureInv h7
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hnp := hrefNotPA ref _ c6 h6
    exact ⟨ht1, hl1, hrbn1, hslen1, hv1, hws1, hmeta1,
      fun held h => absurd h (hnp.1 held), fun me hme => absurd hme (hnp.2 me),
      by cases f with | Pass held => cases held.hop <;> omega | _ => omega⟩
  | Ok _ =>
    obtain ⟨sl1, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hc6 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s1.queue).run_le h6
    have hah1 := (Counted.queue.Queue.impl.at_hand.erase slotRoom s1.queue sl1).mpr ⟨c6, h6⟩
    obtain ⟨hsl1L, hsl1B0⟩ := hmeta1 sl1 hah1
    obtain ⟨oct1, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
    have hc8 := (Counted.memory.Slot.impl.octets.bounded sl1).run_le h8
    have hoct1 := (Counted.memory.Slot.impl.octets.erase sl1 oct1).mpr ⟨c8, h8⟩
    obtain ⟨ho1l, ho1b0⟩ := slot_octets_meta hsl1L hsl1B0 hpos hmtu hoct1
    obtain ⟨o1, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (hread oct1 ho1l ho1b0).run_le h10
    have hr1Nat := (Counted.header.read.erase oct1 o1).mpr ⟨c10, h10⟩
    cases o1 with
    | none =>
      obtain ⟨heq, hc11⟩ := pollRunPureInv h11
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨ht1, hl1, hrbn1, hslen1, hv1, hws1, hmeta1, (fun _ h => by cases h), (fun _ h => by cases h), by omega⟩
    | some seen1 =>
      obtain ⟨o10, ho10, hsp10⟩ := header_read_total oct1
      obtain ⟨hvs1, hle1, _, hsb01, hv4iff1, _⟩ := hsp10 seen1 (Library.ok_inj (ho10.symm.trans hr1Nat))
      obtain ⟨r2, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
      have hc12 := (ht1.symm ▸ hfind sl.origin seen1 hvs1 (hle1.trans (le_of_eq ho1l)) (hsb01.trans ho1b0) (ho1b0 ▸ hv4iff1)).run_le h12
      cases r2 with
      | Err fate =>
        obtain ⟨heq, hc13⟩ := pollRunPureInv h13
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hfNat := (Counted.table.Table.find.erase portRoom routeRoom s'.table sl.origin isMade seen1 (.Err f)).mpr ⟨c12, h12⟩
        have hnp := glue_find_err_not_pass_ans portRoom routeRoom hfNat
        exact ⟨ht1, hl1, hrbn1, hslen1, hv1, hws1, hmeta1,
          fun held h => absurd h (hnp.1 held), fun me hme => absurd hme (hnp.2 me),
          by cases f with | Pass held => cases held.hop <;> omega | _ => omega⟩
      | Ok found =>
        obtain ⟨⟨r3, s2, hop⟩, c14, c15, h14, h15, rfl⟩ := _root_.Counted.run_bind_inv_explicit h13
        obtain ⟨ht2, hl2, hrbn2, hslen2, hv2, hws2, hmeta2, hc14⟩ :=
          glue_ask_routed_step driver portRoom routeRoom slotRoom slotsIn rule hSlots
            hv1 hmeta1 hpos hmtu hmax hread (fun x h1 h2 h3 h4 => ht1.symm ▸ htold x h1 h2 h3 h4) hflow h14
        cases r3 with
        | Err ref =>
          obtain ⟨f0, c16, c17, h16, h17, rfl⟩ := _root_.Counted.run_bind_inv_explicit h15
          have hc16 := (Counted.router.refused.bounded ref).run_le h16
          obtain ⟨heq, hc17⟩ := pollRunPureInv h17
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hnp := hrefNotPA ref _ c16 h16
          exact ⟨ht2.trans ht1, hl2.trans hl1, hrbn2.trans hrbn1, hslen2.trans hslen1, hv2,
            fun g => (hws2 g).trans (hws1 g), hmeta2,
            fun held h => absurd h (hnp.1 held), fun me hme => absurd hme (hnp.2 me),
            by cases f with | Pass held => cases held.hop <;> omega | _ => omega⟩
        | Ok _ =>
          obtain ⟨sl2, c16, c17, h16, h17, rfl⟩ := _root_.Counted.run_bind_inv_explicit h15
          have hc16 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s2.queue).run_le h16
          have hah2 := (Counted.queue.Queue.impl.at_hand.erase slotRoom s2.queue sl2).mpr ⟨c16, h16⟩
          obtain ⟨hsl2L, hsl2B0⟩ := hmeta2 sl2 hah2
          obtain ⟨oct2, c18, c19, h18, h19, rfl⟩ := _root_.Counted.run_bind_inv_explicit h17
          have hc18 := (Counted.memory.Slot.impl.octets.bounded sl2).run_le h18
          have hoct2 := (Counted.memory.Slot.impl.octets.erase sl2 oct2).mpr ⟨c18, h18⟩
          obtain ⟨ho2l, ho2b0⟩ := slot_octets_meta hsl2L hsl2B0 hpos hmtu hoct2
          obtain ⟨o2, c20, c21, h20, h21, rfl⟩ := _root_.Counted.run_bind_inv_explicit h19
          have hc20 := (hread oct2 ho2l ho2b0).run_le h20
          have hr2Nat := (Counted.header.read.erase oct2 o2).mpr ⟨c20, h20⟩
          cases o2 with
          | none =>
            obtain ⟨heq, hc21⟩ := pollRunPureInv h21
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨ht2.trans ht1, hl2.trans hl1, hrbn2.trans hrbn1, hslen2.trans hslen1, hv2,
              fun g => (hws2 g).trans (hws1 g), hmeta2, (fun _ h => by cases h), (fun _ h => by cases h), by omega⟩
          | some seen2 =>
            obtain ⟨o20, ho20, hsp20⟩ := header_read_total oct2
            obtain ⟨hvs2, hle2, _, hsb02, hv4iff2, _⟩ := hsp20 seen2 (Library.ok_inj (ho20.symm.trans hr2Nat))
            have h20len : 20 ≤ len := by have := Effect.Header.validSeen_len_ge20 hvs2; omega
            obtain ⟨f0, c22, c23, h22, h23, rfl⟩ := _root_.Counted.run_bind_inv_explicit h21
            obtain ⟨heq, hc23⟩ := pollRunPureInv h23
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have htabEq : s'.table = s.table := ht2.trans ht1
            have hansFam : ∀ me, f = .Answer me →
                (b0.val / 16 = 4 → ∃ a4, me = .V4 a4) ∧ (b0.val / 16 ≠ 4 → ∃ a6, me = .V6 a6) := by
              intro me hme
              have hsn := (Counted.table.Table.settle.erase portRoom routeRoom s'.table sl.origin
                isMade seen2 found hop f).mpr ⟨c22, h22⟩
              have hsf := glue_settle_answer_family portRoom routeRoom hvs2 (hme ▸ hsn)
              refine ⟨fun h4 => ?_, fun hne4 => ?_⟩
              · obtain ⟨a4, ha4⟩ := hv4iff2.mpr (by rw [ho2b0]; exact h4)
                rcases hsf with ⟨x, _, hx, _⟩ | ⟨_, y, _, hy⟩
                · exact ⟨x, hx⟩
                · rw [ha4] at hy; cases hy
              · rcases hsf with ⟨x, y, _, hy⟩ | ⟨x, _, hx, _⟩
                · exact absurd (ho2b0 ▸ hv4iff2.mp ⟨y, hy⟩) hne4
                · exact ⟨x, hx⟩
            refine ⟨htabEq, hl2.trans hl1, hrbn2.trans hrbn1, hslen2.trans hslen1, hv2,
              fun g => (hws2 g).trans (hws1 g), hmeta2, fun _ _ => h20len, hansFam, ?_⟩
            cases hop with
            | Port p a =>
              have hle := (htabEq.symm ▸ hsetPort sl.origin seen2 found p a hvs2
                (hle2.trans (le_of_eq ho2l)) (hsb02.trans ho2b0) (ho2b0 ▸ hv4iff2)).run_le h22
              cases f with
              | Tell _ _ | Answer _ | Drop _ => dsimp only; omega
              | Pass held => cases hhp : held.hop <;> simp only [hhp] <;> omega
            | Host =>
              have hle := (htabEq.symm ▸ hsetHost sl.origin seen2 found hvs2
                (hle2.trans (le_of_eq ho2l)) (hsb02.trans ho2b0) (ho2b0 ▸ hv4iff2)).run_le h22
              have hnat := (Counted.table.Table.settle.erase portRoom routeRoom s'.table sl.origin
                isMade seen2 found .Host f).mpr ⟨c22, h22⟩
              obtain ⟨hnt, hnp⟩ := settle_host_not_tell_or_port portRoom routeRoom hnat
              cases f with
              | Tell e r => exact absurd rfl (hnt e r)
              | Answer _ | Drop _ => dsimp only; omega
              | Pass held =>
                cases hhp : held.hop with
                | Host => simp only [hhp]; omega
                | Port p a => exact absurd hhp (hnp held p a rfl)

/-- Unified parametric step bound and state preservation for `Router::judge`,
separating `Port`-hop settle cost `KsetPort` from `Host`-hop settle cost `KsetHost`. -/
theorem glue_judge_step (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {isMade : Bool} {f : table.Fate}
    {c len Kread Ktold Kflow Kfind KsetPort KsetHost : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hread : ∀ oct : Slice U8, oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.header.read oct) Kread)
    (htold : ∀ seen, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 →
      Bounded (Counted.table.Table.may_be_told portRoom routeRoom s.table seen) Ktold)
    (hflow : ∀ flow (oct : Slice U8), oct.length = len → oct.val[0]! = b0 →
      Bounded (Counted.flows.write oct flow) Kflow)
    (hfind : ∀ orig seen, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 →
      Bounded (Counted.table.Table.find portRoom routeRoom s.table orig isMade seen) Kfind)
    (hsetPort : ∀ orig seen found p a, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 →
      Bounded (Counted.table.Table.settle portRoom routeRoom s.table orig isMade seen found (.Port p a)) KsetPort)
    (hsetHost : ∀ orig seen found, Effect.Header.ValidSeen seen → seen.octets.length ≤ len →
      seen.octets.val[0]! = b0 →
      Bounded (Counted.table.Table.settle portRoom routeRoom s.table orig isMade seen found .Host) KsetHost)
    (hrun : (Counted.router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s isMade).run =
      ok ((f, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ g, waitingSum slotsIn g s' = waitingSum slotsIn g s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    (∀ held, f = .Pass held → 20 ≤ len) ∧
    (∀ me, f = .Answer me → (b0.val / 16 = 4 → ∃ a4, me = .V4 a4) ∧ (b0.val / 16 ≠ 4 → ∃ a6, me = .V6 a6)) ∧
    c ≤ 220 + 4 * Kread + 2 * Ktold + 2 * Kflow + Kfind +
      (match f with
        | .Tell _ _ => KsetPort
        | .Pass held => match held.hop with | .Port _ _ => KsetPort | .Host => max KsetPort KsetHost
        | .Answer _ | .Drop _ => max KsetPort KsetHost) :=
  glue_judge_step_aux driver portRoom routeRoom slotRoom slotsIn rule hSlots hv hmeta hpos hmtu hmax
    hread (fun seen h1 h2 h3 _ => htold seen h1 h2 h3) hflow
    (fun orig seen h1 h2 h3 _ => hfind orig seen h1 h2 h3)
    (fun orig seen found p a h1 h2 h3 _ => hsetPort orig seen found p a h1 h2 h3)
    (fun orig seen found h1 h2 h3 _ => hsetHost orig seen found h1 h2 h3) hrun

private theorem validSeen_dst_v4 {seen : header.Seen} {a4 : Array U8 4#usize}
    (hvs : Effect.Header.ValidSeen seen) (hsrc : seen.source = .V4 a4) :
    ∃ d4, seen.destination = .V4 d4 := by
  rcases hvs with ⟨_, d4, _, hdst, _⟩ | ⟨_, _, hs6, _⟩
  · exact ⟨d4, hdst⟩
  · rw [hsrc] at hs6; cases hs6

theorem glue_judge_made_plainV4_step (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {f : table.Fate} {c len : Nat}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hmeta : AtHandMeta slotRoom s len 69#u8)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hrun : (Counted.router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s true).run =
      ok ((f, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ g, waitingSum slotsIn g s' = waitingSum slotsIn g s) ∧
    AtHandMeta slotRoom s' len 69#u8 ∧
    c ≤ 5770 + 2 * len + 484 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
  have hb4 : (69#u8 : U8).val / 16 = 4 := by decide
  obtain ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', _, _, hc⟩ :=
    glue_judge_step_aux driver portRoom routeRoom slotRoom slotsIn rule hSlots
      (Kflow := len + 2100) hv hmeta hpos hmtu hmax
      (fun oct _ hob0 => header_read_plain_v4_work oct (Or.inr hob0))
      (fun seen _ _ _ hv4iff => by
        obtain ⟨a4, ha4⟩ := hv4iff.mpr hb4
        exact glue_table_may_be_told_v4_work portRoom routeRoom portsIn hPorts s.table seen a4 ha4)
      (fun flow oct hol hob0 => (flows_write_v4_work oct flow (Or.inr (by rw [hob0]; exact hb4))).mono (by omega))
      (fun orig seen hvs _ _ hv4iff => by
        obtain ⟨a4, ha4⟩ := hv4iff.mpr hb4
        obtain ⟨d4, hd4⟩ := validSeen_dst_v4 hvs ha4
        exact glue_table_find_made_v4_work portRoom routeRoom portsIn routesIn hPorts hRoutes s.table orig seen hidx d4 hd4)
      (fun orig seen found p a _ _ _ _ => glue_table_settle_made_work portRoom routeRoom portsIn hPorts s.table orig seen found (.Port p a))
      (fun orig seen found _ _ _ _ => glue_table_settle_made_work portRoom routeRoom portsIn hPorts s.table orig seen found .Host)
      hrun
  exact ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', by
    cases f with
    | Tell _ _ | Answer _ | Drop _ => dsimp only at hc; omega
    | Pass held => cases hhp : held.hop <;> simp only [hhp] at hc <;> omega⟩

theorem glue_judge_made_anyV4_step (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {f : table.Fate} {c len : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hmeta : AtHandMeta slotRoom s len b0) (hv4 : b0.val / 16 = 4)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hrun : (Counted.router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s true).run =
      ok ((f, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ g, waitingSum slotsIn g s' = waitingSum slotsIn g s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    c ≤ 32570 + 2 * len + 484 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
  obtain ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', _, _, hc⟩ :=
    glue_judge_step_aux driver portRoom routeRoom slotRoom slotsIn rule hSlots
      (Kflow := len + 2100) hv hmeta hpos hmtu hmax
      (fun oct _ _ => header_read_tight_work oct)
      (fun seen _ _ _ hv4iff => by
        obtain ⟨a4, ha4⟩ := hv4iff.mpr hv4
        exact glue_table_may_be_told_v4_work portRoom routeRoom portsIn hPorts s.table seen a4 ha4)
      (fun flow oct hol hob0 => (flows_write_v4_work oct flow (Or.inr (by rw [hob0]; exact hv4))).mono (by omega))
      (fun orig seen hvs _ _ hv4iff => by
        obtain ⟨a4, ha4⟩ := hv4iff.mpr hv4
        obtain ⟨d4, hd4⟩ := validSeen_dst_v4 hvs ha4
        exact glue_table_find_made_v4_work portRoom routeRoom portsIn routesIn hPorts hRoutes s.table orig seen hidx d4 hd4)
      (fun orig seen found p a _ _ _ _ => glue_table_settle_made_work portRoom routeRoom portsIn hPorts s.table orig seen found (.Port p a))
      (fun orig seen found _ _ _ _ => glue_table_settle_made_work portRoom routeRoom portsIn hPorts s.table orig seen found .Host)
      hrun
  exact ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', by
    cases f with
    | Tell _ _ | Answer _ | Drop _ => dsimp only at hc; omega
    | Pass held => cases hhp : held.hop <;> simp only [hhp] at hc <;> omega⟩

theorem glue_judge_made_non4_step (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {f : table.Fate} {c len : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hmeta : AtHandMeta slotRoom s len b0) (hne4 : b0.val / 16 ≠ 4)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hrun : (Counted.router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s true).run =
      ok ((f, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ g, waitingSum slotsIn g s' = waitingSum slotsIn g s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    c ≤ 7828 + 28 * len + 484 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
  obtain ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', _, _, hc⟩ :=
    glue_judge_step_aux driver portRoom routeRoom slotRoom slotsIn rule hSlots
      (Ktold := 140 + 2 * len + 92 * (portsIn s.table.ports).length)
      (Kflow := 12 * len + 2500) hv hmeta hpos hmtu hmax
      (fun oct _ hob0 => header_read_non4_work oct (Or.inr (hob0 ▸ hne4)))
      (fun seen _ hle _ _ => (glue_table_may_be_told_any_work portRoom routeRoom portsIn hPorts s.table seen).mono (by omega))
      (fun flow oct hol _ => (Counted.flows.write.work oct flow).mono (by omega))
      (fun orig seen _ _ _ _ => glue_table_find_made_work portRoom routeRoom portsIn routesIn hPorts hRoutes s.table orig seen hidx)
      (fun orig seen found p a _ _ _ _ => glue_table_settle_made_work portRoom routeRoom portsIn hPorts s.table orig seen found (.Port p a))
      (fun orig seen found _ _ _ _ => glue_table_settle_made_work portRoom routeRoom portsIn hPorts s.table orig seen found .Host)
      hrun
  exact ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', by
    cases f with
    | Tell _ _ | Answer _ | Drop _ => dsimp only at hc; omega
    | Pass held => cases hhp : held.hop <;> simp only [hhp] at hc <;> omega⟩

theorem glue_judge_v4_step (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {f : table.Fate} {c len : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hmeta : AtHandMeta slotRoom s len b0) (hv4 : b0.val / 16 = 4)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hrun : (Counted.router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s false).run =
      ok ((f, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ g, waitingSum slotsIn g s' = waitingSum slotsIn g s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    (∀ held, f = .Pass held → 20 ≤ len) ∧
    (∀ me, f = .Answer me → ∃ a4, me = .V4 a4) ∧
    c ≤ match f with
      | .Tell _ _ =>
        34840 + 2 * len + 1463 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
      | .Pass held =>
        match held.hop with
        | .Port _ _ =>
          34840 + 2 * len + 1463 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
        | .Host =>
          35210 + 3 * len + 1677 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
      | .Answer _ | .Drop _ =>
        35210 + 3 * len + 1677 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
  obtain ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', hp20, hans, hc⟩ :=
    glue_judge_step_aux driver portRoom routeRoom slotRoom slotsIn rule hSlots
      (Kflow := len + 2100)
      (Kfind := 2620 + 1233 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length)
      (KsetHost := 450 + len + 260 * (portsIn s.table.ports).length) hv hmeta hpos hmtu hmax
      (fun oct _ _ => header_read_tight_work oct)
      (fun seen _ _ _ hv4iff => by
        obtain ⟨a4, ha4⟩ := hv4iff.mpr hv4
        exact glue_table_may_be_told_v4_work portRoom routeRoom portsIn hPorts s.table seen a4 ha4)
      (fun flow oct hol hob0 => (flows_write_v4_work oct flow (Or.inr (by rw [hob0]; exact hv4))).mono (by omega))
      (fun orig seen hvs _ _ hv4iff => by
        obtain ⟨a4, ha4⟩ := hv4iff.mpr hv4
        obtain ⟨d4, hd4⟩ := validSeen_dst_v4 hvs ha4
        exact (glue_table_find_v4_work portRoom routeRoom portsIn routesIn hPorts hRoutes s.table orig seen hvs hidx d4 hd4).mono (by
          split <;> omega))
      (fun orig seen found p a _ _ _ _ => glue_table_settle_port_work portRoom routeRoom portsIn hPorts s.table orig false seen found p a)
      (fun orig seen found _ hle _ hv4iff => by
        obtain ⟨a4, ha4⟩ := hv4iff.mpr hv4
        exact (glue_table_settle_v4_work portRoom routeRoom portsIn hPorts s.table orig seen found .Host a4 ha4).mono (by omega))
      hrun
  exact ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', hp20, fun me hme => (hans me hme).1 hv4, by
    cases f with
    | Tell _ _ | Answer _ | Drop _ => dsimp only at hc ⊢; omega
    | Pass held => cases hhp : held.hop <;> simp only [hhp] at hc ⊢ <;> omega⟩

theorem glue_judge_non4_step (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {f : table.Fate} {c len : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hmeta : AtHandMeta slotRoom s len b0) (hne4 : b0.val / 16 ≠ 4)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hrun : (Counted.router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s false).run =
      ok ((f, s'), c)) :
    s'.table = s.table ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length ∧
    Queue.Valid slotsIn s'.queue s'.read_by_net w fr ∧
    (∀ g, waitingSum slotsIn g s' = waitingSum slotsIn g s) ∧
    AtHandMeta slotRoom s' len b0 ∧
    (∀ held, f = .Pass held → 20 ≤ len) ∧
    (∀ me, f = .Answer me → ∃ a6, me = .V6 a6) ∧
    c ≤ match f with
      | .Tell _ _ =>
        7928 + 28 * len + 573 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
      | .Pass held =>
        match held.hop with
        | .Port _ _ =>
          7928 + 28 * len + 573 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
        | .Host =>
          10448 + 29 * len + 2901 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
      | .Answer _ | .Drop _ =>
        10448 + 29 * len + 2901 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
  obtain ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', hp20, hans, hc⟩ :=
    glue_judge_step_aux driver portRoom routeRoom slotRoom slotsIn rule hSlots
      (Ktold := 140 + 2 * len + 92 * (portsIn s.table.ports).length)
      (Kflow := 12 * len + 2500)
      (Kfind := 1678 + 343 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length)
      (KsetHost := 2600 + len + 2374 * (portsIn s.table.ports).length) hv hmeta hpos hmtu hmax
      (fun oct _ hob0 => header_read_non4_work oct (Or.inr (hob0 ▸ hne4)))
      (fun seen _ hle _ _ => (glue_table_may_be_told_any_work portRoom routeRoom portsIn hPorts s.table seen).mono (by omega))
      (fun flow oct hol _ => (Counted.flows.write.work oct flow).mono (by omega))
      (fun orig seen hvs _ _ hv4iff => by
        have hpl : seen.is_plain = true := by
          rcases hvs with ⟨a4, _, hsrc, _⟩ | ⟨_, _, _, _, _, _, hpl, _⟩
          · exact absurd (hv4iff.mp ⟨a4, hsrc⟩) hne4
          · exact hpl
        exact (glue_table_find_work portRoom routeRoom portsIn routesIn hPorts hRoutes s.table orig seen hvs hidx).mono (by
          rw [hpl]; simp only [↓reduceIte]; exact Nat.le_refl _))
      (fun orig seen found p a _ _ _ _ => glue_table_settle_port_work portRoom routeRoom portsIn hPorts s.table orig false seen found p a)
      (fun orig seen found _ hle _ _ => (glue_table_settle_any_work portRoom routeRoom portsIn hPorts s.table orig seen found .Host).mono (by omega))
      hrun
  exact ⟨ht, hl, hrbn, hslen, hv', hws, hmeta', hp20, fun me hme => (hans me hme).2 hne4, by
    cases f with
    | Tell _ _ | Answer _ | Drop _ => dsimp only at hc ⊢; omega
    | Pass held => cases hhp : held.hop <;> simp only [hhp] at hc ⊢ <;> omega⟩

end GlueJudge

end RouterProofs.Top

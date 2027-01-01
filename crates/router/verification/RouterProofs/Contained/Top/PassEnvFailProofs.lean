import RouterProofs.Contained.Top.PassComposed
import RouterProofs.Contained.Top.TableValid
import FictionetRouter.Groups.router_Router_fail
import FictionetRouter.Groups.router_Router_end_waits_loop
import CoreProofs.Lemmas.Loop.For

/-! # Discharge proofs for `Router.fail`, `Router.end_waits`, and `PassStepContract`

Re-exports the `PassStateRel` table-validity wrappers over `Top/TableValid.lean`,
discharges `fresh_whole`, proves pure queue/cursor preservation across
`pass_made(..., false)` when a free slot is available, proves `Router.fail` for
arbitrary waiting-chain positions (both tail and non-tail), and constructs
`PollSteps.PassStepContract` from `PassEnv`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## 1. `PassStateRel` wrappers over `TableValid` -/

/-- Direct discharge of `Ways.TableLimitsInv` from `PassStateRel`. -/
theorem tableLimitsInv_of_passStateRel {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
    {LinkInv : RouterLinkInv} {s : router.Router Ports Routes Slots R} {v : View R} {extra : List Kept}
    (hrel : PassStateRel portsIn routesIn slotsIn LinkInv s v extra) :
    Ways.TableLimitsInv (portsIn s.table.ports) s.table.limit v.now v.told :=
  tableLimitsInv_of_pollState hrel.host_limit hrel.port_limits

/-! ## 2. `fresh_whole` discharge -/

/-! ## 3. `Router.fail` (`fail_step`) discharge over `WalkCursor` -/

section FailStep

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  {portRoom : room.Room Ports (interface.Port (Recorded D))}
  {routeRoom : room.Room Routes RouteBy} {slotRoom : room.Room Slots (memory.Slot MTU)}
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
  {LinkInv : RouterLinkInv} {opts : RouterLinkOpts} {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}

private theorem fail_wrapping_add_one {id : U16} {n : Nat} (hid : id.val = n % 65536) :
    (core.num.U16.wrapping_add id 1#u16).val = (n + 1) % 65536 := by
  rw [core.num.U16.wrapping_add_val_eq,
    show UScalar.size .U16 = 65536 by simp only [UScalar.size, UScalarTy.U16_numBits_eq]; decide, hid]
  change (n % 65536 + 1) % 65536 = (n + 1) % 65536; omega

private theorem fail_array_slice_range_to_ok (a : Std.Array U8 1280#usize) (len : Usize) (hlen : len.val ≤ 1280) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := len } = ok s ∧
      s.val = a.val.take len.val ∧ s.length = len.val := by
  have hl : len.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq, exists_eq_left']
  exact ⟨by simp [Array.to_slice, List.slice], by simp [Array.to_slice, List.slice, a.property, Nat.min_eq_left hlen]⟩

private theorem drop_for_split_rel (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (s : router.Router Ports Routes Slots R) {pre suf free : List Nat} {a : Nat} {place : queue.Place}
    {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net (pre ++ a :: suf) free silents held)
    (hw : WalkCursor (slotsIn s.queue.slots) pre (a :: suf) (some place))
    (end_ : table.End) {next' : Option queue.Place} {s' : router.Router Ports Routes Slots R}
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (next', s')) :
    RouterDropFrame portsIn slotsIn s s' ∧
    held = heldOfChain (slotsIn s.queue.slots) silents pre ++
      slotAtKept (slotsIn s.queue.slots) silents place.at.val :: heldOfChain (slotsIn s.queue.slots) silents suf ∧
    QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents
      (heldOfChain (slotsIn s.queue.slots) silents pre ++ heldOfChain (slotsIn s.queue.slots) silents suf) ∧
    WalkCursor (slotsIn s'.queue.slots) pre suf next' := by
  obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
  have hat : place.at.val < (slotsIn s.queue.slots).length :=
    Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
  have hslot := Queue.slot_spec hSlots s.queue place.at hat
  obtain ⟨out, q1, q2, hrem, hgb, hlen2, hah2, hmeta, hsplit, hr2, hw2⟩ :=
    queueViewRel_remove_give_back hSlots s.queue s.read_by_net hr hw
  unfold router.Router.drop_for at hrun
  rw [hslot, bind_ok] at hrun
  have htail : ∀ t0, Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t0.ports) →
      t0.routes = s.table.routes → t0.index = s.table.index → t0.now = s.table.now → t0.expiry = s.table.expiry →
      t0.has_net = s.table.has_net → t0.limit = s.table.limit → t0.identification = s.table.identification →
      router.Router.drop_packet portRoom routeRoom slotRoom rule (recording driver) { s with table := t0 } place = ok (next', s') →
      RouterDropFrame portsIn slotsIn s s' ∧
      held = heldOfChain (slotsIn s.queue.slots) silents pre ++
        slotAtKept (slotsIn s.queue.slots) silents place.at.val :: heldOfChain (slotsIn s.queue.slots) silents suf ∧
      QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents
        (heldOfChain (slotsIn s.queue.slots) silents pre ++ heldOfChain (slotsIn s.queue.slots) silents suf) ∧
      WalkCursor (slotsIn s'.queue.slots) pre suf next' := by
    intro t0 hpm0 hrt0 hidx0 hnow0 hexp0 hnet0 hlim0 hid0 hdp
    obtain ⟨t1, hgoes, hpm1, hrt1, hnow1, hexp1, hnet1, hlim1, hid1⟩ :=
      Table.one_goes_frame hPorts routeRoom t0 ((slotsIn s.queue.slots)[place.at.val]'hat).origin
        (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩)
        (fun ps p => interface_at_mut_frame ps p)
    have hidx1 := Effect.Router.table_one_goes_index hgoes
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hdp.symm.trans (Effect.Router.drop_packet_ok
      portRoom routeRoom slotRoom rule (recording driver) { s with table := t0 } place hslot hgoes hrem hgb))
    exact ⟨⟨portsOnlyMeta_trans hpm0 hpm1, hrt1.trans hrt0, hidx1.trans hidx0, hnow1.trans hnow0,
      hexp1.trans hexp0, hnet1.trans hnet0, hlim1.trans hlim0, hid1.trans hid0,
      rfl, rfl, rfl, hah2, hlen2, fun h1 h0 => by
        simpa only [hah2] using hmeta s.queue.at_hand.val (by simpa only [hah2] using h1) h0
          (fun eq => hr.valid.at_hand_not_wait (by simp [eq]))⟩,
      hsplit, hr2, hw2⟩
  cases hmade : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_made with
  | true =>
    simp only [hmade, ↓reduceIte, bind_ok] at hrun
    exact htail s.table (Table.portsOnlyMeta_refl _) rfl rfl rfl rfl rfl rfl rfl hrun
  | false =>
    simp only [hmade, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨t0, hcnt, hpm0, hrt0, hnow0, hexp0, hnet0, _, hlim0, hid0⟩ :=
      Table.count_frame hPorts routeRoom s.table ((slotsIn s.queue.slots)[place.at.val]'hat).origin end_
        (fun ps p => interface_at_mut_frame ps p)
    rw [hcnt, bind_ok] at hrun; exact htail t0 hpm0 hrt0 (Effect.Router.table_count_index hcnt) hnow0 hexp0 hnet0 hlim0 hid0 hrun

private theorem fail_drop_for_portsLimitEq (hPorts : Keeps portRoom portsIn) {s after : router.Router Ports Routes Slots R}
    {place : queue.Place} {end_ : table.End} {next' : Option queue.Place}
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (next', after)) :
    PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.drop_for at hrun; obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨t1, ht1, hdp⟩ := Library.bind_ok_inv h1
  have hlim1 : PortsLimitEq (portsIn s.table.ports) (portsIn t1.ports) := by
    cases hmade : sl.held.is_made with
    | true => rw [hmade, ite_eq_left rfl] at ht1; obtain rfl := Library.ok_inj ht1; exact portsLimitEq_refl _
    | false => rw [hmade, ite_eq_right (by decide)] at ht1; exact table_count_portsLimitEq hPorts routeRoom s.table sl.origin end_ ht1
  unfold router.Router.drop_packet at hdp; obtain ⟨_, _, hd1⟩ := Library.bind_ok_inv hdp; obtain ⟨t2, hgoes, hd2⟩ := Library.bind_ok_inv hd1
  obtain ⟨⟨_, _⟩, _, hd3⟩ := Library.bind_ok_inv hd2; simp only [uncurry_apply_pair] at hd3; obtain ⟨_, _, hd4⟩ := Library.bind_ok_inv hd3
  obtain ⟨_, heq⟩ := Library.ok_pair_inj hd4; rw [← heq]; exact portsLimitEq_trans hlim1 (table_one_goes_portsLimitEq hPorts routeRoom t1 _ hgoes)

private theorem fail_source_len_of_whole {p : Octets} (hw : Whole p) : (source p).length = if IsV4 p then 4 else 16 := by
  unfold Whole at hw; unfold source part; by_cases hv4 : IsV4 p <;> simp only [hv4, ↓reduceIte, List.length_take, List.length_drop] at hw ⊢ <;> omega

private theorem fail_whole_of_packet4 {v : View R} {tos : Nat} {me dest msg out : Octets}
    (hp : v.Packet4 tos me dest msg out) (hme : me.length = 4) (hdest : dest.length = 4) (hlt : out.length < 65536) : Whole out := by
  obtain ⟨sum, _, hsum, _, rfl, rfl⟩ := hp
  have hbe : Wire.beBytes 2 (20 + msg.length) = [Wire.byte ((20 + msg.length) / 256), Wire.byte (20 + msg.length)] := by simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one]
  set p := ([0x45#u8, Wire.byte tos] ++ Wire.beBytes 2 (20 + msg.length) ++ Wire.beBytes 2 (v.numbered + 1) ++ [0#u8, 0#u8, 64#u8, 1#u8] ++ sum ++ me ++ dest) ++ msg
  have hlen : p.length = 20 + msg.length := by simp only [p, List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes, hsum, hme, hdest]
  have hp_eq : p = 0x45#u8 :: Wire.byte tos :: Wire.byte ((20 + msg.length) / 256) :: Wire.byte (20 + msg.length) :: (Wire.beBytes 2 (v.numbered + 1) ++ [0#u8, 0#u8, 64#u8, 1#u8] ++ sum ++ me ++ dest ++ msg) := by
    simp only [p, hbe, List.append_assoc, List.cons_append, List.nil_append]
  have hb0 : byte p 0 = 0x45 := by rw [hp_eq]; rfl
  have hp2 : pair p 2 = 20 + msg.length := by rw [hp_eq]; change (Wire.byte ((20 + msg.length) / 256)).val * 256 + (Wire.byte (20 + msg.length)).val = 20 + msg.length; rw [Wire.byte_val, Wire.byte_val]; omega
  have hv4 : IsV4 p := by unfold IsV4; rw [hb0]
  unfold Whole headerLength; rw [ite_eq_left hv4, ite_eq_left hv4, hb0, hp2, hlen]; omega

private theorem fail_whole_of_header6 {tos hops : Nat} {me dest msg out : Octets}
    (hout : out = header6 tos msg.length hops me dest ++ msg) (hme : me.length = 16) (hdest : dest.length = 16) (htos : tos < 256) (hlt : msg.length < 65536) : Whole out := by
  subst hout; unfold header6
  have hbe0 : Wire.beBytes 2 (0x6000 + tos * 16) = [Wire.byte ((0x6000 + tos * 16) / 256), Wire.byte (0x6000 + tos * 16)] := by simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one]
  have hbe4 : Wire.beBytes 2 msg.length = [Wire.byte (msg.length / 256), Wire.byte msg.length] := by simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one]
  set p := (Wire.beBytes 2 (0x6000 + tos * 16) ++ [0#u8, 0#u8] ++ Wire.beBytes 2 msg.length ++ [58#u8, Wire.byte hops] ++ me ++ dest) ++ msg
  have hlen : p.length = 40 + msg.length := by simp only [p, List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes, hme, hdest]
  have hp_eq : p = Wire.byte ((0x6000 + tos * 16) / 256) :: Wire.byte (0x6000 + tos * 16) :: 0#u8 :: 0#u8 :: Wire.byte (msg.length / 256) :: Wire.byte msg.length :: ([58#u8, Wire.byte hops] ++ me ++ dest ++ msg) := by
    simp only [p, hbe0, hbe4, List.append_assoc, List.cons_append, List.nil_append]
  have hb0 : byte p 0 / 16 = 6 := by rw [hp_eq]; change (Wire.byte ((0x6000 + tos * 16) / 256)).val / 16 = 6; rw [Wire.byte_val]; omega
  have hp4 : pair p 4 = msg.length := by rw [hp_eq]; change (Wire.byte (msg.length / 256)).val * 256 + (Wire.byte msg.length).val = msg.length; rw [Wire.byte_val, Wire.byte_val]; omega
  have hnv4 : ¬ IsV4 p := by unfold IsV4; omega
  unfold Whole; rw [ite_eq_right hnv4, hb0, hp4, hlen]; omega

private theorem fail_whole_of_tellsError {v : View R} {k : Kept} {out : Octets} (hw : Whole k.octets) (h : v.TellsError k out) : Whole out := by
  obtain ⟨_, _, _, _, _, msg, hown, _, hbody⟩ := h; have hsrc := fail_source_len_of_whole hw
  by_cases hv4 : IsV4 k.octets
  · simp only [hv4, ↓reduceIte] at hbody hsrc; exact fail_whole_of_packet4 hbody.2.2.2 (hown.1.trans hsrc) hsrc (by have := hbody.2.2.1; omega)
  · simp only [hv4, ↓reduceIte] at hbody hsrc; have hle := hbody.2.2.1; rw [hbody.2.2.2, List.length_append] at hle; exact fail_whole_of_header6 hbody.2.2.2 (hown.1.trans hsrc) hsrc (by decide) (by omega)

private theorem pollQuietStep_of_drop (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {s s' : router.Router Ports Routes Slots R} {v : View R} {w f : List Nat} {sil : Nat → Prop}
    {told' : List (rules.Origin × Nat)} {num' : Nat} {held' : List Kept}
    (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hpm : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn s'.table.ports))
    (hrt : s'.table.routes = s.table.routes) (hidx : s'.table.index = s.table.index) (hnw : s'.table.now = s.table.now) (hex : s'.table.expiry = s.table.expiry)
    (hru : s'.rule = s.rule) (hid : s'.table.identification.val = num' % 65536)
    (hlim : IpLayerQueue.LimitInv s'.table.limit (Messages.pastTimes .Host told'))
    (hlent' : s'.is_lent = s.is_lent)
    (hpl : PollPortLimits (portsIn s'.table.ports) s'.table.limit v.now told')
    (hq' : QueueViewRel slotsIn s'.queue s'.read_by_net w f sil held')
    (hsub : held'.Sublist v.held)
    (hmv : Moves rule v [] { v with told := told', numbered := num', held := held' }) :
    PollQuietStep rule portsIn routesIn slotsIn LinkInv s s' v { v with told := told', numbered := num', held := held' } [] :=
  ⟨⟨⟨corePortsRel_of_onlyMeta hrel.core.ports_rel hpm, hrt ▸ hidx ▸ hrel.core.routes_eq, hnw ▸ hrel.core.now_eq,
      hex ▸ hrel.core.expiry_le, hru.trans hrel.core.rule_eq, hid, hlim,
      hq'.valid.at_hand_lt, ⟨w, f, sil, hq'⟩, by rw [hwr]; exact hlent'.trans hlent⟩,
    Link.portsLinkRel_of_frame hc (Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hpm)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ⟨k, hk, hka⟩ => Or.inl ⟨k, hsub.subset hk, hka⟩⟩),
    hrel.lookups_nodup, hrel.now_nonneg,
    pollPortsV4Unicast_of_ports_eq (v1 := v) (v2 := { v with told := told', numbered := num', held := held' }) rfl hrel.ports_v4_unicast, hpl,
    fun k hk stop found hop gone asked hst =>
      let ⟨h0, hwy⟩ := hrel.waiting_ready k (hsub.subset hk) stop found hop gone asked hst
      ⟨h0, pollWay_congr (v1 := v) (v2 := { v with told := told', numbered := num', held := held' }) rfl rfl (fun _ _ => rfl) hwy⟩,
    fun k hk stop found hop gone asked hst =>
      keptWaitBaseReady_congr (v1 := v) (v2 := { v with told := told', numbered := num', held := held' })
        rfl rfl (fun _ _ => rfl) (hrel.slots_base_ready k (hsub.subset hk) stop found hop gone asked hst)⟩,
   movesPerm_of_moves hmv, rfl, rfl, fun p => congrArg Prod.fst (recordAt_of_onlyMeta hpm p),
   fun p => by rw [framesBy_nil, List.append_nil]; exact congrArg Prod.snd (recordAt_of_onlyMeta hpm p)⟩

/-- Pure slot-preservation relation across `at_hand`-only mutations. -/
private structure QueueAtHandOnly {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (q q' : queue.Queue Slots) : Prop where
  at_hand : q'.at_hand = q.at_hand
  first : q'.first = q.first
  last : q'.last = q.last
  free : q'.free = q.free
  len : (slotsIn q'.slots).length = (slotsIn q.slots).length
  other : ∀ i, i ≠ q.at_hand.val → (slotsIn q'.slots)[i]? = (slotsIn q.slots)[i]?

private theorem queueAtHandOnly_refl {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (q : queue.Queue Slots) :
    QueueAtHandOnly slotsIn q q :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem queueAtHandOnly_trans {Slots : Type} {MTU : Usize}
    {slotsIn : Slots → List (memory.Slot MTU)} {q0 q1 q2 : queue.Queue Slots}
    (h1 : QueueAtHandOnly slotsIn q0 q1) (h2 : QueueAtHandOnly slotsIn q1 q2) :
    QueueAtHandOnly slotsIn q0 q2 :=
  ⟨h2.at_hand.trans h1.at_hand, h2.first.trans h1.first, h2.last.trans h1.last, h2.free.trans h1.free,
   h2.len.trans h1.len, fun i hne => (h2.other i (h1.at_hand ▸ hne)).trans (h1.other i hne)⟩

private theorem queueAtHandOnly_of_mut (hSlots : Keeps slotRoom slotsIn)
    {q q' : queue.Queue Slots} {sl : memory.Slot MTU} {back : memory.Slot MTU → queue.Queue Slots}
    (hat : q.at_hand.val < (slotsIn q.slots).length)
    (hmut : queue.Queue.at_hand_mut slotRoom q = ok (sl, back)) (v : memory.Slot MTU) (hq' : q' = back v) :
    QueueAtHandOnly slotsIn q q' := by
  obtain ⟨back0, hmut0, hback0⟩ := Queue.at_hand_mut_spec hSlots q hat
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut.symm.trans hmut0)
  obtain ⟨hslots, hfirst, hlast, hfree, hah⟩ := hback0 v
  subst hq'
  exact ⟨hah, hfirst, hlast, hfree, by rw [hslots, List.length_set],
    fun i hne => by rw [hslots, List.getElem?_set_ne (Ne.symm hne)]⟩

private theorem chain_of_other_eq {slots1 slots2 : List (memory.Slot MTU)} {head : Usize} {xs : List Nat}
    {skip : Nat} (hlen : slots2.length = slots1.length)
    (hother : ∀ i, i ≠ skip → slots2[i]? = slots1[i]?) (hskip : skip ∉ xs)
    (hc : Queue.Chain slots1 head xs) : Queue.Chain slots2 head xs := by
  induction hc with
  | nil done => exact .nil (by rw [hlen]; exact done)
  | @cons h rest lt tail ih =>
    have hne : h.val ≠ skip := fun eq => hskip (by simp [eq])
    have hlt2 : h.val < slots2.length := hlen.symm ▸ lt
    have hget : slots2[h.val]'hlt2 = slots1[h.val]'lt := by
      have h1 := hother h.val hne
      rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem lt] at h1
      exact Option.some.inj h1
    exact .cons hlt2 (by rw [hget]; exact ih (fun hm => hskip (List.mem_cons_of_mem _ hm)))

private theorem queueAtHandOnly_valid {q q' : queue.Queue Slots} {read : Option Usize}
    {w f : List Nat} (hv : Queue.Valid slotsIn q read w f) (h : QueueAtHandOnly slotsIn q q') :
    Queue.Valid slotsIn q' read w f :=
  { len_ge_two := h.len ▸ hv.len_ge_two
    at_hand_lt := by rw [h.at_hand, h.len]; exact hv.at_hand_lt
    wait_chain := by rw [h.first]; exact chain_of_other_eq h.len h.other hv.at_hand_not_wait hv.wait_chain
    wait_last := by rw [h.len, h.last]; exact hv.wait_last
    free_chain := by rw [h.free]; exact chain_of_other_eq h.len h.other hv.at_hand_not_free hv.free_chain
    wait_nodup := hv.wait_nodup
    free_nodup := hv.free_nodup
    disjoint_wf := hv.disjoint_wf
    at_hand_not_wait := h.at_hand ▸ hv.at_hand_not_wait
    at_hand_not_free := h.at_hand ▸ hv.at_hand_not_free
    read_lt := fun r hr => h.len ▸ hv.read_lt r hr
    read_not_wait := hv.read_not_wait
    read_not_free := hv.read_not_free
    read_ne_at_hand := fun r hr => h.at_hand ▸ hv.read_ne_at_hand r hr }

private theorem queueAtHandOnly_walkCursor {q q' : queue.Queue Slots} {read : Option Usize}
    {pre suf f : List Nat} {next : Option queue.Place}
    (hv : Queue.Valid slotsIn q read (pre ++ suf) f)
    (hw : WalkCursor (slotsIn q.slots) pre suf next) (h : QueueAtHandOnly slotsIn q q') :
    WalkCursor (slotsIn q'.slots) pre suf next := by
  cases hw with
  | done => exact .done
  | head hbef => exact .head (by rw [h.len]; exact hbef)
  | @mid pre0 suf0 b a hb hlink =>
    have hne : b.val ≠ q.at_hand.val := fun eq => hv.at_hand_not_wait (by rw [← eq]; simp)
    have hb2 : b.val < (slotsIn q'.slots).length := h.len.symm ▸ hb
    have hget : (slotsIn q'.slots)[b.val]'hb2 = (slotsIn q.slots)[b.val]'hb := by
      have h1 := h.other b.val hne
      rw [List.getElem?_eq_getElem hb2, List.getElem?_eq_getElem hb] at h1
      exact Option.some.inj h1
    exact .mid hb2 (by rw [hget]; exact hlink)

private theorem judge_queueAtHandOnly (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R} {isMade : Bool} {fate : table.Fate}
    (hat : s.queue.at_hand.val < (slotsIn s.queue.slots).length)
    (hrun : router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s isMade = ok (fate, after)) :
    QueueAtHandOnly slotsIn s.queue after.queue ∧ after.read_by_net = s.read_by_net := by
  have hch : ∀ {s0 s1 : router.Router Ports Routes Slots R} {fl res},
      s0.queue.at_hand.val < (slotsIn s0.queue.slots).length →
      router.Router.change portRoom routeRoom slotRoom rule (recording driver) s0 fl = ok (res, s1) →
      QueueAtHandOnly slotsIn s0.queue s1.queue ∧ s1.read_by_net = s0.read_by_net := by
    intro s0 s1 fl res hat0 hc; unfold router.Router.change at hc
    obtain ⟨_, _, hc1⟩ := Library.bind_ok_inv hc; obtain ⟨_, _, hc2⟩ := Library.bind_ok_inv hc1
    obtain ⟨_, _, hc3⟩ := Library.bind_ok_inv hc2; obtain ⟨_, _, hc4⟩ := Library.bind_ok_inv hc3
    obtain ⟨⟨_, back⟩, hmut, hc5⟩ := Library.bind_ok_inv hc4; simp only [uncurry_apply_pair] at hc5
    obtain ⟨⟨_, s2⟩, _, hc6⟩ := Library.bind_ok_inv hc5; simp only [uncurry_apply_pair] at hc6
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hc6
    exact ⟨queueAtHandOnly_of_mut hSlots hat0 hmut s2 rfl, rfl⟩
  have har : ∀ {s0 s1 : router.Router Ports Routes Slots R} {r},
      s0.queue.at_hand.val < (slotsIn s0.queue.slots).length →
      router.Router.ask_received portRoom routeRoom slotRoom rule (recording driver) s0 = ok (r, s1) →
      QueueAtHandOnly slotsIn s0.queue s1.queue ∧ s1.read_by_net = s0.read_by_net := by
    intro s0 s1 r hat0 ha; unfold router.Router.ask_received at ha
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv ha; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨_, next, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
    obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
    cases cf with
    | Break _ => obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact ⟨queueAtHandOnly_refl slotsIn _, rfl⟩
    | Continue _ =>
      obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
      cases o with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact ⟨queueAtHandOnly_refl slotsIn _, rfl⟩
      | some _ => dsimp only at h5; exact hch (s0 := { s0 with rule := next }) hat0 h5
  have haro : ∀ {s0 s1 : router.Router Ports Routes Slots R} {hop hop1 r},
      s0.queue.at_hand.val < (slotsIn s0.queue.slots).length →
      router.Router.ask_routed portRoom routeRoom slotRoom rule (recording driver) s0 hop = ok (r, s1, hop1) →
      QueueAtHandOnly slotsIn s0.queue s1.queue ∧ s1.read_by_net = s0.read_by_net := by
    intro s0 s1 hop hop1 r hat0 ha; unfold router.Router.ask_routed at ha
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv ha; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨_, next, _, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
    obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
    cases cf with
    | Break _ => obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; exact ⟨queueAtHandOnly_refl slotsIn _, rfl⟩
    | Continue _ =>
      obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
      cases o with
      | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; exact ⟨queueAtHandOnly_refl slotsIn _, rfl⟩
      | some _ =>
        obtain ⟨⟨_, _⟩, hc, h6⟩ := Library.bind_ok_inv h5; simp only [uncurry_apply_pair] at h6
        obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h6; exact hch (s0 := { s0 with rule := next }) hat0 hc
  unfold router.Router.judge at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨r1, s1⟩, hr1, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  obtain ⟨hq1, hrb1⟩ := har hat hr1
  have hat1 : s1.queue.at_hand.val < (slotsIn s1.queue.slots).length := by rw [hq1.at_hand, hq1.len]; exact hat
  cases r1 with
  | Err _ => obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact ⟨hq1, hrb1⟩
  | Ok _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact ⟨hq1, hrb1⟩
    | some _ =>
      obtain ⟨r2, _, h6⟩ := Library.bind_ok_inv h5
      cases r2 with
      | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h6; exact ⟨hq1, hrb1⟩
      | Ok _ =>
        obtain ⟨⟨r3, s2, _⟩, hr3, h7⟩ := Library.bind_ok_inv h6; simp only [uncurry_apply_pair] at h7
        obtain ⟨hq2, hrb2⟩ := haro hat1 hr3
        have hq12 := queueAtHandOnly_trans hq1 hq2; have hrb12 := hrb2.trans hrb1
        cases r3 with
        | Err _ => obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h8; exact ⟨hq12, hrb12⟩
        | Ok _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
          obtain ⟨o1, _, h10⟩ := Library.bind_ok_inv h9
          cases o1 with
          | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h10; exact ⟨hq12, hrb12⟩
          | some _ => obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h11; exact ⟨hq12, hrb12⟩

private theorem pass_made_false_cursor (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R} {from_ : rules.Origin} {octets : Slice U8}
    {pre suf : List Nat} {f0 : Nat} {freeRest : List Nat} {next : Option queue.Place}
    (hv : Queue.Valid slotsIn s.queue s.read_by_net (pre ++ suf) (f0 :: freeRest))
    (hw : WalkCursor (slotsIn s.queue.slots) pre suf next)
    (hrun : router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octets false = ok after) :
    ∃ (tail free' : List Nat),
      Queue.Valid slotsIn after.queue after.read_by_net (pre ++ (suf ++ tail)) free' ∧
      (suf = [] → next = none) ∧
      (suf ≠ [] → WalkCursor (slotsIn after.queue.slots) pre (suf ++ tail) next) := by
  unfold router.Router.pass_made at hrun
  obtain ⟨⟨_, back0⟩, hmut0, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨sl1, _, h2⟩ := Library.bind_ok_inv h1
  have hq0 := queueAtHandOnly_of_mut hSlots hv.at_hand_lt hmut0 { sl1 with origin := from_ } rfl
  have hv0 := queueAtHandOnly_valid hv hq0; have hw0 := queueAtHandOnly_walkCursor hv hw hq0
  unfold router.Router.send_made at h2
  obtain ⟨⟨sl_sm, back1⟩, hmut1, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
  have hq1 := queueAtHandOnly_of_mut hSlots hv0.at_hand_lt hmut1 { sl_sm with time := s.table.now } rfl
  have hv1 := queueAtHandOnly_valid hv0 hq1; have hw1 := queueAtHandOnly_walkCursor hv0 hw0 hq1
  obtain ⟨⟨fate, s2⟩, hjudge, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
  obtain ⟨hq2, hrb2⟩ := judge_queueAtHandOnly hSlots hv1.at_hand_lt hjudge
  have hv2 : Queue.Valid slotsIn s2.queue s2.read_by_net (pre ++ suf) (f0 :: freeRest) :=
    hrb2.symm ▸ queueAtHandOnly_valid hv1 hq2
  have hw2 := queueAtHandOnly_walkCursor hv1 hw1 hq2
  cases fate with
  | Drop _ | Tell _ _ | Answer _ =>
    obtain rfl := Library.ok_inj h4
    exact ⟨[], f0 :: freeRest, by simpa only [List.append_nil] using hv2,
      fun hs => by subst hs; cases hw2; rfl,
      fun _ => by simpa only [List.append_nil] using hw2⟩
  | Pass held =>
    unfold router.Router.go at h4
    obtain ⟨⟨sl_go, back3⟩, hmut3, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5
    have hq3 := queueAtHandOnly_of_mut hSlots hv2.at_hand_lt hmut3 { sl_go with held } rfl
    have hv3 := queueAtHandOnly_valid hv2 hq3; have hw3 := queueAtHandOnly_walkCursor hv2 hw2 hq3
    have henter : ∀ {s_in s_out : router.Router Ports Routes Slots R},
        Queue.Valid slotsIn s_in.queue s_in.read_by_net (pre ++ suf) (f0 :: freeRest) →
        WalkCursor (slotsIn s_in.queue.slots) pre suf next →
        router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s_in = ok s_out →
        ∃ (tail free' : List Nat),
          Queue.Valid slotsIn s_out.queue s_out.read_by_net (pre ++ (suf ++ tail)) free' ∧
          (suf = [] → next = none) ∧
          (suf ≠ [] → WalkCursor (slotsIn s_out.queue.slots) pre (suf ++ tail) next) := by
      intro s_in s_out hv_in hw_in he
      obtain ⟨q1, q2, free', htf, happ, hv_app, hnil, hne⟩ :=
        queueValid_take_free_append_cursor hSlots s_in.queue s_in.read_by_net hv_in hw_in
      unfold router.Router.enter at he; obtain ⟨_, _, he1⟩ := Library.bind_ok_inv he
      obtain ⟨⟨o, s_mr⟩, hmr, he2⟩ := Library.bind_ok_inv he1; simp only [uncurry_apply_pair] at he2
      unfold router.Router.make_room at hmr; rw [htf, bind_ok] at hmr
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmr
      dsimp only at he2; rw [happ, bind_ok] at he2; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv he2
      obtain rfl := Library.ok_inj hok
      exact ⟨[s_in.queue.at_hand.val], free', hv_app, hnil, hne⟩
    cases hhop : held.hop with
    | Host => rw [hhop] at h5; exact henter hv3 hw3 h5
    | Port port _ =>
      rw [hhop] at h5; obtain ⟨turn, hturn, h6⟩ := Library.bind_ok_inv h5
      rw [turn_false_eq_later hturn] at h6
      obtain ⟨s_ent, hent, hmg⟩ := Library.bind_ok_inv h6
      obtain ⟨tail, free', hv_ent, hnil, hne⟩ := henter hv3 hw3 hent
      have hmg_q : after.queue = s_ent.queue ∧ after.read_by_net = s_ent.read_by_net := by
        unfold router.Router.may_go at hmg
        obtain ⟨⟨o, _⟩, _, hmg1⟩ := Library.bind_ok_inv hmg; simp only [uncurry_apply_pair] at hmg1
        cases o <;> (obtain rfl := Library.ok_inj hmg1; exact ⟨rfl, rfl⟩)
      exact ⟨tail, free', by rw [hmg_q.1, hmg_q.2]; exact hv_ent, hnil, by rw [hmg_q.1]; exact hne⟩

theorem fail_any_step (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R}
    {pre suf free : List Nat} {a : Nat} {place : queue.Place} {silents : Nat → Prop}
    {was_asked : Bool} {next' : Option queue.Place}
    (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hq : QueueViewRel slotsIn s.queue s.read_by_net (pre ++ a :: suf) free silents v.held)
    (hwc : WalkCursor (slotsIn s.queue.slots) pre (a :: suf) (some place))
    (hslot_info : ∀ (hat : place.at.val < (slotsIn s.queue.slots).length),
      let k := slotKept ((slotsIn s.queue.slots)[place.at.val]'hat) (silents place.at.val)
      Whole k.octets ∧ (was_asked = true → Ways.ReportError v k .NoAnswer))
    (hrun : router.Router.fail portRoom routeRoom slotRoom rule (recording driver) s place was_asked = ok (next', after)) :
    ∃ v' sent pre' suf' free' silents',
      PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent ∧
      sent = [] ∧
      v'.lookups = v.lookups ∧
      QueueViewRel slotsIn after.queue after.read_by_net (pre' ++ suf') free' silents' v'.held ∧
      WalkCursor (slotsIn after.queue.slots) pre' suf' next' := by
  obtain ⟨rfl, _⟩ := walkCursor_placeIn hwc
  have hat : place.at.val < (slotsIn s.queue.slots).length := Queue.chain_lt hq.valid.wait_chain place.at.val (by simp)
  set sl := (slotsIn s.queue.slots)[place.at.val]'hat
  have hsl_len : sl.len.val ≤ MTU.val := hq.len_le place.at.val (by simp) hat
  obtain ⟨s_oct, hocts, hs_oct_val, _⟩ := Effect.Memory.slot_octets_ok sl hsl_len
  obtain ⟨o, hread, hread_spec⟩ := Library.ok_of_spec (Packets.read_semantic s_oct)
  unfold router.Router.fail at hrun
  rw [Queue.slot_spec hSlots s.queue place.at hat, bind_ok, hocts, bind_ok, hread, bind_ok] at hrun
  obtain ⟨⟨t, out, told⟩, hbr, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨⟨next1, self1⟩, hdrop, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  have hnone_case : told = none → Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t.ports) →
      t.routes = s.table.routes → t.index = s.table.index → t.now = s.table.now → t.expiry = s.table.expiry →
      t.identification = s.table.identification → IpLayerQueue.LimitInv t.limit (Messages.pastTimes .Host v.told) →
      PollPortLimits (portsIn t.ports) t.limit v.now v.told →
      ∃ v' sent pre' suf' free' silents',
        PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent ∧
        sent = [] ∧
        v'.lookups = v.lookups ∧
        QueueViewRel slotsIn after.queue after.read_by_net (pre' ++ suf') free' silents' v'.held ∧
        WalkCursor (slotsIn after.queue.slots) pre' suf' next' := by
    intro htold hpm0 hrt0 hidx0 hnw0 hex0 hid0 hlim0 hpl0
    subst htold; dsimp only at h2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2
    obtain ⟨hf, held1, hq1, hwc1, hsub1, hmv1⟩ :=
      drop_for_rel portRoom routeRoom slotRoom hPorts hSlots rule (recording driver) { s with table := t } v hq hwc .NoAnswer hdrop
    exact ⟨{ v with held := held1 }, [], pre, suf, place.at.val :: free, silents,
      pollQuietStep_of_drop (told' := v.told) (num' := v.numbered) henv.link_contract hlent hwr hrel (portsOnlyMeta_trans hpm0 hf.ports_meta)
        (hf.routes.trans hrt0) (hf.index.trans hidx0) (hf.now.trans hnw0) (hf.expiry.trans hex0) hf.rule
        ((hf.identification.trans hid0) ▸ hrel.core.id_eq) (hf.limit ▸ hlim0) hf.is_lent
        (by rw [hf.limit]; exact pollPortLimits_of_limitEq hpl0 (fail_drop_for_portsLimitEq hPorts hdrop) (Nat.le_refl _))
        hq1 hsub1 hmv1, rfl, rfl, hq1, hwc1⟩
  cases o with
  | none =>
    dsimp only at hbr; have h3 := Library.ok_inj hbr; simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
    exact hnone_case rfl (Table.portsOnlyMeta_refl _) rfl rfl rfl rfl rfl hrel.core.host_limit hrel.port_limits
  | some seen =>
    dsimp only at hbr
    by_cases hcond : ((was_asked && decide (¬ ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_made = true)) &&
        decide (¬ ((slotsIn s.queue.slots)[place.at.val]'hat).is_silent = true)) = true
    · rw [ite_eq_left hcond] at hbr
      have hwa : was_asked = true := by cases h1' : was_asked with | true => rfl | false => simp [h1'] at hcond
      have hnm : sl.held.is_made = false := by cases h1' : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_made with | false => rfl | true => simp [h1'] at hcond
      have hns : sl.is_silent = false := by cases h1' : ((slotsIn s.queue.slots)[place.at.val]'hat).is_silent with | false => rfl | true => simp [h1'] at hcond
      obtain ⟨⟨told1, t1, out1⟩, hrep, hok⟩ := Library.bind_ok_inv hbr; simp only [uncurry_apply_pair] at hok
      have h3 := Library.ok_inj hok; simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      set k := slotKept sl (silents place.at.val); obtain ⟨hwhole, herr_imp⟩ := hslot_info hat
      have herr : Ways.ReportError v k .NoAnswer := herr_imp hwa
      have hnsil_k : ¬ k.silent := fun hs => by have := hq.silent_imp place.at.val (by simp) hat hs; rw [hns] at this; cases this
      have hseen_oct : k.octets = seen.octets.val := ((Packets.seenSpec_octets_eq_of_whole hread_spec (hs_oct_val.symm ▸ hwhole)).trans hs_oct_val).symm
      have hpa : Ways.PortsAddrsRel (portsIn s.table.ports) v := corePortsRel_to_portsAddrsRel hrel.core.ports_rel
      obtain ⟨res0, t0, out0, hrep0, ⟨hpm0, hrt0, hnw0, hex0, _, _, hidx0⟩, houtc⟩ :=
        table_report_ghost_error_spec hPorts hRoutes ⟨hpa, hrel.core.routes_eq, hrel.core.now_eq,
          linkMtuSpec_of_links henv.link_contract hrel.links, tableLimitsInv_of_passStateRel (pollStateRel_to_pass_nil hrel), hrel.core.host_limit⟩
          hread_spec rfl hnm hnsil_k hseen_oct .NoAnswer (fun _ h => by cases h) herr
          (fun _ => fail_wrapping_add_one hrel.core.id_eq) MTU message.NOTHING
      have heq := Library.ok_inj (hrep.symm.trans hrep0); simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      cases houtc with
      | unchanged htold hid1 hhl1 hlim1 => exact hnone_case htold hpm0 hrt0 hidx0 hnw0 hex0 hid1 hhl1 ⟨hlim1.1.2, hlim1.2⟩
      | ghost htold hid1 hhl1 hlim1 hmay hghost =>
        subst htold; dsimp only at h2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2; obtain ⟨ghostOut, herr_ghost⟩ := hghost
        obtain ⟨hf, hsplit, hq1, hwc1⟩ := drop_for_split_rel hPorts hSlots { s with table := t1 } hq hwc .NoAnswer hdrop
        have hsplit_k : v.held = heldOfChain (slotsIn s.queue.slots) silents pre ++ k :: heldOfChain (slotsIn s.queue.slots) silents suf := by
          rw [slotAtKept_of_lt hat] at hsplit; exact hsplit
        have hsub1 : (heldOfChain (slotsIn s.queue.slots) silents pre ++ heldOfChain (slotsIn s.queue.slots) silents suf).Sublist v.held := by
          rw [hsplit]; exact List.Sublist.append_left (List.sublist_cons_self _ _) _
        exact ⟨_, [], pre, suf, place.at.val :: free, silents,
          pollQuietStep_of_drop (told' := v.told ++ [(k.source, v.ms)]) (num' := v.numbered + 1)
            henv.link_contract hlent hwr hrel (portsOnlyMeta_trans hpm0 hf.ports_meta)
            (hf.routes.trans hrt0) (hf.index.trans hidx0) (hf.now.trans hnw0) (hf.expiry.trans hex0) hf.rule
            (by rw [hf.identification, hid1]; exact fail_wrapping_add_one hrel.core.id_eq) (hf.limit ▸ hhl1) hf.is_lent
            (by rw [hf.limit]; exact pollPortLimits_of_limitEq ⟨hlim1.1.2, hlim1.2⟩ (fail_drop_for_portsLimitEq hPorts hdrop) (Nat.le_refl _))
            hq1 hsub1 (moves_ghost_tells rule hsplit_k hmay herr_ghost), rfl, rfl, hq1, hwc1⟩
      | sent len htold hlen_mtu hlen_1280 hid1 hhl1 hlim1 hmay herr_out =>
        subst htold; dsimp only at h2
        obtain ⟨s_err, hidx, hs_err_val, hs_err_len⟩ := fail_array_slice_range_to_ok out1 len hlen_1280
        rw [hidx, bind_ok] at h2
        obtain ⟨self2, hpm_run, hok2⟩ := Library.bind_ok_inv h2
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok2
        obtain ⟨hf, hsplit, hq1, hwc1⟩ := drop_for_split_rel hPorts hSlots { s with table := t1 } hq hwc .NoAnswer hdrop
        have hsplit_k : v.held = heldOfChain (slotsIn s.queue.slots) silents pre ++ k :: heldOfChain (slotsIn s.queue.slots) silents suf := by
          rw [slotAtKept_of_lt hat] at hsplit; exact hsplit
        let held_pre := heldOfChain (slotsIn s.queue.slots) silents pre
        let held_suf := heldOfChain (slotsIn s.queue.slots) silents suf
        let held_rem := held_pre ++ held_suf
        have hsub1 : held_rem.Sublist v.held := by
          rw [hsplit]; exact List.Sublist.append_left (List.sublist_cons_self _ _) _
        let k_err := k.message v.now (out1.val.take len.val)
        let v1_mid : View R := { v with told := v.told ++ [(k.source, v.ms)], numbered := v.numbered + 1, held := held_pre ++ [k_err] ++ held_suf }
        let v1 : View R := { v with told := v.told ++ [(k.source, v.ms)], numbered := v.numbered + 1, held := held_rem ++ [k_err] }
        have hperm1 : v1_mid.held.Perm v1.held := by
          change (held_pre ++ [k_err] ++ held_suf).Perm ((held_pre ++ held_suf) ++ [k_err])
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left held_pre List.perm_append_comm
        have hmv_mid := moves_of_packet rule hsplit_k (Step.tells hmay herr_out)
        have hmv1 : MovesPerm rule v [] v1 := ⟨v1_mid.held, hperm1, hmv_mid⟩
        have hmeta_all := portsOnlyMeta_trans hpm0 hf.ports_meta
        have hrel1 : PassStateRel portsIn routesIn slotsIn LinkInv self1 v1 [k_err] := by
          refine ⟨corePortsRel_of_onlyMeta hrel.core.ports_rel hmeta_all,
            (hf.routes.trans hrt0) ▸ (hf.index.trans hidx0) ▸ hrel.core.routes_eq, (hf.now.trans hnw0) ▸ hrel.core.now_eq,
            (hf.expiry.trans hex0) ▸ hrel.core.expiry_le, hf.rule.trans hrel.core.rule_eq,
            by rw [hf.identification, hid1]; exact fail_wrapping_add_one hrel.core.id_eq,
            hf.limit ▸ hhl1, hq1.valid.at_hand_lt,
            ⟨pre ++ suf, place.at.val :: free, silents, held_rem, hq1, rfl⟩,
            by rw [show v1.written = none from hwr]; exact hf.is_lent.trans hlent,
            Link.portsLinkRel_of_frame henv.link_contract
              (Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hmeta_all)
              (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ⟨x, hx, hxa⟩ => by
                rcases List.mem_append.mp hx with hm | h1
                · exact Or.inl ⟨x, hsub1.subset hm, hxa⟩
                · rw [List.mem_singleton.mp h1] at hxa; rcases hxa with ⟨_, _, _, _, hst, _⟩; cases hst⟩),
            hrel.lookups_nodup, hrel.now_nonneg,
            pollPortsV4Unicast_of_ports_eq (v1 := v) (v2 := v1) rfl hrel.ports_v4_unicast,
            by rw [hf.limit]; exact pollPortLimits_of_limitEq ⟨hlim1.1.2, hlim1.2⟩ (fail_drop_for_portsLimitEq hPorts hdrop) (Nat.le_refl _),
            ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx_rem | hx_err
            · have hgw := (pollStateRel_to_pass_nil hrel).goes_waits x (hsub1.subset hx_rem)
              exact ⟨fun stop found hop hst => pollWay_congr (v1 := v) (v2 := v1) rfl rfl (fun _ _ => rfl) (hgw.1 stop found hop hst),
                fun stop found hop gone asked hst => let ⟨hg, hw⟩ := hgw.2 stop found hop gone asked hst
                  ⟨hg, pollWay_congr (v1 := v) (v2 := v1) rfl rfl (fun _ _ => rfl) hw⟩⟩
            · rw [List.mem_singleton.mp hx_err]
              exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
          · intro x hx stop found hop gone asked hst
            rcases List.mem_append.mp hx with hx_rem | hx_err
            · exact keptWaitBaseReady_congr (v1 := v) (v2 := v1) rfl rfl (fun _ _ => rfl)
                (hrel.slots_base_ready x (hsub1.subset hx_rem) stop found hop gone asked hst)
            · rw [List.mem_singleton.mp hx_err] at hst; cases hst
        obtain ⟨v2, sent2, hst2, hnf2⟩ :=
          pass_made_rel hPorts hRoutes hSlots henv (v := v1) sl.origin s_err false (hf.is_lent.trans hlent) hwr
            (fail_whole_of_tellsError hwhole herr_out) hrel1 (hs_err_len ▸ hlen_mtu) hs_err_val
            rfl rfl rfl rfl rfl (fun _ h => by cases h) hpm_run
        have hqstep : PollQuietStep rule portsIn routesIn slotsIn LinkInv s self2 v v2 ([] ++ sent2) :=
          ⟨passStateRel_nil_to_poll hst2.rel,
           movesPerm_trans rule hmv1 (movesPerm_of_moves hst2.moves),
           by rw [List.nil_append]; exact hst2.no_hand,
           hst2.coming_eq,
           fun p => (hst2.came_eq p).trans (congrArg Prod.fst (recordAt_of_onlyMeta hmeta_all p)),
           fun p => by rw [List.nil_append, hst2.went_eq p, congrArg Prod.snd (recordAt_of_onlyMeta hmeta_all p)]⟩
        obtain ⟨tail, free2, hv2, hnil2, hne2⟩ := pass_made_false_cursor hSlots hq1.valid hwc1 hpm_run
        obtain ⟨w2, f2, sil2, hq2⟩ := (passStateRel_nil_to_poll hst2.rel).core.queue_rel
        have hw2_eq : w2 = pre ++ (suf ++ tail) := queue_chain_det hq2.valid.wait_chain hv2.wait_chain
        cases hsuf : suf with
        | nil =>
          have hnext_none : next1 = none := hnil2 hsuf
          subst hnext_none
          have hw2' : w2 = (pre ++ tail) ++ [] := by simpa only [hsuf, List.nil_append, List.append_nil] using hw2_eq
          exact ⟨v2, [] ++ sent2, pre ++ tail, [], f2, sil2, hqstep, (hnf2 rfl).1, (hnf2 rfl).2, hw2' ▸ hq2, .done⟩
        | cons b bs =>
          have hwc2 := hne2 (by rw [hsuf]; intro h; cases h)
          exact ⟨v2, [] ++ sent2, pre, suf ++ tail, f2, sil2, hqstep, (hnf2 rfl).1, (hnf2 rfl).2, hw2_eq ▸ hq2, hwc2⟩
    · rw [ite_eq_right hcond] at hbr
      have h3 := Library.ok_inj hbr; simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      exact hnone_case rfl (Table.portsOnlyMeta_refl _) rfl rfl rfl rfl rfl hrel.core.host_limit hrel.port_limits

/-! ## 4. `Router.end_waits` and `PassStepContract` discharge -/

private theorem end_waits_loop_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    (port : Usize) (lost : fictionet_core.addresses.Address) (was_asked : Bool) :
    ∀ (k : Nat) (steps : Usize) (next : Option queue.Place)
      (s after : router.Router Ports Routes Slots R) (v : View R)
      (pre suf free : List Nat) (silents : Nat → Prop),
      Usize.max - steps.val = k →
      s.is_lent = false → v.written = none →
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      QueueViewRel slotsIn s.queue s.read_by_net (pre ++ suf) free silents v.held →
      WalkCursor (slotsIn s.queue.slots) pre suf next →
      (was_asked = true →
        (∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∨
        ((octetsOf lost).length = 16 ∧
          ((∃ k ∈ v.held, k.Asked (port.val, octetsOf lost)) →
            ∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost)) ∧
          ∀ own ∈ v.own port.val, own.length = 16 → (port.val, own) ∈ v.failed)) →
      router.Router.end_waits_loop portRoom routeRoom slotRoom rule (recording driver)
        next s port lost was_asked steps = ok after →
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro steps next s after v pre suf free silents hk hlent hwr hrel hq hwc hunans hrun
    subst hk; rw [router.Router.end_waits_loop.eq_def] at hrun
    cases next with
    | none =>
      obtain rfl := Library.ok_inj hrun
      exact ⟨v, [], pollQuietStep_refl hrel⟩
    | some place =>
      obtain ⟨i, hlen, h1⟩ := Library.bind_ok_inv hrun
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h1
        cases suf with
        | nil => cases hwc
        | cons a suf' =>
          obtain ⟨rfl, _⟩ := walkCursor_placeIn hwc
          have hat : place.at.val < (slotsIn s.queue.slots).length := Queue.chain_lt hq.valid.wait_chain place.at.val (by simp)
          rw [Queue.slot_spec hSlots s.queue place.at hat, bind_ok] at h1
          set sl := (slotsIn s.queue.slots)[place.at.val]'hat
          obtain ⟨b, hlb, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨⟨self1, next1⟩, hbr, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
          obtain ⟨steps1, hst1, hloop⟩ := Library.bind_ok_inv h3
          obtain ⟨steps1', hst1', hst1_val⟩ := Loop.loopIndex_next steps i hlt
          obtain rfl := Library.ok_inj (hst1.symm.trans hst1')
          have hdec : Usize.max - steps1.val < Usize.max - steps.val := by scalar_tac
          have hskip : self1 = s → queue.Queue.after slotRoom s.queue place = ok next1 →
              ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
            intro hs_eq haft
            obtain ⟨nxt0, haft0, hwc'⟩ := walkCursor_after hSlots s.queue s.read_by_net hq.valid hwc
            have hne1 : next1 = nxt0 := Library.ok_inj (haft.symm.trans haft0)
            have hq' : QueueViewRel slotsIn s.queue s.read_by_net ((pre ++ [place.at.val]) ++ suf') free silents v.held := by
              simpa only [List.append_assoc, List.singleton_append] using hq
            rw [hs_eq, hne1] at hloop
            exact ih (Usize.max - steps1.val) hdec steps1 nxt0 s after v (pre ++ [place.at.val]) suf' free silents
              rfl hlent hwr hrel hq' hwc' hunans hloop
          by_cases hcond : (sl.held.is_asked && b) = true
          · rw [ite_eq_left hcond] at hbr
            have his_asked : sl.held.is_asked = true := by cases ha' : sl.held.is_asked with | true => rfl | false => simp [ha'] at hcond
            have hb_true : b = true := by cases hb' : b with | true => rfl | false => simp [hb'] at hcond
            obtain ⟨b1, hlt_ok, hbr1⟩ := Library.bind_ok_inv hbr
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hbr1
              obtain ⟨nxt2, haft2, hok⟩ := Library.bind_ok_inv hbr1
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
              exact hskip rfl haft2
            | true =>
              simp only [↓reduceIte] at hbr1
              obtain ⟨⟨next2, self2⟩, hfail, hok⟩ := Library.bind_ok_inv hbr1; simp only [uncurry_apply_pair] at hok
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
              have hslot_info : ∀ (hat' : place.at.val < (slotsIn s.queue.slots).length),
                  let k := slotKept ((slotsIn s.queue.slots)[place.at.val]'hat') (silents place.at.val)
                  Whole k.octets ∧ (was_asked = true → Ways.ReportError v k .NoAnswer) := by
                intro hat'
                have hk_mem : slotKept sl (silents place.at.val) ∈ v.held := by
                  rw [hq.held_eq]
                  have hmem : place.at.val ∈ pre ++ place.at.val :: suf' := by simp
                  have := List.mem_map_of_mem (f := slotAtKept (slotsIn s.queue.slots) silents) hmem
                  rwa [slotAtKept_of_lt hat] at this
                cases hhop : sl.held.hop with
                | Host =>
                  rw [hhop] at hlb; unfold router.leaves_by at hlb
                  have := Library.ok_inj hlb; rw [hb_true] at this; cases this
                | Port by_ next_ip =>
                  rw [hhop] at hlb; unfold router.leaves_by at hlb
                  have hby : by_ = port := by have := Library.ok_inj hlb; rw [hb_true] at this; simpa using this.symm
                  rw [hhop] at hlt_ok; unfold table.leads_to at hlt_ok
                  have hnip : next_ip = lost := (Packets.same_eq_iff_eq next_ip lost).mp hlt_ok
                  have hk_stage : (slotKept sl (silents place.at.val)).stage =
                      .waits (Packets.addrOctets sl.held.stop) sl.held.found (.Port port lost) sl.held.sent.val true := by
                    simp only [slotKept, hhop, hby, hnip, his_asked]
                  have hbr_k := hrel.slots_base_ready _ hk_mem _ _ _ _ _ hk_stage
                  refine ⟨hbr_k.whole, fun hwa => ?_⟩
                  rcases hunans hwa with ⟨lk, hlk_mem, hlk_hop, hlk_left, hlk_last⟩ | ⟨hlen16, hlk_imp, hfail_own⟩
                  · have hun : v.Unanswered (slotKept sl (silents place.at.val)) :=
                      ⟨lk, hlk_mem, ⟨_, _, _, _, hk_stage, by rw [hlk_hop]; exact List.mem_singleton.mpr rfl⟩,
                        hlk_left, hlk_last⟩
                    dsimp only [Ways.ReportError]; split <;> exact .noAnswer hun
                  · have hnv4 : ¬ IsV4 (slotKept sl (silents place.at.val)).octets := by
                      intro hv4
                      have h4 := (hbr_k.hop_family port lost rfl).mp hv4
                      omega
                    have hka : (slotKept sl (silents place.at.val)).Asked (port.val, octetsOf lost) :=
                      ⟨_, _, _, _, hk_stage, List.mem_singleton.mpr rfl⟩
                    obtain ⟨lk, hlk_mem, hlk_hop⟩ := hlk_imp ⟨_, hk_mem, hka⟩
                    have hns : v.NoSource6 (slotKept sl (silents place.at.val)) :=
                      ⟨lk, hlk_mem, ⟨_, _, _, _, hk_stage, by rw [hlk_hop]; exact List.mem_singleton.mpr rfl⟩,
                        by rw [hlk_hop]; exact hlen16,
                        Or.inl (by rw [hlk_hop]; exact hfail_own)⟩
                    dsimp only [Ways.ReportError]; rw [ite_eq_right hnv4]; exact .noSource hns
              obtain ⟨v1, sent1, pre1, suf1, free1, sil1, hq1, hsent1, hlk1, hq1_rel, hwc1⟩ :=
                fail_any_step hPorts hRoutes hSlots henv hlent hwr hrel hq hwc hslot_info hfail
              have hst_s := movesPerm_preserves_static hq1.moves
              have hwr1 : v1.written = none := hst_s.2.2.2.trans hwr
              have hlent1 : self2.is_lent = false := by have hw := hq1.rel.core.written_rel; rw [hwr1] at hw; exact hw
              have hunans1 : was_asked = true →
                  (∃ lk ∈ v1.lookups, lk.hop = (port.val, octetsOf lost) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v1.ms) ∨
                  ((octetsOf lost).length = 16 ∧
                    ((∃ k ∈ v1.held, k.Asked (port.val, octetsOf lost)) →
                      ∃ lk ∈ v1.lookups, lk.hop = (port.val, octetsOf lost)) ∧
                    ∀ own ∈ v1.own port.val, own.length = 16 → (port.val, own) ∈ v1.failed) := by
                intro hwa
                rcases hunans hwa with h1 | ⟨hlen16, hlk_imp, hfail_own⟩
                · left; rw [hlk1, show v1.ms = v.ms by unfold View.ms; rw [hst_s.2.2.1]]; exact h1
                · right
                  refine ⟨hlen16, fun ha1 =>
                    (movesPerm_nil_asked_backed (hsent1 ▸ hq1.moves) port.val (octetsOf lost) ha1).elim
                      (fun ha0 => hlk1.symm ▸ hlk_imp ha0) id,
                    fun own hown h16 =>
                    movesPerm_failed_subset hq1.moves _ (hfail_own own (by unfold View.own at hown ⊢; rw [hst_s.1] at hown; exact hown) h16)⟩
              obtain ⟨v2, sent2, hq2⟩ :=
                ih (Usize.max - steps1.val) hdec steps1 next2 self2 after v1 pre1 suf1 free1 sil1
                  rfl hlent1 hwr1 hq1.rel hq1_rel hwc1 hunans1 hloop
              exact ⟨v2, sent1 ++ sent2, pollQuietStep_trans hq1 hq2⟩
          · rw [ite_eq_right hcond] at hbr
            obtain ⟨nxt2, haft2, hok⟩ := Library.bind_ok_inv hbr
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
            exact hskip rfl haft2
      · rw [ite_eq_right hlt] at h1
        obtain rfl := Library.ok_inj h1
        exact ⟨v, [], pollQuietStep_refl hrel⟩

/-- Complete discharge of `Router.end_waits` from `PassEnv`. -/
theorem end_waits_rel (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R}
    {port : Usize} {lost : fictionet_core.addresses.Address}
    {reason : fictionet_interface_packets.UnreachableReason}
    (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hmay_ask : match reason with
      | .NoAnswer => ∀ was_asked : Bool,
          router.Router.may_ask portRoom routeRoom slotRoom rule (recording driver) s port lost = ok was_asked →
          was_asked = true →
          ∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms
      | .NoSource => ∀ no_src : Bool,
          router.Router.no_source6 portRoom routeRoom slotRoom rule (recording driver) s port = ok no_src →
          no_src = true →
          (octetsOf lost).length = 16 ∧
          ((∃ k ∈ v.held, k.Asked (port.val, octetsOf lost)) →
            ∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost)) ∧
          ∀ own ∈ v.own port.val, own.length = 16 → (port.val, own) ∈ v.failed
      | .PlaceNeeded => True)
    (hrun : router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s port lost reason = ok after) :
    ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
  unfold router.Router.end_waits at hrun
  obtain ⟨was_asked, hma, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨w, f, sil, hq⟩ := hrel.core.queue_rel
  obtain ⟨first, hfirst, hwc⟩ := walkCursor_first hSlots s.queue s.read_by_net hq.valid
  rw [hfirst, bind_ok] at h1
  have hwa : was_asked = true →
      (∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∨
      ((octetsOf lost).length = 16 ∧
        ((∃ k ∈ v.held, k.Asked (port.val, octetsOf lost)) →
          ∃ lk ∈ v.lookups, lk.hop = (port.val, octetsOf lost)) ∧
        ∀ own ∈ v.own port.val, own.length = 16 → (port.val, own) ∈ v.failed) := by
    cases reason with
    | PlaceNeeded =>
      obtain rfl := Library.ok_inj hma; intro hc; cases hc
    | NoAnswer =>
      intro hwt; exact Or.inl (hmay_ask was_asked hma hwt)
    | NoSource =>
      intro hwt; exact Or.inr (hmay_ask was_asked hma hwt)
  exact end_waits_loop_rel hPorts hRoutes hSlots henv port lost was_asked
    (Usize.max - (0#usize).val) 0#usize first s after v [] w f sil rfl hlent hwr hrel hq hwc hwa h1

/-- Constructs `PollSteps.PassStepContract` directly from `PassEnv`. -/
theorem passStepContract_of_env (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts) :
    PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv where
  pass_fresh := fun s after v port pkt hlent hwr hwhole hrel hat_slot hrun => by
    let k_fresh : Kept := ⟨.Port port, false, v.now, pkt, .came, False⟩
    let v1 : View R := { v with held := v.held ++ [k_fresh] }
    have hrel1 : PassStateRel portsIn routesIn slotsIn LinkInv s v1 [k_fresh] := by
      obtain ⟨w, f, sil, hq⟩ := hrel.core.queue_rel
      exact ⟨hrel.core.ports_rel, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le,
        hrel.core.rule_eq, hrel.core.id_eq, hrel.core.host_limit, hrel.core.at_hand_lt,
        ⟨w, f, sil, v.held, hq, rfl⟩, hrel.core.written_rel,
        Link.portsLinkRel_of_frame henv.link_contract hrel.links (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ⟨x, hx, hxa⟩ => by
          rcases List.mem_append.mp hx with hm | h1
          · exact Or.inl ⟨x, hm, hxa⟩
          · rw [List.mem_singleton.mp h1] at hxa; rcases hxa with ⟨_, _, _, _, hst, _⟩; cases hst⟩),
        hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits,
        (fun x hx => by
          rcases List.mem_append.mp hx with hm | h1
          · have hgw := (pollStateRel_to_pass_nil hrel).goes_waits x hm
            exact ⟨fun stop found hop hst => pollWay_congr (v1 := v) (v2 := v1) rfl rfl (fun _ _ => rfl) (hgw.1 stop found hop hst),
              fun stop found hop gone asked hst => let ⟨hg, hw⟩ := hgw.2 stop found hop gone asked hst
                ⟨hg, pollWay_congr (v1 := v) (v2 := v1) rfl rfl (fun _ _ => rfl) hw⟩⟩
          · rw [List.mem_singleton.mp h1]
            exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩),
        pollSlotsBaseReady_of_extra hrel.slots_base_ready rfl rfl rfl (fun x hx => by
          rcases List.mem_append.mp hx with hm | h1
          · exact Or.inl hm
          · exact Or.inr (fun _ _ _ _ _ h => by rw [List.mem_singleton.mp h1] at h; cases h))⟩
    have hah : ∀ hat, AtHandRel ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hat) k_fresh := fun hat => by
      obtain ⟨horg, htime, hsil, hlen, hoct⟩ := hat_slot hat
      exact ⟨hlen, hoct, horg, htime.trans hrel.core.now_eq, False.elim⟩
    obtain ⟨v', sent, hst, _⟩ := pass_rel hPorts hRoutes hSlots henv (v := v1) true hlent hwr hwhole hrel1 hah rfl rfl (fun _ h => by cases h) hrun
    exact ⟨v', sent, passQuietStep_to_poll hst⟩
  end_waits := fun s after v port lost silent hlent hwr hrel hmay hrun =>
    end_waits_rel hPorts hRoutes hSlots henv hlent hwr hrel hmay hrun

end FailStep

end RouterProofs.Contained.Top

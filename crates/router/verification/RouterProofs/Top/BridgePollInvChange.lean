import RouterProofs.Top.BridgePollInvPass

/-! # `PollInv` totality for `change`, `ask_received`, `ask_routed`, and `judge`

Proves `PollInv`, `AtHandFit`, and `AtHandV4Opts` preservation across
`change`, `ask_received`, `ask_routed`, and `judge`, establishing
`WaitingSlotValid` on `.Pass held` and echo-length bounds on `.Answer me`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

section PollChange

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

private theorem flows_index_mut_ge1_b0 (y : Slice U8) (lo hi : Usize)
    (sub : Slice U8) (bk : Slice U8 → Slice U8) (sub' : Slice U8) (hlo : 1 ≤ lo.val)
    (hm : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) y
      { start := lo, «end» := hi } = ok (sub, bk)) :
    (bk sub').val[0]! = y.val[0]! := by
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
  split at hm
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hm)
    simp only [Slice.from_val, List.getElem!_eq_getElem?_getD,
      List.setSlice!_getElem?_prefix y.val sub'.val lo.val 0 (by omega)]
  · simp at hm

private theorem flows_put_ge1_b0 (y : Slice U8) (k : Usize) (v : U16) (y' : Slice U8)
    (hk : 1 ≤ k.val) (hp : flows.put y k v = ok y') : y'.val[0]! = y.val[0]! := by
  unfold flows.put at hp
  obtain ⟨_, _, a1⟩ := Library.bind_ok_inv hp; obtain ⟨_, _, a2⟩ := Library.bind_ok_inv a1
  obtain ⟨_, _, a3⟩ := Library.bind_ok_inv a2; obtain ⟨y1, hy1, a4⟩ := Library.bind_ok_inv a3
  obtain ⟨k1, hk1, a5⟩ := Library.bind_ok_inv a4
  have hk1v : k1.val = k.val + 1 := by
    have := Library.add_val hk1
    have : (1#usize : Usize).val = 1 := by decide
    omega
  unfold Slice.update at hy1 a5
  split at hy1
  · simp at hy1
  · obtain rfl := Library.ok_inj hy1
    split at a5
    · simp at a5
    · obtain rfl := Library.ok_inj a5
      simp only [Slice.from_val, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private theorem flows_amend_ge1_b0 (y : Slice U8) (k : Usize) (o n : U16) (y' : Slice U8)
    (hk : 1 ≤ k.val) (ham : flows.amend y k o n = ok y') : y'.val[0]! = y.val[0]! := by
  unfold flows.amend at ham
  obtain ⟨_, _, a1⟩ := Library.bind_ok_inv ham; obtain ⟨_, _, a2⟩ := Library.bind_ok_inv a1
  obtain ⟨_, _, a3⟩ := Library.bind_ok_inv a2; obtain ⟨_, _, a4⟩ := Library.bind_ok_inv a3
  obtain ⟨_, _, a5⟩ := Library.bind_ok_inv a4; obtain ⟨_, _, a6⟩ := Library.bind_ok_inv a5
  obtain ⟨_, _, a7⟩ := Library.bind_ok_inv a6; obtain ⟨_, _, a8⟩ := Library.bind_ok_inv a7
  obtain ⟨_, _, a9⟩ := Library.bind_ok_inv a8; obtain ⟨_, _, a10⟩ := Library.bind_ok_inv a9
  exact flows_put_ge1_b0 y k _ y' hk a10

private theorem flows_write_port_ge1_b0 (y : Slice U8) (a : Usize) (pt : U16) (s : Bool)
    (cs : Usize) (y' : Slice U8) (ha : 1 ≤ a.val) (hcs : 1 ≤ cs.val)
    (hwp : flows.write_port y a pt s cs = ok y') : y'.val[0]! = y.val[0]! := by
  unfold flows.write_port at hwp
  obtain ⟨_, _, w1⟩ := Library.bind_ok_inv hwp
  obtain ⟨y1, hy1, w2⟩ := Library.bind_ok_inv w1
  have h1' := flows_put_ge1_b0 y a pt y1 ha hy1
  cases s with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at w2; obtain rfl := Library.ok_inj w2; exact h1'
  | true => simp only [↓reduceIte] at w2; exact (flows_amend_ge1_b0 y1 cs _ _ y' hcs w2).trans h1'

private theorem flows_write_addresses_b0 (x : Slice U8) (a b : fictionet_core.addresses.Address)
    (res : (U16 × U16) × Slice U8) (hwa : flows.write_addresses x a b = ok res) :
    res.2.val[0]! = x.val[0]! := by
  unfold flows.write_addresses at hwa
  cases a <;> cases b
  · obtain ⟨_, _, h1'⟩ := Library.bind_ok_inv hwa; obtain ⟨_, _, h2'⟩ := Library.bind_ok_inv h1'
    obtain ⟨⟨_, bk1⟩, hm1, h3'⟩ := Library.bind_ok_inv h2'; simp only [Std.uncurry_apply_pair] at h3'
    obtain ⟨_, _, h4'⟩ := Library.bind_ok_inv h3'; obtain ⟨_, _, h5'⟩ := Library.bind_ok_inv h4'
    obtain ⟨⟨_, bk2⟩, hm2, h6'⟩ := Library.bind_ok_inv h5'; simp only [Std.uncurry_apply_pair] at h6'
    obtain ⟨_, _, h7'⟩ := Library.bind_ok_inv h6'; obtain ⟨_, _, h8'⟩ := Library.bind_ok_inv h7'
    obtain ⟨_, _, h9'⟩ := Library.bind_ok_inv h8'; obtain ⟨_, _, h10'⟩ := Library.bind_ok_inv h9'
    obtain ⟨p3, hp3, h11'⟩ := Library.bind_ok_inv h10'; obtain rfl := Library.ok_inj h11'
    exact (flows_amend_ge1_b0 _ _ _ _ _ (by decide) hp3).trans
      ((flows_index_mut_ge1_b0 _ _ _ _ _ _ (by decide) hm2).trans
        (flows_index_mut_ge1_b0 _ _ _ _ _ _ (by decide) hm1))
  · obtain rfl := Library.ok_inj hwa; rfl
  · obtain rfl := Library.ok_inj hwa; rfl
  · obtain ⟨_, _, h1'⟩ := Library.bind_ok_inv hwa; obtain ⟨_, _, h2'⟩ := Library.bind_ok_inv h1'
    obtain ⟨⟨_, bk1⟩, hm1, h3'⟩ := Library.bind_ok_inv h2'; simp only [Std.uncurry_apply_pair] at h3'
    obtain ⟨_, _, h4'⟩ := Library.bind_ok_inv h3'; obtain ⟨_, _, h5'⟩ := Library.bind_ok_inv h4'
    obtain ⟨⟨_, bk2⟩, hm2, h6'⟩ := Library.bind_ok_inv h5'; simp only [Std.uncurry_apply_pair] at h6'
    obtain ⟨_, _, h7'⟩ := Library.bind_ok_inv h6'; obtain ⟨_, _, h8'⟩ := Library.bind_ok_inv h7'
    obtain ⟨_, _, h9'⟩ := Library.bind_ok_inv h8'; obtain ⟨_, _, h10'⟩ := Library.bind_ok_inv h9'
    obtain rfl := Library.ok_inj h10'
    exact (flows_index_mut_ge1_b0 _ _ _ _ _ _ (by decide) hm2).trans
      (flows_index_mut_ge1_b0 _ _ _ _ _ _ (by decide) hm1)

private theorem flows_write_preserves_b0 (p0 : Slice U8) (flow : flows.Flow)
    (r0 : core.result.Result Unit rules.Refusal) (p1 : Slice U8)
    (hfw : flows.write p0 flow = ok (r0, p1)) :
    p1.val[0]! = p0.val[0]! := by
  unfold flows.write at hfw
  obtain ⟨rm, hrm, h1⟩ := Library.bind_ok_inv hfw
  cases rm with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h1
    obtain ⟨_, rfl⟩ := h1; rfl
  | Ok u0 =>
    cases u0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h1
    obtain ⟨rm', hrm', hmay⟩ := Library.ok_of_spec
      (Flows.may_say_spec flows_headerLenSpec flows_sameFamilySpec p0 flow)
    obtain rfl := Library.ok_inj (hrm.symm.trans hrm')
    obtain ⟨⟨at_, upper⟩, hspk, h2⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨⟨at_', upper'⟩, hspk', hsp⟩ := Flows.speaker_ok flows_headerLenSpec p0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hspk.symm.trans hspk'))
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    by_cases hat0 : at_ = 0#usize
    · rw [ite_eq_left hat0] at h3
      let said : Slice U8 := Slice.from (p0.val.drop at_.val) (by
        have := p0.property; simp only [List.length_drop]; scalar_tac)
      have hsaid : said.val = p0.val.drop at_.val := Slice.from_val _ _
      have h0u : (0#usize).val = 0 := by decide
      have hspEq : said = p0 := slice_eq (by rw [hsaid, hat0, h0u, List.drop_zero])
      have hup0 := hspEq ▸ hsp.said_valid said hsaid
      unfold flows.write_direct at h3
      obtain ⟨rp, hrp, wd1⟩ := Library.bind_ok_inv h3
      obtain ⟨rp', hrp', hpv⟩ := Library.ok_of_spec (Flows.ports_of_spec p0 upper hup0)
      obtain rfl := Library.ok_inj (hrp.symm.trans hrp')
      cases rp with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at wd1
        obtain ⟨_, rfl⟩ := wd1; rfl
      | Ok opt =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at wd1
        cases upper with
        | Hidden | Elsewhere _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd1); rfl
        | Here pr at2 =>
          cases opt with
          | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd1); rfl
          | some ports =>
            have hat2_20 : 20 ≤ at2.val := by rcases hup0 with ⟨_, h20, _⟩ | ⟨_, h40, _⟩ <;> omega
            obtain ⟨_, at2', heqU, hpv'⟩ := hpv
            injection heqU with _ hatEq; subst hatEq
            obtain ⟨⟨⟨_, _⟩, p1w⟩, hwa, wd4⟩ := Library.bind_ok_inv wd1
            simp only [Std.uncurry_apply_pair] at wd4
            obtain ⟨cs, hcs, wd5⟩ := Library.bind_ok_inv wd4
            have hcs_ge : at2.val ≤ cs.val := by split at hcs <;> (have := Library.add_val hcs; omega)
            obtain ⟨_, _, wd6⟩ := Library.bind_ok_inv wd5
            obtain ⟨isSum, _, wd7⟩ := Library.bind_ok_inv wd6
            obtain ⟨p2, hp2, wd8⟩ := Library.bind_ok_inv wd7
            have hp2_0 : p2.val[0]! = p1w.val[0]! := by
              split at hp2
              · exact flows_amend_ge1_b0 p1w cs _ _ p2 (by omega) hp2
              · obtain rfl := Library.ok_inj hp2; rfl
            obtain ⟨p3, hp3, wd9⟩ := Library.bind_ok_inv wd8
            have hp3_0 : p3.val[0]! = p2.val[0]! := by
              cases ports with
              | Both a =>
                obtain ⟨rfl, _⟩ := hpv'
                obtain ⟨p4, hp4, hp3'⟩ := Library.bind_ok_inv hp3
                obtain ⟨i2, hi2, hp3''⟩ := Library.bind_ok_inv hp3'
                have hi2v := Library.add_val hi2
                exact (flows_write_port_ge1_b0 p4 i2 _ isSum cs p3 (by omega) (by omega) hp3'').trans
                  (flows_write_port_ge1_b0 p2 a _ isSum cs p4 (by omega) (by omega) hp4)
              | Source a => obtain ⟨ha, _⟩ := hpv'; exact flows_write_port_ge1_b0 p2 a _ isSum cs p3 (by omega) (by omega) hp3
              | Destination a => obtain ⟨ha, _⟩ := hpv'; exact flows_write_port_ge1_b0 p2 a _ isSum cs p3 (by omega) (by omega) hp3
            have hp1_0 : p1.val[0]! = p3.val[0]! := by
              split at wd9
              · obtain ⟨_, _, wd10⟩ := Library.bind_ok_inv wd9
                split at wd10
                · obtain ⟨p4, hp4, wd11⟩ := Library.bind_ok_inv wd10
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd11)
                  exact flows_put_ge1_b0 p3 cs _ p4 (by omega) hp4
                · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd10); rfl
              · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj wd9); rfl
            exact hp1_0.trans (hp3_0.trans (hp2_0.trans (flows_write_addresses_b0 p0 _ _ _ hwa)))
    · rw [ite_eq_right hat0] at h3
      have hposAt : at_.val > 0 := by have : at_.val ≠ 0 := fun hz => hat0 (UScalar.eq_of_val_eq hz); omega
      let said : Slice U8 := Slice.from (p0.val.drop at_.val) (by
        have := p0.property; simp only [List.length_drop]; scalar_tac)
      have hqge := ((hmay rfl).speaker at_ upper said hspk (Slice.from_val _ _)).quoted_ge hposAt
      obtain ⟨⟨src, dst⟩, _, h4⟩ := Library.bind_ok_inv h3
      simp only [Std.uncurry_apply_pair] at h4
      obtain ⟨⟨quoted, qback⟩, hqmut, h5⟩ := Library.bind_ok_inv h4
      simp only [Std.uncurry_apply_pair] at h5
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨⟨r1, q1⟩, _, h7⟩ := Library.bind_ok_inv h6
      simp only [Std.uncurry_apply_pair] at h7
      have hqb0 : (qback q1).val[0]! = p0.val[0]! := by
        simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at hqmut
        split at hqmut
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hqmut)
          simp only [Slice.from_val, List.getElem!_eq_getElem?_getD,
            List.setSlice!_getElem?_prefix p0.val q1.val at_.val 0 hposAt]
        · simp at hqmut
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at h7
        obtain ⟨_, rfl⟩ := h7; exact hqb0
      | Ok u1 =>
        cases u1
        simp only [Std.bind_ok] at h7
        obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
        obtain ⟨cs, hcs, h9⟩ := Library.bind_ok_inv h8
        have hcsv : cs.val = at_.val - 6 := by have := Library.sub_val hcs; scalar_tac
        obtain ⟨p2, hp2, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨⟨⟨_, _⟩, p3⟩, hwa, h11⟩ := Library.bind_ok_inv h10
        simp only [Std.uncurry_apply_pair] at h11
        obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
        obtain ⟨_, _, h13⟩ := Library.bind_ok_inv h12
        have hp30 : p3.val[0]! = p0.val[0]! :=
          (flows_write_addresses_b0 p2 src dst _ hwa).trans
            ((flows_amend_ge1_b0 (qback q1) cs _ _ p2 (by omega) hp2).trans hqb0)
        split at h13
        · obtain ⟨p4, hp4, h14⟩ := Library.bind_ok_inv h13
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h14)
          exact (flows_amend_ge1_b0 p3 cs _ _ p4 (by omega) hp4).trans hp30
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h13); exact hp30

private theorem optionsOkFrom_congr (hA hB : Slice U8) (j : Nat) (hlenAB : hA.length = hB.length)
    (heqAB : ∀ idx, j ≤ idx → idx < hA.length → hA.val[idx]! = hB.val[idx]!)
    (hokA : Effect.Options.OptionsOkFrom hA j) : Effect.Options.OptionsOkFrom hB j := by
  generalize hk : hA.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold Effect.Options.OptionsOkFrom at hokA ⊢
    by_cases hj : j < hA.length
    · have hjB : j < hB.length := by omega
      simp only [hj, ↓reduceDIte] at hokA; simp only [hjB, ↓reduceDIte]
      rw [← heqAB j (Nat.le_refl _) hj]
      split at hokA <;> rename_i hk0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        split at hokA <;> rename_i hk1
        · simp only [hk1, ↓reduceIte]
          exact ih (hA.length - (j + 1)) (by omega) (j + 1)
            (fun idx hge hlt => heqAB idx (by omega) hlt) hokA rfl
        · simp only [hk1, ↓reduceIte]
          obtain ⟨h1lt, h2sz, hle, hrt, hts, hrest⟩ := hokA
          rw [← heqAB (j + 1) (by omega) h1lt]
          refine ⟨by omega, h2sz, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
          · have hrt' := hrt hrk; rw [← heqAB (j + 2) (by omega) (by have := hrt'.1; omega)]; exact hrt'
          · have hts' := hts htk
            rw [← heqAB (j + 2) (by omega) (by have := hts'.1; omega),
                ← heqAB (j + 3) (by omega) (by have := hts'.1; omega)]; exact hts'
          · exact ih (hA.length - (j + hA.val[j + 1]!.val)) (by omega) _
              (fun idx hge hlt => heqAB idx (by omega) hlt) (hrest h2sz) rfl
    · simp only [show ¬ j < hB.length by omega, ↓reduceDIte]

theorem change_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (flow : flows.Flow)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s) :
    ∃ r after, router.Router.change portRoom routeRoom slotRoom rule (recording driver) s flow = ok (r, after) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ AtHandFit slotRoom after ∧
      (AtHandV4Opts slotRoom s → AtHandV4Opts slotRoom after) := by
  obtain ⟨w0, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨hlen_sl, hmax_sl⟩ := hfit.2 _ hhand0
  obtain ⟨octs, hocts, _, _⟩ := Effect.Memory.slot_octets_ok _ hlen_sl
  obtain ⟨o, hread, hreadSpec⟩ := header_read_total octs
  have hkPred : Effect.Header.KindsPredTotal :=
    ⟨Effect.Kinds.is_unicast_ok, Effect.Kinds.is_v4_ok, Effect.Kinds.is_link_local_ok⟩
  obtain ⟨mb, hmb⟩ : ∃ mb,
      (match o with | none => ok false | some seen => table.Table.may_be_told portRoom routeRoom s.table seen) = ok mb := by
    cases o with
    | none => exact ⟨false, rfl⟩
    | some seen =>
      exact Table.may_be_told_ok hPorts routeRoom s.table seen
        (let ⟨b, hb, _⟩ := Library.ok_of_spec (Effect.Header.may_be_told_spec hkPred seen (hreadSpec seen rfl).1); ⟨b, hb⟩)
        (fun s' p a => Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s' p a)
  obtain ⟨sl, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs
  have hsl_eq : sl = (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt := by
    obtain ⟨_, hmut2, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    exact (Library.ok_pair_inj (hqmut.symm.trans hmut2)).1
  let sl1 : memory.Slot MTU := { sl with is_silent := sl.is_silent || (¬ mb) }
  have hlen_sl1 : sl1.len.val ≤ MTU.val := by dsimp only [sl1]; rw [hsl_eq]; exact hlen_sl
  have hmax_sl1 : sl1.len.val ≤ 65575 := by dsimp only [sl1]; rw [hsl_eq]; exact hmax_sl
  have hflow_ok : ∀ (p : Slice U8), p.length = sl1.len.val →
      ∃ r p', flows.write p flow = ok (r, p') ∧ p'.length = p.length := fun p hp => by
    have hmax18 : p.length + 18 ≤ Usize.max := by
      have : 65600 ≤ Usize.max := by scalar_tac
      omega
    obtain ⟨⟨r, p'⟩, hw, hwl⟩ := Flows.write_ok flows_headerLenSpec flows_sameFamilySpec
      Effect.Kinds.same_ok p flow hmax18
    exact ⟨r, p', hw, hwl⟩
  obtain ⟨res, sl2, hsf, hsl2Len, _, _, _, _, _⟩ := Effect.Memory.slot_set_flow_ok sl1 flow hlen_sl1 hflow_ok
  obtain ⟨_, _, hathand2, hs2⟩ := hqspec sl2 (fun hc => by rw [hfit.1] at hc; cases hc)
  refine ⟨res, { s with queue := qback sl2 }, ?_,
    hs2, ⟨hfit.1, fun sl' hsl' => by
      obtain rfl := Library.ok_inj (hathand2.symm.trans hsl')
      rw [hsl2Len]; exact ⟨hlen_sl1, hmax_sl1⟩⟩, fun hv4o sl' hsl' _ hv4' => ?_⟩
  · unfold router.Router.change
    rw [hhand0, Std.bind_ok, hocts, Std.bind_ok, hread, Std.bind_ok]
    dsimp only [sl1] at hsf
    cases o with
    | none =>
      dsimp only at hmb
      obtain rfl := Library.ok_inj hmb
      simp only [Std.bind_ok, hqmut, hsf, Std.uncurry_apply_pair]
    | some seen =>
      dsimp only at hmb
      simp only [hmb, Std.bind_ok, hqmut, hsf, Std.uncurry_apply_pair]
  obtain rfl := Library.ok_inj (hathand2.symm.trans hsl')
  unfold memory.Slot.set_flow at hsf
  obtain ⟨⟨p0, oback⟩, homut, hsf1⟩ := Library.bind_ok_inv hsf
  simp only [Std.uncurry_apply_pair] at hsf1
  obtain ⟨⟨r0, p1⟩, hfw, hsf2⟩ := Library.bind_ok_inv hsf1
  simp only [Std.uncurry_apply_pair] at hsf2
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hsf2)
  obtain ⟨p0', oback', homut', hp0v, hp0l, hoback'⟩ := Effect.Memory.slot_octets_mut_ok sl1 hlen_sl1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (homut.symm.trans homut'))
  have hp1_len : p1.length = p0.length := by
    obtain ⟨_, p1', hw', hl'⟩ := hflow_ok p0 hp0l
    rw [(Library.ok_pair_inj (hfw.symm.trans hw')).2]; exact hl'
  obtain ⟨htake1, hlen1, _, _, _, _, _⟩ := hoback' p1 (hp1_len.trans hp0l)
  have hpos1 : 0 < sl1.len.val := by
    by_contra h0
    have hz : sl1.len.val = 0 := by omega
    have hsame0 : (oback p1).octets.val[0]! = sl1.octets.val[0]! := by
      unfold memory.Slot.octets_mut at homut
      obtain ⟨⟨_, _⟩, hmA, hoA⟩ := Library.bind_ok_inv homut
      simp only [Std.uncurry_apply_pair] at hoA
      obtain ⟨_, hbkA⟩ := Prod.mk.inj (Library.ok_inj hoA)
      rw [← hbkA]
      have hl0 : sl1.len.val ≤ sl1.octets.to_slice.length := by simp [sl1.octets.property]; omega
      simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
        hl0, ↓reduceIte, bind_tc_ok] at hmA
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hmA)
      have hp1z : p1.val = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.length, hp0l, hz] using hp1_len)
      rw [Array.from_slice_val]
      · simp [Slice.from_val, Array.val_to_slice, List.setSlice!, hp1z]
      · simp [Slice.from_val, Array.val_to_slice, List.setSlice!, hp1z, sl1.octets.property]
    have hv4_0 : sl.octets.val[0]!.val / 16 = 4 := by rw [← hsame0]; exact hv4'
    exact absurd (hv4o sl (hsl_eq ▸ hhand0) (hsl_eq ▸ hlen_sl) hv4_0).1 (by omega)
  have hb0_p0 : p0.val[0]! = sl.octets.val[0]! := by
    rw [hp0v]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hpos1]; rfl
  have hb0_p1 : p1.val[0]! = (oback p1).octets.val[0]! := by
    rw [← htake1]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hpos1]
  have hv4_p0 : p0.val[0]!.val / 16 = 4 := by
    rw [← flows_write_preserves_b0 p0 flow r0 p1 hfw, hb0_p1]; exact hv4'
  obtain ⟨hpos0, hihl20, hihl_le, hopts0⟩ := hv4o sl (hsl_eq ▸ hhand0) (hsl_eq ▸ hlen_sl) (hb0_p0 ▸ hv4_p0)
  obtain ⟨_, hp1_0, hp1_opt⟩ := flows_write_v4_preserves_options p0 flow r0 p1 hv4_p0
    (hb0_p0 ▸ hihl20) (by rw [hp0l, hb0_p0]; exact hihl_le) hfw
  have hlenEq1 : (oback p1).len = sl.len := hlen1
  have h0Eq1 : (oback p1).octets.val[0]! = sl.octets.val[0]! := by rw [← hb0_p1, hp1_0, hb0_p0]
  refine ⟨hlenEq1 ▸ hpos0, h0Eq1 ▸ hihl20, hlenEq1 ▸ (h0Eq1 ▸ hihl_le), fun octs' hdr' hocts' hhdr' => ?_⟩
  obtain ⟨octs0', hocts0', hocts0'v, hocts0'l⟩ := Effect.Memory.slot_octets_ok sl (hsl_eq ▸ hlen_sl)
  obtain ⟨hdr0, hhdr0, hhdr0l, _, hhdr0v⟩ := Library.ok_of_spec
    (Effect.Header.header4_spec octs0' (by rw [hocts0'l]; exact hpos0) (by
      have : octs0'.val[0]! = sl.octets.val[0]! := by
        rw [hocts0'v]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hpos0]
      rw [this, hocts0'l]; exact hihl_le))
  have hok0 := hopts0 octs0' hdr0 hocts0' hhdr0
  obtain ⟨octs1', hocts1', hocts1'v, hocts1'l⟩ := Effect.Memory.slot_octets_ok (oback p1) (hlenEq1 ▸ (hsl_eq ▸ hlen_sl))
  obtain rfl := Library.ok_inj (hocts'.symm.trans hocts1')
  obtain ⟨hdr1', hhdr1', hhdr1'l, _, hhdr1'v⟩ := Library.ok_of_spec
    (Effect.Header.header4_spec octs' (by rw [hocts1'l, hlenEq1]; exact hpos0) (by
      have : octs'.val[0]! = sl.octets.val[0]! := by
        rw [hocts1'v, hlenEq1, htake1, hp1_0, hb0_p0]
      rw [this, hocts1'l, hlenEq1]; exact hihl_le))
  obtain rfl := Library.ok_inj (hhdr'.symm.trans hhdr1')
  have hlenH : hdr0.length = hdr'.length := by
    rw [hhdr0l, hhdr1'l]
    have h1' : octs0'.val[0]! = sl.octets.val[0]! := by
      rw [hocts0'v]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hpos0]
    have h2' : octs'.val[0]! = sl.octets.val[0]! := by
      rw [hocts1'v, hlenEq1, htake1]; exact hb0_p1.trans h0Eq1
    rw [h1', h2']
  refine ⟨by rw [← hlenH]; exact hok0.1, by rw [← hlenH]; exact hok0.2.1, ?_⟩
  refine optionsOkFrom_congr hdr0 hdr' 20 hlenH (fun idx hge hlt => ?_) hok0.2.2
  rw [hhdr0v, hhdr1'v, hocts0'v, hocts1'v, hlenEq1, htake1]
  simp only [List.getElem!_eq_getElem?_getD,
    List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt (by omega : idx < hdr'.length)]
  have h1' : (sl.octets.val.take sl.len.val)[idx]? = p0.val[idx]? := by rw [hp0v]
  rw [h1']
  have h2' := hp1_opt idx hge (by
    rw [hhdr0l] at hlt
    have : octs0'.val[0]! = p0.val[0]! := by rw [hocts0'v, hp0v]
    rwa [← this])
  simpa only [List.getElem!_eq_getElem?_getD] using h2'.symm

private theorem pollInv_with_rule {numPorts : Nat} {routes : Routes}
    {s : router.Router Ports Routes Slots R} (r1 : R)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    PollInv portsIn slotsIn slots numPorts routes { s with rule := r1 } :=
  ⟨⟨⟨hs.reach.base.slots_len, hs.reach.base.ports_inv, hs.reach.base.queue_valid⟩,
    hs.reach.waiting_valid, hs.reach.link_now_le, hs.reach.host_limit_le,
    hs.reach.port_limit_le, hs.reach.extra_link⟩, hs.ports_len, hs.routes_eq⟩

theorem ask_received_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule)
    {s : router.Router Ports Routes Slots R}
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s) :
    ∃ r after, router.Router.ask_received portRoom routeRoom slotRoom rule (recording driver) s = ok (r, after) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ AtHandFit slotRoom after := by
  obtain ⟨w0, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨hlen_sl, _⟩ := hfit.2 _ hhand0
  obtain ⟨octs, hocts, _, _⟩ := Effect.Memory.slot_octets_ok _ hlen_sl
  have hpkt := View.of_spec _ octs hocts
  obtain ⟨⟨r, r1, pkt1⟩, hrule⟩ := hRep.received s.rule _
  unfold router.Router.ask_received
  rw [hhand0, Std.bind_ok, hpkt, Std.bind_ok, hrule, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  have hsR := pollInv_with_rule portsIn slotsIn slots r1 hs
  have hfitR : AtHandFit slotRoom { s with rule := r1 } := hfit
  cases r with
  | Err ref =>
    exact ⟨.Err ref, { s with rule := r1 }, by
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, Std.bind_ok], hsR, hfitR⟩
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, View.changed_eq, Std.bind_ok]
    cases _hchP : pkt1.changed with
    | none => exact ⟨.Ok (), { s with rule := r1 }, rfl, hsR, hfitR⟩
    | some flow =>
      obtain ⟨res, after, hch, hafter, hfitA, _⟩ :=
        change_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots flow hsR hfitR
      exact ⟨res, after, hch, hafter, hfitA⟩

theorem ask_routed_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule)
    {s : router.Router Ports Routes Slots R} (hop : rules.Hop)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s) :
    ∃ r after hop1, router.Router.ask_routed portRoom routeRoom slotRoom rule (recording driver) s hop = ok (r, after, hop1) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ AtHandFit slotRoom after ∧
      (AtHandV4Opts slotRoom s → AtHandV4Opts slotRoom after) := by
  obtain ⟨w0, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨hlen_sl, _⟩ := hfit.2 _ hhand0
  obtain ⟨octs, hocts, _, _⟩ := Effect.Memory.slot_octets_ok _ hlen_sl
  have hpkt := View.of_spec _ octs hocts
  obtain ⟨⟨r, r1, pkt1, hop1⟩, hrule⟩ := hRep.routed s.rule _ hop
  unfold router.Router.ask_routed
  rw [hhand0, Std.bind_ok, hpkt, Std.bind_ok, hrule, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  have hsR := pollInv_with_rule portsIn slotsIn slots r1 hs
  have hfitR : AtHandFit slotRoom { s with rule := r1 } := hfit
  cases r with
  | Err ref =>
    exact ⟨.Err ref, { s with rule := r1 }, hop1, by
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, Std.bind_ok], hsR, hfitR, fun h => h⟩
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, View.changed_eq, Std.bind_ok]
    cases _hchP : pkt1.changed with
    | none => exact ⟨.Ok (), { s with rule := r1 }, hop1, rfl, hsR, hfitR, fun h => h⟩
    | some flow =>
      obtain ⟨res, after, hch, hafter, hfitA, hv4A⟩ :=
        change_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots flow hsR hfitR
      exact ⟨res, after, hop1, by simp only [hch, Std.bind_ok, Std.uncurry_apply_pair], hafter, hfitA, hv4A⟩

private theorem stop_unreached_not_pass_ans (st : table.Stop) (f : table.Fate)
    (h : table.Stop.unreached st = ok f) :
    (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
  unfold table.Stop.unreached at h
  cases hf : st.is_followed with
  | true =>
    rw [hf] at h; simp only [↓reduceIte] at h
    obtain rfl := Library.ok_inj h; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | false =>
    rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩

private theorem table_stop_err_not_pass_ans
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen) (f : table.Fate)
    (h : table.Table.stop portRoom routeRoom t from_ seen = ok (.Err f)) :
    (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
  unfold table.Table.stop at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  cases hp : seen.is_plain with
  | true => rw [hp] at h1; simp only [↓reduceIte] at h1; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; cases Library.ok_inj h2
  | false =>
    rw [hp] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; cases Library.ok_inj h4
    | true =>
      simp only [↓reduceIte] at h3
      obtain ⟨isS, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨b1, _, h5⟩ := Library.bind_ok_inv h4
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h5
        obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
        obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
        cases Library.ok_inj h7
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        cases isS with
        | true =>
          simp only [↓reduceIte] at h5
          cases Library.ok_inj h5
          exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; cases Library.ok_inj h6

private theorem table_find_way_err_not_pass_ans
    (t : table.Table Ports Routes) (from_ : rules.Origin) (isMade : Bool) (st : table.Stop) (f : table.Fate)
    (h : (do
      let w ← table.Table.way portRoom routeRoom t from_ isMade st.address
      match w with
      | table.Way.Hop hop =>
        let b ← table.leads_to hop st.address
        if (st.is_strict && st.is_followed) && (¬ b)
        then let f1 ← table.Stop.unreached st; ok (core.result.Result.Err f1)
        else ok (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
      | table.Way.NoRoute =>
        let f1 ← table.Stop.unreached st; ok (core.result.Result.Err f1)
      | table.Way.Never => ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))) = ok (.Err f)) :
    (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
  obtain ⟨w, _, hw⟩ := Library.bind_ok_inv h
  cases w with
  | Hop hop =>
    obtain ⟨b, _, hb⟩ := Library.bind_ok_inv hw
    split at hb
    · obtain ⟨f1, hf1, h2⟩ := Library.bind_ok_inv hb
      obtain rfl := core.result.Result.Err.inj (Library.ok_inj h2)
      exact stop_unreached_not_pass_ans st f1 hf1
    · cases Library.ok_inj hb
  | NoRoute =>
    obtain ⟨f1, hf1, h2⟩ := Library.bind_ok_inv hw
    obtain rfl := core.result.Result.Err.inj (Library.ok_inj h2)
    exact stop_unreached_not_pass_ans st f1 hf1
  | Never =>
    obtain rfl := core.result.Result.Err.inj (Library.ok_inj hw)
    exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩

private theorem table_find_err_not_pass_ans
    (t : table.Table Ports Routes) (from_ : rules.Origin) (isMade : Bool) (seen : header.Seen) (f : table.Fate)
    (h : table.Table.find portRoom routeRoom t from_ isMade seen = ok (.Err f)) :
    (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
  have hbranch : ∀ (h0 : (match seen.fault with
      | none =>
        if isMade then do
          let stop ← table.Stop.at seen.destination
          let w ← table.Table.way portRoom routeRoom t from_ isMade stop.address
          match w with
          | table.Way.Hop hop =>
            let b ← table.leads_to hop stop.address
            if (stop.is_strict && stop.is_followed) && (¬ b)
            then let f1 ← table.Stop.unreached stop; ok (core.result.Result.Err f1)
            else ok (core.result.Result.Ok ({ stop := stop.address, hop } : table.Found))
          | table.Way.NoRoute =>
            let f1 ← table.Stop.unreached stop; ok (core.result.Result.Err f1)
          | table.Way.Never => ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))
        else do
          let r ← table.Table.stop portRoom routeRoom t from_ seen
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let w ← table.Table.way portRoom routeRoom t from_ isMade val.address
            match w with
            | table.Way.Hop hop =>
              let b ← table.leads_to hop val.address
              if (val.is_strict && val.is_followed) && (¬ b)
              then let f1 ← table.Stop.unreached val; ok (core.result.Result.Err f1)
              else ok (core.result.Result.Ok ({ stop := val.address, hop } : table.Found))
            | table.Way.NoRoute =>
              let f1 ← table.Stop.unreached val; ok (core.result.Result.Err f1)
            | table.Way.Never => ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              table.Found (core.convert.FromSame table.Fate) residual
      | some octet => ok (core.result.Result.Err (table.Fate.Tell table.End.Malformed (message.Report.Wrong octet)))) =
      ok (.Err f)),
      (∀ held, f ≠ .Pass held) ∧ (∀ me, f ≠ .Answer me) := by
    intro h0
    cases hf : seen.fault with
    | some _ => rw [hf] at h0; cases Library.ok_inj h0; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
    | none =>
      rw [hf] at h0; dsimp only at h0
      cases isMade with
      | true =>
        simp only [↓reduceIte] at h0
        obtain ⟨st, _, h1⟩ := Library.bind_ok_inv h0
        exact table_find_way_err_not_pass_ans portRoom routeRoom t from_ true st f h1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        obtain ⟨r, hr, h1⟩ := Library.bind_ok_inv h0
        cases r with
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h1
          exact table_find_way_err_not_pass_ans portRoom routeRoom t from_ false val f h1
        | Err f1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok, Std.bind_ok] at h1
          obtain rfl := core.result.Result.Err.inj (Library.ok_inj h1)
          exact table_stop_err_not_pass_ans portRoom routeRoom t from_ seen f1 hr
  unfold table.Table.find at h
  cases from_ with
  | Host =>
    dsimp only at h
    cases hf : seen.fault with
    | some _ => rw [hf] at h; cases Library.ok_inj h; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
    | none =>
      rw [hf] at h; dsimp only at h
      obtain ⟨st, _, h1⟩ := Library.bind_ok_inv h
      exact table_find_way_err_not_pass_ans portRoom routeRoom t .Host isMade st f h1
  | Port p =>
    dsimp only at h
    cases isMade with
    | true => simp only [↓reduceIte] at h; exact hbranch h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
      obtain ⟨owns, _, h2⟩ := Library.bind_ok_inv h1
      cases owns with
      | true => simp only [↓reduceIte] at h2; cases Library.ok_inj h2; exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; exact hbranch h2

theorem judge_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (isMade : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s) :
    ∃ fate after, router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s isMade = ok (fate, after) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ AtHandFit slotRoom after ∧
      (∀ held, fate = .Pass held →
        AtHandV4Opts slotRoom after ∧
        ∀ sl, queue.Queue.impl.at_hand slotRoom after.queue = ok sl →
          9 ≤ sl.len.val ∧ WaitingSlotValid { sl with held }) ∧
      (∀ me, fate = .Answer me →
        ∀ sl, queue.Queue.impl.at_hand slotRoom after.queue = ok sl →
          ((∃ a, me = .V4 a) → 22 ≤ sl.len.val) ∧ ((∃ a, me = .V6 a) → 42 ≤ sl.len.val)) := by
  unfold router.Router.judge
  obtain ⟨_, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨r, s1, hrec1, hs1, hfit1⟩ :=
    ask_received_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hRep hs hfit
  rw [hhand0, Std.bind_ok, hrec1, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases r with
  | Err ref =>
    cases ref with
    | Drop =>
      exact ⟨.Drop .Refused, s1, by dsimp only; simp only [Effect.Router.refused_ok, Std.bind_ok],
        hs1, hfit1, (fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
    | Reject =>
      exact ⟨.Tell .Refused .Refused, s1, by dsimp only; simp only [Effect.Router.refused_ok, Std.bind_ok],
        hs1, hfit1, (fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | Ok _ =>
    dsimp only
    obtain ⟨_, _, hv1, _⟩ := hs1.reach.base.queue_valid
    have hhand1 := Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt
    obtain ⟨hlen1, _⟩ := hfit1.2 _ hhand1
    obtain ⟨octs1, hocts1, hocts1v, hocts1l⟩ := Effect.Memory.slot_octets_ok _ hlen1
    obtain ⟨o1, hread1, hread1Spec⟩ := header_read_total octs1
    rw [hhand1, Std.bind_ok, hocts1, Std.bind_ok, hread1, Std.bind_ok]
    cases o1 with
    | none =>
      exact ⟨.Drop .Malformed, s1, rfl, hs1, hfit1, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | some seen1 =>
      dsimp only
      obtain ⟨hval1, hle1, hpos1, hb0_1, hv4_1, _⟩ := hread1Spec seen1 rfl
      obtain ⟨r1, hfind1, hfault1⟩ :=
        table_find_poll_ok portRoom routeRoom portsIn routesIn hPorts hRoutes s1.table
          ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).origin isMade seen1 hval1
      rw [hfind1, Std.bind_ok]
      cases r1 with
      | Err fate =>
        have hnotPassAns := table_find_err_not_pass_ans portRoom routeRoom s1.table
          ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).origin isMade seen1 fate hfind1
        exact ⟨fate, s1, rfl, hs1, hfit1,
          fun h heq => absurd heq (hnotPassAns.1 h), fun m hm => absurd hm (hnotPassAns.2 m)⟩
      | Ok found =>
        dsimp only
        have hfaultNone : seen1.fault = none := hfault1 found rfl
        have hv4o1 : AtHandV4Opts slotRoom s1 := by
          intro sl1 hsl1 _ hv4s1
          have hsl1_eq := Library.ok_inj (hhand1.symm.trans hsl1)
          rw [hsl1_eq] at hocts1 hocts1v hocts1l
          have hposSl1 : 0 < sl1.len.val := by omega
          have hocts1b0 : octs1.val[0]! = sl1.octets.val[0]! := by
            rw [hocts1v]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hposSl1]
          have hv4Oct1 : octs1.val[0]!.val / 16 = 4 := hocts1b0 ▸ hv4s1
          have hv4Src1 := hv4_1.mpr hv4Oct1
          rcases hval1 with ⟨_, _, _, _, _, _, hihl20, hihlLe, _, hopts1⟩ | ⟨_, _, hsrc6, _⟩
          · have hpref1 := header_read_v4_prefix octs1 seen1 hread1 hv4Oct1
            have hb0eq : seen1.octets.val[0]! = sl1.octets.val[0]! := hb0_1.trans hocts1b0
            refine ⟨hposSl1, hb0eq ▸ hihl20, by rw [← hb0eq]; omega, fun octs' hdr' hocts' hhdr' => ?_⟩
            obtain rfl := Library.ok_inj (hocts1.symm.trans hocts')
            obtain ⟨hdrS, hhdrS, hhdrSl, _, hhdrSv⟩ := Library.ok_of_spec
              (Effect.Header.header4_spec seen1.octets (by omega) hihlLe)
            obtain ⟨hdrO, hhdrO, hhdrOl, _, hhdrOv⟩ := Library.ok_of_spec
              (Effect.Header.header4_spec octs1 (by omega) (by rw [← hb0_1]; omega))
            obtain rfl := Library.ok_inj (hhdr'.symm.trans hhdrO)
            have hhdrEq : hdr' = hdrS := slice_eq (by
              rw [hhdrOv, hhdrSv, hhdrOl, hhdrSl, hb0_1, hpref1, List.take_take,
                Nat.min_eq_left (by rw [← hb0_1]; exact hihlLe)])
            rw [hhdrEq]; exact hopts1 hfaultNone hdrS hhdrS
          · obtain ⟨_, hc⟩ := hv4Src1; rw [hsrc6] at hc; cases hc
        obtain ⟨r2, s2, hop', hrout2, hs2, hfit2, hv4o2Fn⟩ :=
          ask_routed_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
            hPorts hSlots hRep found.hop hs1 hfit1
        have hv4o2 : AtHandV4Opts slotRoom s2 := hv4o2Fn hv4o1
        rw [hrout2, Std.bind_ok]
        simp only [Std.uncurry_apply_pair]
        cases r2 with
        | Err ref =>
          cases ref with
          | Drop =>
            exact ⟨.Drop .Refused, s2, by dsimp only; simp only [Effect.Router.refused_ok, Std.bind_ok],
              hs2, hfit2, (fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
          | Reject =>
            exact ⟨.Tell .Refused .Refused, s2, by dsimp only; simp only [Effect.Router.refused_ok, Std.bind_ok],
              hs2, hfit2, (fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
        | Ok _ =>
          dsimp only
          obtain ⟨_, _, hv2, _⟩ := hs2.reach.base.queue_valid
          have hhand2 := Queue.at_hand_spec hSlots s2.queue hv2.at_hand_lt
          obtain ⟨hlen2, hmax2⟩ := hfit2.2 _ hhand2
          obtain ⟨octs2, hocts2, hocts2v, hocts2l⟩ := Effect.Memory.slot_octets_ok _ hlen2
          obtain ⟨o2, hread2, hread2Spec⟩ := header_read_total octs2
          rw [hhand2, Std.bind_ok, hocts2, Std.bind_ok, hread2, Std.bind_ok]
          cases o2 with
          | none =>
            exact ⟨.Drop .Malformed, s2, rfl, hs2, hfit2, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
          | some seen2 =>
            dsimp only
            obtain ⟨hval2, hle2, hpos2, hb0_2, hv4_2, _⟩ := hread2Spec seen2 rfl
            obtain ⟨fate, hsettle, hpass, hans⟩ :=
              table_settle_poll_ok portRoom routeRoom portsIn hPorts hPlaces s2.table
                ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).origin isMade
                seen2 found hop' hs2.reach.base.ports_inv hval2
            refine ⟨fate, s2, by rw [hsettle, Std.bind_ok], hs2, hfit2, fun held hheld => ⟨hv4o2, fun sl2 hsl2 => ?_⟩,
              fun me hme sl2 hsl2 => ?_⟩
            · have hsl2_eq := Library.ok_inj (hhand2.symm.trans hsl2)
              rw [hsl2_eq] at hocts2v hocts2l hmax2
              obtain ⟨hsent0, hv4hop⟩ := hpass held hheld
              have h20Sl2 : 20 ≤ sl2.len.val := by
                have := Effect.Header.validSeen_len_ge20 hval2; omega
              have hposSl2 : 0 < sl2.len.val := by omega
              have hocts2b0 : octs2.val[0]! = sl2.octets.val[0]! := by
                rw [hocts2v]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hposSl2]
              refine ⟨by omega,
                { len_pos := hposSl2
                  len_le_max := hmax2
                  v4_valid := fun hv4s2 => ?_
                  v4_hop_v4 := fun hv4s2 port' addr' hhop => ?_
                  non4_sent := fun _ => by dsimp only; rw [hsent0]; decide }⟩
              · have hv4Src2 := hv4_2.mpr (hocts2b0 ▸ hv4s2)
                rcases hval2 with ⟨_, _, _, _, _, _, hihl20, hihlLe, _, _⟩ | ⟨_, _, hsrc6, _⟩
                · have hb0eq : seen2.octets.val[0]! = sl2.octets.val[0]! := hb0_2.trans hocts2b0
                  rw [hb0eq] at hihl20 hihlLe
                  refine ⟨hihl20, ?_⟩
                  dsimp only; rw [hsent0]
                  have : (0#usize).val = 0 := by decide
                  omega
                · obtain ⟨_, hc⟩ := hv4Src2; rw [hsrc6] at hc; cases hc
              · have hv4Src2 := hv4_2.mpr (hocts2b0 ▸ hv4s2)
                have hv4Dst2 : ∃ b, seen2.destination = .V4 b := by
                  rcases hval2 with ⟨_, b, _, hdst, _⟩ | ⟨_, _, hsrc6, _⟩
                  · exact ⟨b, hdst⟩
                  · obtain ⟨_, hc⟩ := hv4Src2; rw [hsrc6] at hc; cases hc
                exact hv4hop hv4Dst2 port' addr' hhop
            · obtain rfl := Library.ok_inj (hhand2.symm.trans hsl2)
              obtain ⟨h4, h6⟩ := hans me hme
              exact ⟨fun h => by have := h4 h; omega, fun h => by have := h6 h; omega⟩

end PollChange

end RouterProofs.Top

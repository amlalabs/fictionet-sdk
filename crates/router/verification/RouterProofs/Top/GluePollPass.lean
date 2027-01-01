import RouterProofs.Top.GluePollGo

/-! # Amortized `go_a_hop`, `send_made`, `pass_made`, and `leave`

Provides:
- `glue_go_a_hop_work` (non-IPv4 fast path `≤ 30`, IPv4 `≤ 3085 + 1496 * P`),
- `glue_send_made_false_work` and `glue_pass_made_false_work` (plain IPv4 `69#u8`
  and non-IPv4, used by `Device::send` and `Router::fail`),
- `glue_send_made_true_amortized` and `glue_pass_made_true_amortized` (plain IPv4
  `69#u8` and non-IPv4, used by `Router::take`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

set_option autoImplicit false

namespace RouterProofs.Top

section PassBounded
unseal _root_.Counted.Bounded
private theorem pass_bounded_of_run {α : Type _} {t : _root_.Counted.C α} {K : Nat}
    (h : ∀ r c, t.run = ok (r, c) → c ≤ K) : Bounded t K := h
end PassBounded

private theorem pass_optionsOkFrom_congr (h1 h2 : Slice U8) (j : Nat)
    (hlen : h1.length = h2.length)
    (heq : ∀ idx, j ≤ idx → idx < h1.length → h1.val[idx]! = h2.val[idx]!)
    (hok : Effect.Options.OptionsOkFrom h1 j) : Effect.Options.OptionsOkFrom h2 j := by
  generalize hk : h1.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold Effect.Options.OptionsOkFrom at hok ⊢
    by_cases hj : j < h1.length
    · have hj2 : j < h2.length := by omega
      simp only [hj, ↓reduceDIte] at hok
      simp only [hj2, ↓reduceDIte]
      have hkj : h1.val[j]! = h2.val[j]! := heq j (Nat.le_refl _) hj
      rw [← hkj]
      split at hok <;> rename_i hk0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        split at hok <;> rename_i hk1
        · simp only [hk1, ↓reduceIte]
          exact ih (h1.length - (j + 1)) (by omega) (j + 1)
            (fun idx hge hlt => heq idx (by omega) hlt) hok rfl
        · simp only [hk1, ↓reduceIte]
          obtain ⟨h1lt, h2sz, hle, hrt, hts, hrest⟩ := hok
          have hsz : h1.val[j + 1]! = h2.val[j + 1]! := heq (j + 1) (by omega) h1lt
          rw [← hsz]
          refine ⟨by omega, h2sz, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
          · have hrt' := hrt hrk
            have h2lt : j + 2 < h1.length := by have := hrt'.1; omega
            rw [← heq (j + 2) (by omega) h2lt]
            exact hrt'
          · have hts' := hts htk
            have h2lt : j + 2 < h1.length := by have := hts'.1; omega
            have h3lt : j + 3 < h1.length := by have := hts'.1; omega
            rw [← heq (j + 2) (by omega) h2lt, ← heq (j + 3) (by omega) h3lt]
            exact hts'
          · exact ih (h1.length - (j + h1.val[j + 1]!.val)) (by omega) _
              (fun idx hge hlt => heq idx (by omega) hlt) (hrest h2sz) rfl
    · have hj2 : ¬ j < h2.length := by omega
      simp only [hj2, ↓reduceDIte]

section GluePassMade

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

theorem glue_go_a_hop_work (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} {from_ : rules.Origin} {hop : rules.Hop}
    {len : Nat} {b0 : U8}
    (hs : RouterBaseInv portsIn slotsIn slots s)
    (hmeta : AtHandMeta slotRoom s len b0) (h20 : 20 ≤ len) (hmtu : len ≤ MTU.val)
    (hv4o : AtHandV4Opts slotRoom s)
    (hhop4 : b0.val / 16 = 4 → hop = .Host ∨ ∃ p a4, hop = .Port p (.V4 a4)) :
    Bounded (Counted.router.Router.go_a_hop portRoom routeRoom slotRoom rule (recording driver) s from_ hop)
      (if b0.val / 16 ≠ 4 then 30 else 3085 + 1496 * (portsIn s.table.ports).length) := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.octets_mut.cost +
      Counted.header.ipv4_header_len.cost ≤ 25 := by cost_norm; omega
  unfold Counted.router.Router.go_a_hop
  refine Bounded.bind_tick_sub ?_ (by split <;> omega)
  refine Bounded.bind_sub (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue) (fun pr cm hm => ?_) (by split <;> omega)
  obtain ⟨sl, _⟩ := pr
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, _)).mpr ⟨cm, hm⟩
  obtain ⟨_, _, hv0, _⟩ := hs.queue_valid
  have hah : queue.Queue.impl.at_hand slotRoom s.queue = ok sl := by
    obtain ⟨_, hm2, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    rw [(Library.ok_pair_inj (hmutNat.symm.trans hm2)).1]
    exact Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨hslL, hslB0⟩ := hmeta sl hah
  refine Bounded.bind_sub (Counted.memory.Slot.octets_mut.bounded sl) (fun pr1 cm1 hm1 => ?_) (by split <;> omega)
  obtain ⟨octs, _⟩ := pr1
  have homutNat := (Counted.memory.Slot.octets_mut.erase sl (octs, _)).mpr ⟨cm1, hm1⟩
  obtain ⟨hoL, hoB0, _⟩ := slot_octets_mut_meta hslL hslB0 (by omega) hmtu homutNat
  refine Bounded.bind_lift fun b hd0 => Bounded.bind_lift fun ver hver => ?_
  have hverV : ver.val = b0.val / 16 := by
    have h0v : (0#usize : Usize).val = 0 := rfl
    have h16 : 2 ^ (4#i32).toNat = 16 := by decide
    have hoVL : octs.val.length = len := hoL
    obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 0#usize (by omega))
    have hbx : b = x := Library.ok_inj (hd0.symm.trans hx)
    obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec (x := x) (y := 4#i32) (by decide) (by decide))
    have hvy : ver = y := Library.ok_inj (hver.symm.trans (by rw [hbx]; exact hy))
    rw [hvy, hyv, hxe, ← getElem!_pos octs.val (0#usize).val (by omega), h0v, hoB0, Nat.shiftRight_eq_div_pow, h16]
  by_cases hne : (ver != 4#u8) = true
  · rw [ite_eq_left hne]
    exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
  · rw [ite_eq_right hne]
    have hv4 : b0.val / 16 = 4 := by
      have heq' : ver = 4#u8 := by by_contra h; exact hne (bne_iff_ne.mpr h)
      rw [← hverV, heq']; rfl
    simp only [hv4, ne_eq, not_true_eq_false, ↓reduceIte]
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun octs1 hupd => ?_
    have ho1L : octs1.length = len := by
      unfold Slice.update at hupd; split at hupd
      · simp at hupd
      · obtain rfl := Library.ok_inj hupd; simp [Slice.length, hoL]
    have ho1B0 : octs1.val[0]! = b0 := by
      unfold Slice.update at hupd; split at hupd
      · simp at hupd
      · obtain rfl := Library.ok_inj hupd
        simp only [Slice.from_val, List.getElem!_eq_getElem?_getD]
        rw [List.getElem?_set_ne (by decide), ← List.getElem!_eq_getElem?_getD, hoB0]
    refine Bounded.bind_sub (Counted.header.ipv4_header_len.bounded octs1) (fun ihl cihl hihl => ?_) (by omega)
    have hihlNat := (Counted.header.ipv4_header_len.erase octs1 ihl).mpr ⟨cihl, hihl⟩
    obtain ⟨ihl', hihl', hihlV, hihl60⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec octs1 (by omega))
    obtain rfl := Library.ok_inj (hihlNat.symm.trans hihl')
    refine Bounded.bind_sub (K₁ := 2880 + 1496 * (portsIn s.table.ports).length) ?_ (fun octs2 _ _ => ?_) (by omega)
    · bound_ite
      · refine Bounded.bind_lift fun pr2 hpr2 => ?_
        obtain ⟨s1, _⟩ := pr2
        have hokS1 : Effect.Options.OptionsOk s1 := by
          obtain ⟨_, _, hihl4, hoptsSl⟩ := hv4o sl hah (by omega) (hslB0 ▸ hv4)
          obtain ⟨octR, hoctR, hoctRv, hoctRl⟩ := Effect.Memory.slot_octets_ok sl (by omega)
          have h0eq : octR.val[0]! = b0 := by
            rw [hoctRv, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
              ← List.getElem!_eq_getElem?_getD, hslB0]
          have hihl_le : (octR.val[0]!.val % 16) * 4 ≤ octR.length := by
            rw [h0eq, hoctRl]; rw [hslB0] at hihl4; exact hihl4
          obtain ⟨hdr0, hhdr0, hhdr0len, _, hhdr0v⟩ := Library.ok_of_spec (Effect.Header.header4_spec octR (by omega) hihl_le)
          have hok0 := hoptsSl octR hdr0 hoctR hhdr0
          have hs1eq : s1.length = hdr0.length ∧ ∀ i, 20 ≤ i → i < s1.length → s1.val[i]! = hdr0.val[i]! := by
            have hs1v : s1.val = octs1.val.take ihl.val := by
              simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hpr2
              split at hpr2
              · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hpr2; simp [Slice.from_val, List.slice]
              · simp at hpr2
            have hhdr0l : hdr0.length = ihl.val := by
              rw [hhdr0len, hihlV, ho1B0, h0eq]
            have hihl_le_len : ihl.val ≤ len := by
              rw [hihlV, ho1B0]; rw [hslB0, hslL] at hihl4; exact hihl4
            refine ⟨by rw [Slice.length, hs1v, List.length_take, hhdr0l]; have : octs1.val.length = len := ho1L; omega,
              fun i hi20 hilt => ?_⟩
            have hilt' : i < ihl.val := by
              rw [Slice.length, hs1v, List.length_take] at hilt; omega
            rw [hs1v, hhdr0v, hhdr0l]
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hilt']
            have ho1_eq : octs1.val[i]? = octs.val[i]? := by
              unfold Slice.update at hupd; split at hupd
              · simp at hupd
              · obtain rfl := Library.ok_inj hupd
                have h8v : (8#usize : Usize).val = 8 := rfl
                rw [Slice.from_val, List.getElem?_set_ne (by omega)]
            have hoct_eq : octs.val[i]? = octR.val[i]? := by
              have hoV : octs.val = sl.octets.val.take sl.len.val := by
                unfold memory.Slot.octets_mut at homutNat
                obtain ⟨⟨_, _⟩, ham, heq⟩ := Library.bind_ok_inv homutNat
                obtain ⟨rfl, _⟩ := Library.ok_pair_inj heq
                exact (glue_array_index_mut_range_to sl.octets sl.len _ _ ham).2.1
              rw [hoV, hoctRv]
            rw [ho1_eq, hoct_eq]
          exact ⟨by rw [hs1eq.1]; exact hok0.1, by rw [hs1eq.1]; exact hok0.2.1,
            pass_optionsOkFrom_congr hdr0 s1 20 hs1eq.1.symm
              (fun i hi hlt => (hs1eq.2 i hi (by omega)).symm) hok0.2.2⟩
        exact Bounded.bind_sub (glue_table_write_options_work portRoom routeRoom portsIn hPorts s.table s1 from_ hop hokS1 (hhop4 hv4))
          (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      · exact Bounded.pure_le _ _
    · refine Bounded.bind_lift fun pr3 hpr3 => ?_
      obtain ⟨s1, _⟩ := pr3
      have hs1l : s1.length ≤ 60 := by
        have h1 := (_root_.Counted.len_index_mut_range_to hpr3).1; dsimp only at h1
        omega
      exact Bounded.bind_sub ((Counted.cuts.seal.work s1).mono (K' := 180) (by omega))
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem glue_send_made_false_work
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} {len : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hslen : (slotsIn s.queue.slots).length = (slotsIn slots).length)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hb0 : b0 = 69#u8 ∨ b0.val / 16 ≠ 4) :
    Bounded (Counted.router.Router.send_made portRoom routeRoom slotRoom rule (recording driver) s false)
      ((if b0 = 69#u8 then 5870 + 2 * len else 7928 + 28 * len) +
        40 * (slotsIn slots).length + 488 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length) := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost ≤ 20 := by cost_norm; omega
  unfold Counted.router.Router.send_made
  refine Bounded.bind_tick_sub ?_ (by split <;> omega)
  refine Bounded.bind_sub (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue) (fun pr cm hm => ?_) (by split <;> omega)
  obtain ⟨sl, back⟩ := pr
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, back)).mpr ⟨cm, hm⟩
  obtain ⟨b0m, hb0m, hback0⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hb0m)
  obtain ⟨hset1, hv1⟩ := hback0 { sl with time := s.table.now }
  have hslMeta : sl.len.val = len ∧ sl.octets.val[0]! = b0 := by
    obtain ⟨_, hbM, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
    have h1 := (Library.ok_pair_inj (hmutNat.symm.trans hbM)).1
    exact hmeta sl (by rw [h1]; exact Queue.at_hand_spec hSlots s.queue hv.at_hand_lt)
  have hmeta1 : AtHandMeta slotRoom { s with queue := back { sl with time := s.table.now } } len b0 := by
    intro slX hslX
    obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
    obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hmutNat.symm.trans hbM)
    have h1 := Queue.at_hand_spec hSlots _ hv1.at_hand_lt
    obtain rfl := Library.ok_inj (hslX.symm.trans h1)
    have hget : (slotsIn (back { sl with time := s.table.now }).slots)[(back { sl with time := s.table.now }).at_hand.val]'hv1.at_hand_lt =
        { sl with time := s.table.now } := by
      simp only [hbEq, (hspM _).2.2.2.2, (hspM _).1]
      exact List.getElem_set_self (by rw [List.length_set]; exact hv.at_hand_lt)
    rw [hget]; exact hslMeta
  have hlen1 : (slotsIn (back { sl with time := s.table.now }).slots).length = (slotsIn slots).length := by
    rw [hset1, List.length_set]; exact hslen
  apply pass_bounded_of_run
  intro res ctot htot
  obtain ⟨⟨f, sJ⟩, cJ, cG, hJ, hG, rfl⟩ := _root_.Counted.run_bind_inv_explicit htot
  have hjudgeB : sJ.table = s.table ∧ (slotsIn sJ.queue.slots).length = (slotsIn slots).length ∧
      Queue.Valid slotsIn sJ.queue sJ.read_by_net w fr ∧
      cJ ≤ (if b0 = 69#u8 then 5770 + 2 * len else 7828 + 28 * len) +
        484 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
    rcases hb0 with rfl | hne4
    · simp only [↓reduceIte]
      obtain ⟨ht, _, _, hslenJ, hvJ, _, _, hcJ⟩ :=
        glue_judge_made_plainV4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
          hPorts hRoutes hSlots (s := { s with queue := back { sl with time := s.table.now } })
          hv1 hidx hmeta1 hpos hmtu hmax hJ
      exact ⟨ht, hslenJ.trans hlen1, hvJ, hcJ⟩
    · have hne69 : b0 ≠ 69#u8 := fun h => hne4 (by rw [h]; decide)
      simp only [hne69, ↓reduceIte]
      obtain ⟨ht, _, _, hslenJ, hvJ, _, _, hcJ⟩ :=
        glue_judge_made_non4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
          hPorts hRoutes hSlots (s := { s with queue := back { sl with time := s.table.now } })
          hv1 hidx hmeta1 hne4 hpos hmtu hmax hJ
      exact ⟨ht, hslenJ.trans hlen1, hvJ, hcJ⟩
  obtain ⟨htJ, hslenJ, hvJ, hcJ⟩ := hjudgeB
  cases f with
  | Answer _ | Tell _ _ | Drop _ =>
    have hcG := (pollRunPureInv hG).2
    by_cases h69 : b0 = 69#u8 <;> simp only [h69, ↓reduceIte] at hcJ ⊢ <;> omega
  | Pass held =>
    have hcG := (glue_go_false_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots held hvJ hslenJ).run_le hG
    rw [htJ] at hcG
    by_cases h69 : b0 = 69#u8 <;> simp only [h69, ↓reduceIte] at hcJ ⊢ <;> omega

theorem glue_pass_made_false_work
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} {from_ : rules.Origin} {octets : Slice U8}
    (hs : RouterBaseInv portsIn slotsIn slots s)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hpos : 0 < octets.length) (hmtu : octets.length ≤ MTU.val) (hmax : octets.length ≤ 65575)
    (hb0 : octets.val[0]! = 69#u8 ∨ octets.val[0]!.val / 16 ≠ 4) :
    Bounded (Counted.router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octets false)
      ((if octets.val[0]! = 69#u8 then 5890 + 3 * octets.length else 7948 + 29 * octets.length) +
        40 * (slotsIn slots).length + 488 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length) := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost + 2 ≤ 20 := by cost_norm; omega
  unfold Counted.router.Router.pass_made
  refine Bounded.bind_tick_sub ?_ (by split <;> omega)
  refine Bounded.bind_sub (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue) (fun pr cm hm => ?_) (by split <;> omega)
  obtain ⟨sl, back⟩ := pr
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, back)).mpr ⟨cm, hm⟩
  refine Bounded.bind_sub (Work.Memory.slot_fill_work sl octets) (fun sl1 cf hf => ?_) (by split <;> omega)
  have hfillNat := (Counted.memory.Slot.fill.erase sl octets sl1).mpr ⟨cf, hf⟩
  obtain ⟨sl1', hfill', hl1', htake1', _, _, _, _, _⟩ := Effect.Memory.slot_fill_ok sl octets hmtu
  obtain rfl := Library.ok_inj (hfillNat.symm.trans hfill')
  have hsl1_b0 : sl1.octets.val[0]! = octets.val[0]! := by
    simp only [List.getElem!_eq_getElem?_getD]
    rw [← List.getElem?_take_of_lt hpos, htake1']
  obtain ⟨w, fr, hv, _⟩ := hs.queue_valid
  obtain ⟨b0m, hb0m, hback0⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hb0m)
  obtain ⟨hset1, hv1⟩ := hback0 { sl1 with origin := from_ }
  have hmeta1 : AtHandMeta slotRoom { s with queue := back { sl1 with origin := from_ } }
      octets.length octets.val[0]! := by
    intro slX hslX
    obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
    obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hmutNat.symm.trans hbM)
    have h1 := Queue.at_hand_spec hSlots _ hv1.at_hand_lt
    obtain rfl := Library.ok_inj (hslX.symm.trans h1)
    have hget : (slotsIn (back { sl1 with origin := from_ }).slots)[(back { sl1 with origin := from_ }).at_hand.val]'hv1.at_hand_lt =
        { sl1 with origin := from_ } := by
      simp only [hbEq, (hspM _).2.2.2.2, (hspM _).1]
      exact List.getElem_set_self (by rw [List.length_set]; exact hv.at_hand_lt)
    rw [hget]; exact ⟨by rw [hl1', Slice.len_val], hsl1_b0⟩
  exact (glue_send_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hPorts hRoutes hSlots (s := { s with queue := back { sl1 with origin := from_ } })
    hv1 hidx (by rw [hset1, List.length_set]; exact hs.slots_len) hmeta1 hpos hmtu hmax hb0).mono (by
      dsimp only; split <;> omega)

theorem glue_send_made_true_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {len c : Nat} {b0 : U8}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hb0 : b0 = 69#u8 ∨ b0.val / 16 ≠ 4)
    (hrun : (Counted.router.Router.send_made portRoom routeRoom slotRoom rule (recording driver) s true).run =
      ok (s', c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      (if b0 = 69#u8 then 6850 + K_want4 + 15 * len
       else 9108 + K_wrap6 + max K_want4 K_want6 + 29 * len) +
      440 * (slotsIn slots).length + 488 * (portsIn s.table.ports).length +
      42 * (routesIn s.table.routes).length := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost ≤ 20 := by cost_norm; omega
  have hnatAll := (Counted.router.Router.send_made.erase portRoom routeRoom slotRoom rule (recording driver)
    s true s').mpr ⟨c, hrun⟩
  have hfitS : AtHandFit slotRoom s :=
    ⟨hlent, fun sl hsl => by obtain ⟨hl, _⟩ := hmeta sl hsl; exact ⟨by omega, by omega⟩⟩
  obtain ⟨s'0, hsm0, hinv0, hlent0⟩ :=
    send_made_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces true (PollInv.mk hs rfl rfl) hfitS
  obtain rfl := Library.ok_inj (hnatAll.symm.trans hsm0)
  have hsz' : RouterSizedInv portsIn routesIn n s' :=
    ⟨by rw [hinv0.ports_len]; exact hsz.1, by rw [hinv0.routes_eq]; exact hsz.2.1,
     by rw [hinv0.routes_eq, Effect.Router.send_made_index hnatAll]; exact hsz.2.2⟩
  refine ⟨hinv0.reach, hlent0, hsz', ?_⟩
  unfold Counted.router.Router.send_made at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨sl, back⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue).run_le h2
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, back)).mpr ⟨c2, h2⟩
  obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
  obtain ⟨slP, qbackP, hmutP, _, hqspecP⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots (PollInv.mk hs rfl rfl)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hmutP)
  obtain ⟨_, _, hathand1, hinv1⟩ := hqspecP { sl with time := s.table.now } (fun hc => by rw [hlent] at hc; cases hc)
  have hslMeta : sl.len.val = len ∧ sl.octets.val[0]! = b0 := by
    obtain ⟨_, hbM, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    have h1' := (Library.ok_pair_inj (hmutNat.symm.trans hbM)).1
    exact hmeta sl (by rw [h1']; exact Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt)
  have hmeta1 : AtHandMeta slotRoom { s with queue := back { sl with time := s.table.now } } len b0 := by
    intro slX hslX; obtain rfl := Library.ok_inj (hathand1.symm.trans hslX); exact hslMeta
  have hpot1 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s with queue := back { sl with time := s.table.now } } =
      gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
    waitingSum_at_hand_mut hSlots (slotPot K_wrap6 K_want4 K_want6) hv0 hmutNat { sl with time := s.table.now }
  obtain ⟨w1, fr1, hv1, _⟩ := hinv1.reach.base.queue_valid
  obtain ⟨⟨f, sJ⟩, cJ, cG, hJ, hG, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hJnat := (Counted.router.Router.judge.erase portRoom routeRoom slotRoom rule (recording driver)
    { s with queue := back { sl with time := s.table.now } } true (f, sJ)).mpr ⟨cJ, hJ⟩
  have hfit1 : AtHandFit slotRoom { s with queue := back { sl with time := s.table.now } } :=
    ⟨hlent, fun slX hslX => by obtain ⟨hl, _⟩ := hmeta1 slX hslX; exact ⟨by omega, by omega⟩⟩
  obtain ⟨f0, sJ0, hJ0, hinvJ, hfitJ, hpassJ, _⟩ :=
    judge_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep true hinv1 hfit1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hJnat.symm.trans hJ0)
  have hjudgeInfo : sJ.table = s.table ∧
      gluePot K_wrap6 K_want4 K_want6 slotsIn sJ = gluePot K_wrap6 K_want4 K_want6 slotsIn s ∧
      AtHandMeta slotRoom sJ len b0 ∧
      cJ ≤ (if b0 = 69#u8 then 5770 + 2 * len else 7828 + 28 * len) +
        484 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
    rcases hb0 with rfl | hne4
    · simp only [↓reduceIte]
      obtain ⟨ht, _, _, _, _, hws, hmJ, hcJ⟩ :=
        glue_judge_made_plainV4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
          hPorts hRoutes hSlots hv1 hsz.2.2 hmeta1 hpos hmtu hmax hJ
      exact ⟨ht, (hws _).trans hpot1, hmJ, hcJ⟩
    · have hne69 : b0 ≠ 69#u8 := fun h => hne4 (by rw [h]; decide)
      simp only [hne69, ↓reduceIte]
      obtain ⟨ht, _, _, _, _, hws, hmJ, hcJ⟩ :=
        glue_judge_made_non4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
          hPorts hRoutes hSlots hv1 hsz.2.2 hmeta1 hne4 hpos hmtu hmax hJ
      exact ⟨ht, (hws _).trans hpot1, hmJ, hcJ⟩
  obtain ⟨htJ, hpotJ, hmJ, hcJ⟩ := hjudgeInfo
  cases f with
  | Answer _ | Tell _ _ | Drop _ =>
    obtain ⟨rfl, hcG⟩ := pollRunPureInv hG
    rw [hpotJ]
    by_cases h69 : b0 = 69#u8 <;> simp only [h69, ↓reduceIte] at hcJ ⊢ <;> omega
  | Pass held =>
    obtain ⟨_, _, hvJ, _⟩ := hinvJ.reach.base.queue_valid
    have hahJ := Queue.at_hand_spec hSlots sJ.queue hvJ.at_hand_lt
    obtain ⟨hJlen, hJb0⟩ := hmJ _ hahJ
    have hszJ : RouterSizedInv portsIn routesIn n sJ :=
      ⟨by rw [hinvJ.ports_len]; exact hsz.1, by rw [hinvJ.routes_eq]; exact hsz.2.1,
       by rw [htJ]; exact hsz.2.2⟩
    obtain ⟨_, _, _, hcG⟩ := glue_go_true_amortized driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hSlots hWork hPlaces hFrame hinvJ.reach hfitJ.1 hszJ hahJ (by rw [hJlen]; exact hmtu)
      ((hpassJ held rfl).2 _ hahJ).2 hG
    have hslotB : slotPot K_wrap6 K_want4 K_want6 { (slotsIn sJ.queue.slots)[sJ.queue.at_hand.val]'hvJ.at_hand_lt with held } ≤
        if b0 = 69#u8 then 13 * len + (600 + K_want4) else len + (800 + K_wrap6 + max K_want4 K_want6) := by
      rcases hb0 with rfl | hne4
      · simp only [↓reduceIte]
        have hp : isPlainV4Slot { (slotsIn sJ.queue.slots)[sJ.queue.at_hand.val]'hvJ.at_hand_lt with held } = true := by
          unfold isPlainV4Slot; dsimp only; rw [hJb0]; decide
        have h1 := slotPot_plainV4_le K_wrap6 K_want4 K_want6 _ hp
        dsimp only at h1; rw [hJlen] at h1; exact h1
      · have hne69 : b0 ≠ 69#u8 := fun h => hne4 (by rw [h]; decide)
        simp only [hne69, ↓reduceIte]
        have hn4 : isV4Slot { (slotsIn sJ.queue.slots)[sJ.queue.at_hand.val]'hvJ.at_hand_lt with held } = false := by
          unfold isV4Slot; dsimp only; rw [hJb0]; simp [hne4]
        have h1 := slotPot_non4_le K_wrap6 K_want4 K_want6 _ hn4
        dsimp only at h1; rw [hJlen] at h1; exact h1
    rw [hpotJ, htJ] at hcG
    by_cases h69 : b0 = 69#u8 <;> simp only [h69, ↓reduceIte] at hslotB hcJ ⊢ <;> omega

theorem glue_pass_made_true_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {from_ : rules.Origin} {octets : Slice U8} {c : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hpos : 0 < octets.length) (hmtu : octets.length ≤ MTU.val) (hmax : octets.length ≤ 65575)
    (hb0 : octets.val[0]! = 69#u8 ∨ octets.val[0]!.val / 16 ≠ 4)
    (hrun : (Counted.router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver)
      s from_ octets true).run = ok (s', c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      (if octets.val[0]! = 69#u8 then 6870 + K_want4 + 16 * octets.length
       else 9128 + K_wrap6 + max K_want4 K_want6 + 30 * octets.length) +
      440 * (slotsIn slots).length + 488 * (portsIn s.table.ports).length +
      42 * (routesIn s.table.routes).length := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost + 2 ≤ 20 := by cost_norm; omega
  unfold Counted.router.Router.pass_made at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨sl, back⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue).run_le h2
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, back)).mpr ⟨c2, h2⟩
  obtain ⟨sl1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (Work.Memory.slot_fill_work sl octets).run_le h4
  have hfillNat := (Counted.memory.Slot.fill.erase sl octets sl1).mpr ⟨c4, h4⟩
  obtain ⟨sl1', hfill', hl1', htake1', _, _, _, _, _⟩ := Effect.Memory.slot_fill_ok sl octets hmtu
  obtain rfl := Library.ok_inj (hfillNat.symm.trans hfill')
  have hsl1_b0 : sl1.octets.val[0]! = octets.val[0]! := by
    simp only [List.getElem!_eq_getElem?_getD]
    rw [← List.getElem?_take_of_lt hpos, htake1']
  obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
  obtain ⟨slP, qbackP, hmutP, _, hqspecP⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots (PollInv.mk hs rfl rfl)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hmutP)
  obtain ⟨_, _, hathand1, hinv1⟩ := hqspecP { sl1 with origin := from_ } (fun hc => by rw [hlent] at hc; cases hc)
  have hmeta1 : AtHandMeta slotRoom { s with queue := back { sl1 with origin := from_ } }
      octets.length octets.val[0]! := by
    intro slX hslX; obtain rfl := Library.ok_inj (hathand1.symm.trans hslX)
    exact ⟨by rw [hl1', Slice.len_val], hsl1_b0⟩
  have hpot1 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s with queue := back { sl1 with origin := from_ } } =
      gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
    waitingSum_at_hand_mut hSlots (slotPot K_wrap6 K_want4 K_want6) hv0 hmutNat { sl1 with origin := from_ }
  obtain ⟨hs', hl', hsz', hc5⟩ := glue_send_made_true_amortized driver portRoom routeRoom slotRoom
    portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
    hinv1.reach hlent hsz hmeta1 hpos hmtu hmax hb0 h5
  rw [hpot1] at hc5
  exact ⟨hs', hl', hsz', by by_cases h69 : octets.val[0]! = 69#u8 <;> simp only [h69, ↓reduceIte] at hc5 ⊢ <;> omega⟩

theorem glue_array1280_index_range_to_meta (out : Array U8 1280#usize) (len : Usize) (s : Slice U8)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := len } = ok s)
    (hpos : 0 < len.val) :
    s.length = len.val ∧ s.val[0]! = out.val[0]! := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · rename_i hle
    obtain rfl := Library.ok_inj h
    have hle' : len.val ≤ out.val.length := by simp only [Slice.length, Array.val_to_slice] at hle; exact hle
    refine ⟨by simp [Slice.length, Slice.from_val, Array.val_to_slice, List.slice]; have := out.property; scalar_tac, ?_⟩
    simp only [Slice.from_val, Array.val_to_slice, List.slice, Nat.sub_zero, List.drop_zero,
      List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hpos]
  · simp at h

theorem glue_better_hop_v6 {s : router.Router Ports Routes Slots R}
    {from_ : rules.Origin} {hop : rules.Hop} {better : message.Neighbor}
    {len : Nat} {b0 : U8}
    (hmeta : AtHandMeta slotRoom s len b0) (hne4 : b0.val / 16 ≠ 4)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val)
    (hbet : router.Router.better_hop portRoom routeRoom slotRoom rule (recording driver) s from_ hop =
      ok (some better)) :
    ∃ b6, better.address = .V6 b6 := by
  unfold router.Router.better_hop at hbet
  obtain ⟨sl, hsl, b1⟩ := Library.bind_ok_inv hbet
  obtain ⟨hslL, hslB0⟩ := hmeta sl hsl
  obtain ⟨oct, hoct, b2⟩ := Library.bind_ok_inv b1
  obtain ⟨_, hoB0⟩ := slot_octets_meta hslL hslB0 hpos hmtu hoct
  obtain ⟨o, hread, b3⟩ := Library.bind_ok_inv b2
  cases o with
  | none => cases Library.ok_inj b3
  | some seen =>
    dsimp only at b3
    obtain ⟨o0, ho0, hsp0⟩ := header_read_total oct
    obtain ⟨_, _, _, _, hv4iff, _⟩ := hsp0 seen (Library.ok_inj (ho0.symm.trans hread))
    have hnotV4 : ∀ x, seen.source ≠ .V4 x := fun x hx =>
      hne4 (by rw [← hoB0]; exact hv4iff.mp ⟨x, hx⟩)
    unfold table.Table.better_hop at b3
    cases from_ with
    | Host => cases Library.ok_inj b3
    | Port arr =>
      dsimp only at b3
      cases hop with
      | Host => cases Library.ok_inj b3
      | Port port addr =>
        dsimp only at b3
        split at b3
        · cases Library.ok_inj b3
        · obtain ⟨_, _, t1⟩ := Library.bind_ok_inv b3
          obtain ⟨bOwn, _, t2⟩ := Library.bind_ok_inv t1
          cases bOwn with
          | true => simp only [↓reduceIte] at t2; cases Library.ok_inj t2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at t2
            obtain ⟨op, _, t3⟩ := Library.bind_ok_inv t2
            cases op with
            | none => cases Library.ok_inj t3
            | some used =>
              dsimp only at t3
              cases addr with
              | V4 o4 =>
                dsimp only at t3
                obtain ⟨bsh, hbsh, t5⟩ := Library.bind_ok_inv t3
                cases bsh with
                | false => simp only [Bool.false_eq_true, ↓reduceIte] at t5; cases Library.ok_inj t5
                | true =>
                  obtain ⟨x, hx⟩ := is_shared_v4_forces_v4 used seen.source o4 hbsh
                  exact absurd hx (hnotV4 x)
              | V6 o6 =>
                dsimp only at t3
                have hnb : ∀ n, interface.Used.neighbor used (.V6 o6) = ok n → n.address = .V6 o6 := by
                  intro n hn; unfold interface.Used.neighbor at hn
                  simp only [lift, Std.bind_ok] at hn
                  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hn
                  obtain rfl := Library.ok_inj h1; rfl
                obtain ⟨_, _, t5⟩ := Library.bind_ok_inv t3
                split at t5
                · obtain ⟨_, _, t6⟩ := Library.bind_ok_inv t5
                  split at t6
                  · obtain ⟨bll, _, t7⟩ := Library.bind_ok_inv t6
                    cases bll with
                    | true =>
                      simp only [↓reduceIte] at t7
                      obtain ⟨_, _, t8⟩ := Library.bind_ok_inv t7
                      split at t8
                      · obtain ⟨n, hn, t9⟩ := Library.bind_ok_inv t8
                        obtain rfl := Option.some.inj (Library.ok_inj t9)
                        exact ⟨o6, hnb n hn⟩
                      · cases Library.ok_inj t8
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at t7
                      obtain ⟨bs, _, t8⟩ := Library.bind_ok_inv t7
                      cases bs with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte] at t8; cases Library.ok_inj t8
                      | true =>
                        simp only [↓reduceIte] at t8
                        obtain ⟨_, _, t9⟩ := Library.bind_ok_inv t8
                        split at t9
                        · obtain ⟨n, hn, t10⟩ := Library.bind_ok_inv t9
                          obtain rfl := Option.some.inj (Library.ok_inj t10)
                          exact ⟨o6, hnb n hn⟩
                        · cases Library.ok_inj t9
                  · cases Library.ok_inj t6
                · cases Library.ok_inj t5

theorem glue_better_hop_step (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} {from_ : rules.Origin} {hop : rules.Hop}
    {o : Option message.Neighbor} {c len : Nat} {b0 : U8}
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val)
    (hrun : (Counted.router.Router.better_hop portRoom routeRoom slotRoom rule (recording driver)
      s from_ hop).run = ok (o, c)) :
    (∀ better, o = some better → b0.val / 16 ≠ 4 → ∃ b6, better.address = .V6 b6) ∧
    c ≤ (if b0.val / 16 = 4 then 7380 else 680) + 89 * (portsIn s.table.ports).length := by
  have hfix : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.memory.Slot.impl.octets.cost ≤ 20 := by
    cost_norm; omega
  have hnat := (Counted.router.Router.better_hop.erase portRoom routeRoom slotRoom rule (recording driver)
    s from_ hop o).mpr ⟨c, hrun⟩
  refine ⟨fun better ho hne4 => glue_better_hop_v6 driver portRoom routeRoom slotRoom rule
    hmeta hne4 hpos hmtu (ho ▸ hnat), ?_⟩
  unfold Counted.router.Router.better_hop at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  have hahNat := (Counted.queue.Queue.impl.at_hand.erase slotRoom s.queue sl).mpr ⟨c2, h2⟩
  obtain ⟨hslL, hslB0⟩ := hmeta sl hahNat
  obtain ⟨oct, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (Counted.memory.Slot.impl.octets.bounded sl).run_le h4
  have hoctNat := (Counted.memory.Slot.impl.octets.erase sl oct).mpr ⟨c4, h4⟩
  obtain ⟨_, hoB0⟩ := slot_octets_meta hslL hslB0 hpos hmtu hoctNat
  obtain ⟨or, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have hc6 : c6 ≤ if b0.val / 16 = 4 then 6860 else 160 := by
    by_cases h4 : b0.val / 16 = 4
    · simp only [h4, ↓reduceIte]; exact (header_read_tight_work oct).run_le h6
    · simp only [h4, ↓reduceIte]; exact (header_read_non4_work oct (Or.inr (hoB0 ▸ h4))).run_le h6
  cases or with
  | none =>
    have hc7 := (pollRunPureInv h7).2
    by_cases h4 : b0.val / 16 = 4 <;> simp only [h4, ↓reduceIte] at hc6 ⊢ <;> omega
  | some seen =>
    have hc7 := (glue_table_better_hop_work portRoom routeRoom portsIn hPorts s.table from_ seen hop).run_le h7
    by_cases h4 : b0.val / 16 = 4 <;> simp only [h4, ↓reduceIte] at hc6 ⊢ <;> omega

open scoped Classical in
theorem glue_report_step (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    {s s' : router.Router Ports Routes Slots R} {from_ : rules.Origin} {rep : message.Report}
    {out0 out : Array U8 1280#usize} {told : Option Usize} {c len : Nat} {b0 : U8}
    (hs : PollReachInv portsIn slotsIn slots s)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val)
    (hrun : (Counted.router.Router.report portRoom routeRoom slotRoom rule (recording driver)
      s from_ rep out0).run = ok ((told, s', out), c)) :
    s'.queue = s.queue ∧ s'.is_lent = s.is_lent ∧ s'.read_by_net = s.read_by_net ∧
    s'.table.index = s.table.index ∧
    PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes s' ∧
    (∀ rlen, told = some rlen →
      rlen.val ≤ MTU.val ∧
      (b0.val / 16 = 4 → 28 ≤ rlen.val ∧ rlen.val ≤ 576 ∧ out.val[0]! = 69#u8) ∧
      (b0.val / 16 ≠ 4 → 48 ≤ rlen.val ∧ rlen.val ≤ 1280 ∧ out.val[0]!.val / 16 = 6)) ∧
    c ≤ (if b0.val / 16 = 4
         then 8900 + 435 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
         else match rep with
           | .Redirect better =>
             (if ∃ b6, better.address = fictionet_core.addresses.Address.V6 b6
              then 5808 + 32 * len + 346 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
              else 8058 + 32 * len + 2549 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length)
           | _ => 8058 + 32 * len + 2549 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length) := by
  have hfix : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.memory.Slot.impl.octets.cost ≤ 20 := by
    cost_norm; omega
  unfold Counted.router.Router.report at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  have hahNat := (Counted.queue.Queue.impl.at_hand.erase slotRoom s.queue sl).mpr ⟨c2, h2⟩
  obtain ⟨hslL, hslB0⟩ := hmeta sl hahNat
  cases hslS : sl.is_silent with
  | true =>
    simp only [hslS, ↓reduceIte] at h3
    obtain ⟨heq, hc3⟩ := pollRunPureInv h3
    obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
    refine ⟨rfl, rfl, rfl, rfl, PollInv.mk hs rfl rfl, (fun _ h => by cases h), ?_⟩
    by_cases h4 : b0.val / 16 = 4 <;> simp only [h4, ↓reduceIte]
    · omega
    · cases rep with
      | Redirect better =>
        by_cases hb6 : ∃ b6, better.address = fictionet_core.addresses.Address.V6 b6 <;>
          simp only [hb6, ↓reduceIte] <;> omega
      | NoRoute | OutOfHops | NoAnswer | StaysOnLink | TooBig _ | RouteFailed | Wrong _ | OffRoute | Refused =>
        dsimp only; omega
  | false =>
    simp only [hslS, Bool.false_eq_true, ↓reduceIte] at h3
    obtain ⟨oct, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
    have hc4 := (Counted.memory.Slot.impl.octets.bounded sl).run_le h4
    have hoctNat := (Counted.memory.Slot.impl.octets.erase sl oct).mpr ⟨c4, h4⟩
    obtain ⟨hoL, hoB0⟩ := slot_octets_meta hslL hslB0 hpos hmtu hoctNat
    obtain ⟨or, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hrNat := (Counted.header.read.erase oct or).mpr ⟨c6, h6⟩
    have hc6 : c6 ≤ if b0.val / 16 = 4 then 6860 else 160 := by
      by_cases hv4 : b0.val / 16 = 4
      · simp only [hv4, ↓reduceIte]; exact (header_read_tight_work oct).run_le h6
      · simp only [hv4, ↓reduceIte]; exact (header_read_non4_work oct (Or.inr (hoB0 ▸ hv4))).run_le h6
    cases or with
    | none =>
      obtain ⟨heq, hc7⟩ := pollRunPureInv h7
      obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      refine ⟨rfl, rfl, rfl, rfl, PollInv.mk hs rfl rfl, (fun _ h => by cases h), ?_⟩
      by_cases hv4 : b0.val / 16 = 4 <;> simp only [hv4, ↓reduceIte] at hc6 ⊢
      · omega
      · cases rep with
        | Redirect better =>
          by_cases hb6 : ∃ b6, better.address = fictionet_core.addresses.Address.V6 b6 <;>
            simp only [hb6, ↓reduceIte] <;> omega
        | NoRoute | OutOfHops | NoAnswer | StaysOnLink | TooBig _ | RouteFailed | Wrong _ | OffRoute | Refused =>
          dsimp only; omega
    | some seen =>
      obtain ⟨o0, ho0, hsp0⟩ := header_read_total oct
      obtain ⟨hvs, hle, _, _, hv4iff, _⟩ := hsp0 seen (Library.ok_inj (ho0.symm.trans hrNat))
      obtain ⟨⟨t1, tb1, out1⟩, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
      have hrepNat := (Counted.table.Table.report.erase portRoom routeRoom s.table from_ seen rep MTU out0
        (t1, tb1, out1)).mpr ⟨c8, h8⟩
      obtain ⟨heq, hc9⟩ := pollRunPureInv h9
      obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      obtain ⟨t1', tb1', out1', hrep0, _, hinv1⟩ :=
        table_report_poll_ok portRoom routeRoom portsIn routesIn slotsIn slots hPorts hRoutes
          from_ seen rep out0 (PollInv.mk hs rfl rfl) hvs
      have hrepEq := Library.ok_inj (hrepNat.symm.trans hrep0)
      obtain ⟨rfl, hrepEq2⟩ := Prod.mk.inj hrepEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrepEq2
      refine ⟨rfl, rfl, rfl, Effect.Router.table_report_index hrepNat, hinv1, fun rlen hrl => ?_, ?_⟩
      · subst hrl
        obtain ⟨hmost, h4fb, h6fb⟩ := table_report_first_byte hrepNat
        refine ⟨hmost, fun hv4 => ?_, fun hne4 => ?_⟩
        · obtain ⟨a4, ha4⟩ := hv4iff.mpr (by rw [hoB0]; exact hv4); exact h4fb a4 ha4
        · have hv6 : ∃ a6, seen.source = .V6 a6 := by
            rcases hvs with ⟨a4, _, hsrc4, _⟩ | ⟨a6, _, hsrc6, _⟩
            · exact absurd (by rw [← hoB0]; exact hv4iff.mp ⟨a4, hsrc4⟩) hne4
            · exact ⟨a6, hsrc6⟩
          obtain ⟨a6, ha6⟩ := hv6; exact h6fb a6 ha6
      · by_cases hv4 : b0.val / 16 = 4
        · simp only [hv4, ↓reduceIte] at hc6 ⊢
          obtain ⟨a4, ha4⟩ := hv4iff.mpr (by rw [hoB0]; exact hv4)
          have hc8 := (glue_table_report_v4_work portRoom routeRoom portsIn routesIn hPorts hRoutes
            s.table from_ seen rep MTU out0 hidx a4 ha4).run_le h8
          omega
        · simp only [hv4, ↓reduceIte] at hc6 ⊢
          cases rep with
          | Redirect better =>
            by_cases hb6 : ∃ b6, better.address = fictionet_core.addresses.Address.V6 b6
            · simp only [hb6, ↓reduceIte]
              obtain ⟨b6, hb6eq⟩ := hb6
              have hc8 := (glue_table_report_v6_redirect_work portRoom routeRoom portsIn routesIn hPorts hRoutes
                s.table from_ seen better MTU out0 hidx b6 hb6eq).run_le h8
              omega
            · simp only [hb6, ↓reduceIte]
              have hc8 := (glue_table_report_v6_any_work portRoom routeRoom portsIn routesIn hPorts hRoutes
                s.table from_ seen (.Redirect better) MTU out0 hidx).run_le h8
              omega
          | NoRoute | OutOfHops | NoAnswer | StaysOnLink | TooBig _ | RouteFailed | Wrong _ | OffRoute | Refused =>
            dsimp only
            have hc8 := (glue_table_report_v6_any_work portRoom routeRoom portsIn routesIn hPorts hRoutes
              s.table from_ seen _ MTU out0 hidx).run_le h8
            omega

end GluePassMade

end RouterProofs.Top

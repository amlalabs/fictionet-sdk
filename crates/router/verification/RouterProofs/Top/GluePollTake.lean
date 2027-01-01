import RouterProofs.Top.GluePollPassTrue
import RouterProofs.Top.RecordingPass

/-! # Amortized `Router::take` step bound

Discharges `PollSendStateContract.take_step`
(`≤ takeAmortizedCap n.ports n.routes S MTU.val n.length`) by splitting
`receive_frame` into `NoFrame`, `Nothing`, `Malformed`, and `Packet`,
bounding `bytes.length ≤ n.length` from the recording port log, and combining
`is_for_many` with `glue_pass_true_amortized`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

set_option autoImplicit false

namespace RouterProofs.Top

section GlueTake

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

private theorem glue_is_for_many_work (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} {len : Nat} {b0 : U8}
    (hmeta : AtHandMeta slotRoom s len b0) (hpos : 0 < len) (hmtu : len ≤ MTU.val) :
    Bounded (Counted.router.Router.is_for_many portRoom routeRoom slotRoom rule (recording driver) s)
      ((if b0.val / 16 = 4 then 6880 else 180) + 46 * (portsIn s.table.ports).length) := by
  have hfix : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.memory.Slot.impl.octets.cost ≤ 10 := by
    cost_norm; omega
  unfold Counted.router.Router.is_for_many
  refine Bounded.mono ?_ (show 1 + (Counted.queue.Queue.impl.at_hand.cost +
      (Counted.memory.Slot.impl.octets.cost +
        ((if b0.val / 16 = 4 then 6860 else 160) + (10 + 46 * (portsIn s.table.ports).length)))) ≤
      (if b0.val / 16 = 4 then 6880 else 180) + 46 * (portsIn s.table.ports).length by
    by_cases hv4 : b0.val / 16 = 4 <;> simp only [hv4, ↓reduceIte] <;> omega)
  apply Bounded.bind_tick
  refine Bounded.bind_dep (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue) fun sl c1 h1 => ?_
  obtain ⟨hslL, hslB0⟩ := hmeta sl ((Counted.queue.Queue.impl.at_hand.erase slotRoom s.queue sl).mpr ⟨c1, h1⟩)
  refine Bounded.bind_dep (Counted.memory.Slot.impl.octets.bounded sl) fun oct c2 h2 => ?_
  obtain ⟨_, hoB0⟩ := slot_octets_meta hslL hslB0 hpos hmtu ((Counted.memory.Slot.impl.octets.erase sl oct).mpr ⟨c2, h2⟩)
  by_cases hv4 : b0.val / 16 = 4
  · simp only [hv4, ↓reduceIte]
    refine Bounded.bind (header_read_tight_work oct) fun o => ?_
    cases o with
    | none => exact Bounded.pure_le _ _
    | some seen => exact glue_table_is_for_many_work portRoom routeRoom portsIn hPorts s.table seen
  · simp only [hv4, ↓reduceIte]
    refine Bounded.bind (header_read_non4_work oct (Or.inr (hoB0 ▸ hv4))) fun o => ?_
    cases o with
    | none => exact Bounded.pure_le _ _
    | some seen => exact glue_table_is_for_many_work portRoom routeRoom portsIn hPorts s.table seen

private theorem glue_copy_step {sl0 sl1 : memory.Slot MTU} {bytes : Slice U8}
    {ver : U8} {isForOne : Bool} {came : router.Came} {c : Nat}
    (hrun : (Counted.router.copy sl0 bytes ver isForOne).run = ok ((came, sl1), c)) :
    came ≠ .NoFrame ∧ came ≠ .Nothing ∧
    (∀ b, came = .Packet b →
      0 < sl1.len.val ∧ sl1.len.val ≤ MTU.val ∧ sl1.len.val ≤ 65575 ∧
      (sl1.octets.val[0]!.val / 16 = 4 → sl1.len.val ≤ 65535) ∧
      sl1.octets.val[0]!.val / 16 = ver.val ∧
      c ≤ (if ver = 4#u8 then 6890 else 190) + sl1.len.val) ∧
    (came = .Malformed → c ≤ 6890) := by
  unfold Counted.router.copy at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨o, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hrNat := (Counted.header.read.erase bytes o).mpr ⟨c2, h2⟩
  have hc2Any := (header_read_tight_work bytes).run_le h2
  cases o with
  | none =>
    obtain ⟨heq, hc3⟩ := pollRunPureInv h3; obtain ⟨rfl, _⟩ := Prod.mk.inj heq
    exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h), fun _ => by omega⟩
  | some seen =>
    obtain ⟨o0, ho0, hsp0⟩ := header_read_total bytes
    obtain ⟨hvs, _, hposB, hb0eq, hv4iff, _⟩ := hsp0 seen (Library.ok_inj (ho0.symm.trans hrNat))
    obtain ⟨b0, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
    obtain ⟨hb0ok, hc4⟩ := pollRunLiftInv h4
    obtain ⟨b0', hb0', hb0'eq⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 0#usize hposB)
    obtain rfl := Library.ok_inj (hb0ok.symm.trans hb0')
    have hb0val : b0 = bytes.val[0]! := by
      rw [hb0'eq, ← getElem!_pos bytes.val (0#usize).val hposB, show (0#usize : Usize).val = 0 from rfl]
    obtain ⟨sh, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    obtain ⟨hshok, hc6⟩ := pollRunLiftInv h6
    obtain ⟨sh', hsh', hsh'eq, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    obtain rfl := Library.ok_inj (hshok.symm.trans hsh')
    have hshVal : sh.val = bytes.val[0]!.val / 16 := by
      have h16 : 2 ^ (4#i32).toNat = 16 := by decide
      rw [hsh'eq, hb0val, Nat.shiftRight_eq_div_pow, h16]
    by_cases hcond : ((sh = ver) && (Slice.len seen.octets <= MTU)) = true
    · rw [ite_eq_left hcond] at h7
      have hcond' := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
      obtain ⟨hshVer, hlenLe⟩ := hcond'
      have hfit : seen.octets.length ≤ MTU.val := by rw [← Slice.len_val]; exact hlenLe
      obtain ⟨sl1', c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
      have hc8 := (Work.Memory.slot_fill_work sl0 seen.octets).run_le h8
      have hfillNat := (Counted.memory.Slot.fill.erase sl0 seen.octets sl1').mpr ⟨c8, h8⟩
      obtain ⟨sl1'', hfill'', hl1'', htake1'', _, _, _, _, _⟩ := Effect.Memory.slot_fill_ok sl0 seen.octets hfit
      obtain rfl := Library.ok_inj (hfillNat.symm.trans hfill'')
      obtain ⟨heq, hc9⟩ := pollRunPureInv h9; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h20 : 20 ≤ seen.octets.length := Effect.Header.validSeen_len_ge20 hvs
      have hmax : seen.octets.length ≤ 65575 := Effect.Header.validSeen_len_le hvs
      have hsl1_b0 : sl1.octets.val[0]! = bytes.val[0]! := by
        rw [← hb0eq]; simp only [List.getElem!_eq_getElem?_getD]
        rw [← List.getElem?_take_of_lt (by omega : 0 < seen.octets.length), htake1'']
      have hverEq : sl1.octets.val[0]!.val / 16 = ver.val := by
        rw [hsl1_b0, ← hshVal, hshVer]
      have hv4_65535 : sl1.octets.val[0]!.val / 16 = 4 → sl1.len.val ≤ 65535 := by
        intro h4
        obtain ⟨a4, ha4⟩ := hv4iff.mpr (hsl1_b0 ▸ h4)
        rcases hvs with ⟨_, _, _, _, _, h65, _⟩ | ⟨_, _, hs6, _⟩
        · rw [hl1'', Slice.len_val]; exact h65
        · rw [ha4] at hs6; cases hs6
      refine ⟨(fun h => by cases h), (fun h => by cases h),
        fun _ _ => ⟨by rw [hl1'', Slice.len_val]; omega, by rw [hl1'', Slice.len_val]; exact hfit,
          by rw [hl1'', Slice.len_val]; exact hmax, hv4_65535, hverEq, ?_⟩, fun h => by cases h⟩
      by_cases hv4 : ver = 4#u8
      · simp only [hv4, ↓reduceIte]; rw [hl1'', Slice.len_val]; omega
      · simp only [hv4, ↓reduceIte]
        have hne4 : bytes.val[0]!.val / 16 ≠ 4 := by
          intro h4; exact hv4 (UScalar.eq_of_val_eq (by rw [← hshVer, hshVal, h4]; rfl))
        have hc2' := (header_read_non4_work bytes (Or.inr hne4)).run_le h2
        rw [hl1'', Slice.len_val]; omega
    · rw [ite_eq_right hcond] at h7
      obtain ⟨heq, hc7⟩ := pollRunPureInv h7; obtain ⟨rfl, _⟩ := Prod.mk.inj heq
      exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h), fun _ => by omega⟩

theorem glue_take_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    (hK4 : K_arrive_up + 2 * K_want4 ≤ 1380)
    (hK6 : K_arrive_up + 2 * K_wrap6 + 2 * max K_want4 K_want6 ≤ 48000)
    (hKdone : K_arrive_done ≤ 77000)
    (hKb : K_arrive_b ≤ 128)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {port : Usize} {hm : Bool} {c : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hframes : ∀ f ∈ (recordAt (portsIn s'.table.ports) port.val).1.drop
        (recordAt (portsIn s.table.ports) port.val).1.length, f.length ≤ n.length)
    (hrun : (Counted.router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port).run =
      ok ((hm, s'), c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      takeAmortizedCap n.ports n.routes (slotsIn slots).length MTU.val n.length := by
  have htakeNat := (Counted.router.Router.take.erase portRoom routeRoom slotRoom rule (recording driver)
    s port (hm, s')).mpr ⟨c, hrun⟩
  obtain ⟨hm0, s0, htake0, hinvEnd, hlEnd⟩ :=
    take_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces port (PollInv.mk hs rfl rfl) hlent
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (htakeNat.symm.trans htake0)
  have hszEnd : RouterSizedInv portsIn routesIn n s' :=
    ⟨by rw [hinvEnd.ports_len]; exact hsz.1, by rw [hinvEnd.routes_eq]; exact hsz.2.1,
     by rw [hinvEnd.routes_eq, Effect.Router.take_index htakeNat]; exact hsz.2.2⟩
  refine ⟨hinvEnd.reach, hlEnd, hszEnd, ?_⟩
  have hfixRF : 1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost +
      Counted.queue.Queue.at_hand_mut.cost + 1 + Counted.router.is_to_one.cost +
      Counted.memory.Slot.begin.cost ≤ 40 := by
    cost_norm; omega
  have hfixTail : Counted.table.Table.port_mut.cost + Counted.table.Table.count.cost ≤ 40 := by
    cost_norm; omega
  unfold Counted.router.Router.take at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨came, s1⟩, cRF, cTail, hRF, hTail, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hRFnat := (Counted.router.Router.receive_frame.erase portRoom routeRoom slotRoom rule (recording driver)
    s port (came, s1)).mpr ⟨cRF, hRF⟩
  obtain ⟨came0, s10, hRF0, hinv1, hl1, _⟩ :=
    receive_frame_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces port (PollInv.mk hs rfl rfl) hlent
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hRFnat.symm.trans hRF0)
  have hsz1 : RouterSizedInv portsIn routesIn n s1 :=
    ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
     by rw [hinv1.routes_eq, Effect.Router.receive_frame_index hRFnat]; exact hsz.2.2⟩
  have hExtTail : Recording.PortsExtends (portsIn s1.table.ports) (portsIn s'.table.ports) := by
    cases came with
    | NoFrame => obtain ⟨heq, _⟩ := pollRunPureInv hTail; obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact Recording.PortsExtends.refl _
    | Nothing =>
      obtain ⟨s2, c2, _, h2, h3, _⟩ := _root_.Counted.run_bind_inv_explicit hTail
      obtain ⟨heq, _⟩ := pollRunPureInv h3; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact Recording.may_go_extends portRoom routeRoom slotRoom rule driver portsIn hRec
        ((Counted.router.Router.may_go.erase portRoom routeRoom slotRoom rule (recording driver) s1 port s').mpr ⟨c2, h2⟩)
    | Malformed =>
      obtain ⟨t2, c2, _, h2, h3, _⟩ := _root_.Counted.run_bind_inv_explicit hTail
      obtain ⟨heq, _⟩ := pollRunPureInv h3; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact hRec.count s1.table (.Port port) .Malformed t2
        ((Counted.table.Table.count.erase portRoom routeRoom s1.table (.Port port) .Malformed t2).mpr ⟨c2, h2⟩)
    | Packet isForOne =>
      cases isForOne with
      | true =>
        simp only [↓reduceIte] at hTail
        obtain ⟨s2, c2, _, h2, h3, _⟩ := _root_.Counted.run_bind_inv_explicit hTail
        obtain ⟨heq, _⟩ := pollRunPureInv h3; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        exact Recording.pass_extends portRoom routeRoom slotRoom rule driver portsIn hRec
          ((Counted.router.Router.pass.erase portRoom routeRoom slotRoom rule (recording driver) s1 true s').mpr ⟨c2, h2⟩)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hTail
        obtain ⟨b, _, _, _, h3, _⟩ := _root_.Counted.run_bind_inv_explicit hTail
        cases b with
        | true =>
          simp only [↓reduceIte] at h3
          obtain ⟨s2, c2, _, h2, h4, _⟩ := _root_.Counted.run_bind_inv_explicit h3
          obtain ⟨heq, _⟩ := pollRunPureInv h4; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          exact Recording.pass_extends portRoom routeRoom slotRoom rule driver portsIn hRec
            ((Counted.router.Router.pass.erase portRoom routeRoom slotRoom rule (recording driver) s1 true s').mpr ⟨c2, h2⟩)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨t2, c2, _, h2, h4, _⟩ := _root_.Counted.run_bind_inv_explicit h3
          obtain ⟨heq, _⟩ := pollRunPureInv h4; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          exact hRec.count s1.table (.Port port) .Unrouted t2
            ((Counted.table.Table.count.erase portRoom routeRoom s1.table (.Port port) .Unrouted t2).mpr ⟨c2, h2⟩)
  have hRFinfo : gluePot K_wrap6 K_want4 K_want6 slotsIn s1 = gluePot K_wrap6 K_want4 K_want6 slotsIn s ∧
      match came with
      | .NoFrame => cRF ≤ 40
      | .Nothing => cRF ≤ 50 + K_arrive_done + K_arrive_b * n.length
      | .Malformed => cRF ≤ 6940 + K_arrive_up + K_arrive_b * n.length
      | .Packet _ =>
        ∃ len b0, AtHandMeta slotRoom s1 len b0 ∧ 0 < len ∧ len ≤ MTU.val ∧ len ≤ 65575 ∧
          (b0.val / 16 = 4 → len ≤ 65535) ∧
          cRF ≤ (if b0.val / 16 = 4 then 6940 else 240) + len + K_arrive_up + K_arrive_b * n.length := by
    unfold Counted.router.Router.receive_frame at hRF
    obtain ⟨_, r0, r1, hr0, hr1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRF
    have hcr0 := pollRunTickInv hr0
    obtain ⟨ms, r2, r3, hr2, hr3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr1
    have hcr2 := (Counted.table.Table.now_ms.bounded portRoom routeRoom s.table).run_le hr2
    obtain ⟨⟨o, pback⟩, r4, r5, hr4, hr5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr3
    have hcr4 := (Counted.table.Table.port_mut.bounded portRoom routeRoom s.table port).run_le hr4
    have hpmNat := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table port (o, pback)).mpr ⟨r4, hr4⟩
    cases o with
    | none =>
      obtain ⟨heq, hcr5⟩ := pollRunPureInv hr5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl, by omega⟩
    | some used =>
      have hlink := port_mut_some_link_inv portRoom routeRoom portsIn slotsIn slots hPorts hs.base hpmNat
      obtain ⟨⟨o1, d1⟩, r6, r7, hr6, hr7, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr5
      obtain ⟨hrecvOk, hcr6⟩ := pollRunStorageInv hr6
      cases o1 with
      | none =>
        obtain ⟨heq, hcr7⟩ := pollRunPureInv hr7; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨rfl, by omega⟩
      | some bytes =>
        obtain ⟨⟨sl, qback⟩, r8, r9, hr8, hr9, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr7
        have hcr8 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue).run_le hr8
        have hqmut := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, qback)).mpr ⟨r8, hr8⟩
        obtain ⟨⟨a, l⟩, r10, r11, hr10, hr11, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr9
        have hcr10 := hFrame.arrive_work used.link ms bytes a l r10 hlink hr10
        obtain ⟨⟨came1, sl1⟩, r12, r13, hr12, hr13, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr11
        obtain ⟨d2, r14, r15, hr14, hr15, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr13
        obtain ⟨hrelOk, hcr14⟩ := pollRunStorageInv hr14
        obtain ⟨sl2, r16, r17, hr16, hr17, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr15
        have hcr16 := (Counted.memory.Slot.begin.bounded sl1 (.Port port) s.table.now).run_le hr16
        have hbegNat := (Counted.memory.Slot.begin.erase sl1 (.Port port) s.table.now sl2).mpr ⟨r16, hr16⟩
        obtain rfl : sl2 = { sl1 with origin := .Port port, time := s.table.now, is_silent := false } :=
          Library.ok_inj (hbegNat.symm.trans (Effect.Memory.slot_begin_ok ..))
        obtain ⟨heq, hcr17⟩ := pollRunPureInv hr17; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hbytesLe : bytes.length ≤ n.length := by
          obtain ⟨hcurAt, hupdAt⟩ := port_mut_at_port portRoom routeRoom portsIn hPorts s.table port hpmNat
          have hrec0 : (recordAt (portsIn s.table.ports) port.val).1 = used.device.came := by
            unfold recordAt
            cases hg : (portsIn s.table.ports)[port.val]? with
            | none => rw [hg] at hcurAt; cases hcurAt
            | some pt =>
              rcases pt with ⟨pu⟩
              rw [hg, Option.bind_some] at hcurAt
              cases pu with
              | none => cases hcurAt
              | some u => obtain rfl := Option.some.inj hcurAt; rfl
          have hrec1 : (recordAt (portsIn (pback (some { used with device := d2, link := l })).ports) port.val).1 =
              used.device.came ++ [bytes.val] := by
            have h1 := hupdAt (some { used with device := d2, link := l })
            dsimp only [Option.getD] at h1
            have hd1came : d1.came = used.device.came ++ [bytes.val] := by
              unfold recording at hrecvOk; dsimp only at hrecvOk
              obtain ⟨⟨f', dev'⟩, _, hok⟩ := Library.bind_ok_inv hrecvOk
              simp only [Std.uncurry_apply_pair] at hok
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hok)
              simp
            have hd2came : d2.came = d1.came := by
              unfold recording at hrelOk; dsimp only at hrelOk
              obtain ⟨dev', _, hok⟩ := Library.bind_ok_inv hrelOk
              obtain rfl := Library.ok_inj hok; rfl
            unfold recordAt
            cases hg : (portsIn (pback (some { used with device := d2, link := l })).ports)[port.val]? with
            | none => rw [hg] at h1; cases h1
            | some pt =>
              rcases pt with ⟨pu⟩
              rw [hg, Option.bind_some] at h1
              cases pu with
              | none => cases h1
              | some u => obtain rfl := Option.some.inj h1; exact hd2came.trans hd1came
          obtain ⟨cTail', _, hpassT⟩ := Recording.exists_passed_of_portsExtends hExtTail
          have hrecEnd := congrArg Prod.fst (hpassT port.val)
          dsimp only at hrecEnd
          rw [hrec1] at hrecEnd
          have hmem : bytes.val ∈ (recordAt (portsIn s'.table.ports) port.val).1.drop
              (recordAt (portsIn s.table.ports) port.val).1.length := by
            rw [hrecEnd, hrec0, List.append_assoc, List.drop_left]
            exact List.mem_cons_self ..
          exact hframes bytes.val hmem
        have hmulB : K_arrive_b * bytes.length ≤ K_arrive_b * n.length := Nat.mul_le_mul_left _ hbytesLe
        obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
        have hpotEq : gluePot K_wrap6 K_want4 K_want6 slotsIn
            { s with table := pback (some { used with device := d2, link := l }),
                     queue := qback { sl1 with origin := .Port port, time := s.table.now, is_silent := false } } =
            gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
          waitingSum_at_hand_mut hSlots (slotPot K_wrap6 K_want4 K_want6) hv0 hqmut _
        have hmetaSl1 : AtHandMeta slotRoom
            { s with table := pback (some { used with device := d2, link := l }),
                     queue := qback { sl1 with origin := .Port port, time := s.table.now, is_silent := false } }
            sl1.len.val sl1.octets.val[0]! := by
          intro slX hslX
          obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
          obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hqmut.symm.trans hbM)
          obtain ⟨_, _, hv1', _⟩ := hinv1.reach.base.queue_valid
          obtain rfl := Library.ok_inj (hslX.symm.trans (Queue.at_hand_spec hSlots _ hv1'.at_hand_lt))
          have hget : (slotsIn (qback { sl1 with origin := .Port port, time := s.table.now, is_silent := false }).slots)[
              (qback { sl1 with origin := .Port port, time := s.table.now, is_silent := false }).at_hand.val]'hv1'.at_hand_lt =
              { sl1 with origin := .Port port, time := s.table.now, is_silent := false } := by
            simp only [hbEq, (hspM _).2.2.2.2, (hspM _).1]
            exact List.getElem_set_self (by rw [List.length_set]; exact hv0.at_hand_lt)
          rw [hget]; exact ⟨rfl, rfl⟩
        refine ⟨hpotEq, ?_⟩
        unfold Counted.router.keep at hr12
        obtain ⟨_, k0, k1, hk0, hk1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr12
        have hck0 := pollRunTickInv hk0
        cases a with
        | Done | Held | Refused _ =>
          obtain ⟨heq, hck1⟩ := pollRunPureInv hk1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          dsimp only at hcr10 ⊢; omega
        | Up ti =>
          cases ti with
          | Address _ | Unreachable _ | Parameters _ =>
            obtain ⟨heq, hck1⟩ := pollRunPureInv hk1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            dsimp only at hcr10 ⊢; omega
          | Packet ii =>
            cases ii with
            | Failure _ =>
              obtain ⟨heq, hck1⟩ := pollRunPureInv hk1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              dsimp only at hcr10 ⊢; omega
            | Ipv4 bs link =>
              obtain ⟨b1, k2, k3, hk2, hk3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk1
              have hck2 := (Counted.router.is_to_one.bounded link).run_le hk2
              obtain ⟨hnoF, hnoN, hpkt, hmal⟩ := glue_copy_step hk3
              dsimp only at hcr10
              cases came with
              | NoFrame => exact absurd rfl hnoF
              | Nothing => exact absurd rfl hnoN
              | Malformed => have hle := hmal rfl; dsimp only; omega
              | Packet b =>
                obtain ⟨hpos1, hmtu1, hmax1, hv41, hveq1, hcp1⟩ := hpkt b rfl
                refine ⟨sl1.len.val, sl1.octets.val[0]!, hmetaSl1, hpos1, hmtu1, hmax1, hv41, ?_⟩
                have h4 : sl1.octets.val[0]!.val / 16 = 4 := hveq1
                simp only [↓reduceIte] at hcp1
                simp only [h4, ↓reduceIte]; omega
            | Ipv6 bs mc =>
              obtain ⟨hnoF, hnoN, hpkt, hmal⟩ := glue_copy_step hk1
              dsimp only at hcr10
              cases came with
              | NoFrame => exact absurd rfl hnoF
              | Nothing => exact absurd rfl hnoN
              | Malformed => have hle := hmal rfl; dsimp only; omega
              | Packet b =>
                obtain ⟨hpos1, hmtu1, hmax1, hv41, hveq1, hcp1⟩ := hpkt b rfl
                refine ⟨sl1.len.val, sl1.octets.val[0]!, hmetaSl1, hpos1, hmtu1, hmax1, hv41, ?_⟩
                have hne4 : sl1.octets.val[0]!.val / 16 ≠ 4 := by rw [hveq1]; decide
                have h6ne4 : (6#u8 : U8) ≠ 4#u8 := by decide
                simp only [h6ne4, ↓reduceIte] at hcp1
                simp only [hne4, ↓reduceIte]; omega
  obtain ⟨hpot1, hRFcase⟩ := hRFinfo
  have hLmul : K_arrive_b * n.length ≤ 128 * n.length := Nat.mul_le_mul_right n.length hKb
  unfold takeAmortizedCap
  cases came with
  | NoFrame =>
    obtain ⟨heq, hcT⟩ := pollRunPureInv hTail; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    rw [hpot1]; omega
  | Nothing =>
    obtain ⟨s2, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hTail
    obtain ⟨heq, hc3⟩ := pollRunPureInv h3; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    unfold Counted.router.Router.may_go at h2
    obtain ⟨_, m0, m1, hm0, hm1, rfl⟩ := _root_.Counted.run_bind_inv_explicit h2
    have hcm0 := pollRunTickInv hm0
    obtain ⟨⟨om, bkm⟩, m2, m3, hm2, hm3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hm1
    have hcm2 := (Counted.table.Table.port_mut.bounded portRoom routeRoom s1.table port).run_le hm2
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn s' = gluePot K_wrap6 K_want4 K_want6 slotsIn s1 ∧ m3 = 0 := by
      cases om with
      | none => dsimp only at hm3; obtain ⟨hEq, h⟩ := pollRunPureInv hm3; rw [hEq]; exact ⟨rfl, h⟩
      | some _ => dsimp only at hm3; obtain ⟨hEq, h⟩ := pollRunPureInv hm3; rw [hEq]; exact ⟨rfl, h⟩
    rw [hpot2.1, hpot1]; omega
  | Malformed =>
    obtain ⟨t2, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hTail
    have hc2 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table (.Port port) .Malformed).run_le h2
    obtain ⟨heq, hc3⟩ := pollRunPureInv h3; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s1 with table := t2 } =
        gluePot K_wrap6 K_want4 K_want6 slotsIn s1 := rfl
    rw [hpot2, hpot1]; omega
  | Packet isForOne =>
    obtain ⟨len, b0, hmeta1, hpos1, hmtu1, hmax1, hv41, hcRF⟩ := hRFcase
    have hpassBranch : ∀ cP,
        (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s1 true).run = ok (s', cP) →
        cP + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
          gluePot K_wrap6 K_want4 K_want6 slotsIn s +
          880 * (slotsIn slots).length +
          (if b0.val / 16 = 4 then 3975 else 3828) * n.ports +
          126 * n.routes +
          (if b0.val / 16 = 4 then 115 else 92) * MTU.val +
          (if b0.val / 16 = 4 then 62460 + 2 * K_want4
           else 27484 + 2 * K_wrap6 + 2 * max K_want4 K_want6) := by
      intro cP hP
      obtain ⟨_, _, _, hcP⟩ := glue_pass_true_amortized driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
        hinv1.reach hl1 hsz1 hmeta1 hpos1 hmtu1 hmax1 hv41 hP
      rw [hpot1] at hcP
      have hP1 := hsz1.1; have hR1 := hsz1.2.1
      by_cases hv4 : b0.val / 16 = 4 <;> simp only [hv4, ↓reduceIte] at hcP ⊢ <;> omega
    cases isForOne with
    | true =>
      simp only [↓reduceIte] at hTail
      obtain ⟨s2, cP, c3, hP, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hTail
      obtain ⟨heq, hc3⟩ := pollRunPureInv h3; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      have hcP := hpassBranch cP hP
      by_cases hv4 : b0.val / 16 = 4 <;> simp only [hv4, ↓reduceIte] at hcRF hcP <;> omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hTail
      obtain ⟨b, cM, c3, hM, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hTail
      have hcM := (glue_is_for_many_work driver portRoom routeRoom slotRoom portsIn rule
        hPorts hmeta1 hpos1 hmtu1).run_le hM
      have hP1 := hsz1.1
      cases b with
      | true =>
        simp only [↓reduceIte] at h3
        obtain ⟨s2, cP, c4, hP, h4, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
        obtain ⟨heq, hc4⟩ := pollRunPureInv h4; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        have hcP := hpassBranch cP hP
        by_cases hv4 : b0.val / 16 = 4 <;> simp only [hv4, ↓reduceIte] at hcRF hcM hcP <;> omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h3
        obtain ⟨t2, c2, c4, h2, h4, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
        have hc2 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table (.Port port) .Unrouted).run_le h2
        obtain ⟨heq, hc4⟩ := pollRunPureInv h4; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s1 with table := t2 } =
            gluePot K_wrap6 K_want4 K_want6 slotsIn s1 := rfl
        rw [hpot2, hpot1]
        by_cases hv4 : b0.val / 16 = 4 <;> simp only [hv4, ↓reduceIte] at hcRF hcM <;> omega

end GlueTake

end RouterProofs.Top

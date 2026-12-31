import FictionetRouter.Groups.router_Router_take
import FictionetRouter.Groups.router_Router_send_waiting
import FictionetRouter.Groups.router_Router_send_waiting_for_loop
import FictionetRouter.Groups.router_Router_serve
import FictionetRouter.Groups.router_Router_run_timers_loop
import FictionetRouter.Groups.router_Router_send_from_loop
import FictionetRouter.Groups.router_Router_send_own_loop
import RouterProofs.Effect.Router.Basic
import RouterProofs.Effect.Router.QueueLoops
import CoreProofs.Clock
import StackProofs.Effect.Time.TotalMicros
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Per-step totality and invariant preservation for `router::Router::poll`

Totality and invariant preservation for `take`, `send_waiting_loop`,
`send_waiting`, `serve`, `run_timers_loop`, `run_timers`, `send_from_loop`,
`send_from`, `send_own_loop`, and `send_own`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section PollSteps

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

private theorem slice_index_mut_range_to_ok (s : Slice U8) (len : Usize) (h : len.val ≤ s.length) :
    ∃ sub back, core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := len } = ok (sub, back) ∧
      sub.length = len.val ∧ ∀ sub' : Slice U8, (back sub').length = s.length := by
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h, ↓reduceIte]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp [Slice.length, List.slice, Nat.min_eq_left h]
  · intro sub'
    simp [Slice.length, List.length_setSlice!]

private theorem slice_index_mut_range_ok (s : Slice U8) (start «end» : Usize)
    (hle1 : start.val ≤ «end».val) (hle2 : «end».val ≤ s.length) :
    ∃ sub back, core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start, «end» } = ok (sub, back) ∧
      sub.length = «end».val - start.val ∧ ∀ sub' : Slice U8, (back sub').length = s.length := by
  obtain ⟨⟨sub, back⟩, hok, _, hlen, hback⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start, «end» } s (by scalar_tac) hle2)
  refine ⟨sub, back, by rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]; exact hok, hlen, fun sub' => ?_⟩
  rw [hback sub']
  simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]

theorem take_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) (port : Usize) (_hinv : Inv self)
    (hrecv : ∃ c s1, router.Router.receive_frame portRoom routeRoom slotRoom rule dev self port =
      ok (c, s1) ∧ Inv s1)
    (hmay : ∀ s1, Inv s1 →
      ∃ s2, router.Router.may_go portRoom routeRoom slotRoom rule dev s1 port = ok s2 ∧ Inv s2)
    (hcount : ∀ s1 orig e, Inv s1 →
      ∃ t, table.Table.count portRoom routeRoom s1.table orig e = ok t ∧ Inv { s1 with table := t })
    (hmany : ∀ s1, Inv s1 →
      ∃ b, router.Router.is_for_many portRoom routeRoom slotRoom rule dev s1 = ok b)
    (hpass : ∀ s1, Inv s1 →
      ∃ s2, router.Router.pass portRoom routeRoom slotRoom rule dev s1 true = ok s2 ∧ Inv s2) :
    ∃ hm after, router.Router.take portRoom routeRoom slotRoom rule dev self port = ok (hm, after) ∧
      Inv after := by
  unfold router.Router.take
  obtain ⟨c, s1, hrecv1, hinv1⟩ := hrecv
  cases c with
  | NoFrame => exact ⟨false, s1, by simp [hrecv1], hinv1⟩
  | Nothing =>
    obtain ⟨s2, hmg2, hinv2⟩ := hmay s1 hinv1
    exact ⟨true, s2, by simp [hrecv1, hmg2], hinv2⟩
  | Malformed =>
    obtain ⟨t, hcnt, hinv2⟩ := hcount s1 (rules.Origin.Port port) table.End.Malformed hinv1
    exact ⟨true, { s1 with table := t }, by simp [hrecv1, hcnt], hinv2⟩
  | Packet isForOne =>
    cases isForOne with
    | true =>
      obtain ⟨s2, hp2, hinv2⟩ := hpass s1 hinv1
      exact ⟨true, s2, by simp [hrecv1, hp2], hinv2⟩
    | false =>
      obtain ⟨b, hb⟩ := hmany s1 hinv1
      cases b with
      | true =>
        obtain ⟨s2, hp2, hinv2⟩ := hpass s1 hinv1
        exact ⟨true, s2, by simp [hrecv1, hb, hp2], hinv2⟩
      | false =>
        obtain ⟨t, hcnt, hinv2⟩ := hcount s1 (rules.Origin.Port port) table.End.Unrouted hinv1
        exact ⟨true, { s1 with table := t }, by simp [hrecv1, hb, hcnt], hinv2⟩

theorem send_waiting_for_loop_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (asked : Bool)
    (hsend : ∀ s place (sl : memory.Slot MTU), Inv s → Valid s place →
      ∃ res s1, router.Router.send_from portRoom routeRoom slotRoom rule dev s place.at sl.held (!asked) =
        ok (res, s1) ∧ Inv s1 ∧ Valid s1 place)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R)
    (port steps : Usize)
    (hinv : Inv self) (hnext : ∀ p, next = some p → Valid self p) :
    ∃ b after, router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule dev
        next self port asked steps = ok (b, after) ∧ Inv after := by
  generalize hk : n.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.send_waiting_for_loop.eq_def]
    cases next with
    | none => exact ⟨true, self, rfl, hinv⟩
    | some place =>
      dsimp only
      rw [hc.len self hinv, Std.bind_ok]
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt]
        have hv : Valid self place := hnext place rfl
        obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
        obtain ⟨sl, hsl⟩ := hc.slot self place hinv hv
        rw [hsteps1, Std.bind_ok, hsl, Std.bind_ok]
        by_cases hneq : (sl.held.is_asked != asked) = true
        · rw [ite_eq_left hneq]
          obtain ⟨next1, hafter, hnext1⟩ := hc.after self place hinv hv
          obtain ⟨resB, after, hih, hinvA⟩ :=
            ih (n.val - steps1.val) (by scalar_tac) next1 self steps1 hinv hnext1 rfl
          exact ⟨resB, after, by simp [hafter, hih], hinvA⟩
        · rw [ite_eq_right hneq]
          obtain ⟨b, hb⟩ : ∃ b, router.leaves_by sl.held.hop port = ok b := ⟨_, leaves_by_ok _ _⟩
          rw [hb, Std.bind_ok]
          cases b with
          | false =>
            obtain ⟨next1, hafter, hnext1⟩ := hc.after self place hinv hv
            obtain ⟨resB, after, hih, hinvA⟩ :=
              ih (n.val - steps1.val) (by scalar_tac) next1 self steps1 hinv hnext1 rfl
            exact ⟨resB, after, by simp [hafter, hih], hinvA⟩
          | true =>
            obtain ⟨s1, self1, hsf, hinv1, hval1⟩ := hsend self place sl hinv hv
            cases s1 with
            | Ended «end» =>
              obtain ⟨next1, self2, hdf, hinv2, hnext2⟩ := hc.drop_for self1 place «end» hinv1 hval1
              obtain ⟨resB, after, hih, hinvA⟩ :=
                ih (n.val - steps1.val) (by scalar_tac) next1 self2 steps1 hinv2 hnext2 rfl
              exact ⟨resB, after, by simp [hsf, hdf, hih], hinvA⟩
            | Waits | Ask =>
              obtain ⟨next1, hafter, hnext1⟩ := hc.after self1 place hinv1 hval1
              obtain ⟨resB, after, hih, hinvA⟩ :=
                ih (n.val - steps1.val) (by scalar_tac) next1 self1 steps1 hinv1 hnext1 rfl
              exact ⟨resB, after, by simp [hsf, hafter, hih], hinvA⟩
            | Blocked =>
              exact ⟨false, self1, by simp [hsf], hinv1⟩
      · rw [ite_eq_right hlt]
        exact ⟨true, self, rfl, hinv⟩

theorem send_waiting_for_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (self : router.Router Ports Routes Slots R) (port : Usize) (asked : Bool)
    (hinv : Inv self)
    (hfirst : ∃ next, queue.Queue.impl.first slotRoom self.queue = ok next ∧
      ∀ p, next = some p → Valid self p)
    (hsend : ∀ s place (sl : memory.Slot MTU), Inv s → Valid s place →
      ∃ res s1, router.Router.send_from portRoom routeRoom slotRoom rule dev s place.at sl.held (!asked) =
        ok (res, s1) ∧ Inv s1 ∧ Valid s1 place) :
    ∃ b after, router.Router.send_waiting_for portRoom routeRoom slotRoom rule dev self port asked =
      ok (b, after) ∧ Inv after := by
  unfold router.Router.send_waiting_for
  obtain ⟨next, hfirst1, hfv⟩ := hfirst
  obtain ⟨b, after, hloop, hinvA⟩ :=
    send_waiting_for_loop_ok portRoom routeRoom slotRoom rule dev hc asked hsend
      next self port 0#usize hinv hfv
  exact ⟨b, after, by simp only [hfirst1, Std.bind_ok, hloop], hinvA⟩

theorem send_waiting_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (self : router.Router Ports Routes Slots R) (port : Usize)
    (hpmut0 : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back) ∧
      (o = none → Inv { self with table := back none }) ∧
      (∀ used, o = some used → Inv { self with table := back (some { used with wake := core.num.U64.MAX, is_blocked := false }) }))
    (hfirst : ∀ s, Inv s →
      ∃ next, queue.Queue.impl.first slotRoom s.queue = ok next ∧
        ∀ p, next = some p → Valid s p)
    (hsend : ∀ (allowFresh : Bool) s place (sl : memory.Slot MTU), Inv s → Valid s place →
      ∃ res s1, router.Router.send_from portRoom routeRoom slotRoom rule dev s place.at sl.held allowFresh =
        ok (res, s1) ∧ Inv s1 ∧ Valid s1 place) :
    ∃ after, router.Router.send_waiting portRoom routeRoom slotRoom rule dev self port = ok after ∧
      Inv after := by
  unfold router.Router.send_waiting
  obtain ⟨o, back, hpm, hnone, hsome⟩ := hpmut0
  simp only [hpm, Std.bind_ok, Std.uncurry_apply_pair]
  have htwo : ∀ s0, Inv s0 →
      ∃ after, (do
        let (b, self1) ← router.Router.send_waiting_for portRoom routeRoom slotRoom rule dev s0 port true
        if b then
          let (_, self2) ← router.Router.send_waiting_for portRoom routeRoom slotRoom rule dev self1 port false
          ok self2
        else ok self1) = ok after ∧ Inv after := fun s0 h0 => by
    obtain ⟨b, s1, h1, hinv1⟩ :=
      send_waiting_for_ok portRoom routeRoom slotRoom rule dev hc s0 port true h0 (hfirst s0 h0) (hsend false)
    rw [h1, Std.bind_ok]
    cases b with
    | false => exact ⟨s1, rfl, hinv1⟩
    | true =>
      obtain ⟨_, s2, h2, hinv2⟩ :=
        send_waiting_for_ok portRoom routeRoom slotRoom rule dev hc s1 port false hinv1 (hfirst s1 hinv1) (hsend true)
      exact ⟨s2, by simp only [↓reduceIte, h2, Std.bind_ok, Std.uncurry_apply_pair], hinv2⟩
  cases o with
  | none =>
    obtain ⟨after, hrun, hinvA⟩ := htwo { self with table := back none } (hnone rfl)
    exact ⟨after, by simp only [Std.bind_ok]; exact hrun, hinvA⟩
  | some used =>
    let t := back (some { used with wake := core.num.U64.MAX, is_blocked := false })
    obtain ⟨after, hrun, hinvA⟩ := htwo { self with table := t } (hsome used rfl)
    exact ⟨after, by simp only [Std.bind_ok]; exact hrun, hinvA⟩

theorem serve_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) (port : Usize) (_hinv : Inv self)
    (hpmut : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back) ∧
      (o = none → Inv { self with table := back none }) ∧
      (∀ used, o = some used →
        ∃ l, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
          fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          used.link = ok l ∧
        Inv { self with table := back (some { used with link := l }) }))
    (hwait : ∀ s1, Inv s1 →
      ∃ s2, router.Router.send_waiting portRoom routeRoom slotRoom rule dev s1 port = ok s2 ∧ Inv s2)
    (hown : ∀ s2, Inv s2 →
      ∃ s3, router.Router.send_own portRoom routeRoom slotRoom rule dev s2 port = ok s3 ∧ Inv s3) :
    ∃ after, router.Router.serve portRoom routeRoom slotRoom rule dev self port = ok after ∧ Inv after := by
  unfold router.Router.serve
  obtain ⟨o, back, hpm, hnone, hsome⟩ := hpmut
  cases o with
  | none => exact ⟨{ self with table := back none }, by simp [hpm], hnone rfl⟩
  | some used =>
    obtain ⟨l, hl, hinv1⟩ := hsome used rfl
    obtain ⟨s1, hwait1, hinv2⟩ := hwait _ hinv1
    obtain ⟨s2, hown2, hinv3⟩ := hown s1 hinv2
    exact ⟨s2, by simp [hpm, hl, hwait1, hown2], hinv3⟩

theorem used_known6_ok {D : Type _} (used : interface.Used D) :
    ∃ k, interface.Used.known6 used = ok k := by
  have hloop : ∀ (m : Nat) (out : Std.Array U128 8#usize) (i : Usize),
      8 - i.val = m → i.val ≤ 8 →
      ∃ out', interface.Used.known6_loop out used.link.nd.cache.to_slice i = ok out' := by
    intro m; induction m with
    | zero =>
      intro out i hm hle
      have hge : ¬ ((i < Slice.len used.link.nd.cache.to_slice) && (i < 8#usize)) := by
        have : (Slice.len used.link.nd.cache.to_slice).val = 8 := by
          rw [Slice.len_val, Slice.length, Array.val_to_slice, used.link.nd.cache.property]; simp
        scalar_tac
      exact ⟨out, by rw [interface.Used.known6_loop.eq_1, ite_eq_right hge]⟩
    | succ m ih =>
      intro out i hm hle
      have hlt8 : i.val < 8 := by omega
      have hlen8 : (Slice.len used.link.nd.cache.to_slice).val = 8 := by
        rw [Slice.len_val, Slice.length, Array.val_to_slice, used.link.nd.cache.property]; simp
      have hcond : ((i < Slice.len used.link.nd.cache.to_slice) && (i < 8#usize)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
      obtain ⟨n, hn, _⟩ := Library.ok_of_spec
        (Slice.index_usize_spec used.link.nd.cache.to_slice i (by
          rw [Slice.length, Array.val_to_slice, used.link.nd.cache.property]; simpa using hlt8))
      obtain ⟨i2, hi2, hi2v⟩ := Library.usize_add_ok i 1#usize (by scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      have hstep : ∀ (b : Bool),
          ∃ out1, (if (¬ n.failed) && (¬ b) then Std.Array.update out i n.address else ok out) = ok out1 := by
        intro b
        split
        · obtain ⟨out1, hout1, _⟩ := Library.ok_of_spec (Std.Array.update_spec out i n.address (by scalar_tac))
          exact ⟨out1, hout1⟩
        · exact ⟨out, rfl⟩
      have hbr : ∀ (b : Bool),
          ∃ out',
            (do
              let out1 ← if (¬ n.failed) && (¬ b) then Std.Array.update out i n.address else ok out
              let i2 ← i + 1#usize
              interface.Used.known6_loop out1 used.link.nd.cache.to_slice i2) = ok out' := by
        intro b
        obtain ⟨out1, hout1⟩ := hstep b
        obtain ⟨out', hout'⟩ := ih out1 i2 (by omega) (by omega)
        exact ⟨out', by rw [hout1, Std.bind_ok, hi2, Std.bind_ok]; exact hout'⟩
      cases hrc : n.entry.reach with
      | Incomplete =>
        obtain ⟨out', hout'⟩ := hbr true
        exact ⟨out', by rw [interface.Used.known6_loop.eq_1, ite_eq_left hcond, hn, Std.bind_ok, hrc, Std.bind_ok]; exact hout'⟩
      | Reachable | Stale | Delay | Probe =>
        obtain ⟨out', hout'⟩ := hbr false
        exact ⟨out', by rw [interface.Used.known6_loop.eq_1, ite_eq_left hcond, hn, Std.bind_ok, hrc, Std.bind_ok]; exact hout'⟩
  unfold interface.Used.known6
  have hasref : Array.Insts.CoreConvertAsRefSlice.as_ref used.link.nd.cache = ok used.link.nd.cache.to_slice := rfl
  simp only [hasref, Std.bind_ok]
  exact hloop 8 (Std.Array.repeat 8#usize 0#u128) 0#usize (by scalar_tac) (by scalar_tac)

theorem router_has6_ok (known : Std.Array U128 8#usize) (hop : fictionet_core.addresses.Address) :
    ∃ b, router.has6 known hop = ok b := by
  unfold router.has6
  cases hop with
  | V4 _ => exact ⟨false, rfl⟩
  | V6 a =>
    simp only [lift, Std.bind_ok]
    split
    · exact ⟨false, rfl⟩
    · have hloop : ∀ (m : Nat) (i : Usize), 8 - i.val = m → i.val ≤ 8 →
          ∃ b, router.has6_loop known (core.num.U128.from_be_bytes a) i = ok b := by
        intro m; induction m with
        | zero =>
          intro i hm hle
          exact ⟨false, by rw [router.has6_loop.eq_1, ite_eq_right (by scalar_tac)]⟩
        | succ m ih =>
          intro i hm hle
          have hlt : i < 8#usize := by scalar_tac
          obtain ⟨v, hv, _⟩ := Library.ok_of_spec (Std.Array.index_usize_spec known i (by scalar_tac))
          by_cases heq : v = core.num.U128.from_be_bytes a
          · exact ⟨true, by rw [router.has6_loop.eq_1, ite_eq_left hlt, hv, Std.bind_ok, ite_eq_left heq]⟩
          · obtain ⟨i2, hi2, hi2v⟩ := Library.usize_add_ok i 1#usize (by scalar_tac)
            have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
            obtain ⟨b, hb⟩ := ih i2 (by omega) (by omega)
            exact ⟨b, by rw [router.has6_loop.eq_1, ite_eq_left hlt, hv, Std.bind_ok, ite_eq_right heq, hi2, Std.bind_ok]; exact hb⟩
      exact hloop 8 0#usize (by scalar_tac) (by scalar_tac)

theorem run_timers_loop_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (measure : router.Router Ports Routes Slots R → Nat) (ms : U64) (port : Usize)
    (known6 : Std.Array U128 8#usize)
    (hun : ∀ s, Inv s → ∃ o s1,
      router.Router.unanswered portRoom routeRoom slotRoom rule dev s port ms = ok (o, s1) ∧
      Inv s1 ∧ (o.isSome → measure s1 < measure s))
    (hend : ∀ s1 hop reason, Inv s1 → ∃ s2,
      router.Router.end_waits portRoom routeRoom slotRoom rule dev s1 port hop reason = ok s2 ∧
      Inv s2 ∧ measure s2 ≤ measure s1)
    (self : router.Router Ports Routes Slots R) (hinv : Inv self) :
    ∃ after, router.Router.run_timers_loop portRoom routeRoom slotRoom rule dev ms self port known6 = ok after ∧
      Inv after := by
  generalize hk : measure self = k
  induction k using Nat.strong_induction_on generalizing self with
  | _ k ih =>
    subst hk
    rw [router.Router.run_timers_loop.eq_def]
    obtain ⟨o, s1, hun1, hinv1, hdec⟩ := hun self hinv
    cases o with
    | none => exact ⟨s1, by simp [hun1], hinv1⟩
    | some p =>
      obtain ⟨hop, reason⟩ := p
      cases reason with
      | NoSource =>
        obtain ⟨b1, hb1⟩ := router_has6_ok known6 hop
        cases b1 with
        | true =>
          obtain ⟨after, hih, hinvA⟩ := ih (measure s1) (hdec rfl) s1 hinv1 rfl
          exact ⟨after, by simp [hun1, hb1, hih], hinvA⟩
        | false =>
          obtain ⟨s2, hend2, hinv2, hle⟩ := hend s1 hop .NoSource hinv1
          have hlt : measure s2 < measure self := Nat.lt_of_le_of_lt hle (hdec rfl)
          obtain ⟨after, hih, hinvA⟩ := ih (measure s2) hlt s2 hinv2 rfl
          exact ⟨after, by simp [hun1, hb1, hend2, hih], hinvA⟩
      | NoAnswer =>
        obtain ⟨s2, hend2, hinv2, hle⟩ := hend s1 hop .NoAnswer hinv1
        have hlt : measure s2 < measure self := Nat.lt_of_le_of_lt hle (hdec rfl)
        obtain ⟨after, hih, hinvA⟩ := ih (measure s2) hlt s2 hinv2 rfl
        exact ⟨after, by simp [hun1, hend2, hih], hinvA⟩
      | PlaceNeeded =>
        obtain ⟨s2, hend2, hinv2, hle⟩ := hend s1 hop .PlaceNeeded hinv1
        have hlt : measure s2 < measure self := Nat.lt_of_le_of_lt hle (hdec rfl)
        obtain ⟨after, hih, hinvA⟩ := ih (measure s2) hlt s2 hinv2 rfl
        exact ⟨after, by simp [hun1, hend2, hih], hinvA⟩

theorem run_timers_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (measure : router.Router Ports Routes Slots R → Nat)
    (self : router.Router Ports Routes Slots R) (port : Usize) (_hinv : Inv self)
    (hnow : ∃ ms, table.Table.now_ms portRoom routeRoom self.table = ok ms)
    (hpmut : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back) ∧
      (o = none → Inv { self with table := back none }) ∧
      (∀ used, o = some used →
        (used.is_blocked = true → Inv { self with table := back (some { used with wake := 0#u64, is_blocked := false }) }) ∧
        (used.is_blocked = false → Inv { self with table := back (some used) })))
    (hun : ∀ ms s, Inv s → ∃ o s1,
      router.Router.unanswered portRoom routeRoom slotRoom rule dev s port ms = ok (o, s1) ∧
      Inv s1 ∧ (o.isSome → measure s1 < measure s))
    (hend : ∀ s1 hop reason, Inv s1 → ∃ s2,
      router.Router.end_waits portRoom routeRoom slotRoom rule dev s1 port hop reason = ok s2 ∧
      Inv s2 ∧ measure s2 ≤ measure s1) :
    ∃ after, router.Router.run_timers portRoom routeRoom slotRoom rule dev self port = ok after ∧
      Inv after := by
  unfold router.Router.run_timers
  obtain ⟨ms, hms⟩ := hnow
  obtain ⟨o, back, hpm, hnone, hsome⟩ := hpmut
  simp only [hms, hpm, Std.bind_ok, Std.uncurry_apply_pair]
  cases o with
  | none =>
    obtain ⟨after, hloop, hinvA⟩ :=
      run_timers_loop_ok portRoom routeRoom slotRoom rule dev measure ms port (Std.Array.repeat 8#usize 0#u128) (hun ms) hend
        { self with table := back none } (hnone rfl)
    exact ⟨after, by simp only [Std.bind_ok, Std.uncurry_apply_pair, hloop], hinvA⟩
  | some used =>
    try dsimp only
    cases hb : used.is_blocked with
    | true =>
      have hinv1 := (hsome used rfl).1 hb
      by_cases how : used.link.owed_up_len != 0#usize
      · obtain ⟨k6, hk6⟩ := used_known6_ok { used with wake := 0#u64, is_blocked := false }
        obtain ⟨after, hloop, hinvA⟩ :=
          run_timers_loop_ok portRoom routeRoom slotRoom rule dev measure ms port k6 (hun ms) hend
            { self with table := back (some { used with wake := 0#u64, is_blocked := false }) } hinv1
        exact ⟨after, by simp only [↓reduceIte, how, hk6, Std.bind_ok, Std.uncurry_apply_pair, hloop], hinvA⟩
      · obtain ⟨after, hloop, hinvA⟩ :=
          run_timers_loop_ok portRoom routeRoom slotRoom rule dev measure ms port (Std.Array.repeat 8#usize 0#u128) (hun ms) hend
            { self with table := back (some { used with wake := 0#u64, is_blocked := false }) } hinv1
        exact ⟨after, by simp only [↓reduceIte, how, Bool.false_eq_true, Std.bind_ok, Std.uncurry_apply_pair, hloop], hinvA⟩
    | false =>
      have hinv1 := (hsome used rfl).2 hb
      have hu_eq : { used with wake := used.wake, is_blocked := false } = used := by
        cases used; simp only at hb; subst hb; rfl
      by_cases how : used.link.owed_up_len != 0#usize
      · obtain ⟨k6, hk6⟩ := used_known6_ok used
        obtain ⟨after, hloop, hinvA⟩ :=
          run_timers_loop_ok portRoom routeRoom slotRoom rule dev measure ms port k6 (hun ms) hend
            { self with table := back (some used) } hinv1
        exact ⟨after, by simp only [Bool.false_eq_true, ↓reduceIte, how, hu_eq, hk6, Std.bind_ok, Std.uncurry_apply_pair, hloop], hinvA⟩
      · obtain ⟨after, hloop, hinvA⟩ :=
          run_timers_loop_ok portRoom routeRoom slotRoom rule dev measure ms port (Std.Array.repeat 8#usize 0#u128) (hun ms) hend
            { self with table := back (some used) } hinv1
        exact ⟨after, by simp only [Bool.false_eq_true, ↓reduceIte, how, hu_eq, Std.bind_ok, Std.uncurry_apply_pair, hloop], hinvA⟩

theorem send_from_loop_ok {InvTQ : table.Table Ports Routes → queue.Queue Slots → Prop}
    («at» : Usize) (b allowFresh : Bool) (now : fictionet_stack.time.Instant) (ms : U64)
    (port : Usize) (nextHop : fictionet_core.addresses.Address)
    (hstep : ∀ t q sent, InvTQ t q →
      ∃ sl octs,
        queue.Queue.slot slotRoom q «at» = ok sl ∧
        memory.Slot.impl.octets sl = ok octs ∧
        ∃ o back,
          table.Table.port_mut portRoom routeRoom t port = ok (o, back) ∧
          (o = none → InvTQ (back none) q) ∧
          (∀ used, o = some used →
            ∃ mtu piece i1 l s1 l1,
              interface.Used.mtu used nextHop = ok mtu ∧
              cuts.piece octs sent mtu = ok piece ∧
              piece.header + piece.data = ok i1 ∧
              fictionet_layer_link.Link.advance
                fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                used.link ms = ok l ∧
              fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
                fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                l { next_hop := nextHop, bytes := UScalar.cast .U32 i1, tos := 0#u8 } = ok (s1, l1) ∧
              (∀ link, s1 = .Now link →
                ∃ i3 «end» o1 tback,
                  link.len + piece.header = ok i3 ∧
                  i3 + piece.data = ok «end» ∧
                  dev.transmit used.device now (core.cmp.impls.OrdUsize.max «end» link.least) = ok (o1, tback) ∧
                  (o1 = none → ∃ l2,
                    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
                      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                      l1 ms = ok l2 ∧
                    InvTQ (back (some { used with device := tback none, link := l2, wake := core.num.U64.saturating_add ms 1#u64, is_blocked := true })) q) ∧
                  (∀ out, o1 = some out →
                    (¬ Slice.len out >= core.cmp.impls.OrdUsize.max «end» link.least → ∃ l2,
                      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
                        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                        l1 ms = ok l2 ∧
                      InvTQ (back (some { used with device := tback (some out), link := l2, wake := core.num.U64.saturating_add ms 1#u64, is_blocked := true })) q) ∧
                    (Slice.len out >= core.cmp.impls.OrdUsize.max «end» link.least →
                      ∃ l2 out1,
                        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
                          fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                          l1 ms { next_hop := nextHop, bytes := UScalar.cast .U32 i1, tos := 0#u8 } out = ok (l2, out1) ∧
                        link.len.val ≤ «end».val ∧
                        «end».val ≤ (core.cmp.impls.OrdUsize.max «end» link.least).val ∧
                        (core.cmp.impls.OrdUsize.max «end» link.least).val ≤ out1.length ∧
                        (∀ s2 : Slice U8, s2.length = «end».val - link.len.val →
                          ∃ s3, cuts.write octs piece s2 = ok s3) ∧
                        (∀ d1 : D, ∃ d2, dev.send d1 = ok d2 ∧
                          (piece.more = false →
                            InvTQ (back (some { used with device := d2, link := l2 })) q) ∧
                          (piece.more = true →
                            ∃ sent1 q1,
                              sent + piece.data = ok sent1 ∧
                              queue.Queue.has_sent slotRoom q «at» sent1 = ok q1 ∧
                              InvTQ (back (some { used with device := d2, link := l2 })) q1 ∧
                              octs.length - sent1.val < octs.length - sent.val ∧
                              (∀ sl' octs', queue.Queue.slot slotRoom q1 «at» = ok sl' →
                                memory.Slot.impl.octets sl' = ok octs' → octs'.length = octs.length)))))) ∧
              (s1 = .Later →
                (b = true → ∃ b1,
                  fictionet_layer_link.Link.resolving
                    fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                    l1 nextHop = ok b1 ∧
                  (b1 = false → InvTQ (back (some { used with link := l1 })) q) ∧
                  (b1 = true → ∃ q1, queue.Queue.is_asked slotRoom q «at» = ok q1 ∧
                    InvTQ (back (some { used with link := l1 })) q1)) ∧
                (b = false →
                  (allowFresh = false → ∃ b0,
                    fictionet_layer_link.Link.resolving
                      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                      l1 nextHop = ok b0 ∧
                    (b0 = false → InvTQ (back (some { used with link := l1 })) q)) ∧
                  ∃ l2 b1,
                    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
                      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                      l1 ms { next_hop := nextHop, bytes := UScalar.cast .U32 i1, tos := 0#u8 } = ok l2 ∧
                    fictionet_layer_link.Link.resolving
                      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                      l2 nextHop = ok b1 ∧
                    (b1 = false → InvTQ (back (some { used with link := l2 })) q) ∧
                    (b1 = true → ∃ q1, queue.Queue.is_asked slotRoom q «at» = ok q1 ∧
                      InvTQ (back (some { used with link := l2 })) q1))) ∧
              (∀ err, s1 = .Never err →
                InvTQ (back (some { used with link := l1 })) q ∧
                (b = false → ∃ b1,
                  fictionet_layer_link.Link.resolution_failed
                    fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                    l1 nextHop = ok b1 ∧
                  (b1 = true → InvTQ (back (some { used with link := l1, wake := core.num.U64.saturating_add ms 1#u64 })) q)))))
    (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize) (hinv : InvTQ t q) :
    ∃ res t' q', router.Router.send_from_loop portRoom routeRoom slotRoom dev
        t q «at» b allowFresh now ms port nextHop sent = ok (res, t', q') ∧ InvTQ t' q' := by
  obtain ⟨sl0, octs0, hsl0, hocts0, -⟩ := hstep t q sent hinv
  generalize hk : octs0.length - sent.val = k
  induction k using Nat.strong_induction_on generalizing t q sent sl0 octs0 with
  | _ k ih =>
    subst hk
    rw [router.Router.send_from_loop.eq_def]
    obtain ⟨sl, octs, hsl, hocts, o, back, hpm, hnone, hsome⟩ := hstep t q sent hinv
    obtain rfl := Library.ok_inj (hsl0.symm.trans hsl)
    obtain rfl := Library.ok_inj (hocts0.symm.trans hocts)
    simp only [hsl, hocts, hpm, Std.bind_ok, Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨.Ended .NoAnswer, back none, q, rfl, hnone rfl⟩
    | some used =>
      try dsimp only
      obtain ⟨mtu, piece, i1, l, s1, l1, hmtu, hpiece, hi1, hadv, hhdr, hnow, hlater, hnever⟩ := hsome used rfl
      simp only [hmtu, hpiece, hi1, lift, hadv, hhdr, Std.bind_ok, Std.uncurry_apply_pair]
      cases s1 with
      | Now link =>
        try dsimp only
        obtain ⟨i3, «end», o1, tback, hi3, hend, htr, htrNone, htrSome⟩ := hnow link rfl
        simp only [hi3, hend, htr, Std.bind_ok, Std.uncurry_apply_pair]
        cases o1 with
        | none =>
          try dsimp only
          obtain ⟨l2, hdef, hinv2⟩ := htrNone rfl
          exact ⟨.Blocked, back (some { used with device := tback none, link := l2, wake := core.num.U64.saturating_add ms 1#u64, is_blocked := true }), q,
            by simp only [Std.bind_ok, hdef], hinv2⟩
        | some out =>
          try dsimp only
          set len := core.cmp.impls.OrdUsize.max «end» link.least
          obtain ⟨hltCase, hgeCase⟩ := htrSome out rfl
          by_cases hge : Slice.len out >= len
          · rw [ite_eq_left hge]
            obtain ⟨l2, out1, hwrap, hle1, hle2, hle3, hwrite, hsend⟩ := hgeCase hge
            obtain ⟨s2, idxBack1, hidx1, hs2len, hback1Len⟩ :=
              slice_index_mut_range_ok out1 link.len «end» hle1 (Nat.le_trans hle2 hle3)
            obtain ⟨s3, hwrite1⟩ := hwrite s2 hs2len
            obtain ⟨s4, idxBack2, hidx2, _, _⟩ :=
              slice_index_mut_range_ok (idxBack1 s3) «end» len hle2 (by rw [hback1Len s3]; exact hle3)
            obtain ⟨s5, hfill, -⟩ :=
              Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8 (by simp [liftFun1]))
            obtain ⟨d2, hsend1, hfalse, htrue⟩ := hsend (tback (some (idxBack2 s5)))
            simp only [hwrap, hidx1, hwrite1, hidx2, hfill, hsend1, Std.bind_ok, Std.uncurry_apply_pair]
            cases hm : piece.more with
            | false =>
              exact ⟨.Ended .Forwarded, back (some { used with device := d2, link := l2 }), q,
                by simp only [Bool.false_eq_true, ↓reduceIte], hfalse hm⟩
            | true =>
              obtain ⟨sent1, q1, hsent1, hhs1, hinv1, hdec, hsameLen⟩ := htrue hm
              obtain ⟨sl1, octs1, hsl1, hocts1, -⟩ := hstep _ q1 sent1 hinv1
              have hlenEq := hsameLen sl1 octs1 hsl1 hocts1
              obtain ⟨res, t', q', hih, hinv'⟩ :=
                ih (octs1.length - sent1.val) (by omega)
                  (back (some { used with device := d2, link := l2 })) q1 sent1 hinv1 sl1 octs1 hsl1 hocts1 rfl
              exact ⟨res, t', q', by simp only [↓reduceIte, hsent1, hhs1, Std.bind_ok, hih], hinv'⟩
          · rw [ite_eq_right hge]
            obtain ⟨l2, hdef, hinv2⟩ := hltCase hge
            exact ⟨.Blocked, back (some { used with device := tback (some out), link := l2, wake := core.num.U64.saturating_add ms 1#u64, is_blocked := true }), q,
              by simp only [Std.bind_ok, hdef], hinv2⟩
      | Later =>
        try dsimp only
        obtain ⟨hlT, hlF⟩ := hlater rfl
        cases b with
        | true =>
          obtain ⟨b1, hres, hbf, hbt⟩ := hlT rfl
          simp only [↓reduceIte, hres, Std.bind_ok]
          cases hb1 : b1 with
          | false => exact ⟨.Ended .Full, back (some { used with link := l1 }), q, by simp only [Bool.false_eq_true, ↓reduceIte], hbf hb1⟩
          | true =>
            obtain ⟨q1, hq1, hinv1⟩ := hbt hb1
            exact ⟨.Waits, back (some { used with link := l1 }), q1, by simp only [↓reduceIte, hq1, Std.bind_ok], hinv1⟩
        | false =>
          obtain ⟨hpre, l2, b1, hwant, hres, hbf, hbt⟩ := hlF rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases allowFresh with
          | true =>
            simp only [↓reduceIte, hwant, hres, Std.bind_ok]
            cases hb1 : b1 with
            | false => exact ⟨.Ended .Full, back (some { used with link := l2 }), q, by simp only [Bool.false_eq_true, ↓reduceIte], hbf hb1⟩
            | true =>
              obtain ⟨q1, hq1, hinv1⟩ := hbt hb1
              exact ⟨.Waits, back (some { used with link := l2 }), q1, by simp only [↓reduceIte, hq1, Std.bind_ok], hinv1⟩
          | false =>
            by_cases hsent0 : sent = 0#usize
            · obtain ⟨b0, hres0, hb0f⟩ := hpre rfl
              simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left hsent0, hres0, Std.bind_ok]
              cases hb0 : b0 with
              | false => exact ⟨.Ask, back (some { used with link := l1 }), q, by simp only [Bool.false_eq_true, ↓reduceIte], hb0f hb0⟩
              | true =>
                simp only [↓reduceIte, hwant, hres, Std.bind_ok]
                cases hb1 : b1 with
                | false => exact ⟨.Ended .Full, back (some { used with link := l2 }), q, by simp only [Bool.false_eq_true, ↓reduceIte], hbf hb1⟩
                | true =>
                  obtain ⟨q1, hq1, hinv1⟩ := hbt hb1
                  exact ⟨.Waits, back (some { used with link := l2 }), q1, by simp only [↓reduceIte, hq1, Std.bind_ok], hinv1⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hsent0, hwant, hres, Std.bind_ok]
              cases hb1 : b1 with
              | false => exact ⟨.Ended .Full, back (some { used with link := l2 }), q, by simp only [Bool.false_eq_true, ↓reduceIte], hbf hb1⟩
              | true =>
                obtain ⟨q1, hq1, hinv1⟩ := hbt hb1
                exact ⟨.Waits, back (some { used with link := l2 }), q1, by simp only [↓reduceIte, hq1, Std.bind_ok], hinv1⟩
      | Never err =>
        try dsimp only
        obtain ⟨hinvNo, hrf_fn⟩ := hnever err rfl
        cases b with
        | true =>
          exact ⟨.Ended .NoAnswer, back (some { used with link := l1 }), q,
            by simp only [↓reduceIte], hinvNo⟩
        | false =>
          obtain ⟨i4, hi4, -⟩ := CoreClock.micros_to_ms_spec sl0.time.micros
          simp only [Bool.false_eq_true, ↓reduceIte, StackTime.total_micros_eq, hi4, Std.bind_ok]
          by_cases hlt : ms < core.num.U64.saturating_add i4 1000#u64
          · rw [ite_eq_left hlt]
            obtain ⟨b1, hrf, hbt⟩ := hrf_fn rfl
            rw [hrf, Std.bind_ok]
            cases hb1 : b1 with
            | false =>
              exact ⟨.Ended .NoAnswer, back (some { used with link := l1 }), q,
                by simp only [Bool.false_eq_true, ↓reduceIte], hinvNo⟩
            | true =>
              exact ⟨.Waits, back (some { used with link := l1, wake := core.num.U64.saturating_add ms 1#u64 }), q,
                by simp only [↓reduceIte], hbt hb1⟩
          · rw [ite_eq_right hlt]
            exact ⟨.Ended .NoAnswer, back (some { used with link := l1 }), q, rfl, hinvNo⟩

theorem send_from_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) («at» : Usize) (held : memory.Held) (allowFresh : Bool) (hinv : Inv self)
    (hnow : ∃ ms, table.Table.now_ms portRoom routeRoom self.table = ok ms)
    (hloop : ∀ ms port addr, held.hop = .Port port addr →
      ∃ res t' q', router.Router.send_from_loop portRoom routeRoom slotRoom dev
        self.table self.queue «at» held.is_asked allowFresh self.table.now ms port addr held.sent = ok (res, t', q') ∧
      Inv { self with table := t', queue := q' }) :
    ∃ res after, router.Router.send_from portRoom routeRoom slotRoom rule dev self «at» held allowFresh =
      ok (res, after) ∧ Inv after := by
  unfold router.Router.send_from
  obtain ⟨ms, hms⟩ := hnow
  rw [hms, Std.bind_ok]
  cases hhop : held.hop with
  | Host => exact ⟨.Ended .NoAnswer, self, rfl, hinv⟩
  | Port port addr =>
    try dsimp only
    obtain ⟨res, t', q', hl, hinv'⟩ := hloop ms port addr hhop
    exact ⟨res, { self with table := t', queue := q' },
      by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair], hinv'⟩

theorem send_own_loop_ok {InvU : interface.Used D → Prop}
    (measure : interface.Used D → Nat)
    (portMutBack : Option (interface.Used D) → table.Table Ports Routes)
    (ms : U64) (now : fictionet_stack.time.Instant)
    (hstep : ∀ used, InvU used →
      ∃ o l,
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
          fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          used.link ms = ok (o, l) ∧
        (o = none → InvU { used with link := l }) ∧
        (∀ own, o = some own →
          ∃ o1 tback,
            dev.transmit used.device now own.len = ok (o1, tback) ∧
            (o1 = none → ∃ l1,
              fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
                fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                l ms = ok l1 ∧
              InvU { used with device := tback none, link := l1 }) ∧
            (∀ out, o1 = some out →
              (¬ Slice.len out >= own.len → ∃ l1,
                fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
                  fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                  l ms = ok l1 ∧
                InvU { used with device := tback (some out), link := l1 }) ∧
              (Slice.len out >= own.len →
                ∀ s : Slice U8, s.length = own.len.val →
                  ∃ l1 s1,
                    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
                      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                      l ms s = ok (l1, s1) ∧
                    ∀ d0 : D, ∃ d1, dev.send d0 = ok d1 ∧
                      InvU { used with device := d1, link := l1 } ∧
                      measure { used with device := d1, link := l1 } < measure used))))
    (used : interface.Used D) (hinv : InvU used) :
    ∃ used', router.Router.send_own_loop dev portMutBack ms now used = ok (portMutBack (some used')) ∧
      InvU used' := by
  generalize hk : measure used = k
  induction k using Nat.strong_induction_on generalizing used with
  | _ k ih =>
    subst hk
    rw [router.Router.send_own_loop.eq_def]
    obtain ⟨o, l, hprep, hnone, hsome⟩ := hstep used hinv
    simp only [hprep, Std.bind_ok, Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨{ used with link := l }, rfl, hnone rfl⟩
    | some own =>
      try dsimp only
      obtain ⟨o1, tback, htr, htrNone, htrSome⟩ := hsome own rfl
      simp only [htr, Std.bind_ok, Std.uncurry_apply_pair]
      cases o1 with
      | none =>
        try dsimp only
        obtain ⟨l1, hdef, hinv1⟩ := htrNone rfl
        exact ⟨{ used with device := tback none, link := l1 }, by simp only [hdef, Std.bind_ok], hinv1⟩
      | some out =>
        try dsimp only
        obtain ⟨hltCase, hgeCase⟩ := htrSome out rfl
        by_cases hge : Slice.len out >= own.len
        · rw [ite_eq_left hge]
          have hle : own.len.val ≤ out.length := by
            have h1 : (Slice.len out).val = out.length := Slice.len_val out
            scalar_tac
          obtain ⟨s, idxBack, hidx, hslen, _⟩ := slice_index_mut_range_to_ok out own.len hle
          obtain ⟨l1, s1, hemit1, hsend⟩ := hgeCase hge s hslen
          obtain ⟨d1, hsend1, hinv1, hdec⟩ := hsend (tback (some (idxBack s1)))
          obtain ⟨used', hih, hinv'⟩ :=
            ih (measure { used with device := d1, link := l1 }) hdec _ hinv1 rfl
          simp only [hidx, hemit1, hsend1, Std.bind_ok, Std.uncurry_apply_pair]
          exact ⟨used', hih, hinv'⟩
        · rw [ite_eq_right hge]
          obtain ⟨l1, hdef, hinv1⟩ := hltCase hge
          exact ⟨{ used with device := tback (some out), link := l1 }, by simp only [hdef, Std.bind_ok], hinv1⟩

theorem send_own_ok {Inv : router.Router Ports Routes Slots R → Prop}
    {InvU : interface.Used D → Prop}
    (self : router.Router Ports Routes Slots R) (port : Usize)
    (hnow : ∃ ms, table.Table.now_ms portRoom routeRoom self.table = ok ms)
    (hpmut : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back) ∧
      (o = none → Inv { self with table := back none }) ∧
      (∀ used, o = some used → InvU used ∧
        ∀ used', InvU used' → Inv { self with table := back (some used') }))
    (hloop : ∀ ms (back : Option (interface.Used D) → table.Table Ports Routes) used, InvU used →
      ∃ used', router.Router.send_own_loop dev back ms self.table.now used = ok (back (some used')) ∧
        InvU used') :
    ∃ after, router.Router.send_own portRoom routeRoom slotRoom rule dev self port = ok after ∧
      Inv after := by
  unfold router.Router.send_own
  obtain ⟨ms, hms⟩ := hnow
  obtain ⟨o, back, hpm, hnone, hsome⟩ := hpmut
  simp only [hms, hpm, Std.bind_ok, Std.uncurry_apply_pair]
  cases o with
  | none => exact ⟨{ self with table := back none }, rfl, hnone rfl⟩
  | some used =>
    try dsimp only
    obtain ⟨hinvU, hbackInv⟩ := hsome used rfl
    obtain ⟨used', hloop1, hinvU'⟩ := hloop ms back used hinvU
    rw [hloop1, Std.bind_ok]
    exact ⟨{ self with table := back (some used') }, rfl, hbackInv used' hinvU'⟩

end PollSteps

end RouterProofs.Effect.Router

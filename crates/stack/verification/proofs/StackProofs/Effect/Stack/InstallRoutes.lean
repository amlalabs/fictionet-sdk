import StackProofs.Effect.Stack.DrainNotice
import FictionetLayerIp.Groups.routes_ROUTES
import IpLayer.Top.Routes.Lookup4Loop
import IpLayer.Top.SetNow
import StorageLaws

/-! Exact active-table and cache readback for the stack's static route installation. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip FictionetSpec.Ip
open StackDifftest (StackHost)
open IpLayerWire (ok_of_spec)
open Machines (callNow)

set_option autoImplicit false

namespace StackEffect

variable {im : IpMemory}

private theorem route_capacity : fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT = 8#usize := by
  unfold fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT fictionet_layer_ip.routes.ROUTES
  rfl

private theorem take_through_write {A : Type} (table : List A) (i : Nat) (entry : A)
    (inside : i < table.length) :
    (table.set i entry).take (i + 1) = table.take i ++ [entry] := by
  induction table generalizing i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.set, List.take_succ_cons, List.cons_append]
      exact congrArg (head :: ·) (ih i (by simpa using inside))

private abbrev accepted (seen capacity : Nat) := min seen (min 8 capacity)

def withRoutes4 (host : StackHost im)
    (table : Array routes.Route4 8#usize) (count : Usize) : StackHost im :=
  { host with
    routes4 := table, routes4_len := count, default4 := 0#usize,
    last4 := (0#u32, none), last4_until := core.num.U64.MAX }

/-- The time a call at `now` leaves on a host's clock. -/
private abbrev later (host : StackHost im) (now : U64) : U64 :=
  if host.now < callNow now then callNow now else host.now

private theorem later_val (host : StackHost im) (now : U64) :
    (later host now).val = max host.now.val (callNow now).val := by
  unfold later
  split_ifs <;> scalar_tac

private theorem add_route4_readback (host : StackHost im) (now : U64) (entry : routes.Route4)
    (first : host.default4 = 0#usize) :
    if host.routes4_len.val < min 8 host.route_limits.fst.val then
      ∃ table count last6 until_,
        Host.add_route4 (stackMem im) host now entry = ok (true, withRoutes4
          { host with now := later host now, last6, last6_until := until_ } table count) ∧
        table.val = host.routes4.val.set host.routes4_len.val entry ∧
        count.val = host.routes4_len.val + 1
    else Host.add_route4 (stackMem im) host now entry = ok (false, host) := by
  unfold Host.add_route4
  obtain ⟨⟨places, back⟩, mutable, vals, size, written⟩ :=
    ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec host.routes4)
  have native : (stackMem im).coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut
      host.routes4 = ok (places, back) := mutable
  rw [native, bind_ok]
  have exactSize : places.length = 8 := size
  have slotBound : (Slice.len places).val = 8 := size
  by_cases room : host.routes4_len.val < min 8 host.route_limits.fst.val
  · rw [ite_eq_left room]
    change ∃ table count last6 until_, (if (decide (host.routes4_len ≥ Slice.len places) ||
      decide (host.routes4_len ≥ host.route_limits.fst)) = true then _ else _) =
      ok (true, withRoutes4 { host with now := later host now, last6, last6_until := until_ } table count) ∧ _ ∧ _
    have arenaRoom : host.routes4_len.val < places.length := by omega
    have slotRoom : host.routes4_len < Slice.len places := arenaRoom
    have limitRoom : host.routes4_len < host.route_limits.fst := by
      change host.routes4_len.val < host.route_limits.fst.val
      omega
    have hasRoom : ¬ (decide (host.routes4_len ≥ Slice.len places) ||
        decide (host.routes4_len ≥ host.route_limits.fst)) = true := by
      simp [not_le_of_gt slotRoom, not_le_of_gt limitRoom]
    rw [ite_eq_right hasRoom]
    obtain ⟨updated, update, upd⟩ := ok_of_spec (Slice.update_spec places host.routes4_len entry arenaRoom)
    obtain ⟨cnt, increment, inc⟩ := ok_of_spec (Usize.add_spec (x := host.routes4_len) (y := 1#usize) (by scalar_tac))
    have rowVals : updated.val = host.routes4.val.set host.routes4_len.val entry := by
      simp only [upd, Slice.set, Slice.setAtNat, Slice.from_val, vals]
    have rowSize : updated.length = (8#usize).val := by
      simp [Slice.length, rowVals]
    rw [update, bind_ok, increment, bind_ok]
    refine ⟨back updated, cnt, if host.last6_until ≤ now then (0#u128, 0#u128, none) else host.last6,
      if host.last6_until ≤ now then core.num.U64.MAX else host.last6_until, ?_,
      (written updated rowSize).trans rowVals, inc⟩
    dsimp only
    rw [IpLayerHost.set_now_route_cache_eq, bind_ok]
    simp only [ite_self]
    rw [withRoutes4, ← first]
  · rw [ite_eq_right room]
    change (if (decide (host.routes4_len ≥ Slice.len places) ||
      decide (host.routes4_len ≥ host.route_limits.fst)) = true then _ else _) = _
    have full : (decide (host.routes4_len ≥ Slice.len places) ||
        decide (host.routes4_len ≥ host.route_limits.fst)) = true := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      change (Slice.len places).val ≤ host.routes4_len.val ∨
        host.route_limits.fst.val ≤ host.routes4_len.val
      omega
    have kept : back places = host.routes4 := Aeneas.Std.Array.ext _ _ ((written places size).trans vals)
    rw [ite_eq_left full, kept]

def withRoutes6 (host : StackHost im)
    (table : Array routes.Route6 8#usize) (count : Usize) : StackHost im :=
  { host with
    routes6 := table, routes6_len := count, default6 := 0#usize,
    last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }

private theorem add_route6_readback (host : StackHost im) (now : U64) (entry : routes.Route6) (first : host.default6 = 0#usize)
    (empty4 : host.last4 = (0#u32, none)) (ends4 : host.last4_until = core.num.U64.MAX) :
    if host.routes6_len.val < min 8 host.route_limits.snd.val then
      ∃ table count,
        Host.add_route6 (stackMem im) host now entry = ok (true, withRoutes6 { host with now := later host now } table count) ∧
        table.val = host.routes6.val.set host.routes6_len.val entry ∧
        count.val = host.routes6_len.val + 1
    else Host.add_route6 (stackMem im) host now entry = ok (false, host) := by
  unfold Host.add_route6
  obtain ⟨⟨places, back⟩, mutable, vals, size, written⟩ :=
    ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec host.routes6)
  have native : (stackMem im).coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut
      host.routes6 = ok (places, back) := mutable
  rw [native, bind_ok]
  have exactSize : places.length = 8 := size
  have slotBound : (Slice.len places).val = 8 := size
  by_cases room : host.routes6_len.val < min 8 host.route_limits.snd.val
  · rw [ite_eq_left room]
    change ∃ table count, (if (decide (host.routes6_len ≥ Slice.len places) ||
      decide (host.routes6_len ≥ host.route_limits.snd)) = true then _ else _) =
      ok (true, withRoutes6 { host with now := later host now } table count) ∧ _ ∧ _
    have arenaRoom : host.routes6_len.val < places.length := by omega
    have slotRoom : host.routes6_len < Slice.len places := arenaRoom
    have limitRoom : host.routes6_len < host.route_limits.snd := by
      change host.routes6_len.val < host.route_limits.snd.val
      omega
    have hasRoom : ¬ (decide (host.routes6_len ≥ Slice.len places) ||
        decide (host.routes6_len ≥ host.route_limits.snd)) = true := by
      simp [not_le_of_gt slotRoom, not_le_of_gt limitRoom]
    rw [ite_eq_right hasRoom]
    obtain ⟨updated, update, upd⟩ := ok_of_spec (Slice.update_spec places host.routes6_len entry arenaRoom)
    obtain ⟨cnt, increment, inc⟩ := ok_of_spec (Usize.add_spec (x := host.routes6_len) (y := 1#usize) (by scalar_tac))
    have rowVals : updated.val = host.routes6.val.set host.routes6_len.val entry := by
      simp only [upd, Slice.set, Slice.setAtNat, Slice.from_val, vals]
    have rowSize : updated.length = (8#usize).val := by
      simp [Slice.length, rowVals]
    rw [update, bind_ok, increment, bind_ok]
    refine ⟨back updated, cnt, ?_, (written updated rowSize).trans rowVals, inc⟩
    dsimp only
    rw [IpLayerHost.set_now_route_cache_eq, bind_ok]
    simp only [withRoutes6, ← first, empty4, ends4, ite_self, gt_iff_lt]
  · rw [ite_eq_right room]
    change (if (decide (host.routes6_len ≥ Slice.len places) ||
      decide (host.routes6_len ≥ host.route_limits.snd)) = true then _ else _) = _
    have full : (decide (host.routes6_len ≥ Slice.len places) ||
        decide (host.routes6_len ≥ host.route_limits.snd)) = true := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      change (Slice.len places).val ≤ host.routes6_len.val ∨
        host.route_limits.snd.val ≤ host.routes6_len.val
      omega
    have kept : back places = host.routes6 := Aeneas.Std.Array.ext _ _ ((written places size).trans vals)
    rw [ite_eq_left full, kept]

private theorem install_routes_loop0_readback (initial : StackHost im) (now : U64) (routing : fictionet_layer_ip.given.Routing)
    (cursor : Usize) (stored : Array routes.Route4 8#usize) (storedCount : Usize)
    (aligned : storedCount.val = accepted cursor.val initial.route_limits.fst.val)
    (readPrefix : stored.val.take storedCount.val = routing.routes4.val.take storedCount.val)
    (bound : cursor.val ≤ min routing.routes4_len.val 8) :
    ∃ clock last6 until_ replacement count,
      install_routes_loop0 im.mem (withRoutes4 initial stored storedCount) now routing cursor = ok (withRoutes4
        { initial with now := clock, last6, last6_until := until_ } replacement count, routing.routes6, routing.routes6_len) ∧
      clock.val = (if storedCount.val < count.val then max initial.now.val (callNow now).val else initial.now.val) ∧
      count.val = accepted routing.routes4_len.val initial.route_limits.fst.val ∧
      replacement.val.take count.val = routing.routes4.val.take count.val := by
  generalize remaining : 8 - cursor.val = size
  induction size using Nat.strong_induction_on generalizing initial cursor stored storedCount with
  | h _ ih =>
    subst remaining
    rw [install_routes_loop0]
    by_cases visit : cursor.val < min routing.routes4_len.val 8
    · have earlier : cursor < routing.routes4_len := by scalar_tac
      have inside : cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT := by rw [route_capacity]; scalar_tac
      have enter : (decide (cursor < routing.routes4_len) &&
          decide (cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT)) = true := by
        simp [earlier, inside]
      simp only [enter, ↓reduceIte]
      have indexBound : cursor.val < routing.routes4.length := by scalar_tac
      obtain ⟨entry, read, value⟩ := ok_of_spec (Array.index_usize_spec routing.routes4 cursor indexBound)
      obtain ⟨following, increment, inc⟩ := ok_of_spec (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      rw [read, bind_ok]
      have incVal : following.val = cursor.val + 1 := inc
      have less : 8 - following.val < 8 - cursor.val := by omega
      have nextBound : following.val ≤ min routing.routes4_len.val 8 := by omega
      have effect := add_route4_readback (withRoutes4 initial stored storedCount) now entry rfl
      change (if storedCount.val < min 8 initial.route_limits.fst.val then _ else _) at effect
      by_cases room : storedCount.val < min 8 initial.route_limits.fst.val
      · rw [ite_eq_left room] at effect
        obtain ⟨updated, cnt, last6, until_, write, vals, cntVal⟩ := effect
        let moved : StackHost im := { initial with now := later initial now, last6, last6_until := until_ }
        change Host.add_route4 (stackMem im) (withRoutes4 initial stored storedCount) now entry =
          ok (true, withRoutes4 moved updated cnt) at write
        change updated.val = stored.val.set storedCount.val entry at vals
        change cnt.val = storedCount.val + 1 at cntVal
        have atCount : storedCount.val = cursor.val := by
          simp only [accepted] at aligned
          omega
        have nextCount : cnt.val = accepted following.val initial.route_limits.fst.val := by
          simp only [accepted] at aligned ⊢
          omega
        have copy : updated.val.take cnt.val = routing.routes4.val.take cnt.val := by
          have limitOld : storedCount.val < stored.val.length := by
            rw [stored.property]
            exact (Nat.lt_min.mp room).1
          rw [vals, cntVal, take_through_write _ _ _ limitOld, readPrefix, atCount,
            List.take_succ_eq_append_getElem (show cursor.val < routing.routes4.val.length from indexBound), value]
        rw [write, bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [increment, bind_ok]
        obtain ⟨clock, lastHop, ends, replacement, count, run, time, size, same⟩ :=
          ih _ less moved following updated cnt nextCount copy nextBound rfl
        refine ⟨clock, lastHop, ends, replacement, count, run, ?_, size, same⟩
        have more : storedCount.val < count.val := by
          change count.val = accepted routing.routes4_len.val initial.route_limits.fst.val at size
          simp only [accepted] at size nextCount
          omega
        have latest : moved.now.val = max initial.now.val (callNow now).val := later_val initial now
        rw [ite_eq_left more, time, latest]
        split_ifs <;> omega
      · rw [ite_eq_right room] at effect
        rw [effect, bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [increment, bind_ok]
        have nextCount : storedCount.val = accepted following.val initial.route_limits.fst.val := by
          simp only [accepted] at aligned ⊢
          omega
        exact ih _ less initial following stored storedCount nextCount readPrefix nextBound rfl
    · have stay : (decide (cursor < routing.routes4_len) &&
          decide (cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT)) = false := by
        by_cases smaller : cursor < routing.routes4_len
        · have smallerVal : cursor.val < routing.routes4_len.val := smaller
          have full : ¬ cursor.val < 8 := fun lt => visit (Nat.lt_min.mpr ⟨smallerVal, lt⟩)
          have noCap : ¬ cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT := by
            rw [route_capacity]
            exact full
          simp [noCap]
        · simp [smaller]
      simp only [stay, Bool.false_eq_true, ↓reduceIte]
      refine ⟨initial.now, _, _, stored, storedCount, rfl, by simp, ?_, readPrefix⟩
      simp only [accepted] at aligned ⊢
      omega

private theorem install_routes_loop1_readback (initial : StackHost im) (now : U64)
    (incoming : Array routes.Route6 8#usize) (requested : Usize)
    (empty4 : initial.last4 = (0#u32, none)) (ends4 : initial.last4_until = core.num.U64.MAX)
    (cursor : Usize) (stored : Array routes.Route6 8#usize) (storedCount : Usize)
    (aligned : storedCount.val = accepted cursor.val initial.route_limits.snd.val)
    (readPrefix : stored.val.take storedCount.val = incoming.val.take storedCount.val)
    (bound : cursor.val ≤ min requested.val 8) :
    ∃ clock replacement count,
      install_routes_loop1 im.mem (withRoutes6 initial stored storedCount) now incoming requested cursor =
        ok (withRoutes6 { initial with now := clock } replacement count) ∧
      clock.val = (if storedCount.val < count.val then max initial.now.val (callNow now).val else initial.now.val) ∧
      count.val = accepted requested.val initial.route_limits.snd.val ∧
      replacement.val.take count.val = incoming.val.take count.val := by
  generalize remaining : 8 - cursor.val = size
  induction size using Nat.strong_induction_on generalizing initial cursor stored storedCount with
  | h _ ih =>
    subst remaining
    rw [install_routes_loop1]
    by_cases visit : cursor.val < min requested.val 8
    · have earlier : cursor < requested := by scalar_tac
      have inside : cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT := by rw [route_capacity]; scalar_tac
      have enter : (decide (cursor < requested) && decide (cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT)) = true := by
        simp [earlier, inside]
      simp only [enter, ↓reduceIte]
      have indexBound : cursor.val < incoming.length := by scalar_tac
      obtain ⟨entry, read, value⟩ := ok_of_spec (Array.index_usize_spec incoming cursor indexBound)
      obtain ⟨following, increment, inc⟩ := ok_of_spec (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      rw [read, bind_ok]
      have incVal : following.val = cursor.val + 1 := inc
      have less : 8 - following.val < 8 - cursor.val := by omega
      have nextBound : following.val ≤ min requested.val 8 := by omega
      have effect := add_route6_readback (withRoutes6 initial stored storedCount) now entry rfl empty4 ends4
      change (if storedCount.val < min 8 initial.route_limits.snd.val then _ else _) at effect
      by_cases room : storedCount.val < min 8 initial.route_limits.snd.val
      · rw [ite_eq_left room] at effect
        obtain ⟨updated, cnt, write, vals, cntVal⟩ := effect
        let moved : StackHost im := { initial with now := later initial now }
        change Host.add_route6 (stackMem im) (withRoutes6 initial stored storedCount) now entry =
          ok (true, withRoutes6 moved updated cnt) at write
        change updated.val = stored.val.set storedCount.val entry at vals
        change cnt.val = storedCount.val + 1 at cntVal
        have atCount : storedCount.val = cursor.val := by
          simp only [accepted] at aligned
          omega
        have nextCount : cnt.val = accepted following.val initial.route_limits.snd.val := by
          simp only [accepted] at aligned ⊢
          omega
        have copy : updated.val.take cnt.val = incoming.val.take cnt.val := by
          have limitOld : storedCount.val < stored.val.length := by
            rw [stored.property]
            exact (Nat.lt_min.mp room).1
          rw [vals, cntVal, take_through_write _ _ _ limitOld, readPrefix, atCount,
            List.take_succ_eq_append_getElem (show cursor.val < incoming.val.length from indexBound), value]
        rw [write, bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [increment, bind_ok]
        obtain ⟨clock, replacement, count, run, time, size, same⟩ :=
          ih _ less moved empty4 ends4 following updated cnt nextCount copy nextBound rfl
        refine ⟨clock, replacement, count, run, ?_, size, same⟩
        have more : storedCount.val < count.val := by
          change count.val = accepted requested.val initial.route_limits.snd.val at size
          simp only [accepted] at size nextCount
          omega
        have latest : moved.now.val = max initial.now.val (callNow now).val := later_val initial now
        rw [ite_eq_left more, time, latest]
        split_ifs <;> omega
      · rw [ite_eq_right room] at effect
        rw [effect, bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [increment, bind_ok]
        have nextCount : storedCount.val = accepted following.val initial.route_limits.snd.val := by
          simp only [accepted] at aligned ⊢
          omega
        exact ih _ less initial empty4 ends4 following stored storedCount nextCount readPrefix nextBound rfl
    · have stay : (decide (cursor < requested) && decide (cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT)) = false := by
        by_cases smaller : cursor < requested
        · have smallerVal : cursor.val < requested.val := smaller
          have full : ¬ cursor.val < 8 := fun lt => visit (Nat.lt_min.mpr ⟨smallerVal, lt⟩)
          have noCap : ¬ cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT := by
            rw [route_capacity]
            exact full
          simp [noCap]
        · simp [smaller]
      simp only [stay, Bool.false_eq_true, ↓reduceIte]
      refine ⟨initial.now, stored, storedCount, rfl, by simp, ?_, readPrefix⟩
      simp only [accepted] at aligned ⊢
      omega

/-- The stack installs the ordered active prefix of each configured table.
Each prefix is clipped by the configured count, the eight-entry storage
capacity and the corresponding host limit. With a route installed the clock is the later of the
clock and the call's time. Other host fields are framed. -/
theorem install_routes_readback (host : StackHost im) (now : U64) (routing : fictionet_layer_ip.given.Routing) :
    ∃ clock table4 count4 table6 count6,
      install_routes im.mem host now routing =
        ok (withRoutes6 (withRoutes4 { host with now := clock } table4 count4) table6 count6) ∧
      clock.val = (if count4 ≠ 0#usize ∨ count6 ≠ 0#usize then max host.now.val (callNow now).val
        else host.now.val) ∧
      count4.val = min routing.routes4_len.val (min 8 host.route_limits.1.val) ∧
      count6.val = min routing.routes6_len.val (min 8 host.route_limits.2.val) ∧
      table4.val.take count4.val = routing.routes4.val.take count4.val ∧
      table6.val.take count6.val = routing.routes6.val.take count6.val := by
  obtain ⟨clock4, last6, until6, table4, count4, run4, time4, size4, prefix4⟩ :=
    install_routes_loop0_readback host now routing 0#usize host.routes4 0#usize
      (by simp [accepted]) (by simp) (by simp)
  let first : StackHost im := { host with now := clock4, last6, last6_until := until6 }
  obtain ⟨clock, table6, count6, run6, time, size6, prefix6⟩ :=
    install_routes_loop1_readback (withRoutes4 first table4 count4) now routing.routes6 routing.routes6_len
      rfl rfl 0#usize host.routes6 0#usize (by simp [accepted]) (by simp) (by simp)
  refine ⟨clock, table4, count4, table6, count6, ?_, ?_, size4, size6, prefix4, prefix6⟩
  · unfold install_routes
    have clear4 : Host.clear_routes4 (stackMem im) host =
        ok (withRoutes4 host host.routes4 0#usize) := rfl
    rw [clear4, bind_ok, run4, bind_ok]
    simp only [Std.uncurry_apply_pair]
    have clear6 : Host.clear_routes6 (stackMem im) (withRoutes4 first table4 count4) =
        ok (withRoutes6 (withRoutes4 first table4 count4) host.routes6 0#usize) := rfl
    rw [clear6, bind_ok]
    exact run6
  · change clock.val = (if 0 < count6.val then max clock4.val _ else clock4.val) at time
    change clock4.val = (if 0 < count4.val then _ else _) at time4
    have none4 : count4 ≠ 0#usize ↔ 0 < count4.val := by scalar_tac
    have none6 : count6 ≠ 0#usize ↔ 0 < count6.val := by scalar_tac
    simp only [time, time4, none4, none6]
    split_ifs <;> omega

/-- The first default route of each installed table is the one in use. -/
theorem install_routes_defaults {host after : StackHost im} {now : U64} {routing : fictionet_layer_ip.given.Routing}
    (run : install_routes im.mem host now routing = ok after) : after.default4 = 0#usize ∧ after.default6 = 0#usize := by
  obtain ⟨_, _, _, _, _, installed, -⟩ := install_routes_readback host now routing
  cases Result.ok_injective (run.symm.trans installed)
  exact ⟨rfl, rfl⟩

/-- The native static lookups on the installed tables select an unexpired
longest-prefix route among the accepted configuration entries. -/
theorem install_routes_lookup_rfc (host : StackHost im) (now : U64) (routing : fictionet_layer_ip.given.Routing) :
    ∃ configured, install_routes im.mem host now routing = ok configured ∧
      (∀ (dst : U32) (at_ : U64), ∃ res,
        routes.lookup4 configured.routes4.to_slice configured.routes4_len configured.default4 dst at_ = ok res ∧
        LongestPrefixRoute4
          ((routing.routes4.val.take (min routing.routes4_len.val (min 8 host.route_limits.1.val))).map
             (fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
          dst.bv at_.val (res.map UScalar.bv)) ∧
      (∀ (dst : U128) (at_ : U64), ∃ res,
        routes.lookup6 configured.routes6.to_slice configured.routes6_len configured.default6 dst at_ = ok res ∧
        LongestPrefixRoute6
          ((routing.routes6.val.take (min routing.routes6_len.val (min 8 host.route_limits.2.val))).map
             (fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
          dst.bv at_.val (res.map UScalar.bv)) := by
  obtain ⟨_, table4, count4, table6, count6, installed, _, count4Val, count6Val, entries4, entries6⟩ :=
    install_routes_readback host now routing
  refine ⟨_, installed, ?_, ?_⟩
  · intro dst at_
    obtain ⟨result, run, longest⟩ := IpLayerRoutes.lookup4_rfc table4.to_slice count4 0#usize dst at_
    refine ⟨result, run, ?_⟩
    rw [Array.val_to_slice, entries4, count4Val] at longest
    exact longest
  · intro dst at_
    obtain ⟨result, run, longest⟩ := IpLayerRoutes.lookup6_rfc table6.to_slice count6 0#usize dst at_
    refine ⟨result, run, ?_⟩
    rw [Array.val_to_slice, entries6, count6Val] at longest
    exact longest

#print axioms install_routes_readback
#print axioms install_routes_lookup_rfc

end StackEffect

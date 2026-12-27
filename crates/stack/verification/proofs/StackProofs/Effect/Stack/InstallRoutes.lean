import StackProofs.Effect.Stack.DrainNotice
import FictionetLayerIp.Groups.routes_ROUTES
import IpLayer.Top.Routes.Lookup4Loop
import StorageLaws

/-! Exact active-table and cache readback for the stack's static route installation. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip FictionetSpec.Ip
open StackDifftest (StackHost)
open IpLayerWire (ok_of_spec)

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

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

def withRoutes4 (host : StackHost R MB)
    (table : Array routes.Route4 8#usize) (count : Usize) : StackHost R MB :=
  { host with
    routes4 := table, routes4_len := count, default4 := 0#usize,
    last4 := (0#u32, none), last4_until := core.num.U64.MAX }

private theorem add_route4_readback (host : StackHost R MB) (entry : routes.Route4) (first : host.default4 = 0#usize) :
    if host.routes4_len.val < min 8 host.route_limits.fst.val then
      ∃ table count,
        Host.add_route4 (stackMem R MB) host entry = ok (true, withRoutes4 host table count) ∧
        table.val = host.routes4.val.set host.routes4_len.val entry ∧
        count.val = host.routes4_len.val + 1
    else Host.add_route4 (stackMem R MB) host entry = ok (false, host) := by
  unfold Host.add_route4
  obtain ⟨⟨places, back⟩, mutable, vals, size, written⟩ :=
    ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec host.routes4)
  have native : (stackMem R MB).coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut
      host.routes4 = ok (places, back) := mutable
  rw [native, bind_ok]
  have exactSize : places.length = 8 := size
  have slotBound : (Slice.len places).val = 8 := size
  by_cases room : host.routes4_len.val < min 8 host.route_limits.fst.val
  · rw [ite_eq_left room]
    change ∃ table count, (if (decide (host.routes4_len ≥ Slice.len places) ||
      decide (host.routes4_len ≥ host.route_limits.fst)) = true then _ else _) =
      ok (true, withRoutes4 host table count) ∧ _ ∧ _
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
    exact ⟨back updated, cnt, by rw [withRoutes4, ← first], (written updated rowSize).trans rowVals, inc⟩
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

def withRoutes6 (host : StackHost R MB)
    (table : Array routes.Route6 8#usize) (count : Usize) : StackHost R MB :=
  { host with
    routes6 := table, routes6_len := count, default6 := 0#usize,
    last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }

private theorem add_route6_readback (host : StackHost R MB) (entry : routes.Route6) (first : host.default6 = 0#usize) :
    if host.routes6_len.val < min 8 host.route_limits.snd.val then
      ∃ table count,
        Host.add_route6 (stackMem R MB) host entry = ok (true, withRoutes6 host table count) ∧
        table.val = host.routes6.val.set host.routes6_len.val entry ∧
        count.val = host.routes6_len.val + 1
    else Host.add_route6 (stackMem R MB) host entry = ok (false, host) := by
  unfold Host.add_route6
  obtain ⟨⟨places, back⟩, mutable, vals, size, written⟩ :=
    ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec host.routes6)
  have native : (stackMem R MB).coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut
      host.routes6 = ok (places, back) := mutable
  rw [native, bind_ok]
  have exactSize : places.length = 8 := size
  have slotBound : (Slice.len places).val = 8 := size
  by_cases room : host.routes6_len.val < min 8 host.route_limits.snd.val
  · rw [ite_eq_left room]
    change ∃ table count, (if (decide (host.routes6_len ≥ Slice.len places) ||
      decide (host.routes6_len ≥ host.route_limits.snd)) = true then _ else _) =
      ok (true, withRoutes6 host table count) ∧ _ ∧ _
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
    exact ⟨back updated, cnt, by rw [withRoutes6, ← first], (written updated rowSize).trans rowVals, inc⟩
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

private theorem install_routes_loop0_readback (initial : StackHost R MB) (routing : fictionet_layer_ip.given.Routing)
    (cursor : Usize) (stored : Array routes.Route4 8#usize) (storedCount : Usize)
    (aligned : storedCount.val = accepted cursor.val initial.route_limits.fst.val)
    (readPrefix : stored.val.take storedCount.val = routing.routes4.val.take storedCount.val)
    (bound : cursor.val ≤ min routing.routes4_len.val 8) :
    ∃ replacement count,
      install_routes_loop0 (withRoutes4 initial stored storedCount) routing cursor = ok (withRoutes4 initial replacement count, routing.routes6, routing.routes6_len) ∧
      count.val = accepted routing.routes4_len.val initial.route_limits.fst.val ∧
      replacement.val.take count.val = routing.routes4.val.take count.val := by
  generalize remaining : 8 - cursor.val = size
  induction size using Nat.strong_induction_on generalizing cursor stored storedCount with
  | h _ ih =>
    subst remaining
    rw [install_routes_loop0]
    by_cases visit : cursor.val < min routing.routes4_len.val 8
    · have earlier : cursor < routing.routes4_len := by scalar_tac
      have inside : cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT := by rw [route_capacity]; scalar_tac
      have enter : (decide (cursor < routing.routes4_len) && decide (cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT)) = true := by
        simp [earlier, inside]
      simp only [enter, ↓reduceIte]
      have indexBound : cursor.val < routing.routes4.length := by scalar_tac
      obtain ⟨entry, read, value⟩ := ok_of_spec (Array.index_usize_spec routing.routes4 cursor indexBound)
      obtain ⟨following, increment, inc⟩ := ok_of_spec (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      rw [read, bind_ok]
      have incVal : following.val = cursor.val + 1 := inc
      have less : 8 - following.val < 8 - cursor.val := by omega
      have nextBound : following.val ≤ min routing.routes4_len.val 8 := by omega
      have effect := add_route4_readback (withRoutes4 initial stored storedCount) entry rfl
      change (if storedCount.val < min 8 initial.route_limits.fst.val then _ else _) at effect
      by_cases room : storedCount.val < min 8 initial.route_limits.fst.val
      · rw [ite_eq_left room] at effect
        obtain ⟨updated, cnt, write, vals, cntVal⟩ := effect
        change Host.add_route4 (stackMem R MB) (withRoutes4 initial stored storedCount) entry =
          ok (true, withRoutes4 initial updated cnt) at write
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
        exact ih _ less following updated cnt nextCount copy nextBound rfl
      · rw [ite_eq_right room] at effect
        rw [effect, bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [increment, bind_ok]
        have nextCount : storedCount.val = accepted following.val initial.route_limits.fst.val := by
          simp only [accepted] at aligned ⊢
          omega
        exact ih _ less following stored storedCount nextCount readPrefix nextBound rfl
    · have stay : (decide (cursor < routing.routes4_len) && decide (cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT)) = false := by
        by_cases smaller : cursor < routing.routes4_len
        · have smallerVal : cursor.val < routing.routes4_len.val := smaller
          have full : ¬ cursor.val < 8 := fun lt => visit (Nat.lt_min.mpr ⟨smallerVal, lt⟩)
          have noCap : ¬ cursor < fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT := by
            rw [route_capacity]
            exact full
          simp [noCap]
        · simp [smaller]
      simp only [stay, Bool.false_eq_true, ↓reduceIte]
      refine ⟨stored, storedCount, rfl, ?_, readPrefix⟩
      simp only [accepted] at aligned ⊢
      omega

private theorem install_routes_loop1_readback (initial : StackHost R MB) (incoming : Array routes.Route6 8#usize) (requested : Usize)
    (cursor : Usize) (stored : Array routes.Route6 8#usize) (storedCount : Usize)
    (aligned : storedCount.val = accepted cursor.val initial.route_limits.snd.val)
    (readPrefix : stored.val.take storedCount.val = incoming.val.take storedCount.val)
    (bound : cursor.val ≤ min requested.val 8) :
    ∃ replacement count,
      install_routes_loop1 (withRoutes6 initial stored storedCount) incoming requested cursor = ok (withRoutes6 initial replacement count) ∧
      count.val = accepted requested.val initial.route_limits.snd.val ∧
      replacement.val.take count.val = incoming.val.take count.val := by
  generalize remaining : 8 - cursor.val = size
  induction size using Nat.strong_induction_on generalizing cursor stored storedCount with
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
      have effect := add_route6_readback (withRoutes6 initial stored storedCount) entry rfl
      change (if storedCount.val < min 8 initial.route_limits.snd.val then _ else _) at effect
      by_cases room : storedCount.val < min 8 initial.route_limits.snd.val
      · rw [ite_eq_left room] at effect
        obtain ⟨updated, cnt, write, vals, cntVal⟩ := effect
        change Host.add_route6 (stackMem R MB) (withRoutes6 initial stored storedCount) entry =
          ok (true, withRoutes6 initial updated cnt) at write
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
        exact ih _ less following updated cnt nextCount copy nextBound rfl
      · rw [ite_eq_right room] at effect
        rw [effect, bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [increment, bind_ok]
        have nextCount : storedCount.val = accepted following.val initial.route_limits.snd.val := by
          simp only [accepted] at aligned ⊢
          omega
        exact ih _ less following stored storedCount nextCount readPrefix nextBound rfl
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
      refine ⟨stored, storedCount, rfl, ?_, readPrefix⟩
      simp only [accepted] at aligned ⊢
      omega

/-- The stack installs the ordered active prefix of each configured table.
Each prefix is clipped by the configured count, the eight-entry storage
capacity and the corresponding host limit. Other host fields are framed. -/
theorem install_routes_readback (host : StackHost R MB) (routing : fictionet_layer_ip.given.Routing) :
    ∃ table4 count4 table6 count6,
      install_routes host routing = ok (withRoutes6 (withRoutes4 host table4 count4) table6 count6) ∧
      count4.val = min routing.routes4_len.val (min 8 host.route_limits.1.val) ∧
      count6.val = min routing.routes6_len.val (min 8 host.route_limits.2.val) ∧
      table4.val.take count4.val = routing.routes4.val.take count4.val ∧
      table6.val.take count6.val = routing.routes6.val.take count6.val := by
  obtain ⟨table4, count4, run4, size4, prefix4⟩ :=
    install_routes_loop0_readback host routing 0#usize host.routes4 0#usize
      (by simp [accepted]) (by simp) (by simp)
  obtain ⟨table6, count6, run6, size6, prefix6⟩ :=
    install_routes_loop1_readback (withRoutes4 host table4 count4) routing.routes6 routing.routes6_len
      0#usize host.routes6 0#usize (by simp [accepted]) (by simp) (by simp)
  refine ⟨table4, count4, table6, count6, ?_, size4, size6, prefix4, prefix6⟩
  unfold install_routes
  have clear4 : Host.clear_routes4 (stackMem R MB) host =
      ok (withRoutes4 host host.routes4 0#usize) := rfl
  rw [clear4, bind_ok, run4, bind_ok]
  simp only [Std.uncurry_apply_pair]
  have clear6 : Host.clear_routes6 (stackMem R MB) (withRoutes4 host table4 count4) =
      ok (withRoutes6 (withRoutes4 host table4 count4) host.routes6 0#usize) := rfl
  rw [clear6, bind_ok]
  exact run6

/-- The first default route of each installed table is the one in use. -/
theorem install_routes_defaults {host after : StackHost R MB} {routing : fictionet_layer_ip.given.Routing}
    (run : install_routes host routing = ok after) : after.default4 = 0#usize ∧ after.default6 = 0#usize := by
  obtain ⟨_, _, _, _, installed, -⟩ := install_routes_readback host routing
  cases Result.ok_injective (run.symm.trans installed)
  exact ⟨rfl, rfl⟩

/-- The native static lookups on the installed tables select an unexpired
longest-prefix route among the accepted configuration entries. -/
theorem install_routes_lookup_rfc (host : StackHost R MB) (routing : fictionet_layer_ip.given.Routing) :
    ∃ configured, install_routes host routing = ok configured ∧
      (∀ (dst : U32) (now : U64), ∃ res,
        routes.lookup4 configured.routes4.to_slice configured.routes4_len configured.default4 dst now = ok res ∧
        LongestPrefixRoute4
          ((routing.routes4.val.take (min routing.routes4_len.val (min 8 host.route_limits.1.val))).map
             (fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
          dst.bv now.val (res.map UScalar.bv)) ∧
      (∀ (dst : U128) (now : U64), ∃ res,
        routes.lookup6 configured.routes6.to_slice configured.routes6_len configured.default6 dst now = ok res ∧
        LongestPrefixRoute6
          ((routing.routes6.val.take (min routing.routes6_len.val (min 8 host.route_limits.2.val))).map
             (fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
          dst.bv now.val (res.map UScalar.bv)) := by
  obtain ⟨table4, count4, table6, count6, installed, count4Val, count6Val, entries4, entries6⟩ :=
    install_routes_readback host routing
  refine ⟨_, installed, ?_, ?_⟩
  · intro dst now
    obtain ⟨result, run, longest⟩ := IpLayerRoutes.lookup4_rfc table4.to_slice count4 0#usize dst now
    refine ⟨result, run, ?_⟩
    rw [Array.val_to_slice, entries4, count4Val] at longest
    exact longest
  · intro dst now
    obtain ⟨result, run, longest⟩ := IpLayerRoutes.lookup6_rfc table6.to_slice count6 0#usize dst now
    refine ⟨result, run, ?_⟩
    rw [Array.val_to_slice, entries6, count6Val] at longest
    exact longest

#print axioms install_routes_readback
#print axioms install_routes_lookup_rfc

end StackEffect

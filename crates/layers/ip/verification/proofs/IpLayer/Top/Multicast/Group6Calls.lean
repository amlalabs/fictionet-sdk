import IpLayer.Effect.Host.JoinGroups
import IpLayer.Lemmas.Multicast.Reports
import IpLayer.Top.Multicast.GroupTables
import IpLayer.Top.Multicast.TableLeave

/-! `Host.join_group6` and `Host.leave_group6`, with the exact table they return. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip IpLayerWire
open IpLayerTop IpLayerReports

set_option autoImplicit false

namespace IpLayerMulticast

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What a change of the IPv6 table returns: the host with only that table changed. -/
structure Table6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (run : Result (Bool × _)) (joined : Bool)
    (groups : Std.Array U128 8#usize) (len : Usize) : Prop where
  run_eq : run = ok (joined, { host with groups6_len := len, groups6 := groups })
  len_le : len.val ≤ 8
  kept : joined = false → groups = host.groups6 ∧ len = host.groups6_len

private theorem join_and {α : Type} {large reportable : Prop} {group : α} {room : Nat} {leaving old new : List α}
    {joined : Bool} (yes : large) (join : GroupJoin reportable group room leaving old joined new) :
    GroupJoin (large ∧ reportable) group room leaving old joined new := by
  cases join with
  | notReportable no => exact .notReportable fun h => no h.2
  | tableFull able absent full => exact .tableFull ⟨yes, able⟩ absent full
  | already able held => exact .already ⟨yes, able⟩ held
  | added able absent space place => exact .added ⟨yes, able⟩ absent space place

/-- What the table alone lets in: there is room for eight groups. -/
private theorem table_join6 (groups : Std.Array U128 8#usize) (n : Usize) (fits : n.val ≤ 8) (group : U128) :
    ∃ joined table len, multicast.join_group6 groups.to_slice n group = ok (joined, table, len) ∧
      GroupJoin (mldReportableGroup group.bv) group 8 [] (groups.val.take n.val) joined
        ((Array.from_slice groups table).val.take len.val) ∧
      (joined = false → Array.from_slice groups table = groups ∧ len = n) ∧ len.val ≤ 8 := by
  have size : groups.to_slice.length = 8 := by simp [Array.to_slice, Slice.length]
  have size' : groups.val.length = 8 := by simp
  have own : groups.to_slice.val = groups.val := Array.val_to_slice _
  obtain ⟨b, hb, reportable⟩ := is_reportable_group6_rfc group
  obtain ⟨found, hfound, member, -⟩ := has_group6_rfc groups.to_slice n group (by omega)
  rw [own, mem_bv] at member
  unfold multicast.join_group6
  rw [hb, bind_ok]
  cases b with
  | false =>
    refine ⟨false, _, _, by simp, ?_, fun _ => ⟨array_from_own_slice _, rfl⟩, fits⟩
    rw [array_from_own_slice]
    exact .notReportable fun h => by cases reportable.mpr h
  | true =>
    have yes := reportable.mp rfl
    simp only [↓reduceIte, hfound, bind_ok]
    cases found with
    | true =>
      refine ⟨true, _, _, by simp, ?_, fun _ => ⟨array_from_own_slice _, rfl⟩, fits⟩
      rw [array_from_own_slice]
      exact .already yes (member.mp rfl)
    | false =>
      have absent : group ∉ groups.val.take n.val := fun h => by cases member.mpr h
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases full : n ≥ Slice.len groups.to_slice
      · simp only [full, ↓reduceIte]
        refine ⟨false, _, _, rfl, ?_, fun _ => ⟨array_from_own_slice _, rfl⟩, fits⟩
        rw [array_from_own_slice]
        refine .tableFull yes absent (.inl ?_)
        have : 8 ≤ n.val := by scalar_tac
        rw [List.length_take]; omega
      · have space : n.val < 8 := by scalar_tac
        simp only [full, ↓reduceIte]
        obtain ⟨table, hupd, updv⟩ := ok_of_spec (Slice.update_spec groups.to_slice n group (by omega))
        obtain ⟨len, hlen, lenv⟩ := ok_of_spec (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))
        rw [hupd, bind_ok, hlen, bind_ok]
        have lenv' : len.val = n.val + 1 := lenv
        have tableVal : table.val = groups.val.set n.val group := by
          rw [updv]; simp [Slice.set, Slice.setAtNat, Array.to_slice]
        have value : (Array.from_slice groups table).val = groups.val.set n.val group := by
          rw [Array.from_slice_val _ _ (by rw [tableVal, List.length_set]; exact size'), tableVal]
        refine ⟨true, _, len, rfl, ?_, (fun h => by cases h), by omega⟩
        rw [value, lenv', take_set_next _ _ _ (by omega)]
        exact .added yes absent (by rw [List.length_take]; omega) (.inr (by simp))

/-- `Host.join_group6` always answers, with the table `GroupJoin` gives. -/
theorem host_join6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fits : host.groups6_len.val ≤ 8) (reports : host.reports.len.val ≤ 32)
    (room : (host.groups6.val.take host.groups6_len.val).length + (leaving6 (dueOf host.reports)).length ≤ 16) (group : U128) :
    ∃ joined groups len,
      Table6 host (Host.join_group6 mem host group) joined groups len ∧
      GroupJoin (1280 ≤ host.config.mtu.val ∧ mldReportableGroup group.bv) group 8 (leaving6 (dueOf host.reports))
        (host.groups6.val.take host.groups6_len.val) joined (groups.val.take len.val) := by
  have stay (refused : Host.join_group6 mem host group = ok (false, host)) :
      Table6 host (Host.join_group6 mem host group) false host.groups6 host.groups6_len := ⟨refused, fits, fun _ => ⟨rfl, rfl⟩⟩
  rw [IpEffect.join_group6_eq] at stay ⊢
  by_cases small : host.config.mtu < v6.MTU_MIN
  · rw [ite_eq_left small] at stay ⊢
    rw [IpEffect.v6_MTU_MIN_eq] at small
    exact ⟨false, _, _, stay rfl, .notReportable fun yes => by scalar_tac⟩
  rw [ite_eq_right small] at stay ⊢
  have large : 1280 ≤ host.config.mtu.val := by rw [IpEffect.v6_MTU_MIN_eq] at small; scalar_tac
  obtain ⟨found, held, member, -⟩ := has_group6_rfc host.groups6.to_slice host.groups6_len group (by simpa [Array.to_slice, Slice.length] using fits)
  rw [Array.val_to_slice, mem_bv] at member
  obtain ⟨left, counted, others⟩ := left6_spec reports group
  have total : (host.groups6.val.take host.groups6_len.val).length = host.groups6_len.val := by simp; omega
  have fewer := List.length_filter_le (· ≠ group) (leaving6 (dueOf host.reports))
  rw [held, bind_ok, IpEffect.placed_eq counted (by scalar_tac)] at stay ⊢
  split
  · next full =>
    rw [ite_eq_left full] at stay
    exact ⟨false, _, _, stay rfl, .unplaced _ room (fun inside => by simp [member.mpr inside] at full) (by rw [total, ← others]; exact full.2)⟩
  · next free =>
    obtain ⟨joined, table, len, run, join, kept, small⟩ := table_join6 host.groups6 host.groups6_len fits group
    refine ⟨joined, _, len, ⟨by rw [run, bind_ok]; rfl, small, kept⟩, join_and large (join.placed (by omega) ?_)⟩
    rw [total, ← others, ← member]
    cases found <;> simp at free ⊢; omega

private theorem leave6_done (groups : Slice U128) (len : Usize) (group : U128) (at' : Usize) :
    multicast.leave_group6_loop groups len group at' true = ok (true, groups, len) := by
  rw [multicast.leave_group6_loop]; simp

/-- The loop stops at the first place that holds `group`. -/
private theorem leave6_loop (groups : Slice U128) (len : Usize) (group : U128)
    (fits : len.val ≤ groups.val.length) : ∀ (n : Nat) (at' : Usize),
    len.val - at'.val ≤ n → at'.val ≤ len.val → group ∉ groups.val.take at'.val →
    (multicast.leave_group6_loop groups len group at' false = ok (false, groups, len) ∧
      group ∉ groups.val.take len.val) ∨
    ∃ (table : Slice U128) (len' : Usize) (place : Nat) (last : U128),
      multicast.leave_group6_loop groups len group at' false = ok (true, table, len') ∧
      len.val = len'.val + 1 ∧ place ≤ len'.val ∧ groups.val[place]? = some group ∧
      group ∉ groups.val.take place ∧ groups.val[len'.val]? = some last ∧
      table.val = (groups.val.set place last).set len'.val multicast.NO_GROUP6 := by
  intro n
  induction n with
  | zero =>
    intro at' gap le absent
    have e : at'.val = len.val := by omega
    have stop : ¬ at' < len := by scalar_tac
    refine .inl ⟨?_, e ▸ absent⟩
    rw [multicast.leave_group6_loop]; simp [stop]
  | succ n ih =>
    intro at' gap le absent
    by_cases more : at' < len
    · have lt : at'.val < len.val := by scalar_tac
      have inside : at'.val < groups.length := by show at'.val < groups.val.length; omega
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Slice.index_usize_spec groups at' inside)
      have here : groups.val[at'.val]? = some x := by
        rw [List.getElem?_eq_getElem (show at'.val < groups.val.length from inside)]
        exact congrArg some xv.symm
      rw [multicast.leave_group6_loop]
      simp only [more, hx, bind_ok]
      by_cases same : x = group
      · right
        subst same
        obtain ⟨last, hlast, lastv⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := 1#usize)
          (by scalar_tac))
        have lastv' : len.val = last.val + 1 := by scalar_tac
        have lastIn : last.val < groups.length := by show last.val < groups.val.length; omega
        obtain ⟨y, hy, yv⟩ := ok_of_spec (Slice.index_usize_spec groups last lastIn)
        obtain ⟨t1, ht1, t1v⟩ := ok_of_spec (Slice.update_spec groups at' y inside)
        have t1val : t1.val = groups.val.set at'.val y := by rw [t1v]; simp [Slice.set, Slice.setAtNat]
        obtain ⟨t2, ht2, t2v⟩ := ok_of_spec (Slice.update_spec t1 last multicast.NO_GROUP6
          (by show last.val < t1.val.length; rw [t1val, List.length_set]; exact lastIn))
        refine ⟨t2, last, at'.val, y, ?_, lastv', by omega, here, absent, ?_, ?_⟩
        · simp only [↓reduceIte, hlast, hy, ht1, ht2, bind_ok]
          exact leave6_done _ _ _ _
        · rw [List.getElem?_eq_getElem (show last.val < groups.val.length from lastIn)]
          exact congrArg some yv.symm
        · rw [t2v]; simp [Slice.set, Slice.setAtNat, t1val]
      · obtain ⟨next, hnext, nextv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
          (by scalar_tac))
        have nextv' : next.val = at'.val + 1 := nextv
        simp only [same, ↓reduceIte, hnext, bind_ok]
        refine ih next (by omega) (by omega) ?_
        rw [nextv', List.take_add_one, here]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
        exact ⟨absent, fun h => same h.symm⟩
    · have e : at'.val = len.val := by scalar_tac
      refine .inl ⟨?_, e ▸ absent⟩
      rw [multicast.leave_group6_loop]; simp [more]

/-- `Host.leave_group6` always answers, with the table `GroupLeave` gives. -/
theorem host_leave6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fits : host.groups6_len.val ≤ 8)
    (group : U128) :
    ∃ joined groups len,
      Table6 host (Host.leave_group6 mem host group) joined groups len ∧
      GroupLeave (mldReportableGroup group.bv) group (host.groups6.val.take host.groups6_len.val) joined (groups.val.take len.val) := by
  have size' : host.groups6.val.length = 8 := by simp
  have own : host.groups6.to_slice.val = host.groups6.val := Array.val_to_slice _
  obtain ⟨b, hb, reportable⟩ := IpLayerMulticast.is_reportable_group6_rfc group
  have run : ∀ joined table len, multicast.leave_group6 host.groups6.to_slice
      host.groups6_len group = ok (joined, table, len) →
      Host.leave_group6 mem host group = ok (joined, { host with
        groups6_len := len, groups6 := Array.from_slice host.groups6 table }) := by
    intro joined table len h
    unfold Host.leave_group6
    simp only [lift, Array.to_slice_mut, bind_ok]
    show (Std.bind (multicast.leave_group6 host.groups6.to_slice host.groups6_len group) _) = _
    rw [h, bind_ok]; rfl
  have stay : multicast.leave_group6 host.groups6.to_slice
      host.groups6_len group = ok (false, host.groups6.to_slice, host.groups6_len) →
      Table6 host (Host.leave_group6 mem host group) false host.groups6
        host.groups6_len := fun h =>
    ⟨by rw [run _ _ _ h, array_from_own_slice], fits, fun _ => ⟨rfl, rfl⟩⟩
  unfold multicast.leave_group6 at stay run
  rw [hb, bind_ok] at stay run
  cases b with
  | false => exact ⟨false, _, _, stay (by simp), .notReportable fun h => by cases reportable.mpr h⟩
  | true =>
    have yes := reportable.mp rfl
    simp only [↓reduceIte] at stay run
    rcases leave6_loop host.groups6.to_slice host.groups6_len group (by rw [own]; omega) _
        0#usize (Nat.le_refl _) (Nat.zero_le _) (by simp) with
      ⟨loop, absent⟩ | ⟨table, len, place, last, loop, lenv, placeLe, here, first, lastAt, tableVal⟩
    · rw [own] at absent
      exact ⟨false, _, _, stay loop, .absent yes absent⟩
    · rw [own] at here first lastAt tableVal
      have value : (Array.from_slice host.groups6 table).val =
          (host.groups6.val.set place last).set len.val multicast.NO_GROUP6 := by
        rw [Array.from_slice_val _ _ (by rw [tableVal, List.length_set, List.length_set]; exact size'),
          tableVal]
      refine ⟨true, _, len, ⟨run _ _ _ loop, by omega, fun h => by cases h⟩, ?_⟩
      rw [value, lenv]
      exact .of_place _ _ _ _ _ yes (by omega) placeLe here first lastAt

end IpLayerMulticast

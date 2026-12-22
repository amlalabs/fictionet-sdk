import IpLayer.Top.Multicast.GroupTables
import StackProofs.Top.Glue.PollPublicMulticastApplicationGroupList

/-! `Host.join_group4` and `Host.leave_group4`, with the exact table they return. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip IpLayerWire
open StackEffect.Tx (ipMem)
open IpLayerMulticast (array_from_own_slice mem_bv take_set_next)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What a change of the IPv4 table returns: the host with only that table changed. -/
structure Table4 (ip : StackDriven.IpState R MB) (run : Result (Bool × _)) (joined : Bool)
    (groups : Std.Array U32 8#usize) (len : Usize) : Prop where
  run_eq : run = ok (joined, { ip.host with groups4_len := len, groups4 := groups })
  len_le : len.val ≤ 8
  kept : joined = false → groups = ip.host.groups4 ∧ len = ip.host.groups4_len

/-- `Host.join_group4` always answers, with the table `GroupJoin` gives. -/
theorem host_join4 (ip : StackDriven.IpState R MB) (fits : ip.host.groups4_len.val ≤ 8)
    (group : U32) :
    ∃ joined groups len,
      Table4 ip (Host.join_group4 (ipMem R MB) ip.host group) joined groups len ∧
      GroupJoin (igmpReportableGroup group.bv) group 8 (liveGroups4 ip) joined (groups.val.take len.val) := by
  have size : ip.host.groups4.to_slice.length = 8 := by
    simp [Array.to_slice, Slice.length]
  have size' : ip.host.groups4.val.length = 8 := by simp
  have own : ip.host.groups4.to_slice.val = ip.host.groups4.val := Array.val_to_slice _
  obtain ⟨b, hb, reportable⟩ := IpLayerMulticast.is_reportable_group4_rfc group
  obtain ⟨found, hfound, member, -⟩ := IpLayerMulticast.has_group4_rfc ip.host.groups4.to_slice
    ip.host.groups4_len group (by omega)
  rw [own, mem_bv] at member
  have run : ∀ joined table len, multicast.join_group4 ip.host.groups4.to_slice
      ip.host.groups4_len group = ok (joined, table, len) →
      Host.join_group4 (ipMem R MB) ip.host group = ok (joined, { ip.host with
        groups4_len := len, groups4 := Array.from_slice ip.host.groups4 table }) := by
    intro joined table len h
    unfold Host.join_group4
    simp only [lift, Array.to_slice_mut, bind_ok]
    show (Std.bind (multicast.join_group4 ip.host.groups4.to_slice ip.host.groups4_len group) _) = _
    rw [h, bind_ok]; rfl
  have stay : ∀ joined, multicast.join_group4 ip.host.groups4.to_slice
      ip.host.groups4_len group = ok (joined, ip.host.groups4.to_slice, ip.host.groups4_len) →
      Table4 ip (Host.join_group4 (ipMem R MB) ip.host group) joined ip.host.groups4
        ip.host.groups4_len := fun joined h =>
    ⟨by rw [run _ _ _ h, array_from_own_slice], fits, fun _ => ⟨rfl, rfl⟩⟩
  unfold multicast.join_group4 at stay run
  rw [hb, bind_ok] at stay run
  cases b with
  | false =>
    exact ⟨false, _, _, stay false (by simp), .notReportable fun h => by cases reportable.mpr h⟩
  | true =>
    have yes := reportable.mp rfl
    simp only [↓reduceIte, hfound, bind_ok] at stay run
    cases found with
    | true => exact ⟨true, _, _, stay true (by simp), .already yes (member.mp rfl)⟩
    | false =>
      have absent : group ∉ liveGroups4 ip := fun h => by cases member.mpr h
      simp only [Bool.false_eq_true, ↓reduceIte] at stay run
      by_cases full : ip.host.groups4_len ≥ Slice.len ip.host.groups4.to_slice
      · simp only [full, ↓reduceIte] at stay
        refine ⟨false, _, _, stay false rfl, .tableFull yes absent ?_⟩
        have : 8 ≤ ip.host.groups4_len.val := by scalar_tac
        unfold liveGroups4; rw [List.length_take]; omega
      · have space : ip.host.groups4_len.val < 8 := by scalar_tac
        simp only [full, ↓reduceIte] at run
        obtain ⟨table, hupd, updv⟩ := ok_of_spec (Slice.update_spec ip.host.groups4.to_slice
          ip.host.groups4_len group (by omega))
        obtain ⟨len, hlen, lenv⟩ := ok_of_spec (UScalar.add_spec (x := ip.host.groups4_len)
          (y := 1#usize) (by scalar_tac))
        rw [hupd, bind_ok, hlen, bind_ok] at run
        have lenv' : len.val = ip.host.groups4_len.val + 1 := lenv
        have tableVal : table.val = ip.host.groups4.val.set ip.host.groups4_len.val group := by
          rw [updv]; simp [Slice.set, Slice.setAtNat, Array.to_slice]
        have value : (Array.from_slice ip.host.groups4 table).val =
            ip.host.groups4.val.set ip.host.groups4_len.val group := by
          rw [Array.from_slice_val _ _ (by rw [tableVal, List.length_set]; exact size'), tableVal]
        refine ⟨true, _, len, ⟨run _ _ _ rfl, by omega, fun h => by cases h⟩, ?_⟩
        rw [value, lenv', take_set_next _ _ _ (by omega)]
        exact .added yes absent (by unfold liveGroups4; rw [List.length_take]; omega)

private theorem leave4_done (groups : Slice U32) (len : Usize) (group : U32) (at' : Usize) :
    multicast.leave_group4_loop groups len group at' true = ok (true, groups, len) := by
  rw [multicast.leave_group4_loop]; simp

/-- The loop stops at the first place that holds `group`. -/
private theorem leave4_loop (groups : Slice U32) (len : Usize) (group : U32)
    (fits : len.val ≤ groups.val.length) : ∀ (n : Nat) (at' : Usize),
    len.val - at'.val ≤ n → at'.val ≤ len.val → group ∉ groups.val.take at'.val →
    (multicast.leave_group4_loop groups len group at' false = ok (false, groups, len) ∧
      group ∉ groups.val.take len.val) ∨
    ∃ (table : Slice U32) (len' : Usize) (place : Nat) (last : U32),
      multicast.leave_group4_loop groups len group at' false = ok (true, table, len') ∧
      len.val = len'.val + 1 ∧ place ≤ len'.val ∧ groups.val[place]? = some group ∧
      group ∉ groups.val.take place ∧ groups.val[len'.val]? = some last ∧
      table.val = (groups.val.set place last).set len'.val multicast.NO_GROUP4 := by
  intro n
  induction n with
  | zero =>
    intro at' gap le absent
    have e : at'.val = len.val := by omega
    have stop : ¬ at' < len := by scalar_tac
    refine .inl ⟨?_, e ▸ absent⟩
    rw [multicast.leave_group4_loop]; simp [stop]
  | succ n ih =>
    intro at' gap le absent
    by_cases more : at' < len
    · have lt : at'.val < len.val := by scalar_tac
      have inside : at'.val < groups.length := by show at'.val < groups.val.length; omega
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Slice.index_usize_spec groups at' inside)
      have here : groups.val[at'.val]? = some x := by
        rw [List.getElem?_eq_getElem (show at'.val < groups.val.length from inside)]
        exact congrArg some xv.symm
      rw [multicast.leave_group4_loop]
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
        obtain ⟨t2, ht2, t2v⟩ := ok_of_spec (Slice.update_spec t1 last multicast.NO_GROUP4
          (by show last.val < t1.val.length; rw [t1val, List.length_set]; exact lastIn))
        refine ⟨t2, last, at'.val, y, ?_, lastv', by omega, here, absent, ?_, ?_⟩
        · simp only [↓reduceIte, hlast, hy, ht1, ht2, bind_ok]
          exact leave4_done _ _ _ _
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
      rw [multicast.leave_group4_loop]; simp [more]

/-- `Host.leave_group4` always answers, with the table `GroupLeave` gives. -/
theorem host_leave4 (ip : StackDriven.IpState R MB) (fits : ip.host.groups4_len.val ≤ 8)
    (group : U32) :
    ∃ joined groups len,
      Table4 ip (Host.leave_group4 (ipMem R MB) ip.host group) joined groups len ∧
      GroupLeave (igmpReportableGroup group.bv) group (liveGroups4 ip) joined (groups.val.take len.val) := by
  have size' : ip.host.groups4.val.length = 8 := by simp
  have own : ip.host.groups4.to_slice.val = ip.host.groups4.val := Array.val_to_slice _
  obtain ⟨b, hb, reportable⟩ := IpLayerMulticast.is_reportable_group4_rfc group
  have run : ∀ joined table len, multicast.leave_group4 ip.host.groups4.to_slice
      ip.host.groups4_len group = ok (joined, table, len) →
      Host.leave_group4 (ipMem R MB) ip.host group = ok (joined, { ip.host with
        groups4_len := len, groups4 := Array.from_slice ip.host.groups4 table }) := by
    intro joined table len h
    unfold Host.leave_group4
    simp only [lift, Array.to_slice_mut, bind_ok]
    show (Std.bind (multicast.leave_group4 ip.host.groups4.to_slice ip.host.groups4_len group) _) = _
    rw [h, bind_ok]; rfl
  have stay : multicast.leave_group4 ip.host.groups4.to_slice
      ip.host.groups4_len group = ok (false, ip.host.groups4.to_slice, ip.host.groups4_len) →
      Table4 ip (Host.leave_group4 (ipMem R MB) ip.host group) false ip.host.groups4
        ip.host.groups4_len := fun h =>
    ⟨by rw [run _ _ _ h, array_from_own_slice], fits, fun _ => ⟨rfl, rfl⟩⟩
  unfold multicast.leave_group4 at stay run
  rw [hb, bind_ok] at stay run
  cases b with
  | false => exact ⟨false, _, _, stay (by simp), .notReportable fun h => by cases reportable.mpr h⟩
  | true =>
    have yes := reportable.mp rfl
    simp only [↓reduceIte] at stay run
    rcases leave4_loop ip.host.groups4.to_slice ip.host.groups4_len group (by rw [own]; omega) _
        0#usize (Nat.le_refl _) (Nat.zero_le _) (by simp) with
      ⟨loop, absent⟩ | ⟨table, len, place, last, loop, lenv, placeLe, here, first, lastAt, tableVal⟩
    · rw [own] at absent
      exact ⟨false, _, _, stay loop, .absent yes absent⟩
    · rw [own] at here first lastAt tableVal
      have value : (Array.from_slice ip.host.groups4 table).val =
          (ip.host.groups4.val.set place last).set len.val multicast.NO_GROUP4 := by
        rw [Array.from_slice_val _ _ (by rw [tableVal, List.length_set, List.length_set]; exact size'),
          tableVal]
      refine ⟨true, _, len, ⟨run _ _ _ loop, by omega, fun h => by cases h⟩, ?_⟩
      unfold liveGroups4
      rw [value, lenv]
      exact .of_place _ _ _ _ _ yes (by omega) placeLe here first lastAt

end StackGlue.Poll

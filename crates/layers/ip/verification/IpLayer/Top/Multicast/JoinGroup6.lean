import IpLayer.Effect.Host.JoinGroup6
import IpLayer.Top.Form.Groups
import IpLayer.Top.Multicast.TableList
import IpLayer.Top.Multicast.GroupTables

/-! The public call `Host.join_group6`: what it answers and what it leaves. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerMulticast

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A join of `group` that answered `joined` and left the host `after`. A table in
use holds at most 8 groups. -/
structure JoinsGroup6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U128) (joined : Bool)
    (after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  /-- Nothing but the table of IPv6 groups changes. -/
  others : ∃ groups len, after = { host with groups6_len := len, groups6 := groups }
  /-- A link that does not carry IPv6 (RFC 8200 section 5) has no IPv6 group. -/
  small : host.config.mtu.val < 1280 → joined = false ∧ after = host
  /-- The answer and the table after, as `GroupJoin` says. -/
  table : host.groups6_len.val ≤ 8 →
    GroupJoin (1280 ≤ host.config.mtu.val ∧ mldReportableGroup group.bv) group 8
      (host.groups6.val.take host.groups6_len.val) joined (after.groups6.val.take after.groups6_len.val)
  refused : host.groups6_len.val ≤ 8 → joined = false → after = host
  room : host.groups6_len.val ≤ 8 → after.groups6_len.val ≤ 8

private theorem mtu_min : v6.MTU_MIN.val = 1280 := by rw [IpEffect.v6_MTU_MIN_eq]; rfl

private theorem join_and {α : Type} {large reportable : Prop} {group : α} {room : Nat} {old new : List α}
    {joined : Bool} (yes : large) (join : GroupJoin reportable group room old joined new) :
    GroupJoin (large ∧ reportable) group room old joined new := by
  cases join with
  | notReportable no => exact .notReportable fun h => no h.2
  | tableFull able absent full => exact .tableFull ⟨yes, able⟩ absent full
  | already able held => exact .already ⟨yes, able⟩ held
  | added able absent space => exact .added ⟨yes, able⟩ absent space

/-- The table call behind it, on a table with room for its groups. -/
private theorem table_join (groups : Std.Array U128 8#usize) (n : Usize) (fits : n.val ≤ 8) (group : U128) :
    ∃ joined table len, multicast.join_group6 groups.to_slice n group = ok (joined, table, len) ∧
      GroupJoin (mldReportableGroup group.bv) group 8 (groups.val.take n.val) joined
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
        refine .tableFull yes absent ?_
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
        exact .added yes absent (by rw [List.length_take]; omega)

/-- What every answer of `Host.join_group6` means. -/
theorem host_join_group6_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {group : U128} {joined : Bool}
    (run : Host.join_group6 mem host group = ok (joined, after)) : JoinsGroup6 host group joined after := by
  have others := IpEffect.join_group6_frame run
  rw [IpEffect.join_group6_eq] at run
  by_cases small : host.config.mtu < v6.MTU_MIN
  · have none : ¬ 1280 ≤ host.config.mtu.val := by have := mtu_min; scalar_tac
    rw [ite_eq_left small] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨others, fun _ => ⟨rfl, rfl⟩, fun _ => .notReportable fun h => none h.1, fun _ _ => rfl, id⟩
  · have large : 1280 ≤ host.config.mtu.val := by have := mtu_min; scalar_tac
    rw [ite_eq_right small] at run
    obtain ⟨⟨_, _, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    have made := fun fits => table_join host.groups6 host.groups6_len fits group
    simp only [inner, ok.injEq, Prod.mk.injEq] at made
    refine ⟨others, fun h => absurd large (by omega), fun fits => ?_, fun fits no => ?_, fun fits => ?_⟩ <;>
      obtain ⟨_, _, _, ⟨rfl, rfl, rfl⟩, join, kept, room⟩ := made fits
    · exact join_and large join
    · obtain ⟨same, len⟩ := kept no
      simp only [same, len]
    · exact room

/-- `Host.join_group6` always answers. -/
theorem host_join_group6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U128) (fits : host.groups6_len.val ≤ 8) :
    ∃ joined after, Host.join_group6 mem host group = ok (joined, after) ∧
      JoinsGroup6 host group joined after := by
  have run : ∃ joined after, Host.join_group6 mem host group = ok (joined, after) := by
    rw [IpEffect.join_group6_eq]
    split
    · exact ⟨_, _, rfl⟩
    · obtain ⟨_, _, _, inner, -⟩ := table_join host.groups6 host.groups6_len fits group
      rw [inner, bind_ok]
      exact ⟨_, _, rfl⟩
  obtain ⟨joined, after, run⟩ := run
  exact ⟨joined, after, run, host_join_group6_run run⟩

#print axioms host_join_group6_run
#print axioms host_join_group6

end IpLayerMulticast

import IpWork.Loops.DefaultRoute
import IpWork.Loops.Lists
import IpWork.Loops.MoreLists
import IpWork.Loops.RouteLookup

/-! # Work of storage scans -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.Host.holds4
counted_work fictionet_layer_ip.Counted.Host.holds6
counted_work fictionet_layer_ip.Counted.Configured6.on_link
counted_work fictionet_layer_ip.Counted.Host.on_prefix6
counted_work fictionet_layer_ip.Counted.v6.Host.own6
counted_work fictionet_layer_ip.Counted.multicast.has_group4
counted_work fictionet_layer_ip.Counted.multicast.has_group6
counted_work fictionet_layer_ip.Counted.reasm.Reassembly.first_free

namespace fictionet_layer_ip.Counted

theorem routes.lookup4.work (table : Slice routes.Route4)
    (len first : Usize) (destination : U32) (now : U64) :
    Bounded (routes.lookup4 table len first destination now) (2 + len.val * 3) := by
  unfold routes.lookup4
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

theorem routes.lookup6.work (table : Slice routes.Route6)
    (len first : Usize) (destination : U128) (now : U64) :
    Bounded (routes.lookup6 table len first destination now) (2 + len.val * 3) := by
  unfold routes.lookup6
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

theorem routes.earliest_expiry4.work (table : Slice routes.Route4)
    (len : Usize) (now : U64) :
    Bounded (routes.earliest_expiry4 table len now) (1 + len.val) := by
  unfold routes.earliest_expiry4
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

theorem routes.earliest_expiry6.work (table : Slice routes.Route6)
    (len : Usize) (now : U64) :
    Bounded (routes.earliest_expiry6 table len now) (1 + len.val) := by
  unfold routes.earliest_expiry6
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted

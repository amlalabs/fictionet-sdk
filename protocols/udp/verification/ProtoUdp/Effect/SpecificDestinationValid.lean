module

public import FictionetProtoUdp.Groups.datagram_has_any_v4_loop
public import ProtoUdp.Effect.EqV4
public import ProtoUdp.Effect.EqV6
public import ProtoUdp.Effect.HasAnyV4
public import ProtoUdp.Effect.ContainsV4
import Library

/-! # `datagram::specific_destination_valid`, the one place proofs read it

`specific_destination_valid` checks the RFC 1122 / RFC 6936 specific-destination
address rule for IPv4 (broadcast/multicast vs unicast) and IPv6 datagrams.

`specific_destination_valid_effect` states every outcome as
`SpecificDestinationValidRun`, carrying the step count of the call plus its
helper calls. This is the only file that unfolds
`datagram.specific_destination_valid`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Whether a broadcast/multicast IPv4 destination check holds for `first` byte. -/
def v4IsGroupDest (broadcast : datagram.BroadcastKind)
    (destination : Std.Array U8 4#usize) (first : U8) : Bool :=
  let is_directed := match broadcast with
    | .Other => false
    | .DirectedBroadcast => true
  let is_limited := eqV4Value destination (Std.Array.repeat 4#usize 255#u8)
  (is_directed || is_limited) || ((224#u8 <= first) && (first < 240#u8))

/-- Checking `specific_destination` for an IPv4 broadcast/multicast datagram. -/
inductive V4GroupSpecificRun (interface_addresses : Slice datagram.IpAddress) :
    datagram.SpecificDestination → Bool → Nat → Prop
  | none {has_v4 : Bool} {wh : Nat}
      (has_run : HasAnyV4Run interface_addresses has_v4 wh) :
      V4GroupSpecificRun interface_addresses .None (!has_v4) wh
  | v4 {sd : Std.Array U8 4#usize} {out : Bool} {wc : Nat}
      (contains_run : ContainsV4Run interface_addresses sd out wc) :
      V4GroupSpecificRun interface_addresses (.V4 sd) out wc
  | v6 {sd : Std.Array U8 16#usize} :
      V4GroupSpecificRun interface_addresses (.V6 sd) false 0

/-- Checking `specific_destination` for a unicast IPv4 datagram. -/
inductive V4UnicastSpecificRun (destination : Std.Array U8 4#usize) :
    datagram.SpecificDestination → Bool → Nat → Prop
  | none : V4UnicastSpecificRun destination .None false 0
  | v4 {sd : Std.Array U8 4#usize} :
      V4UnicastSpecificRun destination (.V4 sd) (eqV4Value sd destination) 1
  | v6 {sd : Std.Array U8 16#usize} :
      V4UnicastSpecificRun destination (.V6 sd) false 0

/-- Checking `specific_destination` for an IPv6 datagram. -/
inductive V6SpecificRun (destination : Std.Array U8 16#usize) :
    datagram.SpecificDestination → Bool → Nat → Prop
  | none : V6SpecificRun destination .None false 0
  | v4 {sd : Std.Array U8 4#usize} :
      V6SpecificRun destination (.V4 sd) false 0
  | v6 {sd : Std.Array U8 16#usize} {out : Bool} {we : Nat}
      (eq_run : EqV6Run sd destination out we) :
      V6SpecificRun destination (.V6 sd) out we

/-- What a run of `datagram::specific_destination_valid` answers and the steps it takes. -/
inductive SpecificDestinationValidRun :
    datagram.Addresses → datagram.BroadcastKind → datagram.SpecificDestination →
      Slice datagram.IpAddress → Bool → Nat → Prop
  | v4_group {source destination : Std.Array U8 4#usize} {broadcast : datagram.BroadcastKind}
      {sd : datagram.SpecificDestination} {ifaces : Slice datagram.IpAddress}
      {first : U8} {out : Bool} {ws : Nat}
      (first_byte : Std.Array.index_usize destination 0#usize = ok first)
      (is_group : v4IsGroupDest broadcast destination first = true)
      (check : V4GroupSpecificRun ifaces sd out ws) :
      SpecificDestinationValidRun (.V4 source destination) broadcast sd ifaces out (1 + 1 + ws)
  | v4_unicast {source destination : Std.Array U8 4#usize} {broadcast : datagram.BroadcastKind}
      {sd : datagram.SpecificDestination} {ifaces : Slice datagram.IpAddress}
      {first : U8} {out : Bool} {ws : Nat}
      (first_byte : Std.Array.index_usize destination 0#usize = ok first)
      (not_group : v4IsGroupDest broadcast destination first = false)
      (check : V4UnicastSpecificRun destination sd out ws) :
      SpecificDestinationValidRun (.V4 source destination) broadcast sd ifaces out (1 + 1 + ws)
  | v6 {source destination : Std.Array U8 16#usize} {broadcast : datagram.BroadcastKind}
      {sd : datagram.SpecificDestination} {ifaces : Slice datagram.IpAddress}
      {out : Bool} {ws : Nat}
      (check : V6SpecificRun destination sd out ws) :
      SpecificDestinationValidRun (.V6 source destination) broadcast sd ifaces out (1 + ws)

private theorem v4_group_det {ifaces : Slice datagram.IpAddress}
    {sd : datagram.SpecificDestination} {o1 o2 : Bool} {s1 s2 : Nat}
    (r1 : V4GroupSpecificRun ifaces sd o1 s1) (r2 : V4GroupSpecificRun ifaces sd o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .none (has_run := h1), .none (has_run := h2) =>
    obtain ⟨rfl, rfl⟩ := HasAnyV4Run.det h1 h2
    exact ⟨rfl, rfl⟩
  | .v4 (contains_run := h1), .v4 (contains_run := h2) =>
    obtain ⟨rfl, rfl⟩ := ContainsV4Run.det h1 h2
    exact ⟨rfl, rfl⟩
  | .v6, .v6 => exact ⟨rfl, rfl⟩

private theorem v4_unicast_det {dest : Std.Array U8 4#usize}
    {sd : datagram.SpecificDestination} {o1 o2 : Bool} {s1 s2 : Nat}
    (r1 : V4UnicastSpecificRun dest sd o1 s1) (r2 : V4UnicastSpecificRun dest sd o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .none, .none => exact ⟨rfl, rfl⟩
  | .v4, .v4 => exact ⟨rfl, rfl⟩
  | .v6, .v6 => exact ⟨rfl, rfl⟩

private theorem v6_specific_det {dest : Std.Array U8 16#usize}
    {sd : datagram.SpecificDestination} {o1 o2 : Bool} {s1 s2 : Nat}
    (r1 : V6SpecificRun dest sd o1 s1) (r2 : V6SpecificRun dest sd o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .none, .none => exact ⟨rfl, rfl⟩
  | .v4, .v4 => exact ⟨rfl, rfl⟩
  | .v6 (eq_run := h1), .v6 (eq_run := h2) =>
    obtain ⟨rfl, rfl⟩ := EqV6Run.det h1 h2
    exact ⟨rfl, rfl⟩

/-- Every run of `datagram::specific_destination_valid` produces the same result and step count. -/
theorem SpecificDestinationValidRun.det {addresses : datagram.Addresses}
    {broadcast : datagram.BroadcastKind} {sd : datagram.SpecificDestination}
    {ifaces : Slice datagram.IpAddress} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : SpecificDestinationValidRun addresses broadcast sd ifaces out1 s1)
    (r2 : SpecificDestinationValidRun addresses broadcast sd ifaces out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v4_group (check := hc1) .., .v4_group (check := hc2) .. =>
    obtain ⟨rfl, rfl⟩ := v4_group_det hc1 hc2
    exact ⟨rfl, rfl⟩
  | .v4_group (first_byte := hf1) (is_group := hg1) ..,
    .v4_unicast (first_byte := hf2) (not_group := hng2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hg1] at hng2; exact absurd hng2 (by decide)
  | .v4_unicast (first_byte := hf1) (not_group := hng1) ..,
    .v4_group (first_byte := hf2) (is_group := hg2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hng1] at hg2; exact absurd hg2 (by decide)
  | .v4_unicast (check := hc1) .., .v4_unicast (check := hc2) .. =>
    obtain ⟨rfl, rfl⟩ := v4_unicast_det hc1 hc2
    exact ⟨rfl, rfl⟩
  | .v6 (check := hc1), .v6 (check := hc2) =>
    obtain ⟨rfl, rfl⟩ := v6_specific_det hc1 hc2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::specific_destination_valid` from its inputs. -/
noncomputable def specificDestinationValidSteps (addresses : datagram.Addresses)
    (broadcast : datagram.BroadcastKind) (sd : datagram.SpecificDestination)
    (ifaces : Slice datagram.IpAddress) : Nat :=
  open Classical in
  if h : ∃ out w, SpecificDestinationValidRun addresses broadcast sd ifaces out w then
    h.choose_spec.choose
  else 0

private theorem v4_branch_to_run {source destination : Std.Array U8 4#usize}
    {broadcast : datagram.BroadcastKind} {sd : datagram.SpecificDestination}
    {ifaces : Slice datagram.IpAddress} {out : Bool}
    (h : (do
      let first ← Std.Array.index_usize destination 0#usize
      if (v4IsGroupDest broadcast destination first) = true then
        match sd with
        | .None => do let b ← datagram.has_any_v4 ifaces; ok (decide (¬ b = true))
        | .V4 sd4 => datagram.contains_v4 ifaces sd4
        | .V6 _ => ok false
      else
        match sd with
        | .None => ok false
        | .V4 sd4 => ok (eqV4Value sd4 destination)
        | .V6 _ => ok false) = ok out) :
    ∃ w, SpecificDestinationValidRun (.V4 source destination) broadcast sd ifaces out w := by
  obtain ⟨first, hfirst, h1⟩ := Library.bind_ok_inv h
  cases hgrp : v4IsGroupDest broadcast destination first with
  | true =>
    simp only [hgrp, ↓reduceIte] at h1
    cases sd with
    | None =>
      obtain ⟨b, hb, hret⟩ := Library.bind_ok_inv h1
      have hrb := has_any_v4_to_run hb
      have hout := Result.ok.injEq.mp hret
      subst hout
      have hnot : decide (¬ b = true) = !b := by cases b <;> rfl
      rw [hnot]
      exact ⟨_, .v4_group hfirst hgrp (.none hrb)⟩
    | V4 sd4 =>
      exact ⟨_, .v4_group hfirst hgrp (.v4 (contains_v4_to_run h1))⟩
    | V6 sd6 =>
      have hout := Result.ok.injEq.mp h1
      subst hout
      exact ⟨_, .v4_group hfirst hgrp .v6⟩
  | false =>
    simp only [hgrp, Bool.false_eq_true, ↓reduceIte] at h1
    cases sd with
    | None =>
      have hout := Result.ok.injEq.mp h1
      subst hout
      exact ⟨_, .v4_unicast hfirst hgrp .none⟩
    | V4 sd4 =>
      dsimp only at h1
      have hout := Result.ok.injEq.mp h1
      subst hout
      exact ⟨_, .v4_unicast hfirst hgrp .v4⟩
    | V6 sd6 =>
      have hout := Result.ok.injEq.mp h1
      subst hout
      exact ⟨_, .v4_unicast hfirst hgrp .v6⟩

theorem specific_destination_valid_to_run {addresses : datagram.Addresses}
    {broadcast : datagram.BroadcastKind} {sd : datagram.SpecificDestination}
    {ifaces : Slice datagram.IpAddress} {out : Bool}
    (h : datagram.specific_destination_valid addresses broadcast sd ifaces = ok out) :
    SpecificDestinationValidRun addresses broadcast sd ifaces out
      (specificDestinationValidSteps addresses broadcast sd ifaces) := by
  have hrun : ∃ w, SpecificDestinationValidRun addresses broadcast sd ifaces out w := by
    unfold datagram.specific_destination_valid at h
    cases addresses with
    | V4 source destination =>
      dsimp only at h
      cases broadcast with
      | Other =>
        simp only [bind_ok, eq_v4_eq] at h
        exact v4_branch_to_run h
      | DirectedBroadcast =>
        simp only [bind_ok, eq_v4_eq] at h
        exact v4_branch_to_run h
    | V6 source destination =>
      dsimp only at h
      cases sd with
      | None =>
        have hout := Result.ok.injEq.mp h
        subst hout
        exact ⟨_, .v6 .none⟩
      | V4 sd4 =>
        have hout := Result.ok.injEq.mp h
        subst hout
        exact ⟨_, .v6 .v4⟩
      | V6 sd6 =>
        exact ⟨_, .v6 (.v6 (eq_v6_to_run h))⟩
  obtain ⟨w, run⟩ := hrun
  have hst : specificDestinationValidSteps addresses broadcast sd ifaces = w := by
    unfold specificDestinationValidSteps
    have hex : ∃ o s, SpecificDestinationValidRun addresses broadcast sd ifaces o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (SpecificDestinationValidRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem specific_destination_valid_of_run {addresses : datagram.Addresses}
    {broadcast : datagram.BroadcastKind} {sd : datagram.SpecificDestination}
    {ifaces : Slice datagram.IpAddress} {out : Bool} {steps : Nat}
    (run : SpecificDestinationValidRun addresses broadcast sd ifaces out steps) :
    datagram.specific_destination_valid addresses broadcast sd ifaces = ok out := by
  unfold datagram.specific_destination_valid
  match run with
  | .v4_group (first_byte := hfirst) (is_group := hgrp) (check := hchk) =>
    dsimp only
    cases broadcast <;> simp only [bind_ok, eq_v4_eq, hfirst] <;>
      (unfold v4IsGroupDest at hgrp; simp only [hgrp, ↓reduceIte]) <;>
      (match hchk with
      | .none (has_v4 := hv) (has_run := hrb) =>
        dsimp only
        rw [has_any_v4_of_run hrb, bind_ok]
        cases hv <;> rfl
      | .v4 (contains_run := hrc) => exact contains_v4_of_run hrc
      | .v6 => rfl)
  | .v4_unicast (first_byte := hfirst) (not_group := hgrp) (check := hchk) =>
    dsimp only
    cases broadcast <;> simp only [bind_ok, eq_v4_eq, hfirst] <;>
      (unfold v4IsGroupDest at hgrp; simp only [hgrp, Bool.false_eq_true, ↓reduceIte]) <;>
      (match hchk with
      | .none => rfl
      | .v4 => rfl
      | .v6 => rfl)
  | .v6 (check := hchk) =>
    dsimp only
    match hchk with
    | .none => rfl
    | .v4 => rfl
    | .v6 (eq_run := hre) => exact eq_v6_of_run hre

/-- `datagram::specific_destination_valid` returns `out` if and only if a
`SpecificDestinationValidRun` yields `out`. -/
theorem specific_destination_valid_effect (addresses : datagram.Addresses)
    (broadcast : datagram.BroadcastKind) (sd : datagram.SpecificDestination)
    (ifaces : Slice datagram.IpAddress) (out : Bool) :
    datagram.specific_destination_valid addresses broadcast sd ifaces = ok out ↔
      SpecificDestinationValidRun addresses broadcast sd ifaces out
        (specificDestinationValidSteps addresses broadcast sd ifaces) :=
  ⟨specific_destination_valid_to_run, specific_destination_valid_of_run⟩

end ProtoUdpEffect

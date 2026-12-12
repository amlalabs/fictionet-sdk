import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.PathRetry.Arm

/-! # The path retry of a row across a path-MTU reduction

`icmp.rs` cuts the learned path at a Packet Too Big. When the cut lowers the
send MSS after our SYN is acknowledged it arms the flight retry
(`Flight::begin_retry`, the `tooBigRetry` run of `icmp_error_with_quote`);
otherwise the flight table is left as it was (`tooBig`).

* `too_big_run_cases` reads the run: the row after is the path-MTU row, or the
  retry is armed and the table after is `Flight::begin_retry` of it.
* `path_reduction_row_retry` gives `RowRetry` of the row after against the log
  grown by the ICMP entry, the reduction and silent entries after it: with no
  retry armed by the inert frame (`RowRetry.of_inert_snd_mss`), with the retry
  armed by `RowPathRetry.after_reduction`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerPathRetry

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveIcmpEnd

/-- A Packet Too Big about a segment in flight runs `path_mtu` and then arms
the retry or not. -/
theorem too_big_run_cases {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row reduced after : conn.Conn B E} {msg : fictionet_interface_datagrams.IcmpMessage}
    {v6 : Bool} {quotedSeq : U32} {total ihl : U16} {mtu : U32} {pos : U64}
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (path : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (run : TcpEffect.IcmpErrorWithQuoteRun bR bM eR eM row msg v6 quotedSeq total ihl
      (.Kept, after)) :
    (¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧ after = reduced) ∨
    ((reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧
      flight.Flight.begin_retry eR eM reduced.flight reduced.incarnation.send.una
        reduced.incarnation.send.max reduced.incarnation.agreed.send_mss
        (TcpEffect.icmpRetryFin reduced) = ok after.flight) := by
  generalize result : ((icmp.Effect.Kept, after) : icmp.Effect × conn.Conn B E) = res at run
  cases run with
  | quench quench =>
    cases TcpLayerScoreboard.ok_inj (reading.symm.trans quench)
  | outside said _ outPosition outside =>
    have same := TcpLayerScoreboard.ok_inj (position.symm.trans outPosition)
    subst same
    rcases outside with below | above
    · exact absurd (Nat.lt_of_lt_of_le below inFlight.1) (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_of_lt_of_le inFlight.2 above) (Nat.lt_irrefl _)
  | tooBig said _ _ pathMtu noRetry =>
    have sameMtu := TcpLayerScoreboard.ok_inj (reading.symm.trans said)
    cases sameMtu
    have same := TcpLayerScoreboard.ok_inj (path.symm.trans pathMtu)
    subst same
    obtain ⟨_, rfl⟩ := Prod.mk.inj result
    exact Or.inl ⟨noRetry, rfl⟩
  | tooBigRetry said _ _ pathMtu lowered synced beginRetry =>
    have sameMtu := TcpLayerScoreboard.ok_inj (reading.symm.trans said)
    cases sameMtu
    have same := TcpLayerScoreboard.ok_inj (path.symm.trans pathMtu)
    subst same
    obtain ⟨_, rfl⟩ := Prod.mk.inj result
    exact Or.inr ⟨⟨lowered, synced⟩, beginRetry⟩
  | ordinary said ordinary _ _ =>
    rcases ordinary with hard | soft
    · subst hard
      cases TcpLayerScoreboard.ok_inj (reading.symm.trans said)
    · subst soft
      cases TcpLayerScoreboard.ok_inj (reading.symm.trans said)

variable {Bf Rn : Type}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The path retry of the row after a path-MTU reduction to `room - ip`,
against the log grown by the ICMP entry, the reduction and the silent entries
`es` (the congestion record). With no retry armed the table is kept and an
MSS lowered before our SYN is acknowledged finds none armed; with the retry
armed `Flight::begin_retry` selects only positions the reduction backs. -/
theorem path_reduction_row_retry {lwE : PoolProofs.Lawful eR eM}
    {row reduced after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc next : Inc Msg}
    {room ip opts textBound time : Nat} {error : IcmpError Msg} {es : List (Entry Msg)}
    (old : RowRetry lwE row (init ++ [inc]))
    (written : PathMtuWrite row reduced room ip opts)
    (frame : IcmpPathRowFrame row reduced after)
    (run : (¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧ after = reduced) ∨
      ((reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
          reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧
        flight.Flight.begin_retry eR eM reduced.flight reduced.incarnation.send.una
          reduced.incarnation.send.max reduced.incarnation.agreed.send_mss
          (TcpEffect.icmpRetryFin reduced) = ok after.flight))
    (rowFlight : FlightWf lwE row.flight row.send.iss.val row.send.una.val row.send.max.val
      textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val)
    (armed : reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una →
      row.agreed.send_mss.val + opts ≤ row.send_cold.path_mss.val ∧
      opts = (if inc.agreed.tsOk then 12 else 0) ∧
      ∀ at' : U64, row.send.fin = .Sent at' → at'.val < row.send.max.val)
    (agreed : next.agreed = inc.agreed)
    (log : entries next.log = entries inc.log ++
      ([.icmp time error, .wire (.pathMtuReduced time (flooredLimit (room - ip)))] ++ es))
    (snd : sndState next.agreed (proj (entries next.log)) =
      sndState inc.agreed (proj (entries inc.log)))
    (silent : ∀ e ∈ es, e.event? = none) :
    RowRetry lwE after (init ++ [next]) := by
  obtain ⟨_, smss, _, _, _, _, _, smssLe, _, _, _, _, _, shape⟩ := id written
  have suffixQuiet : ∀ e ∈ ([.icmp time error, .wire (.pathMtuReduced time (flooredLimit (room - ip)))] ++ es :
      List (Entry Msg)), (∀ z m, e ≠ .sent z m) ∧ ∀ t n, e ≠ .wire (.pathMtuConfirmed t n) := by
    intro e member
    rw [List.mem_append] at member
    rcases member with head | tail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl
      · exact ⟨fun _ _ same => (by cases same), fun _ _ same => (by cases same)⟩
      · exact ⟨fun _ _ same => (by cases same), fun _ _ same => (by cases same)⟩
    · have none := silent e tail
      refine ⟨fun z m same => ?_, fun t n same => ?_⟩ <;> subst same <;> cases none
  rcases run with ⟨noRetry, capped⟩ | ⟨arms, beginRetry⟩
  · subst capped
    have mss : after.agreed.send_mss = row.agreed.send_mss ∨ row.flight.retry_end = 0#u64 := by
      by_cases lower : after.agreed.send_mss < row.agreed.send_mss
      · right
        have unsynced : ¬ row.send.iss < row.send.una := fun synced =>
          noRetry ⟨lower, by rw [shape]; exact synced⟩
        have zero : row.flight.retry_end.val = 0 := by
          by_contra running
          exact unsynced (rowFlight.retry_after_syn running)
        exact UScalar.eq_of_val_eq zero
      · left
        have lowerLe : after.agreed.send_mss.val ≤ row.agreed.send_mss.val := by
          rw [shape]; exact smssLe
        exact UScalar.eq_of_val_eq (Nat.le_antisymm lowerLe (Nat.le_of_not_lt lower))
    exact old.of_inert_snd_mss (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape])
      mss (fun four => by rw [shape] at four; exact four) agreed log snd
      (Inert.of_unsent fun e member z m same => (suffixQuiet e member).1 z m same)
      (fun e member t n same => (suffixQuiet e member).2 t n same)
  · obtain ⟨oldFit, options, finBelowMax⟩ := armed arms
    have afterShape := frame.afterShape
    refine RowRetry.snoc fun four => ?_
    have fourRow : HasFourTuple row.state := by
      rw [afterShape, shape] at four
      exact four
    have prior := old.last fourRow
    have base := RowPathRetry.after_reduction (textBound := textBound) prior
      (FlightAtWireCut.after_path_update prior.history written)
      (by rw [shape]) (by rw [shape]) (by rw [shape])
      (by have lower := arms.1; exact lower)
      (by rw [shape]; exact rowFlight) (by rw [shape]; exact maxInRange) beginRetry
      (by
        rw [← options]
        exact written.repair_budget (by rw [options]; split <;> omega) oldFit arms.1)
      (by rw [shape]; exact finBelowMax)
      rfl (by rw [afterShape]) (by rw [afterShape]) (by rw [afterShape]) (by rw [afterShape])
      time error
    have whole := base.frame rfl rfl rfl rfl rfl silent
    rw [agreed, log, ← List.append_assoc]
    exact whole

/-- The flight clause of the row after a path-MTU reduction: the path-MTU row
keeps the table, and an armed retry runs after our SYN is acknowledged, where
SND.MAX is past ISS. -/
theorem path_reduction_flight_slot {lwE : PoolProofs.Lawful eR eM}
    {row reduced after : conn.Conn Bf Rn} {room ip opts : Nat}
    (written : PathMtuWrite row reduced room ip opts)
    (run : (¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧ after = reduced) ∨
      ((reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
          reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧
        flight.Flight.begin_retry eR eM reduced.flight reduced.incarnation.send.una
          reduced.incarnation.send.max reduced.incarnation.agreed.send_mss
          (TcpEffect.icmpRetryFin reduced) = ok after.flight))
    (old : FlightSlotWf lwE row.flight row.send.iss row.send.una row.send.max row.send_buffer.len)
    (send : after.send = row.send) (unaMax : row.send.una.val ≤ row.send.max.val)
    (bounds : FlightWf lwE after.flight after.send.iss.val after.send.una.val after.send.max.val
      (max row.send.una.val (row.send.iss.val + 1) + row.send_buffer.len.val)) :
    FlightSlotWf lwE after.flight row.send.iss row.send.una row.send.max row.send_buffer.len := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, shape⟩ := written
  refine ⟨by rw [send] at bounds; exact bounds, fun unsent => ?_⟩
  rcases run with ⟨_, capped⟩ | ⟨arms, _⟩
  · rw [capped, shape]
    exact old.beforeSyn unsent
  · have synced := arms.2
    rw [shape] at synced
    change row.send.iss.val < row.send.una.val at synced
    rw [unsent] at unaMax
    exact absurd synced (Nat.not_lt.mpr unaMax)

#print axioms too_big_run_cases
#print axioms path_reduction_row_retry
#print axioms path_reduction_flight_slot

end TcpLayerTopHandshakeArriveIcmpEnd

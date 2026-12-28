import TcpProtoSpec.Endpoint.SendSequence

namespace TcpProtoSpec

variable {Message : Type}

/-- Text or the FIN waits for the peer's closed window, and nothing is
outstanding whose retransmission would ask the peer (RFC 9293 §3.8.6.1). -/
def windowWaits (a : Agreed) (tr : List (Entry Message)) : Bool :=
  let p := proj tr
  zeroWindowRegime a p && (earliestOutstanding a p).isNone &&
    (decide (0 < queued a tr) || (tr.any Entry.closeCall && (ourFinSeq p).isNone))

/-- The probe of a closed window (RFC 9293 §3.8.6.1, `DEVIATIONS.md`): an
empty segment at SND.UNA - 1, sent while text or the FIN waits. A keep-alive
has the same form (`keepAliveForm`); nothing waits when it goes. The timing of
the probes (`ProbeTimingOk`, `ProbeExpiredOk`) is stated in `EndpointRecommended`
only: RFC 9293 §3.8.6.1 has only SHOULDs for it (SHLD-29, SHLD-30), so at MUST
level a probe's timing is unbound. -/
def isWindowProbe (a : Agreed) (tr : List (Entry Message)) (s : Segment) : Bool :=
  windowWaits a tr && keepAliveForm (sndState a (proj tr)) s && s.data.isEmpty

/-- The unanswered probes of the closed window: how many went, how many
expiries of their timer followed the first, and when the first went. A
processed ACK clears them (RFC 9293 §3.8.6.1, MUST-37). -/
def windowProbes (a : Agreed) (tr : List (Entry Message)) : Nat × Nat × Option Nat :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent x _ =>
      if isWindowProbe a pe.1 x.seg then (acc.1 + 1, acc.2.1, acc.2.2.or (some x.t)) else acc
    | .received r _ => if r.seg.header.flags.ack && r.d.action == .process then (0, 0, none) else acc
    | .probeExpired _ => if acc.2.2.isSome then (acc.1, acc.2.1 + 1, acc.2.2) else acc
    | _ => acc) (0, 0, none)

/-- The answer to the probes of the closed window since it last opened
(`opensWindow`): `none` while no probe went, `some false` after a probe, and
`some true` once an ACK arrived after the last. -/
def windowProbesAnswer (a : Agreed) (tr : List (Entry Message)) : Option Bool :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent x _ => if isWindowProbe a pe.1 x.seg then some false else acc
    | .received r _ =>
      if opensWindow a (proj pe.1) (.received r) then none
      else if r.seg.header.flags.ack && r.d.action == .process then acc.map fun _ => true else acc
    | _ => acc) (none : Option Bool)

/-- The peer answers the probes of its closed window (RFC 9293 §3.8.6.1,
MUST-37): one went since the window last opened (`opensWindow`), and an ACK
arrived after the last. -/
def windowProbesAnswered (a : Agreed) (tr : List (Entry Message)) : Bool :=
  windowWaits a tr && (windowProbesAnswer a tr).getD false

/-- A threshold reached by the unanswered probes (`reached` for a segment). -/
def windowProbesReached (a : Agreed) (tr : List (Entry Message)) (now : Nat) : Threshold → Bool
  | .count n => decide (n ≤ (windowProbes a tr).1)
  | .timeouts n => decide (n ≤ (windowProbes a tr).2.1)
  | .elapsed ms => (windowProbes a tr).2.2.any fun f => decide (f + ms ≤ now)
  | .timeoutsAndElapsed n ms => decide (n ≤ (windowProbes a tr).2.1) &&
      (windowProbes a tr).2.2.any fun f => decide (f + ms ≤ now)
  | .both b c => windowProbesReached a tr now b && windowProbesReached a tr now c

/-- `k` and `j` lie in one run of unanswered probes: one went before `k`, and
no ACK is processed from `k` to `j` (a processed ACK ends the run,
`windowProbes`). -/
def sameProbeStall (a : Agreed) (tr : List (Entry Message)) (k j : Nat) : Prop :=
  k < j ∧ (windowProbes a (tr.take k)).2.2.isSome = true ∧
    ∀ l r m, k ≤ l → l < j → tr[l]? = some (.received r m) →
      r.seg.header.flags.ack = true → r.d.action ≠ .process

/-- `sameProbeStall` for `k` before `j` reads only the log before `j`. -/
theorem sameProbeStall_of_take_eq (a : Agreed) (before after : List (Entry Message)) (k j : Nat)
    (same : before.take j = after.take j) (stall : sameProbeStall a before k j) :
    sameProbeStall a after k j := by
  obtain ⟨earlier, started, unanswered⟩ := stall
  have takeK : before.take k = after.take k := by
    have taken := congrArg (fun history : List (Entry Message) => history.take k) same
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt earlier)] using taken
  refine ⟨earlier, takeK ▸ started, fun l r m from_ within heard => unanswered l r m from_ within ?_⟩
  have entry := congrArg (fun history : List (Entry Message) => history[l]?) same
  rw [← heard]
  simpa only [List.getElem?_take_of_lt within] using entry

/-- No send of the log is a window probe. -/
def noWindowProbes (a : Agreed) (tr : List (Entry Message)) : Bool :=
  (List.range tr.length).all fun i => match tr[i]? with
    | some (.sent x _) => !isWindowProbe a (tr.take i) x.seg
    | _ => true

theorem isWindowProbe_of_noWindowProbes {a : Agreed} {tr : List (Entry Message)} {i : Nat}
    {x : Tx} {m : SendMore} (none : noWindowProbes a tr = true) (sent : tr[i]? = some (.sent x m)) :
    isWindowProbe a (tr.take i) x.seg = false := by
  have bound := (List.getElem?_eq_some_iff.mp sent).1
  have each := List.all_eq_true.mp none i (List.mem_range.mpr bound)
  rw [sent] at each
  simpa using each

/-- The log has no expiry of the probes' timer. -/
def noProbeExpired (tr : List (Entry Message)) : Bool :=
  tr.all fun e => match e with
    | .probeExpired _ => false
    | _ => true

theorem noProbeExpired_absurd {tr : List (Entry Message)} {i t : Nat}
    (none : noProbeExpired tr = true) (expired : tr[i]? = some (.probeExpired t)) : False := by
  have each := List.all_eq_true.mp none _ (List.mem_of_getElem? expired)
  simp at each

end TcpProtoSpec

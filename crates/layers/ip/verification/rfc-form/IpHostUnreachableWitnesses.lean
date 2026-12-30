import RfcFormIpHost

/-!
# Witnesses: a next hop the link could not resolve (`Whole.Step.linkUnreachable`)

RFC 4861 7.2.2: "If no Neighbor Advertisement is received after
MAX_MULTICAST_SOLICIT solicitations, address resolution has failed." The ICMP
messages the host owes to that next hop can never leave and are dropped; the
messages owed to other next hops stay owed, in order.

RFC 1122 3.3.1.4: "The IP layer MUST be able to detect the failure of a
"next-hop" gateway that is listed in its route cache and to choose an alternate
gateway". A host that goes on sending to a router a Redirect named, after the
link could not resolve it, is refused.
-/

namespace FictionetSpec.Ip.Host.Whole.UnreachableWitnesses

open FictionetSpec.Ip.Host

variable (silent : Bool)

/-- The next hop whose resolution failed. -/
def gone : List UInt8 := [10, 0, 0, 2]

/-- Another next hop. -/
def other : List UInt8 := [10, 0, 0, 3]

/-- A reply owed to `gone`. -/
def toGone : StackBoundary.Frame := ⟨gone, [69, 0, 0, 20], 0⟩

/-- A reply owed to `other`. -/
def toOther : StackBoundary.Frame := ⟨other, [69, 0, 0, 21], 0⟩

/-- Both owed, the one to `gone` first. -/
def owedBoth : State :=
  { paths := ⟨[], [], [], []⟩, owed := [toGone, toOther], errors6 := [], sent4 := [], sent6 := [],
    sent6Frag := [], reasm := [], slots := 1, ring := 2 }

/-- Positive witness (RFC 4861 7.2.2): the message to `gone` is dropped, the one to `other` kept. -/
theorem unreachable_drops_its_own (cfg : HostConfig) (ch : Choices) :
    Step cfg ch owedBoth (.linkUnreachable gone silent) { owedBoth with owed := [toOther] } :=
  ⟨by unfold SameWay; decide, _, ⟨.inl rfl, fun _ => rfl⟩, rfl⟩

/-- Negative witness: the messages to another next hop are not dropped with it. -/
theorem unreachable_keeps_others (cfg : HostConfig) (ch : Choices) :
    ¬ Step cfg ch owedBoth (.linkUnreachable gone silent) { owedBoth with owed := [] } := by
  rintro ⟨-, _, -, h⟩
  exact absurd (show [] = owedBoth.owed.filter (fun f => decide (f.nextHop ≠ gone)) from congrArg State.owed h) (by decide)

/-- Negative witness: the message to the unresolved next hop does not stay owed. -/
theorem unreachable_drops_all_to_it (cfg : HostConfig) (ch : Choices) :
    ¬ Step cfg ch owedBoth (.linkUnreachable gone silent) owedBoth := by
  rintro ⟨-, _, -, h⟩
  exact absurd (show owedBoth.owed = owedBoth.owed.filter (fun f => decide (f.nextHop ≠ gone)) from congrArg State.owed h) (by decide)

/-- A path that a Redirect sent through `gone`. -/
def moved : PathKey := ⟨false, [10, 0, 0, 1], [192, 0, 2, 1], 0⟩

/-- The host after that Redirect, with nothing owed. -/
def redirected : State := { owedBoth with owed := [], paths := ⟨[⟨moved, gone, none⟩], [], [], []⟩ }

/-- Positive witness (RFC 1122 3.3.1.4): the path loses its entry, so it has its own first hop again. -/
theorem unreachable_ends_redirect (cfg : HostConfig) (ch : Choices) :
    Step cfg ch redirected (.linkUnreachable gone silent) { redirected with paths := ⟨[], [], [], []⟩ } :=
  ⟨.nil, _, ⟨.inl rfl, fun _ => rfl⟩, rfl⟩

/-- Positive witness (RFC 1122 3.3.1.4): the entry stays, and the router counts as failed. -/
theorem unreachable_marks_router (cfg : HostConfig) (ch : Choices) (many : ch.oneRedirect4 = false) :
    Step cfg ch redirected (.linkUnreachable gone silent)
      { redirected with paths := { redirected.paths with failed := [gone] } } :=
  ⟨.nil, { redirected.paths with failed := [gone] }, ⟨.inr ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [many]⟩, rfl⟩

/-- Negative witness: a host that keeps one Redirect does not keep the entry of a router the link gave up. -/
theorem one_redirect_marks_none (cfg : HostConfig) (ch : Choices) (one : ch.oneRedirect4 = true) :
    ¬ Step cfg ch redirected (.linkUnreachable gone silent)
      { redirected with paths := { redirected.paths with failed := [gone] } } := by
  rintro ⟨-, _, ⟨-, same⟩, is⟩
  exact absurd ((congrArg (fun q => q.paths.failed) is).trans (same one)) (by decide)

/-- Negative witness: the entry does not stay as if nothing had happened. -/
theorem unreachable_changes_nothing_refuted (cfg : HostConfig) (ch : Choices) :
    ¬ Step cfg ch redirected (.linkUnreachable gone silent) redirected := by
  rintro ⟨-, paths, ⟨new, -⟩, is⟩
  obtain rfl : paths = redirected.paths := (congrArg State.paths is).symm
  rcases new with new | ⟨-, -, -, new, -⟩
  · exact absurd (congrArg HostPaths.routes new) (by decide)
  · exact absurd new (by decide)

/-- **A host that goes on sending to the dead router is refused**: after the link gave `nh` up, `nh` is the first hop of
no IPv4 path to a remote destination, while a default gateway works that is not `nh`. -/
theorem unreachable_leaves_router (cfg : HostConfig) (ch : Choices) (q q' : State) (nh : List UInt8) (k : PathKey)
    (step : Step cfg ch q (.linkUnreachable nh silent) q') (v4 : k.ipv6 = false)
    (remote : direct cfg k.ipv6 k.source k.destination = false) (notDefault : nh ∉ cfg.gateways4)
    (works : ∃ d ∈ cfg.gateways4, d ∉ q'.paths.failed) : ¬ FirstHop cfg q'.paths k nh := by
  obtain ⟨-, paths, ⟨new, -⟩, rfl⟩ := step
  intro hop
  cases hop with
  | onLink here => rw [here] at remote; cases remote
  | cached e _ found _ usable =>
    rcases new with rfl | ⟨-, -, -, failed, -⟩
    · unfold HostPaths.route at found
      have key : e.key = k := by simpa using List.find?_some found
      have kept := (List.mem_filter.mp (List.mem_of_find?_eq_some found)).2
      simp [key, v4] at kept
    · exact usable ⟨v4, by rw [show State.paths _ = paths from rfl, failed]; exact List.mem_cons_self, works⟩
  | byDefault _ _ _ listed => exact notDefault (by simpa [defaultGateways, v4] using listed)

end FictionetSpec.Ip.Host.Whole.UnreachableWitnesses

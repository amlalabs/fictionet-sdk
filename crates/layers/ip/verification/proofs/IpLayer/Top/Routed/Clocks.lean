import IpLayer.Effect.Settled.Host
import IpLayer.Step.Expire
import IpLayer.Top.Multicast.ReportsAt
import IpLayer.Top.Routed.HeadReady

/-! # What the stack does with IP's clock between two frames

`RoutedAt.clocks`: `set_now` and then `settle_owed` at one time leave IP ready for a packet of a transport. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerId4 Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
  {ticked settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- **The clock goes on to `now`, and the first messages owed that do not fit their paths then are dropped.** -/
theorem RoutedAt.clocks (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ now.val) (small : now.val < U64.max)
    (ticks : Host.set_now mem s.host now = ok ticked) (drops : Host.settle_owed mem ticked now = ok settled) :
    ∃ es st', Readied mem c₀ h now s st es { s with host := settled } st' ∧ settled.now = now ∧
      HeadReady mem now.val settled := by
  have call := callNow_of_lt small
  have run := set_now_route_cache_eq_of_le mem s.host now (by rwa [call])
  rw [call] at run
  cases Library.ok_inj (run.symm.trans ticks)
  have ready : Readied mem c₀ h now s st [] _ st :=
    .still (at_.set_now ticks) (hostIds_idle rfl forward) rfl (.inr rfl)
  have settles := ready.at_.readies_owed (now := now) (call := now) (by rw [call]; exact (max_eq_left le_rfl).symm) fun _ => le_rfl
  rw [call] at settles
  obtain ⟨_, es, st', ran, dropped, _, fits, _⟩ := settles
  cases Library.ok_inj (ran.symm.trans drops)
  have clock : settled.now = now := dropped.clock.elim id id
  exact ⟨es, st', ready.trans dropped, clock, fun _ => congrArg _ clock, st'.q.owed, dropped.at_.inv.owed,
    .inr fun f rest first => .inl (fits f rest first)⟩

/-- Both calls return, and leave IP no more to do. -/
theorem RoutedAt.clocks_returns (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ now.val) (small : now.val < U64.max) :
    ∃ ticked settled, Host.set_now mem s.host now = ok ticked ∧ Host.settle_owed mem ticked now = ok settled ∧
      IpLayerExpire.ipBurst mem { s with host := settled } ≤ IpLayerExpire.ipBurst mem s := by
  have call := callNow_of_lt small
  have ticks := set_now_route_cache_eq_of_le mem s.host now (by rwa [call])
  rw [call] at ticks
  obtain ⟨_, _, _, drops, -⟩ := (at_.set_now ticks).readies_owed (now := now) (call := now) (by rw [call]; exact (max_eq_left le_rfl).symm)
    fun _ => le_rfl
  rw [call] at drops
  obtain ⟨_, _, after, -⟩ := at_.clocks forward small ticks drops
  have reports : _ = s.host.reports :=
    reports_of_groupsRead ((IpEffect.set_now_fit ticks).trans (IpEffect.settle_owed_fit drops)).settled.groupsRead
  refine ⟨_, _, ticks, drops, ?_⟩
  unfold IpLayerExpire.ipBurst
  rw [after.at_.inv.owed.framesOwed, at_.inv.owed.framesOwed, reports]
  exact Nat.add_le_add_right after.work _

#print axioms RoutedAt.clocks
#print axioms RoutedAt.clocks_returns

end IpLayerTop

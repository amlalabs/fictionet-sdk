import IpLayer.Lemmas.NativeOwedReturn
import FictionetLayerIp.Groups.Ip_configure6_loop

/-! The literal IPv6 configuration tail revalidates the queue from the
actual address-table result and leaves the prior queue intact until then. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

private theorem add6_keeps_owed (mem : Mem) {host after : HostState}
    {cidr : Cidr6} {added : Bool} (run : Host.add6 mem host cidr = ok (added, after)) :
    after.icmp = host.icmp ∧ after.six = host.six := by
  unfold Host.add6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨places, write⟩, _, run⟩ := Library.bind_ok_inv run
    cases limits : host.address_limits
    simp [limits] at run
    split at run
    · cases (Library.ok_pair_inj run).2
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact ⟨rfl, rfl⟩
  · cases (Library.ok_pair_inj run).2
    exact ⟨rfl, rfl⟩

private theorem hold6_loop_keeps_owed (mem : Mem) (deprecated : Bool) :
    ∀ (fuel : Nat) (host : HostState) (cursor : Usize) {out : _},
      host.six.len.val - cursor.val ≤ fuel →
      Host.hold6_loop mem host deprecated cursor = ok out →
      out.2.2.2.2.2.2.2.2.2.1 = host.icmp := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro host cursor out enough run
    rw [Host.hold6_loop] at run
    split at run
    · rename_i active
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, selected, run⟩ := Library.bind_ok_inv run
      obtain ⟨nextCursor, stepped, run⟩ := Library.bind_ok_inv run
      have preserved : next.icmp = host.icmp ∧ next.six = host.six := by
        split at selected
        · obtain ⟨_, _, selected⟩ := Library.bind_ok_inv selected
          obtain ⟨⟨_, _⟩, add, selected⟩ := Library.bind_ok_inv selected
          obtain rfl := Library.ok_inj selected
          exact add6_keeps_owed mem add
        · obtain rfl := Library.ok_inj selected
          exact ⟨rfl, rfl⟩
      have nextValue : nextCursor.val = cursor.val + 1 := by
        have activeVal : cursor.val < host.six.len.val := active
        obtain ⟨result, added, value⟩ := ok_of_spec
          (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        have resultEq := Library.ok_inj (stepped.symm.trans added)
        exact resultEq ▸ value
      have fuelLess : next.six.len.val - nextCursor.val < fuel := by
        have activeVal : cursor.val < host.six.len.val := active
        rw [preserved.2, nextValue]
        omega
      exact (ih _ fuelLess next nextCursor (Nat.le_refl _) run).trans preserved.1
    · cases Library.ok_inj run
      rfl

theorem native_hold6_keeps_owed (mem : Mem) {host after : HostState} {deprecated : Bool}
    (run : Host.hold6 mem host deprecated = ok after) :
    after.icmp = host.icmp := by
  unfold Host.hold6 at run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  have kept := hold6_loop_keeps_owed mem deprecated host.six.len.val host 0#usize (by simp) loop
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := out
  cases Library.ok_inj run
  exact kept

/-- The actual IPv6 route input follows both holds and the native gateway
choice. The original ICMP queue is still present at that boundary. -/
theorem native_apply6_owed_stages (mem : Mem) {before after : IpState} (now : U64)
    (run : Ip.apply6 mem before now = ok after) :
    ∃ preferred installed : HostState,
      Host.hold6 mem { before.host with v6_len := 0#usize } false = ok preferred ∧
      Host.hold6 mem preferred true = ok installed ∧
      installed.icmp = before.host.icmp ∧
      let routed : HostState :=
        { installed with
          config := { installed.config with
            gateway6 := if installed.six.gateway != 0#u128 then installed.six.gateway
              else installed.six.router }
          last6 := (0#u128, 0#u128, none)
          last6_until := core.num.U64.MAX }
      (routed.icmp.len = 0#usize ∧ after.host.icmp = routed.icmp) ∨
      (routed.icmp.len ≠ 0#usize ∧
        ∃ rechecked, Host.revalidate_owed mem routed now .V6 = ok rechecked ∧
          after.host.icmp = rechecked.icmp) := by
  unfold Ip.apply6 at run
  obtain ⟨preferred, prefers, run⟩ := Library.bind_ok_inv run
  obtain ⟨installed, installs, run⟩ := Library.bind_ok_inv run
  have queueEq : installed.icmp = before.host.icmp :=
    (native_hold6_keeps_owed mem installs).trans
      (native_hold6_keeps_owed mem (host := { before.host with v6_len := 0#usize }) prefers)
  refine ⟨preferred, installed, prefers, installs, queueEq, ?_⟩
  obtain ⟨chosen, choice, run⟩ := Library.bind_ok_inv run
  let gateway := if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router
  have expected : (if installed.six.gateway != 0#u128 then ok installed.six.gateway
      else ok installed.six.router) = ok gateway := by
    unfold gateway
    split <;> rfl
  have sameGateway := Library.ok_inj (choice.symm.trans expected)
  subst chosen
  obtain ⟨rechecked, recheck, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  by_cases empty : installed.icmp.len = 0#usize
  · have noRecheck : (installed.icmp.len != 0#usize) ≠ true := by simp [empty]
    rw [ite_eq_right noRecheck] at recheck
    cases Library.ok_inj recheck
    exact .inl ⟨empty, rfl⟩
  · have doesRecheck : (installed.icmp.len != 0#usize) = true := by simp [empty]
    rw [ite_eq_left doesRecheck] at recheck
    exact .inr ⟨empty, rechecked, recheck, rfl⟩

/-- The queue at the end of literal configure6 contains either the unchanged
empty queue or the survivors obtained from the reached IPv6 route state. -/
theorem native_configure6_owed_occurrences {Id : Type} (mem : Mem) (laws : MemLaws mem)
    {before after : IpState} (now : U64) (addresses : Slice Cidr6) (gateway : U128)
    (pending : List (Id × StackBoundary.Frame))
    (owed : IpLayerQueue.Owes mem before.host.icmp (pending.map Prod.snd))
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    (run : Ip.configure6 mem before now addresses gateway = ok after) :
    ∃ survivors, IpLayerQueue.Owes mem after.host.icmp (survivors.map Prod.snd) ∧
      ((before.host.icmp.len = 0#usize ∧ survivors = pending) ∨
        ∃ routed rechecked : HostState,
          routed.icmp = before.host.icmp ∧ routed.icmp.len ≠ 0#usize ∧
          Host.revalidate_owed mem routed now .V6 = ok rechecked ∧ after.host.icmp = rechecked.icmp ∧
          survivors = nativeOwedSurvivors
            (nativeObservedHop mem routed .V6 (core.cmp.impls.OrdU64.max now routed.now)) pending) := by
  unfold Ip.configure6 at run
  obtain ⟨⟨six, length⟩, _, applied⟩ := Library.bind_ok_inv run
  obtain ⟨preferred, installed, _, _, queueEq, settled⟩ :=
    native_apply6_owed_stages mem now applied
  let routed : HostState :=
    { installed with
      config := { installed.config with gateway6 :=
        if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }
  have sameQueue : routed.icmp = before.host.icmp := queueEq
  rcases settled with ⟨empty, same⟩ | ⟨nonempty, rechecked, recheck, same⟩
  · have emptyBefore : before.host.icmp.len = 0#usize := by
      rw [← sameQueue]
      exact empty
    exact ⟨pending, by rw [same, sameQueue]; exact owed, .inl ⟨emptyBefore, rfl⟩⟩
  · have survives := native_revalidate_owed_occurrences_of_run mem laws now .V6 pending
      (by rw [sameQueue]; exact owed) (by rw [sameQueue]; exact countBound) recheck
    exact ⟨_, by rw [same]; exact survives, .inr ⟨routed, rechecked, sameQueue,
      nonempty, recheck, same, rfl⟩⟩

end IpLayerDropTo

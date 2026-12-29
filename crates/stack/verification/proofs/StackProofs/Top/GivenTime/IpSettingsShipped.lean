import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Top.GivenTime.IpSettings
import StackProofs.Effect.AddressCount
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.SetAnyIp
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollReceivePrep

/-! # The settings of the stack that ships hand IP the stack's clock

`set_any_ip` and `configure` call IP's own functions, each that takes a time at `last_now`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackGlue.Poll
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory}

/-- The loop of `configure` over the IPv4 addresses gives them to the host one by one. -/
private theorem loop_adds {v4 : Array Cidr4 8#usize} {len kept count count' i : Usize} {host host' : IpHost im}
    {link link' : lm.State} {casts casts' : Array U32 4#usize}
    (run : Stack.configure_loop1 lm.mem im.mem v4 len host link kept casts count i = ok (host', link', casts', count')) :
    addEach4 ((v4.val.take len.val).drop i.val) host = ok host' := by
  replace run := StackEffect.configure_loop1_rounds.mp run
  induction run with
  | done last =>
    rw [List.drop_eq_nil_iff.mpr ((List.length_take_le _ _).trans (Nat.le_of_not_lt last))]
    rfl
  | round _ _ more read add _ _ _ _ step _ ih =>
    rw [cidrs4_next more read (Library.add_val step), addEach4, add, Std.bind_ok]
    exact ih

/-- The count `configure` takes of a list: its length, at most the eight there are. -/
private theorem counted {n len : Usize} (run : address_count n = ok len) :
    len = if n.val < 8 then n else 8#usize := by
  have value := StackEffect.address_count_val run
  refine UScalar.eq_of_val_eq ?_
  split_ifs with small
  · omega
  · rw [value]; change _ = 8; omega

private theorem then_ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β} (first : x = ok a)
    (rest : f a = r) : (do let y ← x; f y) = r := by
  rw [first, Std.bind_ok]
  exact rest

/-- The first `limit` of the eight. -/
private theorem part_value {v4 : Array Cidr4 8#usize} {limit : Usize} {part : Slice Cidr4} (fits : limit.val ≤ 8)
    (run : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) v4
      { «end» := limit } = ok part) : part.val = v4.val.take limit.val := by
  have size : v4.val.length = 8 := v4.property
  obtain ⟨found, ran, value, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := limit } (Array.to_slice v4)
      (by simp [Array.to_slice, Slice.length]; omega))
  obtain rfl : found = part := Library.ok_inj (ran.symm.trans run)
  simpa [List.slice, Array.val_to_slice] using value

/-- **The settings that ship hand IP the stack's clock.** -/
theorem shipped_passes : PassesClock (shippedSetters lm) where
  anyIp := by
    intro im before after on run
    have run : Stack.set_any_ip lm.mem im.mem before on = ok after := run
    rw [StackEffect.set_any_ip_eq] at run
    obtain ⟨ip, handed, copied⟩ := Library.bind_ok_inv run
    rw [handed, (copied_preserves_layers copied).2.1]
  configure := by
    intro im before after v4 n4 v6 n6 routing accepted run
    have run : Stack.configure lm.mem im.mem before v4 n4 v6 n6 routing = ok (accepted, after) := run
    cases accepted with
    | true =>
      obtain ⟨stages⟩ := Stack_configure_native_stages run
      have ip : after.ip = stages.configuredV6 := stages.returned_layers.2.1
      have short : stages.len4.val ≤ 8 := by have := StackEffect.address_count_val stages.length4; omega
      have adds := loop_adds stages.address4
      rw [show (0#usize).val = 0 from rfl, List.drop_zero, ← part_value short stages.prefix4] at adds
      have four := stages.prefix4
      have six := stages.prefix6
      rw [counted stages.length4] at four
      rw [counted stages.length6] at six
      rw [ip]
      unfold configureAt
      refine then_ four (then_ six (then_ stages.valid ?_))
      rw [ite_eq_left rfl]
      exact then_ (IpLayerHost.set_now_route_cache_eq _ _ _) (then_ stages.takeRedirect (then_ adds (then_ stages.routes
        (then_ stages.configureIp (then_ stages.setGateway (then_ stages.configure6 rfl))))))
    | false =>
      obtain ⟨rfl, len4, len6, valid4, valid6, length4, length6, four, six, validates⟩ :=
        stack_configure_native_refused run
      rw [counted length4] at four
      rw [counted length6] at six
      unfold configureAt
      exact then_ four (then_ six (then_ validates rfl))

#print axioms shipped_passes

end StackAccept

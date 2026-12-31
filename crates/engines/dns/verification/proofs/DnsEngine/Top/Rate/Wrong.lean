import DnsEngine.Top.Rate.Limits

/-! # Rate limits that break the rules

Six wrong rate limits, and thirteen theorems: one for each rule of `LimitsReplies` that one of them breaks, or for another way to break it. A run
of a few calls is enough, at a rate of one reply a second, but for one theorem without a rate, with a window of one second and networks of 24 bits. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address Endpoint)
open responder.rate (Config Verdict)

set_option autoImplicit false

namespace DnsRate.Wrong

private def settings (slip : U32) (rate : U32 := 1#u32) : Config :=
  { responses_per_second := rate, window_s := 1#u32, slip, ipv4_prefix_bits := 24#u8, ipv6_prefix_bits := 56#u8 }

/-- A rate limit that knows how many replies it was asked for, and nothing of the clients or the clock. A table is its number of accounts. -/
private def counting (verdict : Nat → Verdict) : Calls Nat Nat where
  holds table accounts := table = accounts
  build _ _ := ok (.Ok 0)
  reply s _ _ := ok (verdict s, s + 1)

/-- Sends the first reply and says `rest` to all others. -/
private def sendsOne (rest : Verdict) (before : Nat) : Verdict := if before = 0 then .Send else rest

private def one : Endpoint := ⟨.V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8]), 4000#u16⟩
private def other : Endpoint := ⟨.V4 (Array.make 4#usize [10#u8, 0#u8, 1#u8, 1#u8]), 4000#u16⟩
private def network : Bool × List Bool := networkOf (settings 2#u32) one.address

/-- What a program sees that asks `counting` about these clients at these milliseconds. -/
private def seen (verdict : Nat → Verdict) (calls : List (Endpoint × U64)) : List Asked :=
  calls.zipIdx.map fun ((client, ms), n) => ⟨client, ms.val / 1000, verdict n⟩

private theorem run (verdict : Nat → Verdict) (slip : U32) (accounts : Nat) (calls : List (Endpoint × U64))
    (rate : U32 := 1#u32) : Run (counting verdict) (settings slip rate) accounts (seen verdict calls) calls.length := by
  induction calls using List.reverseRecOn with
  | nil => exact .new (table := accounts) rfl rfl
  | append_singleton before call ih =>
    simpa [seen, List.zipIdx_append] using Run.reply (client := call.1) (ms := call.2) ih rfl

/-- To see that few others asked between two replies, it is enough to look at the calls one can pick. -/
private theorem few {part : List Asked} {accounts : Nat} (picked : ∀ others ∈ part.sublists,
      (∀ one ∈ others, networkOf (settings 2#u32) one.client.address ≠ network) → networksIn (settings 2#u32) others < accounts) :
    ∀ others, others <:+: part → (∀ one ∈ others, networkOf (settings 2#u32) one.client.address ≠ network) →
      networksIn (settings 2#u32) others < accounts :=
  fun others within => picked others (List.mem_sublists.mpr within.sublist)

/-! One that sends everything. -/

theorem open_refuted : ¬ LimitsReplies (counting fun _ => .Send) := fun rules =>
  absurd (rules.bounded (run _ 2#u32 1 [(one, 0#u64), (one, 0#u64)]) (by decide) (by decide) List.infix_rfl (by decide)
    (first := 0) (last := 0) (by decide) network (few (by decide))) (by decide)

/-- So does one that forgets a network as soon as another asks, though there is room for both. -/
theorem forgetting_refuted : ¬ LimitsReplies (counting fun _ => .Send) := fun rules =>
  absurd (rules.bounded (run _ 2#u32 2 [(one, 0#u64), (other, 0#u64), (one, 0#u64)]) (by decide) (by decide) List.infix_rfl (by decide)
    (first := 0) (last := 0) (by decide) network (few (by decide))) (by decide)

/-- It takes any settings. Here it is asked to truncate one reply in eleven. -/
theorem lax_refuted : ¬ LimitsReplies (counting fun _ => .Send) := fun rules => by
  simpa [outOfRange, settings, counting] using rules.builds (table := 1) rfl (settings 11#u32)

/-! One that sends nothing. -/

theorem closed_refuted : ¬ LimitsReplies (counting fun _ => .Drop) := fun rules =>
  absurd (rules.spares (asked := []) (run _ 2#u32 1 [(one, 0#u64)]) (by decide) (by decide)) (by decide)

/-- It holds replies back though the program set no rate. -/
theorem unlimited_refuted : ¬ LimitsReplies (counting fun _ => .Drop) := fun rules =>
  (rules.spares (asked := []) (run _ 2#u32 1 [(one, 0#u64)] 0#u32) (by decide) (by decide)).1 rfl

/-! One that sends the first reply and drops all others. -/

/-- It has a single account for all clients: whoever floods it takes the replies of everybody else. -/
theorem shared_refuted : ¬ LimitsReplies (counting (sendsOne .Drop)) := fun rules =>
  absurd (rules.spares (asked := seen _ [(one, 0#u64)]) (run (sendsOne .Drop) 2#u32 2 [(one, 0#u64), (other, 0#u64)]) (by decide) (by decide))
    (by decide)

/-- It has no floor under the debt: after a flood of four replies a client has to wait longer than the window. -/
theorem bottomless_refuted : ¬ LimitsReplies (counting (sendsOne .Drop)) := fun rules =>
  absurd (rules.spares (asked := seen _ [(one, 0#u64), (one, 0#u64), (one, 0#u64), (one, 0#u64)])
    (run (sendsOne .Drop) 2#u32 1 [(one, 0#u64), (one, 0#u64), (one, 0#u64), (one, 0#u64), (one, 3000#u64)]) (by decide) (by decide)) (by decide)

/-- When the clock goes back, it holds a client back until the clock is where it was. -/
theorem stopped_refuted : ¬ LimitsReplies (counting (sendsOne .Drop)) := fun rules =>
  absurd (rules.recovers (asked := seen _ [(one, 100000#u64)]) (after := []) (start := ⟨one, 0, .Drop⟩) (one := ⟨one, 8, .Drop⟩)
    (run (sendsOne .Drop) 2#u32 1 [(one, 100000#u64), (one, 0#u64), (one, 8000#u64)]) (by decide) rfl (by decide)) (by decide)

/-- It truncates nothing: a client whose name was used never hears that it can ask over TCP. -/
theorem mute_refuted : ¬ LimitsReplies (counting (sendsOne .Drop)) := fun rules =>
  absurd (rules.slips (run (sendsOne .Drop) 2#u32 1 [(one, 0#u64), (one, 0#u64), (one, 0#u64)]) (network := network) (held := [.Drop, .Drop])
    ⟨[.Send], [], by decide⟩ (by decide) rfl (by decide)) (by decide)

/-! One that sends the first reply and truncates all others. -/

/-- The program asked for one in two. -/
theorem talking_refuted : ¬ LimitsReplies (counting (sendsOne .Slip)) := fun rules =>
  absurd (rules.slips (run (sendsOne .Slip) 2#u32 1 [(one, 0#u64), (one, 0#u64), (one, 0#u64)]) (network := network) (held := [.Slip, .Slip])
    ⟨[.Send], [], by decide⟩ (by decide) rfl (by decide)) (by decide)

/-- The program asked for none. -/
theorem unasked_refuted : ¬ LimitsReplies (counting (sendsOne .Slip)) := fun rules =>
  rules.drops (run (sendsOne .Slip) 0#u32 1 [(one, 0#u64), (one, 0#u64)]) rfl ⟨one, 0, .Slip⟩ (.tail _ (.head _)) rfl

/-! One that cannot be made, whatever the settings. -/

theorem refusing_refuted : ¬ LimitsReplies { counting (fun _ => .Send) with build := fun _ _ => ok (.Err .NoAccounts) } := fun rules => by
  simpa [outOfRange, settings] using rules.builds (table := 1) rfl (settings 2#u32)

/-! One that never answers. -/

theorem endless_refuted : ¬ LimitsReplies { counting (fun _ => .Send) with reply := fun _ _ _ => div } := fun rules => by
  obtain ⟨_, returned⟩ := rules.returns (.new (settings := settings 2#u32) (accounts := 1) (table := 1) (s := 0) rfl rfl) one 0#u64
  simp at returned

end DnsRate.Wrong

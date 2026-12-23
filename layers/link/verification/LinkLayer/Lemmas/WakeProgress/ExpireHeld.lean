import LinkLayer.Effect.DeferredBefore
import LinkLayer.Effect.Elapsed
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # Expiring anycast advertisements the time after a "later"

When the layer below answered "later" at the time before the link's
(`LinkEffect.deferredBefore`), that "later" moved every owed anycast
advertisement's deadline to now, so `expire_anycast_owed` drops none and
leaves the link as it was (native `discovery.rs` `expire_anycast_owed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerWakeProgress

private theorem expire_anycast_owed_loop_held :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val ≤ m →
      LinkEffect.deferredBefore s s.now = true →
      discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k = ok
        (s.medium, s.receive_limit, s.device_mtu, s.address, s.addresses, s.addresses_len,
         s.ipv4_broadcasts, s.broadcasts_capacity, s.broadcasts_len,
         s.neighbours, s.neighbours_used, s.neighbour_hint, s.keep_ms, s.unreachable_ms, s.resolution_serial, s.nd, s.owed,
         s.owed_start, s.owed_len, s.owed_up, s.owed_up_start, s.owed_up_len,
         s.upward_notices,
         s.now, s.due, s.arp_due, s.deferred, s.last_deferral, s.prior_deferral) := by
  intro m; induction m with
  | zero =>
    intro s k hst hlen hk hm _
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]
  | succ m ih =>
    intro s k hst hlen hk hm hdb
    by_cases hlt : k < s.owed_len
    · have hk_lt : k.val < s.owed_len.val := hlt
      have hk8 : k.val < 8 := by omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hst hk8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
      have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
      have hloop := ih s k1 hst hlen (by omega) (by omega) hdb
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
      cases hitem_c : item with
      | Arp a =>
        simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c, Bool.false_eq_true, ↓reduceIte, hk1]
        exact hloop
      | Nd out =>
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [LinkEffect.max_rtr_solicitation_delay_ms_eq])
          rwa [this] at hr
        have hexp_exec :
            (match out.anycast_at with
             | .Never => ok false
             | .At t => do
                 let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                 let b ← elapsed s.now t i
                 if b then
                   let b1 ← Link.deferred_before Mem s s.now
                   ok (¬ b1)
                 else ok false) = ok false := by
          cases out.anycast_at with
          | Never => rfl
          | At t =>
            have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
              simpa using elapsed_spec s.now t 1001#u64
            by_cases hle : t.val + 1001 ≤ s.now.val
            · simp [h1001, hel, hle, LinkEffect.deferred_before_eq, hdb]
            · simp [h1001, hel, hle]
        simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c]
        have hstep_b : (do
            let expired_ ← match out.anycast_at with
              | When.Never => ok false
              | When.At t => do
                  let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                  let b ← elapsed s.now t i
                  if b then
                    let b1 ← Link.deferred_before Mem s s.now
                    ok (¬ b1)
                  else ok false
            if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
            else do let k1_ ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1_) =
            discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1 := by
          rw [hexp_exec, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
        exact hstep_b.trans hloop
    · have hge : ¬ (k < s.owed_len) := hlt
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]

/-- The time after a "later", `expire_anycast_owed` keeps the link. -/
theorem expire_anycast_owed_held {s s' : ArrayLink} (hst : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8) (hdb : LinkEffect.deferredBefore s s.now = true)
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s') : s' = s := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice]
  have hloop := expire_anycast_owed_loop_held s.owed_len.val s 0#usize hst hlen (Nat.zero_le _)
    (by simp) hdb
  unfold discovery.Link.expire_anycast_owed at hexp
  simp only [array_as_ref_eq, Std.bind_ok, hlen8, hloop] at hexp
  exact (Result.ok_injective hexp).symm

end LinkLayerWakeProgress

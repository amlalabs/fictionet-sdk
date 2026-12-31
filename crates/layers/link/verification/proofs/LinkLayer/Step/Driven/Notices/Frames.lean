import LinkLayer.Step.Driven.Notices.OwnRow
import LinkLayer.Step.Driven.Notices.Timers
import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Effect.Discovery.ArpKeptRx
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Effect.Prepare

/-! # The Neighbor Discovery frames a link sends leave no more notices -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- An own address written in its place, its address, test state, and anycast flag unchanged. -/
theorem own_row_kept {s s' : lm.State} {i : Nat} {old new : nd.Own} (read : s.nd.own.val[i]? = some old)
    (write : s'.nd.own.val = s.nd.own.val.set i new) (state : new.state = old.state)
    (addr : new.address = old.address) (anycast : new.anycast = old.anycast)
    (kept : LinkRecord.Keeps [.ndOwn, .due] s s') (ready : LinkReady s → LinkReady s') : CountKept s s' := by
  have source := own_row_source read write state addr anycast kept
  have ownNz (counted : CacheCounted s) :
      ∀ j < s'.nd.own_len.val, ∀ o, s'.nd.own.val[j]? = some o → o.address ≠ 0#u128 := by
    intro j hj o ho
    rw [kept.nd_own_len] at hj
    rw [write] at ho
    by_cases h : i = j
    · subst h
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at ho
      rw [← ho, addr]
      exact counted.ownNonzero i hj old read
    · rw [List.getElem?_set_ne h] at ho
      exact counted.ownNonzero j hj o ho
  refine ⟨fun _ => kept.now, fun counted => counted.carry (ready counted.ready)
    (by rw [kept.nd_router_next]; exact counted.next) kept.nd_cache kept.nd_reachable_ms
    (ownNz counted), fun _ => ?_⟩
  have due := noticesDue_beside (kept.mono (cs₂ := beside)) source
  have left := noticesLeft_le (more := 0) kept.nd_routers kept.nd_cache kept.nd_router_next kept.nd_router_told
    (by rw [kept.owed_up_len]; exact Nat.le_refl _)
  have spent : lookupsSpent s' = lookupsSpent s := by unfold lookupsSpent; rw [kept.neighbours, kept.now]
  have tests : testsRunning s' = testsRunning s := by
    unfold testsRunning
    rw [kept.nd_own_len, write, List.take_set]
    by_cases inside : i < s.nd.own_len.val
    · have one := countP_set_slot isTentative (s.nd.own.val.take s.nd.own_len.val) i old new
        (by rw [List.getElem?_take_of_lt inside]; exact read)
      have same : isTentative new = isTentative old := by unfold isTentative; rw [state]
      rw [same] at one
      omega
    · rw [List.set_eq_of_length_le (by simp; omega)]
  omega

theorem dad_refused_kept {s s' : lm.State} {now : U64} {at_ : Usize}
    (run : discovery.Link.dad_refused lm.mem s now at_ = ok s') : CountKept s s' := by
  obtain ⟨_, _, read, write, kept⟩ := dad_refused_row run
  exact own_row_kept read write rfl rfl rfl kept (LinkLayerArp.dad_refused_step_kept run).ready

theorem write_nd_ready_kept {s s' : lm.State} {out out' : Slice U8} {sent : Bool}
    (run : discovery.Link.write_nd_ready lm.mem s s.now out = ok (sent, s', out')) : CountKept s s' := by
  have ready := (LinkLayerArp.write_nd_ready_step_kept run).ready
  cases write_nd_ready_steps run with
  | dad run =>
    obtain ⟨_, _, _, _, _, index, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
    obtain ⟨_, read, write⟩ := array_index_mut_bounds _ _ _ _ index
    exact own_row_kept read (write _) rfl rfl rfl (by frame_same) ready
  | ns run =>
    obtain ⟨_, _, _, read, write, kept⟩ := emit_ns_row run
    exact restart_kept ⟨read, write, kept.mono⟩ ready rfl rfl rfl rfl rfl
  | rs run => exact .unread (emit_rs_keeps_parts run).mono ready
  | none => exact .refl s

theorem prune_owed_kept {s s' : lm.State} (run : discovery.Link.prune_owed lm.mem s s.now = ok s') : CountKept s s' := by
  rw [prune_owed_eq] at run
  obtain ⟨timed, timers, expire⟩ := Library.bind_ok_inv run
  have first : CountKept s timed := by
    split at timers
    · exact timers_kept timers
    · obtain rfl := Library.ok_inj timers
      exact .refl _
  exact first.trans (.unread (expire_anycast_owed_keeps_parts lm.mem expire).mono
    (LinkLayerArp.expire_anycast_owed_step_kept expire).ready)

theorem pop_owed_kept {s s' : lm.State} {offset : Usize} {item : Owed}
    (run : Link.pop_owed lm.mem s offset = ok (item, s')) : CountKept s s' :=
  .unread (pop_owed_keeps_parts lm.mem run).mono (LinkLayerArp.pop_owed_step_kept run).ready

end LinkDriven

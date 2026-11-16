module
public import FictionetEngines
public import Spec
@[expose] public section

open Aeneas Aeneas.Std Result

namespace SshProofs

def phase : fictionet_engines.ssh.state.State → SshSpec.Phase
  | .Version => .version
  | .Algorithms => .algorithms
  | .Exchange => .exchange
  | .NewKeys => .newKeys
  | .Service => .service
  | .Authentication => .authentication
  | .Connection => .connection
  | .Closed => .closed

def message : fictionet_engines.ssh.state.Message → SshSpec.Message
  | .Version => .version
  | .Algorithms => .algorithms
  | .Exchange => .exchange
  | .NewKeys => .newKeys
  | .Service => .service
  | .Authentication => .authentication
  | .Authenticated => .authenticated
  | .Connection => .connection
  | .Ignore => .ignore
  | .Disconnect => .disconnect

theorem transition_refines (resume : fictionet_engines.ssh.state.State) (s : fictionet_engines.ssh.state.State) (m : fictionet_engines.ssh.state.Message) (next)
    (h : fictionet_engines.ssh.state.transition s m resume = ok (some next)) :
    SshSpec.PhaseStep (phase s) (message m) (phase next) := by
  cases s <;> cases m <;> cases resume <;> simp_all [fictionet_engines.ssh.state.transition]
  all_goals subst next
  all_goals simp only [phase, message]
  all_goals first
    | exact .version
    | exact .algorithms
    | exact .exchange
    | exact .newKeys _ (by simp)
    | exact .service
    | exact .authentication
    | exact .authenticated
    | exact .connection
    | apply SshSpec.PhaseStep.rekey; simp
    | apply SshSpec.PhaseStep.ignore <;> decide
    | apply SshSpec.PhaseStep.disconnect; decide

theorem transition_total (resume : fictionet_engines.ssh.state.State) (s : fictionet_engines.ssh.state.State) (m : fictionet_engines.ssh.state.Message) :
    ∃ result, fictionet_engines.ssh.state.transition s m resume = ok result := by
  cases s <;> cases m <;> cases resume <;> simp [fictionet_engines.ssh.state.transition]

theorem closed_has_no_transition (resume : fictionet_engines.ssh.state.State) (m : fictionet_engines.ssh.state.Message) :
    fictionet_engines.ssh.state.transition .Closed m resume = ok none := by
  simp [fictionet_engines.ssh.state.transition]

theorem connection_requires_connection (resume : fictionet_engines.ssh.state.State)
    (s next : fictionet_engines.ssh.state.State)
    (h : fictionet_engines.ssh.state.transition s .Connection resume = ok (some next)) :
    s = .Connection ∧ next = .Connection := by
  cases s <;> simp_all [fictionet_engines.ssh.state.transition]

theorem authentication_requires_authentication (resume : fictionet_engines.ssh.state.State) (s next : fictionet_engines.ssh.state.State)
    (h : fictionet_engines.ssh.state.transition s .Authenticated resume = ok (some next)) :
    s = .Authentication ∧ next = .Connection := by
  cases s <;> simp_all [fictionet_engines.ssh.state.transition]

theorem increase_total (window bytes : U32) :
    ∃ result, fictionet_engines.ssh.state.increase window bytes = ok result := by
  exact ⟨_, rfl⟩

theorem decrease_total (window bytes packet : U32) :
    ∃ result, fictionet_engines.ssh.state.decrease window bytes packet = ok result := by
  unfold fictionet_engines.ssh.state.decrease
  split <;> exact ⟨_, rfl⟩

theorem increase_exact (window bytes result : U32)
    (h : fictionet_engines.ssh.state.increase window bytes = ok (some result)) :
    result.val = window.val + bytes.val := by
  simp only [fictionet_engines.ssh.state.increase, Result.ok.injEq] at h
  have spec := U32.checked_add_bv_spec window bytes
  simp only [h] at spec
  exact spec.2.1

theorem increase_rejects_overflow (window bytes : U32)
    (h : SshSpec.limit < window.val + bytes.val) :
    fictionet_engines.ssh.state.increase window bytes = ok none := by
  simp only [fictionet_engines.ssh.state.increase]
  have spec := U32.checked_add_bv_spec window bytes
  cases he : U32.checked_add window bytes with
  | none => rfl
  | some value =>
    simp only [he] at spec
    simp [SshSpec.limit] at h
    scalar_tac

theorem decrease_exact (window bytes packet result : U32)
    (h : fictionet_engines.ssh.state.decrease window bytes packet = ok (some result)) :
    bytes.val ≤ packet.val ∧ result.val + bytes.val = window.val := by
  unfold fictionet_engines.ssh.state.decrease at h
  split at h
  · simp_all
  · have spec := U32.checked_sub_bv_spec window bytes
    simp only [Result.ok.injEq] at h
    simp only [h] at spec
    scalar_tac

theorem channel_preserves_bounds (packet : Nat) (before after : SshSpec.Channel)
    (input : SshSpec.ChannelMessage) (h : SshSpec.Bounded before)
    (step : SshSpec.ChannelStep packet before input (some after)) :
    SshSpec.Bounded after := by
  cases step <;> simp_all [SshSpec.Bounded] <;> omega

theorem wrapping_control_violates_credit :
    (SshSpec.limit + 1) % (2 ^ 32) ≠ SshSpec.limit + 1 := by
  norm_num [SshSpec.limit]


theorem names_are_total (next : U64) :
    ∃ result, fictionet_engines.ssh.state.name next = ok result := by
  cases hc : U64.checked_add next 1#u64 <;> simp [fictionet_engines.ssh.state.name, lift, hc]

theorem names_advance (next id after : U64)
    (h : fictionet_engines.ssh.state.name next = ok (some (id, after))) :
    id = next ∧ after.val = next.val + 1 := by
  have spec := U64.checked_add_bv_spec next 1#u64
  simp only [fictionet_engines.ssh.state.name, lift, bind_ok] at h
  cases hc : U64.checked_add next 1#u64 with
  | none => simp [hc] at h
  | some value =>
    simp [hc] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [hc] at spec
    constructor
    · rfl
    · scalar_tac

theorem names_never_wrap (next : U64) (h : next.val = 2^64-1) :
    fictionet_engines.ssh.state.name next = ok none := by
  have spec := U64.checked_add_bv_spec next 1#u64
  simp only [fictionet_engines.ssh.state.name, lift, bind_ok]
  cases hc : U64.checked_add next 1#u64 with
  | none => rfl
  | some value =>
    simp only [hc] at spec
    scalar_tac

theorem grant_total (window buffered credit capacity : U32) :
    ∃ result, fictionet_engines.ssh.state.grant window buffered credit capacity = ok result := by
  cases hr : U32.checked_sub capacity buffered with
  | none => simp [fictionet_engines.ssh.state.grant, lift, hr]
  | some room =>
    by_cases hc : window.val < room.val <;> simp [fictionet_engines.ssh.state.grant, lift, hr, hc]

theorem grant_exact (window buffered credit capacity more : U32)
    (h : fictionet_engines.ssh.state.grant window buffered credit capacity = ok (some more)) :
    credit.val + more.val = min window.val (capacity.val - buffered.val) ∧
    credit.val + more.val ≤ window.val ∧
    buffered.val + credit.val + more.val ≤ capacity.val := by
  have roomSpec := U32.checked_sub_bv_spec capacity buffered
  cases hr : U32.checked_sub capacity buffered with
  | none => simp [fictionet_engines.ssh.state.grant, lift, hr] at h
  | some room =>
    simp only [hr] at roomSpec
    by_cases hc : window.val < room.val
    · have spec := U32.checked_sub_bv_spec window credit
      simp [fictionet_engines.ssh.state.grant, lift, hr, hc] at h
      simp only [h] at spec
      scalar_tac
    · have spec := U32.checked_sub_bv_spec room credit
      simp [fictionet_engines.ssh.state.grant, lift, hr, hc] at h
      simp only [h] at spec
      scalar_tac

theorem grant_succeeds (window buffered credit capacity : U32)
    (hb : buffered.val + credit.val ≤ capacity.val)
    (hw : credit.val ≤ window.val) :
    ∃ more, fictionet_engines.ssh.state.grant window buffered credit capacity = ok (some more) := by
  have roomSpec := U32.checked_sub_bv_spec capacity buffered
  cases hr : U32.checked_sub capacity buffered with
  | none =>
    simp only [hr] at roomSpec
    omega
  | some room =>
    simp only [hr] at roomSpec
    by_cases hc : window.val < room.val
    · have spec := U32.checked_sub_bv_spec window credit
      cases hs : U32.checked_sub window credit with
      | none => simp only [hs] at spec; omega
      | some more => exact ⟨more, by simp [fictionet_engines.ssh.state.grant, lift, hr, hc, hs]⟩
    · have spec := U32.checked_sub_bv_spec room credit
      cases hs : U32.checked_sub room credit with
      | none => simp only [hs] at spec; omega
      | some more => exact ⟨more, by simp [fictionet_engines.ssh.state.grant, lift, hr, hc, hs]⟩

theorem channel_preserves_credit (packet : Nat) (before after : SshSpec.Channel)
    (input : SshSpec.ChannelMessage) (h : SshSpec.Credit before)
    (step : SshSpec.ChannelStep packet before input (some after)) :
    SshSpec.Credit after := by
  cases step <;> simp_all [SshSpec.Credit] <;> omega

theorem delivered_data_requires_read_credit (packet : Nat) (before after : SshSpec.Channel)
    (bytes : Nat)
    (step : SshSpec.ChannelStep packet before (.delivered bytes) (some after)) :
    bytes ≤ before.readCredit ∧ bytes ≤ before.buffered ∧
    after.readCredit + bytes = before.readCredit := by
  cases step <;> simp_all

theorem a_decision_has_only_one_answer (password : Bool) (now id : Nat) (first second : Bool) (q : SshSpec.Pending) :
    SshSpec.decideQuestion password now id second (SshSpec.decideQuestion password now id first q) =
      SshSpec.decideQuestion password now id first q := by
  unfold SshSpec.decideQuestion
  split <;> simp_all

theorem a_late_answer_does_nothing (password : Bool) (now id : Nat) (accepted : Bool) (q : SshSpec.Pending)
    (h : q.deadline ≤ now) :
    SshSpec.decideQuestion password now id accepted q = q := by
  simp [SshSpec.decideQuestion, show ¬now < q.deadline by omega]

theorem a_dead_name_does_nothing (password : Bool) (now id : Nat) (accepted : Bool) (q : SshSpec.Pending)
    (h : q.id ≠ id) :
    SshSpec.decideQuestion password now id accepted q = q := by
  simp [SshSpec.decideQuestion, h]

theorem a_wrong_answer_kind_does_nothing (password : Bool) (now id : Nat) (accepted : Bool)
    (q : SshSpec.Pending) (h : q.owner.isNone ≠ password) :
    SshSpec.decideQuestion password now id accepted q = q := by
  simp [SshSpec.decideQuestion, h]

theorem decisions_do_not_grow_the_table (password : Bool) (now id : Nat) (accepted : Bool) (pending : List SshSpec.Pending) :
    (SshSpec.answer password now id accepted pending).length = pending.length := by
  simp [SshSpec.answer]

theorem timeouts_do_not_grow_the_table (now : Nat) (pending : List SshSpec.Pending) :
    (SshSpec.expire now pending).length ≤ pending.length := by
  unfold SshSpec.expire
  split
  · simp
  · exact List.length_filter_le _ _

theorem open_uses_a_fresh_name (before after : SshSpec.State) (c old : SshSpec.Channel)
    (step : SshSpec.Open before c after) (member : old ∈ before.channels) :
    old.localId < c.localId ∧ c.localId < after.nextChannel := by
  cases step with
  | session hp ha hr hs hc hw hn hi hl hm he hz hf =>
    have fresh := (hn old member).2
    simp_all


end SshProofs

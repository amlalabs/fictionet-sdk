module
public import FictionetEngines
public import Spec
@[expose] public section

open Aeneas Aeneas.Std Result

namespace SshProofs

theorem extension_signal_has_one_complete_domain (name : String)
    (valid : SshSpec.SignalName name) (extension : name ∉ SshSpec.signalNames) :
    ∃ pre domain : List Char, name.toList = pre ++ '@' :: domain ∧
      '@' ∉ pre ∧ '@' ∉ domain ∧ domain ≠ [] ∧ pre ≠ [] := by
  exact valid.2.2.resolve_left extension

def phase : fictionet_engines.ssh.state.State → SshSpec.Phase
  | .Version => .version
  | .Algorithms => .algorithms
  | .Exchange => .exchange
  | .NewKeys => .newKeys
  | .Service => .service
  | .Authentication => .authentication
  | .Connection => .connection
  | .Closed => .closed

theorem transition_refines (resume : fictionet_engines.ssh.state.State)
    (s : fictionet_engines.ssh.state.State) (m : fictionet_engines.ssh.state.Message) (next)
    (h : fictionet_engines.ssh.state.transition s m resume = ok (some next)) :
    match m with
    | .Version => phase s = .version ∧ phase next = .algorithms
    | .Algorithms =>
        (phase s = .algorithms ∨ (phase s).Established) ∧ phase next = .exchange
    | .Exchange => phase s = .exchange ∧ phase next = .newKeys
    | .NewKeys =>
        phase s = .newKeys ∧ phase next = phase resume ∧ (phase resume).Established
    | .Service => phase s = .service ∧ phase next = .authentication
    | .Authentication => phase s = .authentication ∧ phase next = .authentication
    | .Authenticated => phase s = .authentication ∧ phase next = .connection
    | .Connection => phase s = .connection ∧ phase next = .connection
    | .Ignore => phase s ≠ .version ∧ phase s ≠ .closed ∧ phase next = phase s
    | .Disconnect => phase s ≠ .closed ∧ phase next = .closed := by
  cases s <;> cases m <;> cases resume <;>
    simp_all [fictionet_engines.ssh.state.transition, phase, SshSpec.Phase.Established]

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
    (h : (SshSpec.modulus - 1) < window.val + bytes.val) :
    fictionet_engines.ssh.state.increase window bytes = ok none := by
  simp only [fictionet_engines.ssh.state.increase]
  have spec := U32.checked_add_bv_spec window bytes
  cases he : U32.checked_add window bytes with
  | none => rfl
  | some value =>
    simp only [he] at spec
    simp [SshSpec.modulus] at h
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

theorem channel_preserves_bounds (before after : SshSpec.Channel)
    (input : SshSpec.ChannelMessage) (outputs deliveries)
    (h : before.send < SshSpec.modulus ∧ before.receive < SshSpec.modulus)
    (step : SshSpec.ChannelStep before input after outputs deliveries) :
    after.send < SshSpec.modulus ∧ after.receive < SshSpec.modulus := by
  cases step <;> simp_all <;> omega

theorem wrapping_control_violates_credit :
    ((SshSpec.modulus - 1) + 1) % (2 ^ 32) ≠ (SshSpec.modulus - 1) + 1 := by
  norm_num [SshSpec.modulus]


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

theorem channel_preserves_credit (before after : SshSpec.Channel)
    (input : SshSpec.ChannelMessage) (outputs deliveries)
    (h : before.credit ≤ before.send ∧ before.queued + before.credit ≤ 4096 ∧
      before.send + before.queued < SshSpec.modulus ∧
      before.receive + SshSpec.bufferedBytes before + before.adjust ≤ 4096)
    (step : SshSpec.ChannelStep before input after outputs deliveries) :
    after.credit ≤ after.send ∧ after.queued + after.credit ≤ 4096 ∧
      after.send + after.queued < SshSpec.modulus ∧
      after.receive + SshSpec.bufferedBytes after + after.adjust ≤ 4096 := by
  cases step <;> simp_all [SshSpec.bufferedBytes, List.map_append, List.sum_append] <;> try omega
  split_ifs <;> simp_all <;> omega

theorem delivered_data_requires_read_credit (before after : SshSpec.Channel)
    (bytes : Nat) (outputs deliveries)
    (step : SshSpec.ChannelStep before (.delivered bytes) after outputs deliveries) :
    bytes ≤ before.readCredit ∧ bytes ≤ SshSpec.bufferedBytes before ∧
      after.readCredit + bytes = before.readCredit := by
  cases step
  simp_all [SshSpec.bufferedBytes]
  omega

theorem a_decision_has_only_one_answer (before middle after : SshSpec.State)
    (kind : SshSpec.Decision) (id port : Nat) (first second : Bool) (o₁ a₁ o₂ a₂)
    (one : SshSpec.Step before (.decision kind id first port) middle o₁ a₁)
    (two : SshSpec.Step middle (.decision kind id second port) after o₂ a₂) :
    after = middle := by
  generalize hi : SshSpec.Input.decision kind id second port = input at two
  cases one <;> cases two <;> simp_all
  case decision.decision =>
    rename_i hp hq hr ha ht ho
    obtain ⟨old, member, equal⟩ := hq
    split_ifs at equal with h
    · have impossible : (some first : Option Bool) = none := by
        simpa [ha] using congrArg SshSpec.Pending.answer equal
      cases impossible
    · exact (h (congrArg SshSpec.Pending.id equal)).elim
  case staleDecision.decision =>
    rename_i q kind₂ accepted₂ port₂ stale hp hq hr ha ht ho
    have bad := stale q hq rfl
    rcases bad with bad | bad | bad | bad
    · exact (bad ho).elim
    · exact (bad hr).elim
    · exact (bad ha).elim
    · omega

theorem a_late_answer_does_nothing (before after : SshSpec.State)
    (kind : SshSpec.Decision) (id port : Nat) (accepted : Bool) (outputs deliveries)
    (late : ∀ q ∈ before.pending, q.id = id → q.deadline ≤ before.now)
    (step : SshSpec.Step before (.decision kind id accepted port) after outputs deliveries) :
    after = before := by
  cases step <;> simp_all
  have bound := late _ (by assumption) rfl
  omega

theorem a_dead_name_does_nothing (before after : SshSpec.State)
    (kind : SshSpec.Decision) (id port : Nat) (accepted : Bool) (outputs deliveries)
    (dead : ∀ q ∈ before.pending, q.id ≠ id)
    (step : SshSpec.Step before (.decision kind id accepted port) after outputs deliveries) :
    after = before := by
  cases step <;> simp_all
  have impossible := dead _ (by assumption)
  exact (impossible rfl).elim

theorem a_wrong_answer_kind_does_nothing (before after : SshSpec.State)
    (kind : SshSpec.Decision) (id port : Nat) (accepted : Bool) (outputs deliveries)
    (wrong : ∀ q ∈ before.pending, q.id = id → q.question.decision ≠ kind)
    (step : SshSpec.Step before (.decision kind id accepted port) after outputs deliveries) :
    after = before := by
  cases step <;> simp_all

theorem decisions_do_not_grow_the_table (before after : SshSpec.State)
    (kind : SshSpec.Decision) (id port : Nat) (accepted : Bool) (outputs deliveries)
    (step : SshSpec.Step before (.decision kind id accepted port) after outputs deliveries) :
    after.pending.length = before.pending.length := by
  cases step <;> simp

theorem timeouts_do_not_grow_the_table (now : Nat) (before : SshSpec.State) :
    (SshSpec.tickState before now).pending.length ≤ before.pending.length := by
  unfold SshSpec.tickState
  split
  · simp [SshSpec.terminated]
  · simpa only [List.length_map] using List.length_filter_le
      (fun q => !SshSpec.ownerExpired before.pending now q.owner) before.pending

theorem open_uses_a_fresh_name (before after : SshSpec.State) (c old : SshSpec.Channel)
    (kind : SshSpec.OpenKind) (peer window packet bytes : Nat) (outputs deliveries)
    (valid : SshSpec.Invariant before) (member : old ∈ before.channels)
    (created : c ∈ after.channels) (fresh : c ∉ before.channels)
    (step : SshSpec.Step before (.«open» kind peer window packet bytes) after outputs deliveries) :
    old.localId < c.localId ∧ c.localId < after.nextChannel := by
  cases step <;> simp_all [SshSpec.openedChannel]
  have bound := (valid.2.2.2.2.2.2.1 old member).2
  omega

end SshProofs

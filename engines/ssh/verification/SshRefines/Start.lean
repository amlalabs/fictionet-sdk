import SshRefines.Steps

/-! # The constructor starts in the spec's start state

`new_starts`: `engine.Ssh.new` returns normally for every setting. A built
engine stands for `SshSpec.initial c`; it refuses only settings the spec's
`Config.Valid` rules out (`SettingsValid`), so under a valid configuration
it always builds (`new_builds`). The settings are trusted; `Limits` is their
named machine bound (queue limits small enough to index). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- The numeric part of `SshSpec.Config.Valid`: positive limits, and room
for every reply a close can owe. -/
def SettingsValid (st : engine.Settings) : Prop :=
  0 < st.inbox_limit.val ∧ 0 < st.notice_limit.val ∧ 0 < st.transport_limit.val ∧
    0 < st.output_limit.val ∧ st.request_limit.val < st.ready_limit.val

theorem settingsValid_of_valid {st : engine.Settings} {c : SshSpec.Config} (ag : Agrees st c)
    (valid : c.Valid) : SettingsValid st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, inbox, notice, transport, output, ready⟩ :=
    valid
  rw [ag.inboxLimit] at inbox
  rw [ag.noticeLimit] at notice
  rw [ag.transportLimit] at transport
  rw [ag.outputLimit] at output
  rw [ag.requestLimit, ag.readyLimit] at ready
  exact ⟨inbox, notice, transport, output, by omega⟩

theorem ordered_new_spec (T : Type) (count : Usize) :
    ∃ o, ring.Ordered.new T count = ok o ∧ OrdHolds o [] := by
  obtain ⟨v, hv, hvv⟩ := slots_spec (T := T) count
  refine ⟨{ slots := v, len := 0#usize }, by simp [ring.Ordered.new, hv], rfl, by simp,
    fun k hk => by simp at hk, fun k _ hk => ?_⟩
  simp only at hk ⊢
  rw [hvv] at hk ⊢
  simp [show k < count.val by simpa using hk]

theorem ordWf_of_holds {T : Type} {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) :
    OrdWf o := by
  unfold OrdWf
  rw [orderedList_of_holds h]
  exact h

/-- `new` returns normally. A built engine stands for `SshSpec.initial c`;
`new` refuses exactly the settings that are not valid. -/
theorem new_starts (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (st : engine.Settings) (w : W) (store : A)
    (laws : Laws bi wi m c w) (ag : Agrees st c) (limits : Limits st)
    (accounts : m.accounts store = c.accounts) :
    ∃ r, engine.Ssh.new bi wi ai st w store = ok r ∧
      match r with
      | some s => Rel m c s (SshSpec.initial c) ∧ s.world = w
      | none => ¬ SettingsValid st := by
  by_cases a1 : st.inbox_limit = 0#usize
  · refine ⟨none, by simp [engine.Ssh.new, a1], fun v => ?_⟩
    have := v.1; rw [a1] at this; exact absurd this (by decide)
  by_cases a2 : st.notice_limit = 0#usize
  · refine ⟨none, by simp [engine.Ssh.new, a1, a2], fun v => ?_⟩
    have := v.2.1; rw [a2] at this; exact absurd this (by decide)
  by_cases a3 : st.transport_limit = 0#usize
  · refine ⟨none, by simp [engine.Ssh.new, a1, a2, a3], fun v => ?_⟩
    have := v.2.2.1; rw [a3] at this; exact absurd this (by decide)
  by_cases a4 : st.output_limit = 0#usize
  · refine ⟨none, by simp [engine.Ssh.new, a1, a2, a3, a4], fun v => ?_⟩
    have := v.2.2.2.1; rw [a4] at this; exact absurd this (by decide)
  by_cases a5 : st.request_limit >= st.ready_limit
  · refine ⟨none, by simp [engine.Ssh.new, a1, a2, a3, a4, a5], fun v => ?_⟩
    have := v.2.2.2.2
    have : st.ready_limit.val ≤ st.request_limit.val := by scalar_tac
    omega
  obtain ⟨r, hr, held⟩ := new_spec (types.TransportOutput B N M)
    (core.num.Usize.saturating_add st.output_limit 2#usize)
  obtain ⟨r1, hr1, held1⟩ := new_spec (types.Msg B N) st.ready_limit
  obtain ⟨r2, hr2, held2⟩ := new_spec (types.Msg B N)
    (core.num.Usize.saturating_add st.transport_limit 3#usize)
  obtain ⟨r3, hr3, held3⟩ := new_spec (engine.Inbound B N) st.inbox_limit
  obtain ⟨r4, hr4, held4⟩ := new_spec (types.Notice B)
    (core.num.Usize.saturating_add st.notice_limit 2#usize)
  obtain ⟨o, ho, oheld⟩ := ordered_new_spec (engine.Channel B) st.channel_limit
  obtain ⟨o1, ho1, o1held⟩ := ordered_new_spec (engine.Opening B) st.channel_limit
  obtain ⟨o2, ho2, o2held⟩ := ordered_new_spec (world.Forward B) 0#usize
  obtain ⟨r5, hr5, held5⟩ := new_spec (engine.PendingGlobal B) st.global_limit
  obtain ⟨t, ht, htv⟩ := laws.empty
  let au : engine.Authentication B :=
    { user := t, service := t, completed := alloc.vec.Vec.new types.Method, busy := false,
      continuation := false, accepted := false, failures := 0#u64 }
  let s : engine.Ssh B W A N M :=
    { closed := false, identification_sent := false, send_sequence := 0#u32,
      receive_sequence := 0#u32, unaccounted := none, send_epoch := 0#u64,
      receive_epoch := 0#u64, transmitted := 0#u64, now := 0#u64, key_since := 0#u64,
      random_index := 0#u64, output := r, ready := r1, transport_ready := r2, inbox := r3,
      notices := r4, channels := o, send_material := none, receive_material := none,
      exchange := none, session_id := none, peer_identification := none, service := none,
      auth := au,
      openings := o1, local_forwards := o2, remote_forwards := o2, global_in := r5,
      global_out := r5, settings := st, world := w, accounts := store }
  refine ⟨some s, by simp [engine.Ssh.new, a1, a2, a3, a4, a5, lift, hr, hr1, hr2, hr3, hr4,
    ho, ho1, ho2, hr5, ht, s, au], ?_, rfl⟩
  have wf : Wf s :=
    { output := ringWf_of_holds held.1, ready := ringWf_of_holds held1.1,
      transportReady := ringWf_of_holds held2.1, inbox := ringWf_of_holds held3.1,
      notices := ringWf_of_holds held4.1, globalIn := ringWf_of_holds held5.1,
      globalOut := ringWf_of_holds held5.1, channels := ordWf_of_holds oheld,
      openings := ordWf_of_holds o1held, localForwards := ordWf_of_holds o2held,
      remoteForwards := ordWf_of_holds o2held,
      channelRings := fun ch hch => by
        simp [s, orderedList_of_holds oheld] at hch }
  refine ⟨wf, ag, limits, Relation.ReflTransGen.refl, ?_⟩
  have rin : requestsIn m (orderedList s.channels) = fun _ => [] := by
    funext id; simp [requestsIn, s, orderedList_of_holds oheld]
  have rout : requestsOut m (orderedList s.channels) = fun _ => [] := by
    funext id; simp [requestsOut, s, orderedList_of_holds oheld]
  simp only [view, rin, rout]
  simp [s, au, SshSpec.initial, ringList_of_holds held.1, ringList_of_holds held1.1,
    ringList_of_holds held2.1, ringList_of_holds held3.1, ringList_of_holds held4.1,
    ringList_of_holds held5.1, orderedList_of_holds oheld, orderedList_of_holds o1held,
    orderedList_of_holds o2held, authentication, htv, accounts, u32]

/-- Under a valid configuration the constructor always builds. -/
theorem new_builds (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid) (st : engine.Settings) (w : W)
    (store : A) (laws : Laws bi wi m c w) (ag : Agrees st c) (limits : Limits st)
    (accounts : m.accounts store = c.accounts) :
    ∃ s, engine.Ssh.new bi wi ai st w store = ok (some s) ∧
      Rel m c s (SshSpec.initial c) ∧ s.world = w := by
  obtain ⟨r, hr, hm⟩ := new_starts bi wi ai m c st w store laws ag limits accounts
  cases r with
  | none => exact absurd (settingsValid_of_valid ag valid) hm
  | some s => exact ⟨s, hr, hm⟩

end SshRefines

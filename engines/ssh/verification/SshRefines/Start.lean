import SshRefines.Steps

/-! # The constructor starts in the spec's start state

`new_starts`: `engine.Ssh.new` returns normally for every setting, and
builds exactly when `SettingsValid` holds: the numeric part of the spec's
`Config.Valid`, whose `Config.TableBounds` is `Limits`, the bound that every
table limit is at most `engine.LIMIT_MAX`, so each table `new` allocates can
be laid out. A built engine stands for `SshSpec.initial c`. Under every
valid configuration it builds (`new_builds`); the spec and the engine accept
the same configurations. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- The settings `new` accepts: the numeric part of `SshSpec.Config.Valid`
(positive limits, and room for every reply a close can owe) and the
machine bound `Limits`. -/
def SettingsValid (st : engine.Settings) : Prop :=
  0 < st.inbox_limit.val ∧ 0 < st.notice_limit.val ∧ 0 < st.transport_limit.val ∧
    0 < st.output_limit.val ∧ st.request_limit.val < st.ready_limit.val ∧
    0 < st.channel_limit.val ∧ 0 < st.buffer_limit.val ∧ Limits st

/-- The spec's table bounds (`Config.TableBounds`, part of `Config.Valid`)
are the engine's `Limits`. -/
theorem limits_of_valid {st : engine.Settings} {c : SshSpec.Config} (ag : Agrees st c)
    (valid : c.Valid) : Limits st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds, _⟩ := valid
  obtain ⟨inbox, notice, transport, output, ready, global, request, channel, buffer⟩ := bounds
  exact ⟨by rw [← ag.inboxLimit]; exact inbox, by rw [← ag.noticeLimit]; exact notice,
    by rw [← ag.transportLimit]; exact transport, by rw [← ag.outputLimit]; exact output,
    by rw [← ag.readyLimit]; exact ready, by rw [← ag.globalLimit]; exact global,
    by rw [← ag.requestLimit]; exact request, by rw [← ag.channelLimit]; exact channel,
    by rw [← ag.bufferLimit]; exact buffer⟩

theorem settingsValid_of_valid {st : engine.Settings} {c : SshSpec.Config} (ag : Agrees st c)
    (valid : c.Valid) : SettingsValid st := by
  have limits := limits_of_valid ag valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, inbox, notice, transport, output, ready,
    channel, buffer, _⟩ := valid
  rw [ag.inboxLimit] at inbox
  rw [ag.noticeLimit] at notice
  rw [ag.transportLimit] at transport
  rw [ag.outputLimit] at output
  rw [ag.requestLimit, ag.readyLimit] at ready
  rw [ag.channelLimit] at channel
  rw [ag.bufferLimit] at buffer
  exact ⟨inbox, notice, transport, output, by omega, channel, buffer, limits⟩

/-- `Settings::addressable` is exactly `Limits`. -/
theorem addressable_iff (st : engine.Settings) :
    ∃ b, engine.Settings.addressable st = ok b ∧ (b = true ↔ Limits st) := by
  refine ⟨_, rfl, ?_⟩
  have hl : engine.LIMIT_MAX.val = 1048576 := by simp [engine.LIMIT_MAX]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, hl]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.inbox, h.notices⟩, h.transport⟩, h.output⟩, h.ready⟩, h.global⟩,
      h.request⟩, h.channel⟩, h.buffer⟩

/-- A table limit and the entries reserved past it fit a `usize`. -/
theorem limit_add_fits (x : Usize) (bound : x.val ≤ 1048576) (k : Nat) (small : k ≤ 4) :
    x.val + k ≤ Usize.max := by
  have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  omega

theorem ordered_new_spec (T : Type) (count : Usize) :
    ∃ o, ring.Ordered.new T count = ok o ∧ OrdHolds o [] := by
  obtain ⟨v, hv, hvv⟩ := slots_spec (T := T) count
  refine ⟨{ slots := v, len := 0#usize }, by simp [ring.Ordered.new, hv], rfl, by simp,
    fun k hk => by simp at hk, fun k _ hk => ?_⟩
  simp only at hk ⊢
  rw [hvv] at hk ⊢
  simp [show k < count.val by simpa using hk]

theorem slab_new_loop_spec (count : Usize) :
    ∀ (n : Nat) (order : alloc.vec.Vec Usize) (made : Usize),
      order.val = List.replicate made.val 0#usize → made.val ≤ count.val →
      count.val - made.val = n →
      ∃ v, ring.Slab.new_loop count order made = ok v ∧
        v.val = List.replicate count.val 0#usize := by
  intro n
  induction n with
  | zero =>
    intro order made ho hle hn
    have heq : made.val = count.val := by omega
    refine ⟨order, ?_, by rw [ho, heq]⟩
    rw [ring.Slab.new_loop]
    have : ¬ made < count := by scalar_tac
    simp [this]
  | succ n ih =>
    intro order made ho hle hn
    have hlt : made < count := by scalar_tac
    have hlen : order.val.length < Usize.max := by
      rw [ho, List.length_replicate]; scalar_tac
    obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec order 0#usize hlen)
    obtain ⟨m1, hm1, hm1v⟩ := ok_of_spec (Usize.add_spec (x := made) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hm1v
    obtain ⟨v, hv, hvv⟩ := ih v1 m1 (by rw [hv1v, ho, hm1v, List.replicate_succ']) (by omega)
      (by omega)
    refine ⟨v, ?_, hvv⟩
    rw [ring.Slab.new_loop]
    simp only [hlt, ↓reduceIte, hv1, hm1, bind_ok]
    exact hv

theorem slab_new_spec (T : Type) (count : Usize) :
    ∃ o, ring.Slab.new T count = ok o ∧ SlabHolds o [] [] ∧
      o.slots.val.length = count.val := by
  obtain ⟨order, ho, hov⟩ := slab_new_loop_spec count count.val (alloc.vec.Vec.with_capacity Usize count) 0#usize
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) (by scalar_tac) (by scalar_tac)
  obtain ⟨v, hv, hvv⟩ := slots_spec (T := T) count
  refine ⟨{ slots := v, order := order, len := 0#usize }, by simp [ring.Slab.new, ho, hv], ?_,
    by simp [hvv]⟩
  refine ⟨rfl, rfl, by simp, by simp [hov, hvv], List.nodup_nil, fun k hk => by simp at hk,
    fun key hk _ => ?_⟩
  simp only at hk ⊢
  rw [hvv] at hk ⊢
  simp [show key < count.val by simpa using hk]

/-- An empty slab holds nothing at any key. -/
theorem slab_empty {T : Type} {o : ring.Slab T} (h : SlabHolds o [] []) (key : Nat) (x : T)
    (at_key : o.slots.val[key]? = some (some x)) : False := by
  have hlt : key < o.slots.val.length := (List.getElem?_eq_some_iff.mp at_key).1
  rw [h.2.2.2.2.2.2 key hlt (by simp)] at at_key
  cases at_key

theorem ordWf_of_holds {T : Type} {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) :
    OrdWf o := by
  unfold OrdWf
  rw [orderedList_of_holds h]
  exact h

/-- `new` returns normally for every setting. It builds exactly when the
settings are valid, and a built engine stands for `SshSpec.initial c`. -/
theorem new_starts (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (st : engine.Settings) (w : W) (store : A)
    (laws : Laws bi wi ai m c w) (ag : Agrees st c)
    (accounts : m.accounts store = c.accounts) :
    ∃ r, engine.Ssh.new bi wi ai st w store = ok r ∧
      match r with
      | some s => SettingsValid st ∧ Rel m c s (SshSpec.initial c) ∧ s.world = w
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
  by_cases a6 : st.channel_limit = 0#usize
  · refine ⟨none, by simp [engine.Ssh.new, a1, a2, a3, a4, a5, a6], fun v => ?_⟩
    have := v.2.2.2.2.2.1; rw [a6] at this; exact absurd this (by decide)
  by_cases a7 : st.buffer_limit = 0#usize
  · refine ⟨none, by simp [engine.Ssh.new, a1, a2, a3, a4, a5, a6, a7], fun v => ?_⟩
    have := v.2.2.2.2.2.2.1; rw [a7] at this; exact absurd this (by decide)
  obtain ⟨ad, had, hadv⟩ := addressable_iff st
  cases ad with
  | false =>
    refine ⟨none, by simp [engine.Ssh.new, a1, a2, a3, a4, a5, a6, a7, had], fun v => ?_⟩
    exact absurd (hadv.mpr v.2.2.2.2.2.2.2) (by simp)
  | true =>
  have limits : Limits st := hadv.mp rfl
  have sv : SettingsValid st := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, limits⟩
    all_goals first
      | (have : st.request_limit.val < st.ready_limit.val := by scalar_tac); exact this
      | scalar_tac
  obtain ⟨r, hr, held⟩ := new_spec (types.TransportOutput B N M)
    (core.num.Usize.saturating_add st.output_limit 2#usize)
  obtain ⟨r1, hr1, held1⟩ := new_spec (types.Msg B N) st.ready_limit
  obtain ⟨r2, hr2, held2⟩ := new_spec (types.Msg B N)
    (core.num.Usize.saturating_add st.transport_limit 3#usize)
  obtain ⟨r3, hr3, held3⟩ := new_spec (engine.Inbound B N) st.inbox_limit
  obtain ⟨r4, hr4, held4⟩ := new_spec (types.Notice B)
    (core.num.Usize.saturating_add st.notice_limit 2#usize)
  obtain ⟨o, ho, oheld, oslots⟩ := slab_new_spec (engine.Channel B) st.channel_limit
  obtain ⟨o1, ho1, o1held, o1slots⟩ := slab_new_spec (engine.Opening B) st.channel_limit
  obtain ⟨o2, ho2, o2held⟩ := ordered_new_spec (world.Forward B) 0#usize
  obtain ⟨r5, hr5, held5⟩ := new_spec (engine.PendingGlobal B) st.global_limit
  obtain ⟨r6, hr6, held6⟩ := new_spec (engine.Spare B) st.channel_limit
  obtain ⟨t, ht, htv⟩ := laws.empty
  let au : engine.Authentication B :=
    { user := t, service := t, completed := alloc.vec.Vec.new types.Method, busy := false,
      continuation := false, accepted := false, failures := 0#u64 }
  let s : engine.Ssh B W A N M :=
    { closed := false, identification_sent := false, send_sequence := 0#u32,
      receive_sequence := 0#u32, unaccounted := none, send_epoch := 0#u64,
      receive_epoch := 0#u64, transmitted := 0#u64, sent_under_keys := 0#u64,
      receive_keys_at := 0#u32, strict := .Off, ext_info := .NotOffered, now := 0#u64,
      key_since := 0#u64,
      random_index := 0#u64, output := r, ready := r1, transport_ready := r2, inbox := r3,
      notices := r4, channels := o, send_material := none, receive_material := none,
      exchange := none, session_id := none, peer_identification := none, service := none,
      auth := au,
      openings := o1, local_forwards := o2, remote_forwards := o2, global_in := r5,
      global_out := r5, spare := r6, settings := st, world := w, accounts := store }
  refine ⟨some s, by simp [engine.Ssh.new, a1, a2, a3, a4, a5, a6, a7, had, lift,
    hr, hr1, hr2, hr3, hr4,
    ho, ho1, ho2, hr5, hr6, ht, s, au], sv, ?_, rfl⟩
  have wf : Wf s :=
    { output := ringWf_of_holds held.1, ready := ringWf_of_holds held1.1,
      transportReady := ringWf_of_holds held2.1, inbox := ringWf_of_holds held3.1,
      notices := ringWf_of_holds held4.1, globalIn := ringWf_of_holds held5.1,
      globalOut := ringWf_of_holds held5.1, channels := slabWf_of_holds oheld,
      openings := slabWf_of_holds o1held, channelSlots := oslots, openingSlots := o1slots,
      channelKeys := fun key _ h => (slab_empty oheld key _ h).elim,
      openingKeys := fun key _ h => (slab_empty o1held key _ h).elim,
      localForwards := ordWf_of_holds o2held,
      remoteForwards := ordWf_of_holds o2held,
      spare := ringWf_of_holds held6.1, spareSlots := held6.2,
      spares := fun x hx => by simp [s, ringList_of_holds held6.1] at hx,
      channelRings := fun ch hch => by
        simp [s, slabList_of_holds oheld] at hch
      disjoint := fun ch hch => by
        simp [s, slabList_of_holds oheld] at hch
      caps := by
        have sat : ∀ (x y : Usize), x.val + y.val ≤ Usize.max →
            (core.num.Usize.saturating_add x y).val = x.val + y.val := by
          intro x y h
          rw [core.num.Usize.saturating_add_val_eq]
          exact Nat.min_eq_right (by scalar_tac)
        refine ⟨?_, ?_, ?_, held1.2, held3.2, held5.2, held5.2⟩
        · rw [held.2]; exact sat _ _ (by have := limit_add_fits _ limits.output 4 (by omega); simp; omega)
        · rw [held4.2]; exact sat _ _ (by have := limit_add_fits _ limits.notices 4 (by omega); simp; omega)
        · rw [held2.2]; exact sat _ _ (by have := limit_add_fits _ limits.transport 4 (by omega); simp; omega) }
  refine ⟨wf, ag, limits, Relation.ReflTransGen.refl, ?_⟩
  have rin : requestsIn m (slabList s.channels) = fun _ => [] := by
    funext id; simp [requestsIn, s, slabList_of_holds oheld]
  have rout : requestsOut m (slabList s.channels) = fun _ => [] := by
    funext id; simp [requestsOut, s, slabList_of_holds oheld]
  simp only [view, rin, rout]
  simp [s, au, SshSpec.initial, ringList_of_holds held.1, ringList_of_holds held1.1,
    ringList_of_holds held2.1, ringList_of_holds held3.1, ringList_of_holds held4.1,
    ringList_of_holds held5.1, slabList_of_holds oheld, slabList_of_holds o1held,
    orderedList_of_holds o2held, authentication, htv, accounts, u32, View.strict, View.extInfo]

/-- Under a valid configuration the constructor always builds. -/
theorem new_builds (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid) (st : engine.Settings) (w : W)
    (store : A) (laws : Laws bi wi ai m c w) (ag : Agrees st c)
    (accounts : m.accounts store = c.accounts) :
    ∃ s, engine.Ssh.new bi wi ai st w store = ok (some s) ∧
      Rel m c s (SshSpec.initial c) ∧ s.world = w := by
  obtain ⟨r, hr, hm⟩ := new_starts bi wi ai m c st w store laws ag accounts
  cases r with
  | none => exact absurd (settingsValid_of_valid ag valid) hm
  | some s => exact ⟨s, hr, hm.2⟩

end SshRefines

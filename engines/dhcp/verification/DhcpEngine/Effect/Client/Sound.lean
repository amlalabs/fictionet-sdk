import FictionetEngineDhcp.Groups.host_address
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.sound

/-! # `sound`, the one place proofs read it

Form: Run + iff (`SoundRun`, `sound_effect`).

`sound` is the first check `Client::new` makes of a configuration: a known
server, when one is set, is a host address; the identity and the messages
the client sends are sound (`identity_sound`, `sends_fit`); the maximum
message size is at least 576; there is at least one request attempt; the
transaction identifiers are fresh; the collect window is below `LIMIT`; the
requested lease is sound; and the output queue holds at least six.

`sound_effect` states a run as `SoundRun`: the calls it makes and what
they answered. It is the only proof that unfolds `sound`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- A run of `sound`: each check it calls and what it answered, and the
conjunction it returns. `known` is `true` with no known server and the
`host_address` answer for one. -/
inductive SoundRun (config : ClientConfig) (out : Usize) : Bool → Prop
  | run {known b b1 b2 b3 : Bool} {i : U64}
      (known_none : config.known_server = none → known = true)
      (known_some : ∀ s, config.known_server = some s → host_address s = ok known)
      (identity : identity_sound config = ok b)
      (sends : sends_fit config = ok b1)
      (fresh : fresh_identifiers config.transaction_identifiers = ok b2)
      (limit : LIMIT = ok i)
      (lease : lease_request_sound config.requested_lease = ok b3) :
      SoundRun config out
        (((((((((b && known) && b1) && (config.maximum_size >= 576#u16)) &&
          (config.request_attempts != 0#u64)) && b2) && (config.collect_milliseconds <= i)) &&
          (config.nak_backoff_milliseconds_max <= i)) && b3) && (out >= 6#usize))

/-- The effect lemma of `sound`. -/
theorem sound_effect (config : ClientConfig) (out : Usize) (r : Bool) :
    sound config out = ok r ↔ SoundRun config out r := by
  constructor
  · intro h
    unfold sound at h
    obtain ⟨⟨o, known⟩, hk, h⟩ := bind_eq_ok.mp h
    have ho : o = config.known_server ∧ (config.known_server = none → known = true) ∧
        (∀ s, config.known_server = some s → host_address s = ok known) := by
      cases hs : config.known_server with
      | none =>
        rw [hs] at hk
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hk)
        subst e2
        refine ⟨e1.symm, fun _ => rfl, fun s e => ?_⟩
        cases e
      | some s =>
        rw [hs] at hk
        obtain ⟨k1, hk1, hk⟩ := bind_eq_ok.mp hk
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hk)
        subst e2
        refine ⟨e1.symm, fun e => ?_, fun s' e => ?_⟩
        · cases e
        · cases e; exact hk1
    obtain ⟨rfl, hn, hs⟩ := ho
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    exact .run hn hs hb hb1 hb2 hi hb3
  · intro r
    match r with
    | .run (known := known) (b := b) (b1 := b1) (b2 := b2) (b3 := b3) (i := i)
        (known_none := hn) (known_some := hs) (identity := hb) (sends := hb1)
        (fresh := hb2) (limit := hi) (lease := hb3) =>
      unfold sound
      apply bind_eq_ok.mpr
      refine ⟨(config.known_server, known), ?_, ?_⟩
      · split
        · rename_i heq
          rw [hn heq, heq]
        · rename_i s heq
          rw [hs s heq, bind_ok]
      · exact bind_eq_ok.mpr ⟨b, hb, bind_eq_ok.mpr ⟨b1, hb1, bind_eq_ok.mpr ⟨b2, hb2,
          bind_eq_ok.mpr ⟨i, hi, bind_eq_ok.mpr ⟨b3, hb3, rfl⟩⟩⟩⟩⟩

/-- What `sound` answering `true` says: each check it calls answered
`true`, and the bounds it tests hold. -/
structure SoundTrue (config : ClientConfig) (out : Usize) : Prop where
  known : ∀ s, config.known_server = some s → host_address s = ok true
  identity : identity_sound config = ok true
  sends : sends_fit config = ok true
  maximum_size : 576 ≤ config.maximum_size.val
  attempts : config.request_attempts ≠ 0#u64
  fresh : fresh_identifiers config.transaction_identifiers = ok true
  collect : ∃ i, LIMIT = ok i ∧ config.collect_milliseconds.val ≤ i.val
  nak_backoff : ∃ i, LIMIT = ok i ∧ config.nak_backoff_milliseconds_max.val ≤ i.val
  lease : lease_request_sound config.requested_lease = ok true
  out : 6 ≤ out.val

/-- `sound` answers `true` exactly when every part of `SoundTrue` holds. -/
theorem sound_true_iff (config : ClientConfig) (out : Usize) :
    sound config out = ok true ↔ SoundTrue config out := by
  rw [sound_effect]
  constructor
  · suffices ∀ rb, SoundRun config out rb → rb = true → SoundTrue config out from
      fun r => this true r rfl
    intro rb r e
    match r with
    | .run (known := known) (b := b) (b1 := b1) (b2 := b2) (b3 := b3) (i := i)
        (known_none := hn) (known_some := hs) (identity := hb) (sends := hb1)
        (fresh := hb2) (limit := hi) (lease := hb3) =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at e
      obtain ⟨e, eout⟩ := e
      obtain ⟨e, eb3⟩ := e
      obtain ⟨e, enak⟩ := e
      obtain ⟨e, ecol⟩ := e
      obtain ⟨e, eb2⟩ := e
      obtain ⟨e, eatt⟩ := e
      obtain ⟨e, emax⟩ := e
      obtain ⟨e, eb1⟩ := e
      obtain ⟨eb, ek⟩ := e
      subst eb ek eb1 eb2 eb3
      exact { known := hs, identity := hb, sends := hb1,
              maximum_size := (UScalar.le_equiv _ _).1 emax, attempts := eatt, fresh := hb2,
              collect := ⟨i, hi, (UScalar.le_equiv _ _).1 ecol⟩,
              nak_backoff := ⟨i, hi, (UScalar.le_equiv _ _).1 enak⟩,
              lease := hb3, out := (UScalar.le_equiv _ _).1 eout }
  · intro t
    obtain ⟨i, hi, hcol⟩ := t.collect
    obtain ⟨i', hi', hnak⟩ := t.nak_backoff
    have hii : i' = i := ok_inj (hi'.symm.trans hi)
    subst hii
    cases e : config.known_server with
    | none =>
      have := SoundRun.run (out := out) (known := true) (fun _ => rfl)
        (fun s h => by simp [e] at h) t.identity t.sends t.fresh hi t.lease
      convert this using 1
      simp [t.maximum_size, t.attempts, bne_iff_ne, (UScalar.le_equiv _ _).2 hcol,
        (UScalar.le_equiv _ _).2 hnak, t.out]
    | some s =>
      have := SoundRun.run (out := out) (known := true) (fun h => by simp [e] at h)
        t.known t.identity t.sends t.fresh hi t.lease
      convert this using 1
      simp [t.maximum_size, t.attempts, bne_iff_ne, (UScalar.le_equiv _ _).2 hcol,
        (UScalar.le_equiv _ _).2 hnak, t.out]

end DhcpEffect

import IpRustTick
import IpRustDueReports
import IpDeadline
import Machine

/-! # The engine's deadline against the spec's

The translated `Ip::deadline` and `Ip::credit_due` (`src/wake.rs`) against
`IpSpec.Machine.deadline` and `IpSpec.Machine.creditDue` (`IpDeadline.lean`).

The spec's moments are natural numbers; the engine's are values of the
64-bit clock. `clip` keeps a moment the clock can reach and makes any later
one never, and the engine's answer is the spec's, clipped:

- `deadline_spec`: under `Rel`, `Ip::deadline` returns
  `clip (m.deadline cfg)`. The engine reads only the oldest Identification
  and the oldest sent packet (`Rel` holds both in the order taken), walks
  the chain of reassemblies once and the Path MTU rows once.
- `credit_due_spec`: under `Rel`, `Ip::credit_due` returns
  `clip (m.creditDue cfg)`.

A clipped moment is due at exactly the clock values the spec's moment is
(`due_moment`: no 64-bit clock reaches a moment that was clipped away). So:

- `deadline_due`: the engine's deadline has come at `now` exactly when
  `now` is not before the spec's.
- `deadline_exact`: the engine's deadline has come at `now` exactly when the
  spec's tick to `now` writes more than the clock and the error credits
  (`IpSpec.tick_rest_iff`). Two-sided, with no premise beyond `Rel`.
- `credit_due_due`, `credit_due_exact`: the head of the outgoing ICMP queue
  is an ICMPv6 error still short of send credit after a tick to `now`
  exactly when the spec names a credit moment and the engine's has not come
  (`IpSpec.credit_iff`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open Machines (Due)

namespace IpRust

variable {B : Type}

/-! ## Moments of the 64-bit clock -/

/-- A moment the 64-bit clock can reach; any later moment is never. -/
def clip : Option Nat → Option Nat
  | none => none
  | some t => if t < 2 ^ 64 then some t else none

/-- The moment an answer of the engine names. -/
def moment (o : Option U64) : Option Nat := o.map (fun t => t.val)

theorem clip_none : clip none = none := rfl

theorem clip_some (t : Nat) : clip (some t) = if t < 2 ^ 64 then some t else none := rfl

/-- The earlier of two clipped moments is the earlier moment, clipped. -/
theorem clip_sooner (a b : Option Nat) :
    clip (IpSpec.sooner a b) = IpSpec.sooner (clip a) (clip b) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none =>
      rw [IpSpec.sooner_none_right, clip_none, IpSpec.sooner_none_right]
    | some y =>
      simp only [IpSpec.sooner, clip_some]
      by_cases hx : x < 2 ^ 64
      · by_cases hy : y < 2 ^ 64
        · have hm : min x y < 2 ^ 64 := by omega
          simp only [hx, hy, hm, ↓reduceIte]
        · have hm : min x y < 2 ^ 64 := by omega
          have e : min x y = x := by omega
          simp only [hx, hy, ↓reduceIte, e]
      · by_cases hy : y < 2 ^ 64
        · have hm : min x y < 2 ^ 64 := by omega
          have e : min x y = y := by omega
          simp only [hx, hy, ↓reduceIte, e]
        · have hm : ¬ min x y < 2 ^ 64 := by omega
          simp only [hx, hy, hm, ↓reduceIte]

/-- **A clipped moment has come at exactly the 64-bit clock values the
moment itself has.** No clock value reaches a moment that was clipped away. -/
theorem due_moment (r : Option U64) (d : Option Nat) (h : moment r = clip d) (now : U64) :
    Due r now ↔ ¬ IpSpec.Before d now.val := by
  have nb : now.val < 2 ^ 64 := by scalar_tac
  rw [IpSpec.not_before]
  cases r with
  | none =>
    simp only [Due, false_iff]
    rintro ⟨t, rfl, le⟩
    have fit : t < 2 ^ 64 := by omega
    rw [clip_some, ite_yes fit] at h
    cases h
  | some u =>
    cases d with
    | none => cases h
    | some t =>
      rw [clip_some] at h
      by_cases fit : t < 2 ^ 64
      · rw [ite_yes fit] at h
        have e : u.val = t := Option.some.inj h
        simp only [Due]
        constructor
        · intro le
          exact ⟨t, rfl, by have := (UScalar.le_equiv _ _).mp le; omega⟩
        · rintro ⟨t', e', le⟩
          cases e'
          exact (UScalar.le_equiv _ _).mpr (by omega)
      · rw [ite_no fit] at h
        cases h

/-- `Time::earliest` is the spec's `sooner`. -/
theorem sooner_spec (a b : Option U64) :
    ∃ r, fictionet_core.Time.earliest a b = ok r ∧ moment r = IpSpec.sooner (moment a) (moment b) := by
  unfold fictionet_core.Time.earliest
  cases a with
  | none => exact ⟨b, rfl, rfl⟩
  | some x =>
    cases b with
    | none => exact ⟨some x, rfl, rfl⟩
    | some y =>
      by_cases le : x <= y
      · have lev := (UScalar.le_equiv _ _).mp le
        refine ⟨some x, by simp only [le, ↓reduceIte], ?_⟩
        simp only [moment, Option.map_some, IpSpec.sooner, Option.some.injEq]
        omega
      · have gt : y.val < x.val :=
          Nat.lt_of_not_le (fun h => le ((UScalar.le_equiv _ _).mpr h))
        refine ⟨some y, by simp only [le, ↓reduceIte], ?_⟩
        simp only [moment, Option.map_some, IpSpec.sooner, Option.some.injEq]
        omega

/-- `after` is the sum, clipped: it adds only when the sum fits. -/
theorem after_spec (t life : U64) :
    ∃ r, wake.after t life = ok r ∧ moment r = clip (some (t.val + life.val)) := by
  unfold wake.after
  have maxv : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  have tb : t.val < 2 ^ 64 := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.sub_spec (x := core.num.U64.MAX) (y := t)
    (by omega))
  have iv : i.val = 2 ^ 64 - 1 - t.val := by rw [hiv.1, maxv]
  rw [hi, bind_ok]
  by_cases g : life > i
  · have gv := (UScalar.lt_equiv _ _).mp g
    refine ⟨none, by simp only [g, ↓reduceIte], ?_⟩
    have big : ¬ t.val + life.val < 2 ^ 64 := by omega
    rw [clip_some, ite_no big]
    rfl
  · have le : life.val ≤ i.val := Nat.le_of_not_lt (fun h => g ((UScalar.lt_equiv _ _).mpr h))
    have fit : t.val + life.val < 2 ^ 64 := by omega
    obtain ⟨r, hr, hrv⟩ := add_ok t life fit
    refine ⟨some r, by simp only [g, ↓reduceIte, hr, bind_ok], ?_⟩
    rw [clip_some, ite_yes fit, ← hrv]
    rfl

/-- `latest` is the largest of three. -/
theorem latest_spec (a b c : U64) :
    ∃ r, wake.latest a b c = ok r ∧ r.val = max a.val (max b.val c.val) := by
  unfold wake.latest
  have h1 := UScalar.lt_equiv b a
  have h2 := UScalar.lt_equiv c a
  have h3 := UScalar.lt_equiv c b
  by_cases ab : a > b
  · have x1 := h1.mp ab
    by_cases ac : a > c
    · exact ⟨a, by simp only [ab, ac, ↓reduceIte, bind_ok], by have := h2.mp ac; omega⟩
    · have := Nat.le_of_not_lt (fun h => ac (h2.mpr h))
      exact ⟨c, by simp only [ab, ac, ↓reduceIte, bind_ok], by omega⟩
  · have x1 := Nat.le_of_not_lt (fun h => ab (h1.mpr h))
    by_cases bc : b > c
    · exact ⟨b, by simp only [ab, bc, ↓reduceIte, bind_ok], by have := h3.mp bc; omega⟩
    · have := Nat.le_of_not_lt (fun h => bc (h3.mpr h))
      exact ⟨c, by simp only [ab, bc, ↓reduceIte, bind_ok], by omega⟩

/-! ## The oldest Identification and the oldest sent packet -/

/-- `recent_due`: the ring holds the Identifications in the order taken, so
the first is the first released, and its release time is the least. -/
theorem recent_due_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List engine.Recent} (h : DequeProofs.Holds s.recent xs)
    (sorted : xs.Pairwise (fun a b => a.at.val ≤ b.at.val)) :
    ∃ r, wake.Ip.recent_due inst s = ok r ∧
      moment r = clip (IpSpec.least
        ((xs.map (recentRow (conf s.config Q S F H).mdl)).map Prod.snd)) := by
  unfold wake.Ip.recent_due
  cases xs with
  | nil =>
    have g : fictionet_core.deque.Deque.get s.recent 0#usize = ok none := by
      rw [DequeProofs.get_spec _ _ h]; rfl
    exact ⟨none, by simp only [g, bind_ok], rfl⟩
  | cons x rest =>
    have g : fictionet_core.deque.Deque.get s.recent 0#usize = ok (some x) := by
      rw [DequeProofs.get_spec _ _ h]; rfl
    obtain ⟨L, hL, hLv⟩ := recent_life_spec s.config Q S F H
    obtain ⟨r, hr, hrv⟩ := after_spec x.at L
    have first : IpSpec.least
        (((x :: rest).map (recentRow (conf s.config Q S F H).mdl)).map Prod.snd) =
        some (x.at.val + (conf s.config Q S F H).mdl) := by
      simp only [List.map_cons]
      exact IpSpec.least_sorted (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        have := (List.pairwise_cons.mp sorted).1 e he
        show x.at.val + (conf s.config Q S F H).mdl ≤ e.at.val + (conf s.config Q S F H).mdl
        omega)
    exact ⟨r, by simp only [g, bind_ok, hL, hr], by rw [hrv, first, hLv]⟩

/-- `sent_due`: the same for the sent packets, kept two MDLs. -/
theorem sent_due_spec (bytes : B → List U8) {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) {xs : List (engine.Sent B)}
    (h : DequeProofs.Holds s.sent xs) (sorted : xs.Pairwise (fun a b => a.at.val ≤ b.at.val)) :
    ∃ r, wake.Ip.sent_due inst s = ok r ∧
      moment r = clip (IpSpec.least
        ((xs.map (sentRow bytes (2 * (conf s.config Q S F H).mdl))).map
          IpSpec.SentPacket.expires)) := by
  unfold wake.Ip.sent_due
  cases xs with
  | nil =>
    have g : fictionet_core.deque.Deque.get s.sent 0#usize = ok none := by
      rw [DequeProofs.get_spec _ _ h]; rfl
    exact ⟨none, by simp only [g, bind_ok], rfl⟩
  | cons x rest =>
    have g : fictionet_core.deque.Deque.get s.sent 0#usize = ok (some x) := by
      rw [DequeProofs.get_spec _ _ h]; rfl
    obtain ⟨L, hL, hLv⟩ := sent_life_spec s.config Q S F H
    obtain ⟨r, hr, hrv⟩ := after_spec x.at L
    have first : IpSpec.least
        (((x :: rest).map (sentRow bytes (2 * (conf s.config Q S F H).mdl))).map
          IpSpec.SentPacket.expires) =
        some (x.at.val + 2 * (conf s.config Q S F H).mdl) := by
      simp only [List.map_cons]
      exact IpSpec.least_sorted (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        have := (List.pairwise_cons.mp sorted).1 e he
        show x.at.val + 2 * (conf s.config Q S F H).mdl ≤
          e.at.val + 2 * (conf s.config Q S F H).mdl
        omega)
    exact ⟨r, by simp only [g, bind_ok, hL, hr], by rw [hrv, first, hLv]⟩

/-! ## The reassemblies -/

/-- `slot_ends`: the moment a reassembly times out (`IpSpec.due`'s
`first + timeout`), clipped. -/
theorem slot_ends_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (r : engine.Reassembly B) :
    ∃ o, wake.Ip.slot_ends inst s r = ok o ∧
      moment o = clip (some
        (r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key))) := by
  unfold wake.Ip.slot_ends
  have t4 : s.config.timeout4.val < 2 ^ 32 := by scalar_tac
  have cv : (UScalar.cast .U64 s.config.timeout4).val = s.config.timeout4.val := by
    simp [UScalar.cast_val_eq]; omega
  cases hk : r.key with
  | V4 a b c d =>
    obtain ⟨o, ho, hov⟩ := after_spec r.first (UScalar.cast .U64 s.config.timeout4)
    refine ⟨o, by simp only [bind_ok, ho], ?_⟩
    rw [hov, cv]
    rfl
  | V6 a b c =>
    obtain ⟨o, ho, hov⟩ := after_spec r.first 60000#u64
    refine ⟨o, by simp only [bind_ok, ho], ?_⟩
    rw [hov]
    rfl

section Slots

variable (bytes : B → List U8)

/-- `slots_due`'s loop from chain position `k` on: the earlier of what it
has and the least timeout of the reassemblies from `k` on. -/
theorem slots_due_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (xs : List (engine.Reassembly B)) (holds : ChainHolds s.slots s.slot_chain xs) :
    ∀ j (k row : Usize) (first : Option U64),
      k.val + j = xs.length →
      (k.val < xs.length → (rowsOf s.slots s.slot_chain)[k.val]? = some row.val) →
      ∃ r, wake.Ip.slots_due_loop inst s first row k = ok r ∧
        moment r = IpSpec.sooner (moment first)
          (clip (IpSpec.least ((xs.drop k.val).map (fun r : engine.Reassembly B =>
            r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key)))))
  | 0, k, row, first, hk, _ => by
    rw [wake.Ip.slots_due_loop]
    have len : s.slot_chain.len.val = xs.length := holds.length
    have nk : ¬ k < s.slot_chain.len := fun h => by
      have := (UScalar.lt_equiv _ _).mp h; omega
    have dx : xs.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨first, by simp only [wake.Ip.slot_count, bind_ok, nk, ↓reduceIte], ?_⟩
    rw [dx, List.map_nil, IpSpec.least, clip_none, IpSpec.sooner_none_right]
  | j + 1, k, row, first, hk, hrow => by
    have len : s.slot_chain.len.val = xs.length := holds.length
    have kx : k.val < xs.length := by omega
    have hr := hrow kx
    have dx : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons kx
    obtain ⟨r', hr', hitem⟩ := holds.items k.val kx
    rw [hr] at hr'
    cases hr'
    have rowS : row.val < S.val := by
      have := rel.slots.1.below row.val (by simp [List.mem_of_getElem? hr])
      have := rel.slots.1.fresh; omega
    obtain ⟨o, ho, hov⟩ := slot_ends_spec inst s xs[k.val]
    have endsAt : wake.Ip.slot_ends_at inst s row = ok o := by
      unfold wake.Ip.slot_ends_at
      rw [links_get_some s.slots row rowS xs[k.val] hitem, bind_ok]
      exact ho
    obtain ⟨f1, hf1, hf1v⟩ := sooner_spec first o
    obtain ⟨nx, hnx, hnxv⟩ := links_next_spec s.slots row rowS
    have hrow' : k.val + 1 < xs.length →
        (rowsOf s.slots s.slot_chain)[k.val + 1]? = some nx.val := by
      intro h; rw [hnxv]; exact chain_succ s.slots s.slot_chain k.val (by omega) row.val hr
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have k1v : k1.val = k.val + 1 := by simpa using hk1v
    have lt : k < s.slot_chain.len := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨r, run, hrv⟩ := slots_due_loop_spec inst s m rel xs holds j k1 nx f1 (by omega)
      (by rw [k1v]; exact hrow')
    rw [wake.Ip.slots_due_loop]
    refine ⟨r, by simp only [wake.Ip.slot_count, wake.Ip.slot_after, bind_ok, lt, ↓reduceIte,
      endsAt, hf1, hnx, hk1, run], ?_⟩
    rw [hrv, hf1v, hov, dx, k1v]
    simp only [List.map_cons, IpSpec.least, clip_sooner, IpSpec.sooner_assoc]

/-- Two lists related item by item map to one list under maps that agree on
related items. -/
theorem forall2_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2) (same : ∀ a b, R a b → f a = g b) :
    l1.map f = l2.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, same _ _ hab, ih]

/-- `slots_due`: the least timeout of the reassemblies held, clipped. -/
theorem slots_due_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r, wake.Ip.slots_due inst s = ok r ∧
      moment r = clip (IpSpec.least (m.slots.map (fun e =>
        e.2.first + IpSpec.timeout (conf s.config Q S F H) e.1))) := by
  obtain ⟨-, xs, holds, -, arranged, -⟩ := rel.slots
  have same : xs.map (fun r : engine.Reassembly B =>
        r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key)) =
      m.slots.map (fun e => e.2.first + IpSpec.timeout (conf s.config Q S F H) e.1) :=
    forall2_map_eq arranged (by
      rintro r e ⟨fs, -, ⟨-, gs, -, -, -, rfl⟩, -⟩
      rfl)
  have z : (0#usize : Usize).val = 0 := rfl
  obtain ⟨r, run, hrv⟩ := slots_due_loop_spec bytes inst s m rel xs holds xs.length 0#usize
    s.slot_chain.head none (by rw [z]; omega) (fun h => by
      rw [z] at h ⊢
      unfold rowsOf
      rw [chainRows_get, ite_yes (by rw [holds.length]; exact h)]
      rfl)
  refine ⟨r, by unfold wake.Ip.slots_due wake.Ip.slot_head; simp only [bind_ok, run], ?_⟩
  rw [hrv, z, List.drop_zero, same]
  rfl

end Slots

/-! ## Path MTU aging -/

/-- From a clock past the base, the rest of the running interval ends at the
next multiple of the interval after the base. -/
theorem next_multiple {n b i : Nat} (past : b < n) (pos : 0 < i) :
    n + (i - (n - b) % i) = b + ((n - b) / i + 1) * i := by
  have split := Nat.div_add_mod (n - b) i
  have small := Nat.mod_lt (n - b) pos
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((n - b) / i) i]
  generalize i * ((n - b) / i) = q at split ⊢
  omega

/-- `ages_at` is the spec's `agingAt` from the engine's clock, clipped. -/
theorem ages_at_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (e : engine.PathMtu) (m : IpSpec.Machine)
    (hm : m.now = s.now.val) :
    ∃ o, wake.Ip.ages_at inst s e = ok o ∧
      moment o = clip (IpSpec.agingAt (conf s.config Q S F H) m (path e)) := by
  unfold wake.Ip.ages_at
  have hc : (conf s.config Q S F H).pmtuAge = s.config.pmtu_age.map (fun x => x.val) := rfl
  cases ha : s.config.pmtu_age with
  | none =>
    have none_ : IpSpec.agingAt (conf s.config Q S F H) m (path e) = none := by
      unfold IpSpec.agingAt
      rw [hc, ha]
      rfl
    exact ⟨none, rfl, by rw [none_]; rfl⟩
  | some age =>
    have cast32 : ∀ x : U32, lift (UScalar.cast .U64 x) = ok (UScalar.cast .U64 x) :=
      fun _ => rfl
    have castv : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := by
      intro x
      have : x.val < 2 ^ 32 := by scalar_tac
      simp [UScalar.cast_val_eq]; omega
    obtain ⟨base, hb, hbv⟩ := latest_spec (e.last_error.getD 0#u64)
      (e.last_increase.getD 0#u64) (e.last_probe.getD 0#u64)
    have hbase : max ((path e).lastError.getD 0) (max ((path e).lastIncrease.getD 0)
        ((path e).lastProbe.getD 0)) = base.val := by
      rw [hbv]; simp only [path]; cases e.last_error <;> cases e.last_increase <;>
        cases e.last_probe <;> simp
    -- The interval: at least 300000, so the remainder is defined.
    obtain ⟨fl, hfl, hflv⟩ : ∃ fl : U64,
        (if (UScalar.cast .U64 s.config.probe_interval) > 300000#u64
          then ok (UScalar.cast .U64 s.config.probe_interval) else ok 300000#u64 : Result U64) =
            ok fl ∧
        fl.val = max s.config.probe_interval.val 300000 := by
      by_cases g : (UScalar.cast .U64 s.config.probe_interval) > 300000#u64
      · have := (UScalar.lt_equiv _ _).mp g; rw [castv] at this
        exact ⟨UScalar.cast .U64 s.config.probe_interval, by simp only [g, ↓reduceIte], by
          rw [castv]; have h3 : (300000#u64 : U64).val = 300000 := rfl; omega⟩
      · have := Nat.le_of_not_lt (fun h => g ((UScalar.lt_equiv _ _).mpr h)); rw [castv] at this
        exact ⟨300000#u64, by simp only [g, ↓reduceIte], by
          have h3 : (300000#u64 : U64).val = 300000 := rfl; omega⟩
    obtain ⟨iv, hiv, hivv⟩ : ∃ iv : U64,
        (if (UScalar.cast .U64 age) > fl then ok (UScalar.cast .U64 age) else ok fl :
          Result U64) = ok iv ∧
        iv.val = max age.val (max s.config.probe_interval.val 300000) := by
      by_cases g : (UScalar.cast .U64 age) > fl
      · have := (UScalar.lt_equiv _ _).mp g; rw [castv] at this
        exact ⟨UScalar.cast .U64 age, by simp only [g, ↓reduceIte], by rw [castv]; omega⟩
      · have := Nat.le_of_not_lt (fun h => g ((UScalar.lt_equiv _ _).mpr h)); rw [castv] at this
        exact ⟨fl, by simp only [g, ↓reduceIte], by omega⟩
    have ne : iv.val ≠ 0 := by omega
    have hint : max age.val (max (conf s.config Q S F H).probeInterval 300000) = iv.val := by
      rw [hivv]; rfl
    -- The spec's moment, in the engine's values.
    have spec : IpSpec.agingAt (conf s.config Q S F H) m (path e) =
        if IpSpec.ages (conf s.config Q S F H) (path e) = true then
          some (base.val + ((s.now.val - base.val) / iv.val + 1) * iv.val)
        else none := by
      unfold IpSpec.agingAt
      simp only [hc, ha, Option.map_some]
      rw [hbase, hint, hm]
    -- Discovery on or off and the first-hop MTU, for the row's family.
    obtain ⟨en, first, h_en, h_first, hages⟩ : ∃ (en : Bool) (first : U32),
        (if isV6 e.destination = true then (ok s.config.discover6 : Result Bool)
          else ok s.config.discover4) = ok en ∧
        (if isV6 e.destination = true then (ok s.config.mtu6 : Result U32)
          else ok s.config.mtu4) = ok first ∧
        IpSpec.ages (conf s.config Q S F H) (path e) =
          (en && decide (e.mtu.val < first.val)) := by
      have hv : (path e).ipv6 = isV6 e.destination := rfl
      unfold IpSpec.ages
      rw [hv]
      cases isV6 e.destination
      · exact ⟨_, _, rfl, rfl, rfl⟩
      · exact ⟨_, _, rfl, rfl, rfl⟩
    simp only [is_v6_spec, cast32, bind_ok, h_en, h_first]
    rw [spec, hages]
    cases en with
    | false =>
      exact ⟨none, by simp only [Bool.false_eq_true, ↓reduceIte], by
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    | true =>
      by_cases big : e.mtu >= first
      · have bv := (UScalar.le_equiv _ _).mp big
        have nd : ¬ e.mtu.val < first.val := by omega
        refine ⟨none, by simp only [big, ↓reduceIte], ?_⟩
        simp only [Bool.true_and, decide_eq_true_eq, nd, ↓reduceIte]
        rfl
      · have nb : e.mtu.val < first.val :=
          Nat.lt_of_not_le (fun h => big ((UScalar.le_equiv _ _).mpr h))
        have sp : ∀ T : Nat, (if (true && decide (e.mtu.val < first.val)) = true then some T
            else (none : Option Nat)) = some T := fun T => by
          simp only [Bool.true_and, decide_eq_true_eq, nb, ↓reduceIte]
        simp only [big, ↓reduceIte, hfl, hiv, bind_ok]
        by_cases g : s.now > base
        · have gv := (UScalar.lt_equiv _ _).mp g
          obtain ⟨i, hi, hi_v⟩ := ok_of_spec (U64.sub_spec (x := s.now) (y := base) (by omega))
          obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (U64.rem_spec i (y := iv) ne)
          have rl : run.val < iv.val := by rw [hrunv]; exact Nat.mod_lt _ (by omega)
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.sub_spec (x := iv) (y := run) (by omega))
          obtain ⟨o, ho, hov⟩ := after_spec s.now i1
          have val : moment o =
              clip (some (base.val + ((s.now.val - base.val) / iv.val + 1) * iv.val)) := by
            rw [hov, hi1v.1, hrunv, hi_v.1, next_multiple gv (by omega)]
          cases hle : e.last_error <;> cases hli : e.last_increase <;>
            cases hlp : e.last_probe <;>
            simp only [hle, hli, hlp, Option.getD_none, Option.getD_some] at hb <;>
            exact ⟨o, by simp only [bind_ok, hb, g, ↓reduceIte, hi, hrun, hi1, ho], by
              rw [val, sp]⟩
        · have le : s.now.val ≤ base.val :=
            Nat.le_of_not_lt (fun h => g ((UScalar.lt_equiv _ _).mpr h))
          obtain ⟨o, ho, hov⟩ := after_spec base iv
          have val : moment o =
              clip (some (base.val + ((s.now.val - base.val) / iv.val + 1) * iv.val)) := by
            rw [hov, Nat.sub_eq_zero_of_le le, Nat.zero_div, Nat.zero_add, Nat.one_mul]
          cases hle : e.last_error <;> cases hli : e.last_increase <;>
            cases hlp : e.last_probe <;>
            simp only [hle, hli, hlp, Option.getD_none, Option.getD_some] at hb <;>
            exact ⟨o, by simp only [bind_ok, hb, g, ↓reduceIte, ho], by rw [val, sp]⟩

/-- `aging_due_at`'s loop from row `j`: the earlier of what it has and the
least aging moment of the rows from `j` on. -/
theorem aging_due_at_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {ys : List engine.PathMtu} (h : RowsHolds s.paths ys)
    (m : IpSpec.Machine) (hm : m.now = s.now.val) :
    ∀ n (j : Usize) (first : Option U64), ys.length - j.val = n → j.val ≤ ys.length →
      ∃ r, wake.Ip.aging_due_at_loop inst s first j = ok r ∧
        moment r = IpSpec.sooner (moment first)
          (clip (IpSpec.least (((ys.drop j.val).map path).filterMap
            (IpSpec.agingAt (conf s.config Q S F H) m))))
  | n, j, first, hn, hj => by
    rw [wake.Ip.aging_due_at_loop]
    have hl := h.1
    by_cases lt : j < s.paths.len
    · have lt' : j.val < ys.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have dropj : ys.drop j.val = ys[j.val] :: ys.drop (j.val + 1) :=
        List.drop_eq_getElem_cons lt'
      have pa := path_at_spec inst s h j lt'
      obtain ⟨o, ho, hov⟩ := ages_at_spec inst s ys[j.val] m hm
      obtain ⟨f1, hf1, hf1v⟩ := sooner_spec first o
      obtain ⟨j2, hj2, hj2v⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize)
        (by scalar_tac))
      simp at hj2v
      obtain ⟨r, run, hrv⟩ := aging_due_at_loop_spec inst s h m hm (n - 1) j2 f1 (by omega)
        (by omega)
      refine ⟨r, ?_, ?_⟩
      · simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
        rw [show engine.Ip.path_at inst s j = ok (true, ys[j.val]) from pa, bind_ok]
        simp [ho, hf1, hj2, run]
      · rw [hrv, hf1v, hov, dropj, hj2v, List.map_cons, List.filterMap_cons]
        cases IpSpec.agingAt (conf s.config Q S F H) m (path ys[j.val]) with
        | none => simp only [clip_none, IpSpec.sooner_none_right]
        | some t => simp only [IpSpec.least, clip_sooner, IpSpec.sooner_assoc]
    · have ge : ys.length ≤ j.val := by
        have : ¬ j.val < s.paths.len.val := fun h' => lt ((UScalar.lt_equiv _ _).mpr h')
        omega
      have nil : ys.drop j.val = [] := List.drop_eq_nil_of_le ge
      refine ⟨first, by simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte], ?_⟩
      rw [nil, List.map_nil, List.filterMap_nil, IpSpec.least, clip_none,
        IpSpec.sooner_none_right]

section Engine

variable (bytes : B → List U8)

/-- `aging_due_at`: the least aging moment of the Path MTU rows, clipped. -/
theorem aging_due_at_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r, wake.Ip.aging_due_at inst s = ok r ∧
      moment r = clip (IpSpec.least
        (m.pathMtu.filterMap (IpSpec.agingAt (conf s.config Q S F H) m))) := by
  obtain ⟨ys, holds, hp⟩ := rel.paths
  have z : (0#usize : Usize).val = 0 := rfl
  obtain ⟨r, run, hrv⟩ := aging_due_at_loop_spec inst s holds m rel.now _ 0#usize none rfl
    (by rw [z]; omega)
  refine ⟨r, run, ?_⟩
  rw [hrv, z, List.drop_zero, hp]
  rfl

/-! ## The deadline -/

/-- **`Ip::deadline` returns the spec's deadline, clipped to the 64-bit
clock.** -/
theorem deadline_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r, wake.Ip.deadline inst s = ok r ∧
      moment r = clip (m.deadline (conf s.config Q S F H)) := by
  obtain ⟨rx, ⟨rh, -⟩, rm, rsorted, -⟩ := rel.recent
  obtain ⟨sx, sh, sm, ssorted, -, -⟩ := rel.sent
  obtain ⟨o, ho, hov⟩ := recent_due_spec inst s rh rsorted
  obtain ⟨o1, ho1, ho1v⟩ := sent_due_spec bytes inst s sh ssorted
  obtain ⟨o2, ho2, ho2v⟩ := slots_due_spec bytes inst s m rel
  obtain ⟨o3, ho3, ho3v⟩ := aging_due_at_spec bytes inst s m rel
  obtain ⟨o4, ho4, ho4v⟩ := sooner_spec o2 o3
  obtain ⟨o5, ho5, ho5v⟩ := sooner_spec o1 o4
  obtain ⟨r, hr, hrv⟩ := sooner_spec o o5
  refine ⟨r, by unfold wake.Ip.deadline; simp only [ho, ho1, ho2, ho3, ho4, ho5, hr, bind_ok],
    ?_⟩
  unfold IpSpec.Machine.deadline
  rw [hrv, ho5v, ho4v, hov, ho1v, ho2v, ho3v, rm, sm, clip_sooner, clip_sooner, clip_sooner]

/-- **The engine's deadline has come at `now` exactly when `now` is not
before the spec's.** -/
theorem deadline_due {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : U64) :
    ∃ r, wake.Ip.deadline inst s = ok r ∧
      (Due r now ↔ ¬ IpSpec.Before (m.deadline (conf s.config Q S F H)) now.val) := by
  obtain ⟨r, hr, hrv⟩ := deadline_spec bytes inst s m rel
  exact ⟨r, hr, due_moment r _ hrv now⟩

/-- **The engine's deadline has come at `now` exactly when the spec's tick
to `now` writes more than the clock and the two error credits.** Before it,
a tick is `rest`; from it on, a tick releases an Identification or a sent
packet, removes a reassembly, or queues a Path MTU aging notice. -/
theorem deadline_exact {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : U64) :
    ∃ r, wake.Ip.deadline inst s = ok r ∧
      (Due r now ↔ m.tick (conf s.config Q S F H) now.val ≠
        m.rest (conf s.config Q S F H) now.val) := by
  obtain ⟨r, hr, due⟩ := deadline_due bytes inst s m rel now
  exact ⟨r, hr, by rw [due, ne_eq, IpSpec.tick_rest_iff]⟩

/-! ## The ICMPv6 error send credit -/

/-- A waiting message is an ICMPv6 error (RFC 4443 2.1: types 0 to 127)
exactly when it goes to an IPv6 address and its type is below 128. -/
theorem error6_outgoing (o : engine.IcmpOutgoing B) :
    (outgoing bytes o).error6 =
      (isV6 o.destination && decide (o.message.kind.val < 128)) := by
  have k : FictionetSpec.Ip.byteAt ([octet o.message.kind, octet o.message.code, 0, 0] ++
      FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data) 0 =
      o.message.kind.val := by
    simp [FictionetSpec.Ip.byteAt, octet_toNat]
  unfold IpRust.outgoing IpRust.message
  cases isV6 o.destination
  · rfl
  · simp only [↓reduceIte, Bool.true_and, IpSpec.icmp6Message, k]
    split
    all_goals (try split)
    all_goals simp_all [IpSpec.IcmpOutgoing.error6]

/-- `credit_due_of`: for an ICMPv6 error with less than a whole error of
send credit, the first moment a tick refills that much, clipped. -/
theorem credit_due_of_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) :
    ∃ r, wake.Ip.credit_due_of inst s o = ok r ∧
      moment r = clip (if (outgoing bytes o).error6 = true ∧ m.errorSendCredit < 1000 then
        some (m.now + (1000 - m.errorSendCredit + (conf s.config Q S F H).errorRate - 1) /
          (conf s.config Q S F H).errorRate)
        else none) := by
  unfold wake.Ip.credit_due_of
  rw [error6_outgoing, rel.errorSendCredit, rel.now]
  simp only [is_v6_spec, bind_ok]
  have e128 : (128#u8 : U8).val = 128 := rfl
  have e1000 : (1000#u64 : U64).val = 1000 := rfl
  have kv : (o.message.kind < 128#u8) ↔ o.message.kind.val < 128 := by
    rw [UScalar.lt_equiv, e128]
  have cast32 : ∀ x : U32, lift (UScalar.cast .U64 x) = ok (UScalar.cast .U64 x) :=
    fun _ => rfl
  have castv : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := by
    intro x
    have : x.val < 2 ^ 32 := by scalar_tac
    simp [UScalar.cast_val_eq]; omega
  by_cases c : (isV6 o.destination && decide (o.message.kind.val < 128)) = true
  · have c' : (isV6 o.destination && decide (o.message.kind < 128#u8)) = true := by
      rw [decide_eq_decide.mpr kv]; exact c
    by_cases full : s.error_send_credit >= 1000#u64
    · have fv := (UScalar.le_equiv _ _).mp full
      refine ⟨none, by simp only [c', ↓reduceIte, full], ?_⟩
      rw [ite_no (fun h => by have := h.2; omega)]
      rfl
    · have low : s.error_send_credit.val < 1000 := by
        have : ¬ (1000#u64 : U64).val ≤ s.error_send_credit.val :=
          fun h => full ((UScalar.le_equiv _ _).mpr h)
        omega
      obtain ⟨gap, hgap, hgapv⟩ := ok_of_spec (U64.sub_spec (x := 1000#u64)
        (y := s.error_send_credit) (by omega))
      have rate0 : (UScalar.cast .U64 s.config.error_rate).val ≠ 0 := by
        rw [castv]; exact Nat.ne_of_gt rel.valid.errorRate
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (UScalar.div_ceil.spec gap
        (UScalar.cast .U64 s.config.error_rate) rate0)
      obtain ⟨r, hr, hrv⟩ := after_spec s.now q
      refine ⟨r, by simp only [c', ↓reduceIte, full, hgap, cast32, bind_ok,
        core.num.U64.div_ceil, hq, hr], ?_⟩
      rw [hrv, hqv, Nat.ceilDiv_eq_add_pred_div, hgapv.1, castv, ite_yes ⟨c, low⟩]
      rfl
  · have c' : ¬ (isV6 o.destination && decide (o.message.kind < 128#u8)) = true := by
      rw [decide_eq_decide.mpr kv]; exact c
    refine ⟨none, by simp only [c', Bool.false_eq_true, ↓reduceIte], ?_⟩
    rw [ite_no (fun h => c h.1)]
    rfl

/-- **`Ip::credit_due` returns the spec's credit moment, clipped to the
64-bit clock.** -/
theorem credit_due_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r, wake.Ip.credit_due inst s = ok r ∧
      moment r = clip (m.creditDue (conf s.config Q S F H)) := by
  obtain ⟨xs, holds, hx, -⟩ := rel.icmp
  unfold wake.Ip.credit_due IpSpec.Machine.creditDue
  rw [hx]
  cases xs with
  | nil =>
    have g : fictionet_core.deque.Deque.get s.icmp 0#usize = ok none := by
      rw [DequeProofs.get_spec _ _ holds]; rfl
    exact ⟨none, by simp only [g, bind_ok], rfl⟩
  | cons x rest =>
    have g : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some x) := by
      rw [DequeProofs.get_spec _ _ holds]; rfl
    obtain ⟨r, hr, hrv⟩ := credit_due_of_spec bytes inst s m rel x
    exact ⟨r, by simp only [g, bind_ok, hr], hrv⟩

/-- **The engine's credit moment has come at `now` exactly when `now` is not
before the spec's.** -/
theorem credit_due_due {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : U64) :
    ∃ r, wake.Ip.credit_due inst s = ok r ∧
      (Due r now ↔ ¬ IpSpec.Before (m.creditDue (conf s.config Q S F H)) now.val) := by
  obtain ⟨r, hr, hrv⟩ := credit_due_spec bytes inst s m rel
  exact ⟨r, hr, due_moment r _ hrv now⟩

/-- **The head of the outgoing ICMP queue is an ICMPv6 error still short of
send credit after a tick to `now` exactly when the spec names a credit
moment and the engine's has not come.** For a clock at or after the
engine's. -/
theorem credit_due_exact {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : U64)
    (later : s.now.val ≤ now.val) :
    ∃ r, wake.Ip.credit_due inst s = ok r ∧
      ((∃ o rest, m.icmpTransmitted = o :: rest ∧ o.error6 = true ∧
          (m.rest (conf s.config Q S F H) now.val).errorSendCredit < 1000) ↔
        (m.creditDue (conf s.config Q S F H)).isSome = true ∧ ¬ Due r now) := by
  obtain ⟨r, hr, due⟩ := credit_due_due bytes inst s m rel now
  have later' : m.now ≤ now.val := by rw [rel.now]; exact later
  refine ⟨r, hr, ?_⟩
  rw [IpSpec.credit_iff rel.valid later', due, Classical.not_not]
  constructor
  · rintro ⟨t, e, lt⟩
    exact ⟨by rw [e]; rfl, by rw [e]; exact IpSpec.before_some.mpr lt⟩
  · rintro ⟨named, before⟩
    cases e : m.creditDue (conf s.config Q S F H) with
    | none => rw [e] at named; cases named
    | some t => exact ⟨t, rfl, before t e⟩

/-! ## The two moments together

What a layer over the engine answers as its wake when nothing was pulled:
the earlier of the deadline and the credit moment (`Machines.earliest`). -/

/-- Two answers that name one moment are one answer. -/
theorem moment_inj {a b : Option U64} (h : moment a = moment b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y => rw [UScalar.eq_of_val_eq (Option.some.inj h)]

/-- `Machines.earliest` is the spec's `sooner`. -/
theorem moment_earliest (a b : Option U64) :
    moment (Machines.earliest a b) = IpSpec.sooner (moment a) (moment b) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      by_cases le : x ≤ y
      · have lev := (UScalar.le_equiv _ _).mp le
        simp only [Machines.earliest, le, ↓reduceIte, moment, Option.map_some, IpSpec.sooner,
          Option.some.injEq]
        omega
      · have gt : y.val < x.val :=
          Nat.lt_of_not_le (fun h => le ((UScalar.le_equiv _ _).mpr h))
        simp only [Machines.earliest, le, ↓reduceIte, moment, Option.map_some, IpSpec.sooner,
          Option.some.injEq]
        omega

/-- **The earlier of the engine's two moments is the earlier of the spec's,
clipped to the 64-bit clock.** -/
theorem wake_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ d c, wake.Ip.deadline inst s = ok d ∧ wake.Ip.credit_due inst s = ok c ∧
      moment (Machines.earliest d c) = clip (IpSpec.sooner
        (m.deadline (conf s.config Q S F H)) (m.creditDue (conf s.config Q S F H))) := by
  obtain ⟨d, hd, hdv⟩ := deadline_spec bytes inst s m rel
  obtain ⟨c, hc, hcv⟩ := credit_due_spec bytes inst s m rel
  exact ⟨d, c, hd, hc, by rw [moment_earliest, hdv, hcv, clip_sooner]⟩

/-- **The earlier of the engine's two moments has come at `now` exactly when
`now` is not before the earlier of the spec's.** -/
theorem wake_due {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : U64) :
    ∃ d c, wake.Ip.deadline inst s = ok d ∧ wake.Ip.credit_due inst s = ok c ∧
      (Due (Machines.earliest d c) now ↔ ¬ IpSpec.Before (IpSpec.sooner
        (m.deadline (conf s.config Q S F H)) (m.creditDue (conf s.config Q S F H))) now.val) := by
  obtain ⟨d, c, hd, hc, hv⟩ := wake_spec bytes inst s m rel
  exact ⟨d, c, hd, hc, due_moment _ _ hv now⟩

end Engine

end IpRust

#print axioms IpRust.deadline_spec
#print axioms IpRust.deadline_due
#print axioms IpRust.deadline_exact
#print axioms IpRust.credit_due_spec
#print axioms IpRust.credit_due_due
#print axioms IpRust.credit_due_exact
#print axioms IpRust.wake_spec
#print axioms IpRust.wake_due

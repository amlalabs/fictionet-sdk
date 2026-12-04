import DhcpEngine.Lemmas.Server.Times
import DhcpEngine.Lemmas.Server.Choice
import DhcpEngine.Effect.Server.Sound
import DhcpEngine.Effect.Values.ValidLoops

section

/-! # The timers the server computes (`receive::server_timers`)

`key_word_ok`: `key_word` returns on every key the server builds.
`server_timers_ok`: `server_timers` returns, and every timer it returns is
one the wire carries as itself (`Wire`) when the pool's configured timers
are: a computed timer is a fraction of the lease, below it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerTimes

namespace DhcpServerComputed

/-- A timer the wire carries as itself, or none. -/
def WireOpt (t : Option Duration) : Prop := ∀ d, t = some d → Wire d

/-- A value a computation returns, passed on. -/
theorem bind_some {α β : Type} (x : Result α) (a : α) (f : α → Result β) (hx : x = ok a) :
    (do let v ← x; f v) = f a := by
  rw [hx, bind_ok]

theorem wireOpt_none : WireOpt none := fun _ h => by cases h

theorem key_word_loop_ok (k : server.Key) (hk : k.length.val ≤ 255) :
    ∀ n (h : U64) (i : Usize), k.length.val - i.val = n → h.val < 4294967291 →
      ∃ r, server.receive.key_word_loop k h i = ok r := by
  intro n
  induction n with
  | zero =>
    intro h i hn _
    rw [server.receive.key_word_loop]
    have : ¬ (i < k.length) := by change ¬ (i.val < k.length.val); omega
    simp only [this, ↓reduceIte]
    exact ⟨h, rfl⟩
  | succ n ih =>
    intro h i hn hh
    rw [server.receive.key_word_loop]
    have hlt : i < k.length := by change i.val < k.length.val; omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec (U64.mul_spec (x := h) (y := 31#u64) (by scalar_tac))
    rw [hm, bind_ok, DhcpEncode.array_idx k.octets i (by simp; omega), bind_ok]
    simp only [lift, bind_ok]
    have hil : i.val < k.octets.val.length := by simp; omega
    have hc : (UScalar.cast .U64 (k.octets.val[i.val]'hil) : U64).val < 256 := by
      rw [UScalar.cast_val_eq]
      have := (k.octets.val[i.val]'hil).hBounds
      simp only [UScalarTy.numBits] at this ⊢
      omega
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (U64.add_spec (x := m) (y := UScalar.cast .U64 (k.octets.val[i.val]'hil)) (by scalar_tac))
    rw [hs, bind_ok]
    obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec
      (U64.rem_spec (x := s) (y := 4294967291#u64) (by simp))
    rw [hq, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
      have := DhcpEncode.usize_max_ge_2_32; scalar_tac))
    rw [hi1, bind_ok]
    exact ih q i1 (by simp only [hi1v]; scalar_tac) (by rw [hqv]; exact Nat.mod_lt _ (by simp))

/-- `key_word` returns. -/
theorem key_word_ok (k : server.Key) (hk : k.length.val ≤ 255) :
    ∃ w, server.receive.key_word k = ok w := by
  unfold server.receive.key_word
  obtain ⟨r, hr⟩ := key_word_loop_ok k hk _ 0#u64 0#usize rfl (by simp)
  rw [hr, bind_ok]
  exact ⟨_, rfl⟩

theorem seven_eighths_spec (n : U32) :
    ∃ r, server.receive.seven_eighths n = ok r ∧ r.val = 7 * n.val / 8 := by
  unfold server.receive.seven_eighths
  have hn := DhcpEngineValues.u32_lt n
  simp only [lift, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (U64.mul_spec (x := 7#u64) (y := UScalar.cast .U64 n)
      (by rw [DhcpEngineValues.cast_u32_u64]; scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U64.div_spec i1 (y := 8#u64) (by simp))
  rw [hi2, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq, hi2v, hi1v, DhcpEngineValues.cast_u32_u64]
  simp only [UScalarTy.numBits]
  have : 7 * n.val / 8 < 2 ^ 32 := by omega
  change 7 * n.val / 8 % 2 ^ 32 = 7 * n.val / 8
  exact Nat.mod_eq_of_lt this

theorem relative_ok (lease : Duration) (t : Option Duration) (num den : U64)
    (hden : 0 < den.val) (hnum : num.val ≤ 8) :
    ∃ r, relative_timer lease t num den = ok r := by
  obtain ⟨r, hr, -⟩ := DhcpEngineValues.relative_timer_spec lease t num den hden (by
    scalar_tac)
  exact ⟨r, hr⟩

theorem timers_ordered_ok (d first second : Duration) :
    ∃ b, server.receive.timers_ordered d first second = ok b := by
  unfold server.receive.timers_ordered
  obtain ⟨a, ha⟩ := relative_ok d (some first) 1#u64 2#u64 (by simp) (by simp)
  obtain ⟨b, hb⟩ := relative_ok d (some second) 7#u64 8#u64 (by simp) (by simp)
  rw [ha, bind_ok, hb, bind_ok, DhcpEngineValues.lt_t_spec, bind_ok]
  split
  · obtain ⟨o, ho, -⟩ := DhcpEngineValues.deadline_spec 0#u64 d (by scalar_tac)
    rw [ho, bind_ok, DhcpEngineValues.lt_t_spec]
    exact ⟨_, rfl⟩
  · exact ⟨false, rfl⟩

/-- Result of `server_timers`: returns two wire-representable `some` timers. -/
structure ServerTimersOk (d : Duration) (t1 t2 : Option Duration) (word : U32) where
  t1' : Option Duration
  t2' : Option Duration
  result : server.receive.server_timers d t1 t2 word = ok (t1', t2')
  t1_wire : WireOpt t1'
  t2_wire : WireOpt t2'
  t1_some : t1'.isSome = true
  t2_some : t2'.isSome = true

/-- `server_timers` returns both timers, each one the wire carries as
itself. -/
theorem server_timers_ok (d : Duration) (t1 t2 : Option Duration) (word : U32)
    (h1 : WireOpt t1) (h2 : WireOpt t2) :
    Nonempty (ServerTimersOk d t1 t2 word) := by
  cases d with
  | Infinity =>
    have hinf : WireOpt (some Duration.Infinity) := fun e he => by cases he; trivial
    obtain ⟨bb, hbb, hbt⟩ : ∃ bb, server.receive.finite_in_order t1 t2 = ok bb ∧
        (bb = true → t1.isSome = true ∧ t2.isSome = true) := by
      unfold server.receive.finite_in_order
      rcases t1 with _ | (x | _) <;> rcases t2 with _ | (y | _) <;> simp
    cases bb with
    | false =>
      exact ⟨{
        t1' := some Duration.Infinity, t2' := some Duration.Infinity
        result := by unfold server.receive.server_timers server.receive.infinite_timers; rw [hbb, bind_ok]; simp
        t1_wire := hinf, t2_wire := hinf, t1_some := rfl, t2_some := rfl
      }⟩
    | true =>
      obtain ⟨h1s, h2s⟩ := hbt rfl
      exact ⟨{
        t1' := t1, t2' := t2
        result := by unfold server.receive.server_timers server.receive.infinite_timers; rw [hbb, bind_ok]; simp
        t1_wire := h1, t2_wire := h2, t1_some := h1s, t2_some := h2s
      }⟩
  | Seconds n =>
    have hn := DhcpEngineValues.u32_lt n
    -- the fuzz, below a sixteenth of the lease
    obtain ⟨fz, hfz, hfzb⟩ : ∃ fz : U32,
        (if n < 16#u32 then ok 0#u32 else do
          let i ← n / 16#u32
          word % i) = ok fz ∧ fz.val ≤ n.val / 16 := by
      by_cases h16 : n < 16#u32
      · simp only [h16, ↓reduceIte]
        exact ⟨0#u32, rfl, by simp⟩
      · simp only [h16, ↓reduceIte]
        have h16' : 16 ≤ n.val := DhcpServerSound.val_le_of_not_lt h16
        obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (U32.div_spec n (y := 16#u32) (by simp))
        have hiv' : i.val = n.val / 16 := by rw [hiv]; rfl
        rw [hi, bind_ok]
        obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (U32.rem_spec (x := word) (y := i) (by
          intro h0; rw [hiv'] at h0; omega))
        refine ⟨r, hr, ?_⟩
        have := Nat.mod_lt word.val (show 0 < i.val by rw [hiv']; omega)
        rw [hrv]
        omega
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (U32.div_spec n (y := 2#u32) (by simp))
    have hiv' : i.val = n.val / 2 := by rw [hiv]; rfl
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U32.add_spec (x := i) (y := fz) (by
      rw [hiv']; scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := seven_eighths_spec n
    obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (U32.add_spec (x := i2) (y := fz) (by
      rw [hi2v]; scalar_tac))
    have hw1 : Wire (.Seconds i1) := by
      show i1.val < 4294967295
      rw [hi1v, hiv']; omega
    have hw3 : Wire (.Seconds i3) := by
      show i3.val < 4294967295
      rw [hi3v, hi2v]; omega
    have hfw : Wire (t1.getD (.Seconds i1)) := by
      cases t1 with
      | none => exact hw1
      | some d => exact h1 d rfl
    have hsw : Wire (t2.getD (.Seconds i3)) := by
      cases t2 with
      | none => exact hw3
      | some d => exact h2 d rfl
    obtain ⟨b, hb⟩ := timers_ordered_ok (.Seconds n) (t1.getD (.Seconds i1)) (t2.getD (.Seconds i3))
    have hrun : server.receive.server_timers (.Seconds n) t1 t2 word =
        ok (if b = true then (some (t1.getD (.Seconds i1)), some (t2.getD (.Seconds i3)))
            else (some (.Seconds i1), some (.Seconds i3))) := by
      unfold server.receive.server_timers
      dsimp only
      rw [hfz, bind_ok, hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok]
      rw [bind_some _ (t1.getD (.Seconds i1)) _ (by cases t1 <;> rfl)]
      rw [bind_some _ (t2.getD (.Seconds i3)) _ (by cases t2 <;> rfl)]
      rw [hb, bind_ok]
      cases b <;> rfl
    cases b with
    | false =>
      exact ⟨{
        t1' := some (.Seconds i1), t2' := some (.Seconds i3)
        result := by simpa using hrun
        t1_wire := fun e he => by cases he; exact hw1
        t2_wire := fun e he => by cases he; exact hw3
        t1_some := rfl, t2_some := rfl
      }⟩
    | true =>
      exact ⟨{
        t1' := some (t1.getD (.Seconds i1)), t2' := some (t2.getD (.Seconds i3))
        result := by simpa using hrun
        t1_wire := fun e he => by cases he; exact hfw
        t2_wire := fun e he => by cases he; exact hsw
        t1_some := rfl, t2_some := rfl
      }⟩

end DhcpServerComputed

end

section

/-! # A timer candidate (`select::timer`, RFC 2131 sections 4.3.1 and 4.4.5)

`timer_spec`: the candidate `select::timer` makes for option 58 or 59 is
`TimerOk` against the value the RFC 2131 section 4.3.1 rules choose
(`wantOf`): a selected value of four octets is the candidate, as the
duration those octets mean; any other selected value gives no candidate;
with none selected, the server's computed timer unless the client
requested the option. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerTimes DhcpServerComputed DhcpServerChoice
  DhcpServerPicks DhcpServerReplyCfg

namespace DhcpServerTimerPick

/-- What a timer candidate is, given the value `w` the rules choose, whether
the client requested the option (`q`), and the server's computed timer. -/
structure TimerOk (w : Option Dhcp.Bytes) (q : Bool) (computed : Option Duration)
    (a : server.select.Timer) : Prop where
  requested : a.requested = q
  wire : WireOpt a.value
  sel : a.selected = true → ∃ d, a.value = some d ∧ w = some (durBytes d)
  unsel : a.selected = false →
    a.value = (if w.isSome = true then none else if q = true then none else computed)
  sel_of : ∀ v, w = some v → v.length = 4 → a.selected = true

/-- The octets of the big-endian word of four octets are those octets. -/
theorem wordBytes_w32 (l : List U8) (hl : l.length = 4) :
    DhcpHostDefaults.wordBytes (UInt32.ofNat (DhcpDecode.w32 l 0)) = octs l := by
  match l, hl with
  | [x0, x1, x2, x3], _ =>
    have b0 := x0.hBounds
    have b1 := x1.hBounds
    have b2 := x2.hBounds
    have b3 := x3.hBounds
    simp only [UScalarTy.numBits] at b0 b1 b2 b3
    have hw : DhcpDecode.w32 [x0, x1, x2, x3] 0 =
        (x0.val * 256 + x1.val) * 65536 + (x2.val * 256 + x3.val) := by
      simp [DhcpDecode.w32, DhcpDecode.w16]
    have hlt : (x0.val * 256 + x1.val) * 65536 + (x2.val * 256 + x3.val) < 2 ^ 32 := by omega
    have hN : (UInt32.ofNat ((x0.val * 256 + x1.val) * 65536 + (x2.val * 256 + x3.val))).toNat =
        (x0.val * 256 + x1.val) * 65536 + (x2.val * 256 + x3.val) := by
      exact UInt32.toNat_ofNat_of_lt' hlt
    rw [hw]
    unfold DhcpHostDefaults.wordBytes
    rw [hN]
    simp only [octs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨(oct_eq_ofNat _ _ ?_).symm, (oct_eq_ofNat _ _ ?_).symm, (oct_eq_ofNat _ _ ?_).symm,
      (oct_eq_ofNat _ _ ?_).symm⟩ <;> omega

/-- `duration_of`: the duration a word means, written back as that word. -/
theorem dur_of_spec (w : U32) :
    ∃ d, duration_of w = ok d ∧ durBytes d = DhcpHostDefaults.wordBytes (ip w) ∧ Wire d := by
  unfold duration_of
  by_cases h : w = 4294967295#u32
  · subst h
    exact ⟨.Infinity, rfl, by decide, trivial⟩
  · simp only [h, ↓reduceIte]
    refine ⟨.Seconds w, rfl, rfl, ?_⟩
    show w.val < 4294967295
    have hw := DhcpEngineValues.u32_lt w
    have hne : w.val ≠ 4294967295 := fun he => h (UScalar.eq_of_val_eq (by rw [he]; rfl))
    omega

/-- `word_of`: four octets give their word, as a duration that writes them back. -/
theorem word_of_spec (s : Slice U8) :
    (s.val.length = 4 → ∃ w, server.select.word_of s = ok (some w) ∧
      ∃ d, duration_of w = ok d ∧ durBytes d = octs s.val ∧ Wire d) ∧
    (s.val.length ≠ 4 → server.select.word_of s = ok none) := by
  unfold server.select.word_of
  have hlen : (Slice.len s = 4#usize) ↔ s.val.length = 4 := by
    constructor
    · intro he
      have := congrArg UScalar.val he
      simpa using this
    · intro he
      apply UScalar.eq_of_val_eq
      simpa using he
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · simp only [hlen.2 h4, ↓reduceIte]
    obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec s 0#usize (by simp; omega)
    rw [hw, bind_ok]
    obtain ⟨d, hd, hdb, hdw⟩ := dur_of_spec w
    refine ⟨w, rfl, d, ⟨hd, ?_, hdw⟩⟩
    rw [hdb, ip, hwv]
    exact wordBytes_w32 s.val h4
  · have : ¬ (Slice.len s = 4#usize) := fun he => h4 (hlen.1 he)
    simp only [this, ↓reduceIte]

/-- `pick_word` reads the octets a pick holds. -/
theorem pick_word_eq (ctx : server.select.Context) (pk : server.select.Pick)
    (hok : PickOk ctx.config pk) (v : List U8) (hv : pickBytes ctx.config ctx.binding pk = some v) :
    ∃ s : Slice U8, s.val = v ∧ server.select.pick_word ctx pk = server.select.word_of s := by
  cases pk with
  | Nothing => simp [pickBytes] at hv
  | Configured sp =>
    obtain ⟨s, hs, hsv⟩ := octets_spec ctx.config.values sp hok
    refine ⟨s, ?_, ?_⟩
    · simp only [pickBytes, Option.some.injEq] at hv
      rw [hsv, ← hv]
    · simp only [server.select.pick_word]
      rw [hs, bind_ok]
  | Stored st ln =>
    have hok' : st.val + ln.val ≤ 308 := hok
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := st) (y := ln) (by
      have := DhcpEncode.usize_max_ge_2_32; omega))
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (Array.index_SliceIndexRangeUsizeSlice.step ctx.binding.octets { start := st, «end» := i }
        (by change st.val ≤ i.val; omega) (by change i.val ≤ (308#usize).val; simp; omega))
    refine ⟨s, ?_, ?_⟩
    · rw [hsv.1]
      simp only [pickBytes, Option.some.injEq] at hv
      rw [← hv, List.slice, hiv]
      simp
    · simp only [server.select.pick_word]
      rw [hi, bind_ok, hs, bind_ok]
  | Default ln b =>
    have hok' : ln.val ≤ 4 := hok
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ln } b.to_slice
        (by change ln.val ≤ b.to_slice.val.length; simp; omega))
    refine ⟨s, ?_, ?_⟩
    · rw [hsv.1]
      simp only [pickBytes, Option.some.injEq] at hv
      rw [← hv]
      simp [List.slice, Array.to_slice]
    · simp only [server.select.pick_word, Array.index_SliceIndexRangeToUsizeSlice]
      rw [hs, bind_ok]

theorem tOk_none (w : Option Dhcp.Bytes) (q : Bool) (computed : Option Duration) (v : List U8)
    (hw : w = some (octs v)) (hl : v.length ≠ 4) :
    TimerOk w q computed { value := none, selected := false, requested := q } where
  requested := rfl
  wire := wireOpt_none
  sel := fun h => by cases h
  unsel := fun _ => by simp [hw]
  sel_of := fun v' hv' hl' => by
    rw [hw, Option.some.injEq] at hv'
    subst hv'
    simp [octs] at hl'
    exact absurd hl' hl

theorem tOk_some (w : Option Dhcp.Bytes) (q : Bool) (computed : Option Duration) (d : Duration)
    (hw : w = some (durBytes d)) (hd : Wire d) :
    TimerOk w q computed { value := some d, selected := true, requested := q } where
  requested := rfl
  wire := fun e he => by cases he; exact hd
  sel := fun _ => ⟨d, rfl, hw⟩
  unsel := fun h => by cases h
  sel_of := fun _ _ _ => rfl

/-- The selected value of a pick other than `Nothing`. -/
theorem picked (ctx : server.select.Context) (pk : server.select.Pick) (hok : PickOk ctx.config pk)
    (w : Option Dhcp.Bytes) (hw : (pickBytes ctx.config ctx.binding pk).map octs = w)
    (hn : pk ≠ .Nothing) (q : Bool) (computed : Option Duration) :
    ∃ a, (do
        let o ← server.select.pick_word ctx pk
        match o with
        | none => ok ({ value := none, selected := false, requested := q } : server.select.Timer)
        | some x => do
          let d ← duration_of x
          ok { value := some d, selected := true, requested := q }) = ok a ∧
      TimerOk w q computed a := by
  obtain ⟨v, hv⟩ : ∃ v, pickBytes ctx.config ctx.binding pk = some v := by
    cases pk with
    | Nothing => exact absurd rfl hn
    | Configured sp => exact ⟨_, rfl⟩
    | Stored st ln => exact ⟨_, rfl⟩
    | Default ln b => exact ⟨_, rfl⟩
  rw [hv, Option.map_some] at hw
  obtain ⟨s, hsv, hs⟩ := pick_word_eq ctx pk hok v hv
  rw [hs]
  obtain ⟨h4, hn4⟩ := word_of_spec s
  by_cases hl : s.val.length = 4
  · obtain ⟨x, hx, d, ⟨hd, hdb, hdw⟩⟩ := h4 hl
    rw [hx, bind_ok]
    simp only [hd, bind_ok]
    exact ⟨_, rfl, tOk_some w q computed d (by rw [← hw, hdb, hsv]) hdw⟩
  · rw [hn4 hl, bind_ok]
    exact ⟨_, rfl, tOk_none w q computed v hw.symm (by rw [← hsv]; exact hl)⟩

/-- `select::timer`: the candidate of timer option `code`. -/
theorem timer_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding) (code : U8)
    (computed : Option Duration) (hc : WireOpt computed) :
    ∃ a, server.select.timer { config := c, pool := p, key := k, request := r, joined := j, binding := prm } code computed = ok a ∧
      TimerOk (wantOf c binding net m (oct code)) (m.requests (oct code)) computed a := by
  unfold server.select.timer
  rw [h.requests code, bind_ok]
  obtain ⟨pk, hpk, hok, hpb⟩ := choice_spec h code
  rw [hpk, bind_ok]
  cases pk with
  | Nothing =>
    have hw : wantOf c binding net m (oct code) = none := by rw [← hpb]; rfl
    cases hq : m.requests (oct code)
    · refine ⟨_, rfl, {
        requested := rfl, wire := hc, sel := (fun h => by cases h),
        unsel := (fun _ => by simp [hw]), sel_of := ?_ }⟩
      intro v hv; rw [hw] at hv; cases hv
    · refine ⟨_, rfl, {
        requested := rfl, wire := wireOpt_none, sel := (fun h => by cases h),
        unsel := (fun _ => by simp [hw]), sel_of := ?_ }⟩
      intro v hv; rw [hw] at hv; cases hv
  | Configured sp =>
    exact picked _ _ hok _ hpb (by simp) _ computed
  | Stored st ln =>
    exact picked _ _ hok _ hpb (by simp) _ computed
  | Default ln b =>
    exact picked _ _ hok _ hpb (by simp) _ computed

end DhcpServerTimerPick

end

section

/-! # The lease time and timers of a reply (`receive::lease_options`)

`lease_options_spec`: when `lease_options` succeeds, the draft gains the
lease time (51), then T1 (58) and T2 (59) as `choose_timers` picked them
from the candidates `select::timer` made (`TimerOk`): a choice that meets
`ServerTimesMust` and that no other such choice outranks. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerTimes DhcpServerComputed DhcpServerChoice
  DhcpServerTimerPick DhcpServerChoose

namespace DhcpServerLease

/-- The octets `duration_octets` writes. -/
def durL (d : Duration) : List U8 :=
  match (server.reply.duration_octets d).match with
  | .ok a => a.val
  | _ => []

theorem durL_spec (d : Duration) :
    ∃ a, server.reply.duration_octets d = ok a ∧ a.val = durL d ∧ octs (durL d) = durBytes d := by
  obtain ⟨a, ha, hav⟩ := duration_octets_spec d
  have he : durL d = a.val := by simp [durL, ha, Result.match.ok]
  exact ⟨a, ha, he.symm, by rw [he, hav]⟩

theorem durL_length (d : Duration) : (durL d).length = 4 := by
  obtain ⟨a, -, hav, -⟩ := durL_spec d
  rw [← hav]; simp

/-- The timer option a choice adds. -/
def tItem (code : U8) : Option Duration → List (U8 × List U8)
  | none => []
  | some v => [(code, durL v)]

/-- Pushing a duration. -/
theorem push_dur (dd : server.select.Draft) (hdd : DraftOk dd) (code : U8) (v : Duration) :
    ∃ b d', (do
        let a ← server.reply.duration_octets v
        server.select.Draft.push dd code (Array.to_slice a)) = ok (b, d') ∧ DraftOk d' ∧
      (b = true → itemsOf d' = itemsOf dd ++ [(code, durL v)]) := by
  obtain ⟨a, ha, hav, -⟩ := durL_spec v
  rw [ha, bind_ok]
  obtain ⟨d', hp, hd', ⟨hi, -⟩⟩ := push_spec dd code (Array.to_slice a) hdd
  refine ⟨_, d', hp, ⟨hd', fun hb => ?_⟩⟩
  rw [hi, ite_t _ _ (of_decide_eq_true hb)]
  simp [Array.to_slice, hav]

/-- What `lease_options` chose: the candidates `select::timer` made from the
server's computed timers (always some), and the values `choose_timers`
picked from them. -/
structure LeaseOk (c : server.config.Config) (binding : Option Dhcp.Binding) (net : Dhcp.IPv4)
    (m : Dhcp.Message) (lease : Duration) (tm : server.receive.Timers)
    (a b : server.select.Timer) : Prop where
  t1 : ∃ t, t.isSome = true ∧ TimerOk (wantOf c binding net m 58) (m.requests 58) t a
  t2 : ∃ t, t.isSome = true ∧ TimerOk (wantOf c binding net m 59) (m.requests 59) t b
  chosen : ChosenOk lease a b tm

/-- `lease_options`: the lease time and the chosen timers. -/
theorem lease_options_spec {c p k r j prm m net binding} (h : Sel c p k r j prm m net binding)
    (d : server.select.Draft) (hd : DraftOk d) (lease : Duration) (pool : server.config.Pool)
    (hl : lease ≠ .Seconds 0#u32) (hp1 : WireOpt pool.renewal_time)
    (hp2 : WireOpt pool.rebinding_time) :
    ∃ b d', server.receive.lease_options d { config := c, pool := p, key := k, request := r, joined := j, binding := prm } lease pool = ok (b, d') ∧
      DraftOk d' ∧
      (b = true → ∃ tm a1 b1, LeaseOk c binding net m lease tm a1 b1 ∧
        itemsOf d' = itemsOf d ++ [(51#u8, durL lease)] ++ tItem 58#u8 tm.t1 ++
          tItem 59#u8 tm.t2) := by
  unfold server.receive.lease_options
  obtain ⟨a0, ha0, ha0v, -⟩ := durL_spec lease
  rw [ha0, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨d1, hp, hd1, ⟨hi1, -⟩⟩ := push_spec d 51#u8 (Array.to_slice a0) hd
  rw [bind_pair _ _ d1 _ hp]
  by_cases hb1 : d.count.val < 160 ∧ (Array.to_slice a0).val.length + d.used.val ≤ 548
  swap
  · rw [decide_eq_false hb1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, d1, rfl, ⟨hd1, fun h => by cases h⟩⟩
  rw [decide_eq_true hb1]
  simp only [↓reduceIte]
  have hi1' : itemsOf d1 = itemsOf d ++ [(51#u8, durL lease)] := by
    rw [hi1, ite_t _ _ hb1]
    simp [Array.to_slice, ha0v]
  obtain ⟨w, hw⟩ := key_word_ok k h.keyLen
  rw [hw, bind_ok]
  obtain ⟨rst⟩ := server_timers_ok lease pool.renewal_time pool.rebinding_time w hp1 hp2
  rw [bind_pair _ rst.t1' rst.t2' _ rst.result]
  obtain ⟨a1, ha1, hta1⟩ := timer_spec h 58#u8 rst.t1' rst.t1_wire
  rw [ha1, bind_ok]
  obtain ⟨b1, hb1', htb1⟩ := timer_spec h 59#u8 rst.t2' rst.t2_wire
  rw [hb1', bind_ok]
  obtain ⟨tm, hch, hco⟩ := choose_spec lease a1 b1 hl hta1.wire htb1.wire
  rw [hch, bind_ok]
  have hok : LeaseOk c binding net m lease tm a1 b1 :=
    ⟨⟨rst.t1', rst.t1_some, hta1⟩, ⟨rst.t2', rst.t2_some, htb1⟩, hco⟩
  rcases htm : tm with ⟨u1, u2⟩
  rw [htm] at hok
  cases u1 with
  | none =>
    cases u2 with
    | none =>
      exact ⟨true, d1, rfl, ⟨hd1, fun _ => ⟨_, a1, b1, ⟨hok, by rw [hi1']; simp [tItem]⟩⟩⟩⟩
    | some y =>
      simp only
      obtain ⟨b, d', he, ⟨hd', hi⟩⟩ := push_dur d1 hd1 59#u8 y
      refine ⟨b, d', he, ⟨hd', fun hb => ⟨_, a1, b1, ⟨hok, ?_⟩⟩⟩⟩
      rw [hi hb, hi1']
      simp [tItem]
  | some x =>
    simp only
    obtain ⟨a2, ha2, ha2v, -⟩ := durL_spec x
    rw [ha2, bind_ok]
    obtain ⟨d2, hp2, hd2, ⟨hi2, -⟩⟩ := push_spec d1 58#u8 (Array.to_slice a2) hd1
    rw [bind_pair _ _ d2 _ hp2]
    by_cases hb2 : d1.count.val < 160 ∧ (Array.to_slice a2).val.length + d1.used.val ≤ 548
    swap
    · rw [decide_eq_false hb2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨false, d2, rfl, ⟨hd2, fun h => by cases h⟩⟩
    rw [decide_eq_true hb2]
    simp only [↓reduceIte]
    have hi2' : itemsOf d2 = itemsOf d1 ++ [(58#u8, durL x)] := by
      rw [hi2, ite_t _ _ hb2]
      simp [Array.to_slice, ha2v]
    cases u2 with
    | none =>
      exact ⟨true, d2, rfl, ⟨hd2, fun _ => ⟨_, a1, b1, ⟨hok, by rw [hi2', hi1']; simp [tItem]⟩⟩⟩⟩
    | some y =>
      simp only
      obtain ⟨b, d', he, ⟨hd', hi⟩⟩ := push_dur d2 hd2 59#u8 y
      refine ⟨b, d', he, ⟨hd', fun hb => ⟨_, a1, b1, ⟨hok, ?_⟩⟩⟩⟩
      rw [hi hb, hi2', hi1']
      simp [tItem]

end DhcpServerLease

end

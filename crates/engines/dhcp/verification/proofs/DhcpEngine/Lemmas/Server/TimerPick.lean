import DhcpEngine.Lemmas.Server.Times
import DhcpEngine.Lemmas.Server.Choice
import DhcpEngine.Effect.Server.Select.PickWord
import DhcpEngine.Effect.Server.Select.WordOf
import DhcpEngine.Effect.Server.Select.Timer
import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Values.ValidLoops
import DhcpEngine.Effect.Values.DurationOf
import DhcpEngine.Effect.Server.Receive.KeyWord
import DhcpEngine.Effect.Server.Receive.ServerTimers
import DhcpEngine.Effect.Server.Receive.LeaseOptions

section

/-! # The timers the server computes (`receive::server_timers`)

`key_word_ok`: `key_word` returns on every key the server builds.
`server_timers_ok`: `server_timers` returns, and every timer it returns is
one the wire carries as itself (`Wire`) when the pool's configured timers
are: a computed timer is a fraction of the lease, below it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerTimes DhcpServerRecv
open DhcpAddress (num)

namespace DhcpServerComputed

/-- A timer the wire carries as itself, or none. -/
def WireOpt (t : Option Duration) : Prop := ∀ d, t = some d → Wire d

/-- A value a computation returns, passed on. -/
theorem bind_some {α β : Type} (x : Result α) (a : α) (f : α → Result β) (hx : x = ok a) :
    (do let v ← x; f v) = f a := by
  rw [hx, bind_ok]

theorem wireOpt_none : WireOpt none := fun _ h => by cases h

/-- `key_word` returns. -/
theorem key_word_ok (k : server.Key) (hk : k.length.val ≤ 255) :
    ∃ w, server.receive.key_word k = ok w :=
  ⟨_, key_word_eq k hk⟩

theorem relative_ok (lease : Duration) (t : Option Duration) (num den : U64)
    (hden : 0 < den.val) (hnum : num.val ≤ 8) :
    ∃ r, relative_timer lease t num den = ok r := by
  obtain ⟨r, hr, -⟩ := DhcpEngineValues.relative_timer_spec lease t num den hden (by
    scalar_tac)
  exact ⟨r, hr⟩

theorem timers_ordered_ok (d first second : Duration) :
    ∃ b, server.receive.timers_ordered d first second = ok b := by
  obtain ⟨a, ha⟩ := relative_ok d (some first) 1#u64 2#u64 (by simp) (by simp)
  obtain ⟨b, hb⟩ := relative_ok d (some second) 7#u64 8#u64 (by simp) (by simp)
  cases ho : Dhcp.ltT (a.map UScalar.val) (b.map UScalar.val)
  · exact ⟨false, (timers_ordered_effect d first second false).2
      (.unordered ha hb (by rw [DhcpEngineValues.lt_t_spec, ho]))⟩
  · obtain ⟨o, hod, -⟩ := DhcpEngineValues.deadline_spec 0#u64 d (by scalar_tac)
    exact ⟨_, (timers_ordered_effect d first second _).2
      (.ordered ha hb (by rw [DhcpEngineValues.lt_t_spec, ho]) hod
          (DhcpEngineValues.lt_t_spec b o))⟩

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
    have hbt : finiteInOrder t1 t2 = true → t1.isSome = true ∧ t2.isSome = true := by
      rcases t1 with _ | (x | _) <;> rcases t2 with _ | (y | _) <;> simp [finiteInOrder]
    have hrun : server.receive.server_timers .Infinity t1 t2 word = ok (infiniteTimersOf t1 t2) :=
      (server_timers_effect .Infinity t1 t2 word _).2 (.infinite (infinite_timers_eq t1 t2))
    cases hb : finiteInOrder t1 t2 with
    | false =>
      exact ⟨{
        t1' := some Duration.Infinity, t2' := some Duration.Infinity
        result := by rw [hrun]; simp [infiniteTimersOf, hb]
        t1_wire := hinf, t2_wire := hinf, t1_some := rfl, t2_some := rfl
      }⟩
    | true =>
      obtain ⟨h1s, h2s⟩ := hbt hb
      exact ⟨{
        t1' := t1, t2' := t2
        result := by rw [hrun]; simp [infiniteTimersOf, hb]
        t1_wire := h1, t2_wire := h2, t1_some := h1s, t2_some := h2s
      }⟩
  | Seconds n =>
    have hn := DhcpEngineValues.u32_lt n
    have hfl := fuzzWord_le n word
    have hrv := renewWord_val n word
    have hbv := rebindWord_val n word
    have hw1 : Wire (.Seconds (renewWord n word)) := by
      show (renewWord n word).val < 4294967295
      omega
    have hw3 : Wire (.Seconds (rebindWord n word)) := by
      show (rebindWord n word).val < 4294967295
      omega
    have hfw : Wire (t1.getD (.Seconds (renewWord n word))) := by
      cases t1 with
      | none => exact hw1
      | some d => exact h1 d rfl
    have hsw : Wire (t2.getD (.Seconds (rebindWord n word))) := by
      cases t2 with
      | none => exact hw3
      | some d => exact h2 d rfl
    obtain ⟨b, hb⟩ := timers_ordered_ok (.Seconds n) (t1.getD (.Seconds (renewWord n word)))
      (t2.getD (.Seconds (rebindWord n word)))
    cases b with
    | false =>
      exact ⟨{
        t1' := some (.Seconds (renewWord n word)), t2' := some (.Seconds (rebindWord n word))
        result := (server_timers_effect _ t1 t2 word _).2 (.defaults hb)
        t1_wire := fun e he => by cases he; exact hw1
        t2_wire := fun e he => by cases he; exact hw3
        t1_some := rfl, t2_some := rfl
      }⟩
    | true =>
      exact ⟨{
        t1' := some (t1.getD (.Seconds (renewWord n word)))
        t2' := some (t2.getD (.Seconds (rebindWord n word)))
        result := (server_timers_effect _ t1 t2 word _).2 (.ordered hb)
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
    DhcpServerRecv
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
  rw [DhcpEffect.duration_of_eq]
  unfold DhcpEffect.durationOf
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
  have hlen : (Slice.len s = 4#usize) ↔ s.val.length = 4 := by
    constructor
    · intro he
      have := congrArg UScalar.val he
      simpa using this
    · intro he
      apply UScalar.eq_of_val_eq
      simpa using he
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec s 0#usize (by simp; omega)
    obtain ⟨d, hd, hdb, hdw⟩ := dur_of_spec w
    refine ⟨w, DhcpServerSelect.word_of_four s w h4 hw, d, ⟨hd, ?_, hdw⟩⟩
    rw [hdb, ip, hwv]
    exact wordBytes_w32 s.val h4
  · exact DhcpServerSelect.word_of_other s h4

theorem tOk_none (w : Option Dhcp.Bytes) (q : Bool) (computed : Option Duration) (v : List U8)
    (hw : w = some (octs v)) (hl : v.length ≠ 4) (a : server.select.Timer)
    (hval : a.value = none) (hsel : a.selected = false) (hreq : a.requested = q) :
    TimerOk w q computed a where
  requested := hreq
  wire := by rw [hval]; exact wireOpt_none
  sel := fun h => by rw [hsel] at h; cases h
  unsel := fun _ => by simp [hw, hval]
  sel_of := fun v' hv' hl' => by
    rw [hw, Option.some.injEq] at hv'
    subst hv'
    simp [octs] at hl'
    exact absurd hl' hl

theorem tOk_some (w : Option Dhcp.Bytes) (q : Bool) (computed : Option Duration) (d : Duration)
    (hw : w = some (durBytes d)) (hd : Wire d) (a : server.select.Timer)
    (hval : a.value = some d) (hsel : a.selected = true) (hreq : a.requested = q) :
    TimerOk w q computed a where
  requested := hreq
  wire := fun e he => by rw [hval] at he; cases he; exact hd
  sel := fun _ => ⟨d, hval, hw⟩
  unsel := fun h => by rw [hsel] at h; cases h
  sel_of := fun _ _ _ => hsel

/-- The candidate `select::timer` makes from a pick other than `Nothing`. -/
theorem picked {ctx m net binding} (h : CtxSel ctx m net binding) (code : U8)
    (computed : Option Duration) (pk : server.select.Pick)
    (hpk : server.select.choice ctx code = ok pk) (hok : PickOk ctx.config pk)
    (w : Option Dhcp.Bytes) (hw : (pickBytes ctx.config ctx.binding pk).map octs = w)
    (hn : pk ≠ .Nothing) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      TimerOk w (m.requests (oct code)) computed a := by
  obtain ⟨v, hv⟩ : ∃ v, pickBytes ctx.config ctx.binding pk = some v := by
    cases pk with
    | Nothing => exact absurd rfl hn
    | Configured sp => exact ⟨_, rfl⟩
    | Stored st ln => exact ⟨_, rfl⟩
    | Default ln b => exact ⟨_, rfl⟩
  rw [hv, Option.map_some] at hw
  obtain ⟨s, hsv, hs⟩ := pick_word_eq ctx pk hok v hv
  obtain ⟨h4, hn4⟩ := word_of_spec s
  by_cases hl : s.val.length = 4
  · obtain ⟨x, hx, d, ⟨hd, hdb, hdw⟩⟩ := h4 hl
    obtain ⟨a, ha, hav, has, har⟩ := DhcpServerSelect.timer_some ctx code computed _ pk x d
      (h.requests code) hpk hn (hs.trans hx) hd
    exact ⟨a, ha, tOk_some w _ computed d (by rw [← hw, hdb, hsv]) hdw a hav has har⟩
  · obtain ⟨a, ha, hav, has, har⟩ := DhcpServerSelect.timer_none ctx code computed _ pk
      (h.requests code) hpk hn (hs.trans (hn4 hl))
    exact ⟨a, ha, tOk_none w _ computed v hw.symm (by rw [← hsv]; exact hl) a hav has har⟩

/-- `select::timer`: the candidate of timer option `code`. -/
theorem timer_spec {ctx m net binding} (h : CtxSel ctx m net binding) (code : U8)
    (computed : Option Duration) (hc : WireOpt computed) :
    ∃ a, server.select.timer ctx code computed = ok a ∧
      TimerOk (wantOf ctx.config binding net m (oct code)) (m.requests (oct code)) computed a := by
  obtain ⟨pk, hpk, hok, hpb⟩ := choice_spec h code
  by_cases hn : pk = .Nothing
  swap
  · exact picked h code computed pk hpk hok _ hpb hn
  subst hn
  have hw : wantOf ctx.config binding net m (oct code) = none := by rw [← hpb]; rfl
  obtain ⟨a, ha, hav, has, har⟩ := DhcpServerSelect.timer_nothing ctx code computed _
    (h.requests code) hpk
  refine ⟨a, ha, {
    requested := har, wire := ?_, sel := (fun h => by rw [has] at h; cases h),
    unsel := (fun _ => by simp [hw, hav]), sel_of := ?_ }⟩
  · rw [hav]
    cases m.requests (oct code)
    · exact hc
    · exact wireOpt_none
  · intro v hv; rw [hw] at hv; cases hv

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
    DhcpServerRecv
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
    ∃ a b d', server.reply.duration_octets v = ok a ∧
      server.select.Draft.push dd code (Array.to_slice a) = ok (b, d') ∧ DraftOk d' ∧
      (b = true → itemsOf d' = itemsOf dd ++ [(code, durL v)]) := by
  obtain ⟨a, ha, hav, -⟩ := durL_spec v
  obtain ⟨d', hp, hd', ⟨hi, -⟩⟩ := push_spec dd code (Array.to_slice a) hdd
  refine ⟨a, _, d', ha, hp, hd', fun hb => ?_⟩
  rw [hi, ite_eq_left (of_decide_eq_true hb)]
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
theorem lease_options_spec {ctx m net binding} (h : CtxSel ctx m net binding)
    (d : server.select.Draft) (hd : DraftOk d) (lease : Duration) (pool : server.config.PoolRow)
    (hl : lease ≠ .Seconds 0#u32) (hp1 : WireOpt pool.renewal_time)
    (hp2 : WireOpt pool.rebinding_time) :
    ∃ b d', server.receive.lease_options d ctx lease pool = ok (b, d') ∧
      DraftOk d' ∧
      (b = true → ∃ tm a1 b1, LeaseOk ctx.config binding net m lease tm a1 b1 ∧
        itemsOf d' = itemsOf d ++ [(51#u8, durL lease)] ++ tItem 58#u8 tm.t1 ++
          tItem 59#u8 tm.t2) := by
  have eff := DhcpServerRecv.lease_options_effect d ctx lease pool
  obtain ⟨a0, ha0, ha0v, -⟩ := durL_spec lease
  obtain ⟨d1, hp, hd1, ⟨hi1, -⟩⟩ := push_spec d 51#u8 (Array.to_slice a0) hd
  by_cases hb1 : d.count.val < 160 ∧ (Array.to_slice a0).val.length + d.used.val ≤ 548
  swap
  · rw [decide_eq_false hb1] at hp
    exact ⟨false, d1, (eff _).2 (.no_room ha0 hp), ⟨hd1, fun h => by cases h⟩⟩
  rw [decide_eq_true hb1] at hp
  have hi1' : itemsOf d1 = itemsOf d ++ [(51#u8, durL lease)] := by
    rw [hi1, ite_eq_left hb1]
    simp [Array.to_slice, ha0v]
  obtain ⟨w, hw⟩ := key_word_ok ctx.key h.keyLen
  obtain ⟨rst⟩ := server_timers_ok lease pool.renewal_time pool.rebinding_time w hp1 hp2
  obtain ⟨a1, ha1, hta1⟩ := timer_spec h 58#u8 rst.t1' rst.t1_wire
  obtain ⟨b1, hb1', htb1⟩ := timer_spec h 59#u8 rst.t2' rst.t2_wire
  obtain ⟨tm, hch, hco⟩ := choose_spec lease a1 b1 hl hta1.wire htb1.wire
  have ch : DhcpServerRecv.LeaseChosen d ctx lease pool d1 tm :=
    .mk ha0 hp hw rst.result ha1 hb1' hch
  have hok : LeaseOk ctx.config binding net m lease tm a1 b1 :=
    ⟨⟨rst.t1', rst.t1_some, hta1⟩, ⟨rst.t2', rst.t2_some, htb1⟩, hco⟩
  rcases htm : tm with ⟨u1, u2⟩
  rw [htm] at hok
  cases u1 with
  | none =>
    cases u2 with
    | none =>
      exact ⟨true, d1, (eff _).2 (.bare ch (by rw [htm]) (by rw [htm])),
        ⟨hd1, fun _ => ⟨_, a1, b1, ⟨hok, by rw [hi1']; simp [tItem]⟩⟩⟩⟩
    | some y =>
      obtain ⟨a2, b, d', ha2, hp2, hd', hi⟩ := push_dur d1 hd1 59#u8 y
      refine ⟨b, d', (eff _).2 (.t2_only ch (by rw [htm]) (by rw [htm]) ha2 hp2),
        ⟨hd', fun hb => ⟨_, a1, b1, ⟨hok, ?_⟩⟩⟩⟩
      rw [hi hb, hi1']
      simp [tItem]
  | some x =>
    obtain ⟨a2, ha2, ha2v, -⟩ := durL_spec x
    obtain ⟨d2, hp2, hd2, ⟨hi2, -⟩⟩ := push_spec d1 58#u8 (Array.to_slice a2) hd1
    by_cases hb2 : d1.count.val < 160 ∧ (Array.to_slice a2).val.length + d1.used.val ≤ 548
    swap
    · rw [decide_eq_false hb2] at hp2
      exact ⟨false, d2, (eff _).2 (.t1_full ch (by rw [htm]) ha2 hp2), ⟨hd2, fun h => by cases h⟩⟩
    rw [decide_eq_true hb2] at hp2
    have hi2' : itemsOf d2 = itemsOf d1 ++ [(58#u8, durL x)] := by
      rw [hi2, ite_eq_left hb2]
      simp [Array.to_slice, ha2v]
    cases u2 with
    | none =>
      exact ⟨true, d2, (eff _).2 (.t1_only ch (by rw [htm]) ha2 hp2 (by rw [htm])),
        ⟨hd2, fun _ => ⟨_, a1, b1, ⟨hok, by rw [hi2', hi1']; simp [tItem]⟩⟩⟩⟩
    | some y =>
      obtain ⟨a3, b, d', ha3, hp3, hd', hi⟩ := push_dur d2 hd2 59#u8 y
      refine ⟨b, d', (eff _).2 (.both ch (by rw [htm]) ha2 hp2 (by rw [htm]) ha3 hp3),
        ⟨hd', fun hb => ⟨_, a1, b1, ⟨hok, ?_⟩⟩⟩⟩
      rw [hi hb, hi2', hi1']
      simp [tItem]

end DhcpServerLease

end

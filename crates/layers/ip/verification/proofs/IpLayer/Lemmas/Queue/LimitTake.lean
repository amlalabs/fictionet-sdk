import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Effect.Constants

/-! # The ICMP output ring (`icmp::Icmp`) and error rate limit (`icmp::Limit`)

This file: `limit_take_spec`, `icmp_new_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `icmp.Limit.take` answers: whether the error is `allowed`, and the limit `lim'` after. -/
structure LimitTakePost (lim : icmp.Limit) (past : List Nat) (now : U64)
    (allowed : Bool) (lim' : icmp.Limit) : Prop where
  run : icmp.Limit.take lim now = ok (allowed, lim')
  last_tick : lim'.last.val / 100 = now.val / 100
  allowed_true : allowed = true →
        LimitInv lim' (past ++ [now.val]) ∧
          Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))
  allowed_false : allowed = false →
        LimitInv lim' past ∧
          ¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))

/-- What `icmp.Limit.take` answers `res` for: the tick it records, and the limit state for each
answer. -/
private structure TakeKept (past : List Nat) (now : U64) (res : Bool × icmp.Limit) : Prop where
  last_tick : res.2.last.val / 100 = now.val / 100
  allowed_true : res.1 = true →
        LimitInv res.2 (past ++ [now.val]) ∧
          Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))
  allowed_false : res.1 = false →
        LimitInv res.2 past ∧
          ¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))

/-- `icmp.Limit.take` always succeeds (`ok (allowed, lim')`), updates `lim'.last`
monotonically in 100 ms ticks, and when `lim.last.val / 100 ≤ now.val / 100`:
* if `allowed = true`: `LimitInv lim' (past ++ [now.val])` and
  `Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))` hold;
* if `allowed = false`: `LimitInv lim' past` holds AND
  `¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))` (exact iff!). -/
theorem limit_take_spec (lim : icmp.Limit) (past : List Nat) (now : U64)
    (hinv : LimitInv lim past) (hmono : lim.last.val / 100 ≤ now.val / 100) :
    ∃ allowed lim', LimitTakePost lim past now allowed lim' := by
  have htok := hinv.tokens_le; have hle := hinv.past_le_last; have hrl := hinv.rate_limited
  have hpot := hinv.potential; have htight := hinv.tight
  have hB : icmp.BURST = 10#u64 := IpEffect.icmp_BURST_eq
  have hnt_ok : now / 100#u64 = ok (UScalar.ofNat (now.val / 100) (by scalar_tac)) := by
    have h : now / 100#u64 ⦃ r => r = UScalar.ofNat (now.val / 100) (by scalar_tac) ⦄ := by
      step as ⟨r, hr⟩; exact UScalar.eq_of_val_eq (by rw [hr]; rfl)
    obtain ⟨r, hr, rfl⟩ := ok_of_spec h; exact hr
  have hlt_ok : lim.last / 100#u64 = ok (UScalar.ofNat (lim.last.val / 100) (by scalar_tac)) := by
    have h : lim.last / 100#u64 ⦃ r => r = UScalar.ofNat (lim.last.val / 100) (by scalar_tac) ⦄ := by
      step as ⟨r, hr⟩; exact UScalar.eq_of_val_eq (by rw [hr]; rfl)
    obtain ⟨r, hr, rfl⟩ := ok_of_spec h; exact hr
  -- Refill step
  set nt : U64 := UScalar.ofNat (now.val / 100) (by scalar_tac)
  set lt : U64 := UScalar.ofNat (lim.last.val / 100) (by scalar_tac)
  have hntv : nt.val = now.val / 100 := rfl
  have hltv : lt.val = lim.last.val / 100 := rfl
  have hrefill :
      (if nt > lt then do
        let elapsed ← nt - lt
        let room ← icmp.BURST - lim.tokens
        let i2 ← if elapsed >= room then ok icmp.BURST else lim.tokens + elapsed
        ok (i2, now)
       else ok (lim.tokens, lim.last)) ⦃ pair =>
        pair.2.val / 100 = now.val / 100 ∧
        pair.1.val = min 10 (lim.tokens.val + (now.val / 100 - lim.last.val / 100)) ⦄ := by
    by_cases hgt : nt > lt
    · simp only [hgt, ↓reduceIte, hB]
      have hgtv : lim.last.val / 100 < now.val / 100 := by scalar_tac
      step as ⟨el, hel⟩
      step as ⟨rm, hrm⟩
      by_cases hge : el >= rm
      · simp only [hge, ↓reduceIte, bind_ok, WP.spec_ok]
        have hgev : rm.val ≤ el.val := by scalar_tac
        have h10 : (10#u64 : U64).val = 10 := rfl
        exact ⟨trivial, by omega⟩
      · simp only [hge, ↓reduceIte]
        have hlt_el : el.val < rm.val := by scalar_tac
        have h10 : (10#u64 : U64).val = 10 := rfl
        step as ⟨sum, hsum⟩
        omega
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have heq_tick : now.val / 100 = lim.last.val / 100 := by scalar_tac
      exact ⟨heq_tick.symm, by omega⟩
  obtain ⟨⟨mid, last'⟩, hm_ok, hlast', hmid_eq⟩ := ok_of_spec hrefill
  dsimp only at hlast' hmid_eq
  have hmid10 : mid.val ≤ 10 := by omega
  have hle' : ∀ x ∈ past, x / 100 ≤ last'.val / 100 := fun x hx => by have := hle x hx; omega
  have hpot_mid : ∀ t, (past.filter (fun x => decide (t ≤ x / 100))).length + mid.val ≤
      10 + (last'.val / 100 - t) := by
    intro t
    by_cases htl : t ≤ lim.last.val / 100
    · have := hpot t; omega
    · have hempty : past.filter (fun x => decide (t ≤ x / 100)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have := hle x hx; simp; omega
      rw [hempty]; simp; omega
  have htight_mid : mid.val < 10 →
      ∃ t, t ≤ last'.val / 100 ∧
        (past.filter (fun x => decide (t ≤ x / 100))).length + mid.val =
          10 + (last'.val / 100 - t) := by
    intro hlt10
    have hlt_old : lim.tokens.val < 10 := by omega
    obtain ⟨t0, ht0_le, ht0_eq⟩ := htight hlt_old
    refine ⟨t0, by omega, by omega⟩
  have htake : icmp.Limit.take lim now ⦃ res => TakeKept past now res ⦄ := by
    unfold icmp.Limit.take
    rw [hnt_ok, bind_ok, hlt_ok, bind_ok]
    change (Std.bind (if nt > lt then _ else _) _) ⦃ _ ⦄
    rw [hm_ok, bind_ok]
    change (if mid = 0#u64 then ok (false, ({ tokens := mid, last := last' } : icmp.Limit))
      else do
        let i2 ← mid - 1#u64
        ok (true, ({ tokens := i2, last := last' } : icmp.Limit))) ⦃ _ ⦄
    by_cases hz : mid = 0#u64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), WP.spec_ok]
      have hmid0 : mid.val = 0 := by rw [hz]; rfl
      refine { last_tick := hlast', allowed_true := fun h => Bool.noConfusion h, allowed_false := fun _ =>
                 ⟨{ tokens_le := hmid10, past_le_last := hle', rate_limited := hrl, potential := hpot_mid,
                    tight := htight_mid }, ?_⟩ }
      intro hrl_bad
      obtain ⟨t0, ht0_le, ht0_eq⟩ := htight_mid (by omega)
      have hspec := hrl_bad t0 (now.val / 100 - t0 + 1)
      have hsub : ((past ++ [now.val]).map (· / 100)).filter
          (fun x => decide (t0 ≤ x ∧ x < t0 + (now.val / 100 - t0 + 1))) =
          ((past ++ [now.val]).filter (fun x => decide (t0 ≤ x / 100))).map (· / 100) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        have hxl : x / 100 ≤ now.val / 100 := by
          rcases hx with hx | rfl
          · have := hle x hx; omega
          · exact le_refl _
        simp only [Function.comp_apply, decide_eq_decide]
        omega
      rw [hsub, List.length_map, List.filter_append, List.length_append] at hspec
      have h1 : ([now.val].filter (fun x => decide (t0 ≤ x / 100))).length = 1 := by
        simp [show t0 ≤ now.val / 100 by omega]
      rw [h1] at hspec
      omega
    · simp only [hz, ↓reduceIte]
      have hpos : 0 < mid.val := by
        have : mid.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
        omega
      step as ⟨rem, hrem⟩
      have hremv : rem.val = mid.val - 1 := by omega
      refine { last_tick := hlast', allowed_true := ?_, allowed_false := fun h => Bool.noConfusion h }
      intro _
      have hle_app : ∀ x ∈ past ++ [now.val], x / 100 ≤ last'.val / 100 := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hle' x hx
        · omega
      have hpot_app : ∀ t, ((past ++ [now.val]).filter (fun x => decide (t ≤ x / 100))).length + rem.val ≤
          10 + (last'.val / 100 - t) := by
        intro t
        rw [List.filter_append, List.length_append]
        by_cases htn : t ≤ now.val / 100
        · have h1 : ([now.val].filter (fun x => decide (t ≤ x / 100))).length = 1 := by simp [htn]
          rw [h1]; have := hpot_mid t; omega
        · have h0 : ([now.val].filter (fun x => decide (t ≤ x / 100))).length = 0 := by simp [htn]
          have hempty : past.filter (fun x => decide (t ≤ x / 100)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hle' x hx; simp; omega
          rw [h0, hempty]; simp; omega
      have htight_app : rem.val < 10 →
          ∃ t, t ≤ last'.val / 100 ∧
            ((past ++ [now.val]).filter (fun x => decide (t ≤ x / 100))).length + rem.val =
              10 + (last'.val / 100 - t) := by
        intro _
        by_cases hm10 : mid.val = 10
        · refine ⟨now.val / 100, by omega, ?_⟩
          rw [List.filter_append, List.length_append]
          have h1 : ([now.val].filter (fun x => decide (now.val / 100 ≤ x / 100))).length = 1 := by simp
          have h0 : (past.filter (fun x => decide (now.val / 100 ≤ x / 100))).length = 0 := by
            have := hpot_mid (now.val / 100)
            omega
          rw [h0, h1]; omega
        · obtain ⟨t0, ht0_le, ht0_eq⟩ := htight_mid (by omega)
          refine ⟨t0, ht0_le, ?_⟩
          rw [List.filter_append, List.length_append]
          have h1 : ([now.val].filter (fun x => decide (t0 ≤ x / 100))).length = 1 := by
            simp [show t0 ≤ now.val / 100 by omega]
          rw [h1]; omega
      have hrl_app : Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100)) := by
        intro t w
        have hsub : ∀ (l : List Nat),
            ((l.map (· / 100)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length ≤
              (l.filter (fun x => decide (t ≤ x / 100))).length := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.filter_cons]
            split_ifs with h1 h2
            · simp only [List.length_cons]; omega
            · exfalso; simp only [decide_eq_true_eq] at h1 h2; omega
            · simp only [List.length_cons]; omega
            · exact ih
        by_cases hin : t ≤ now.val / 100 ∧ now.val / 100 < t + w
        · have hbound := hsub (past ++ [now.val])
          have hp := hpot_app t
          omega
        · rw [List.map_append, List.filter_append, List.length_append]
          have h0 : (([now.val].map (· / 100)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length = 0 := by
            simp [hin]
          rw [h0, Nat.add_zero]
          exact hrl t w
      exact ⟨{ tokens_le := by show rem.val ≤ 10; omega, past_le_last := hle_app,
               rate_limited := hrl_app, potential := hpot_app, tight := htight_app }, hrl_app⟩
  obtain ⟨⟨allowed, lim'⟩, hok, kept⟩ := ok_of_spec htake
  exact ⟨allowed, lim',
    { run := hok, last_tick := kept.last_tick, allowed_true := kept.allowed_true,
      allowed_false := kept.allowed_false }⟩

/-- What `icmp.Icmp.new` builds: a ring `q` that owes nothing, with the layout's `count` and
`size`. -/
structure IcmpNewPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.new mem queue bytes layout = ok q
  owes : Owes mem q []
  count_eq : q.count = layout.messages
  /-- One place fewer for each slot of reassembly. -/
  most_eq : q.most.val = layout.messages.val - layout.slots.val
  size_eq : q.size = layout.message_bytes

/-- `icmp.Icmp.new` establishes `Owes mem q []` from lawful message arenas and
validated `memory.Layout` bounds. -/
theorem icmp_new_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (hcnt_pos : 0 < layout.messages.val) (slots : layout.slots.val ≤ layout.messages.val)
    (hsize : 40 ≤ layout.message_bytes.val ∧ layout.message_bytes.val ≤ 65576)
    (hmul : layout.messages.val * layout.message_bytes.val ≤ Usize.max)
    (hms_fit : ∀ ms, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref queue = ok ms →
      layout.messages.val ≤ ms.length)
    (hbs_fit : ∀ bs, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok bs →
      layout.messages.val * layout.message_bytes.val ≤ bs.length) :
    ∃ q, IcmpNewPost mem queue bytes layout q := by
  obtain ⟨ms0, hms0⟩ := hlaws.refM queue
  obtain ⟨bs0, hbs0⟩ := hlaws.refB bytes
  obtain ⟨back, hmut, hback⟩ := hlaws.mutM queue ms0 hms0
  have hclone : icmp.Message.Insts.CoreCloneClone.clone icmp.NO_MESSAGE ⦃ v => v = icmp.NO_MESSAGE ⦄ := by
    unfold icmp.Message.Insts.CoreCloneClone.clone; simp only [WP.spec_ok]
  obtain ⟨ms1, hfill, hms1_len, _⟩ :=
    ok_of_spec (core.slice.Slice.fill.spec icmp.Message.Insts.CoreCloneClone ms0 icmp.NO_MESSAGE hclone)
  have href1 := hback ms1 hms1_len
  obtain ⟨most, hmost, most_val⟩ := ok_of_spec (Usize.sub_spec (x := layout.messages) (y := layout.slots) slots)
  refine ⟨{ queue := back ms1, bytes := bytes, count := layout.messages, most := most
            size := layout.message_bytes, start := 0#usize, len := 0#usize },
    { run := ?_, owes := ?_, count_eq := rfl, most_eq := most_val.1, size_eq := rfl }⟩
  · unfold icmp.Icmp.new
    rw [hmost, bind_ok, hmut, bind_ok]
    show (Std.bind (core.slice.Slice.fill icmp.Message.Insts.CoreCloneClone ms0 icmp.NO_MESSAGE) _) = _
    rw [hfill, bind_ok]
  · exact ⟨[], { count_pos := hcnt_pos, start_lt := by simpa using hcnt_pos,
                            len_le := by scalar_tac, arena_bound := hmul, size_ge := hsize.1, size_le := hsize.2, held_len := rfl, sound := by simp, begun := by simp,
                            slices := ⟨ms1, bs0, { queue_ref := href1, bytes_ref := hbs0,
                                                   message_room := by rw [hms1_len]; exact hms_fit ms0 hms0, byte_room := hbs_fit bs0 hbs0,
                                                   slots := fun i hi => by simp at hi }⟩ }, rfl⟩

end IpLayerQueue

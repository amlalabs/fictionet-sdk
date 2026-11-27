import DnsEncBackDecode

/-! # What `rdata_walk` returning a walk says of the RDATA

`rdata_walk_inv`: when the writer's pass over a record's RDATA
(`rdata_walk`, the pass `Pieces::fixed_piece` makes) returns a walk, the
pass took clean octets up to the first name field or the end, up to two name
fields each measured by `name_size`, clean octets to the end, and the rule
accepted there; the walk's size, count and first name field are those of
that run. With every name field written in full, that run is a `WalkPath`
(`walkPath_of_run`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncBack

open DnsEncWalk

/-! ## Results that return -/

/-- Every `ok` result of `x` meets `P`. -/
def Ok {α : Type _} (x : Result α) (P : α → Prop) : Prop := ∀ a, x = ok a → P a

section
unseal Result

theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

theorem Ok.admissible {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun call : Result α => Ok call P) := by
  apply Lean.Order.admissible_pi
  intro a
  exact returns_admissible a (P a)

theorem Ok.admissible1 {α : Sort _} {γ : Type} (P : α → γ → Prop) :
    Lean.Order.admissible (fun f : α → Result γ => ∀ a, Ok (f a) (P a)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (call : Result γ) => Ok call (P a)) a
    (Ok.admissible (P a))

theorem Ok.admissible2 {α β : Sort _} {γ : Type} (P : α → β → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → Result γ => ∀ a b, Ok (f a b) (P a b)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → Result γ) => ∀ b, Ok (g b) (P a b)) a
    (Ok.admissible1 (P a))

theorem Ok.admissible3 {α β δ : Sort _} {γ : Type} (P : α → β → δ → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → δ → Result γ => ∀ a b d, Ok (f a b d) (P a b d)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → δ → Result γ) => ∀ b d, Ok (g b d) (P a b d))
    a (Ok.admissible2 (P a))

theorem Ok.admissible4 {α β δ ε : Sort _} {γ : Type} (P : α → β → δ → ε → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → Result γ => ∀ a b d e, Ok (f a b d e) (P a b d e)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → Result γ) => ∀ b d e, Ok (g b d e) (P a b d e)) a
    (Ok.admissible3 (P a))

theorem Ok.admissible5 {α β δ ε ζ : Sort _} {γ : Type} (P : α → β → δ → ε → ζ → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → ζ → Result γ => ∀ a b d e z, Ok (f a b d e z) (P a b d e z)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → ζ → Result γ) => ∀ b d e z, Ok (g b d e z) (P a b d e z)) a
    (Ok.admissible4 (P a))

/-! ## Scalars -/

theorem usz_sub_inv {x y z : Usize} (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this
  omega

theorem usz_add_inv {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  omega

theorem sat_val (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min (x.val + y.val) Usize.max := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, Nat.min_comm]

theorem min_min (a b c M : Nat) : min (min (a + b) M + c) M = min (a + b + c) M := by
  omega

/-! ## `Walk::run`: one run of octets -/

theorem run_length_failed (e : dns_message.Error) :
    dns_message.DataRule.run_length (.Failed e) = ok 0#usize := rfl

theorem run_inv (w : dns_message.Walk) (bytes : Slice U8) (e : Usize) (w1 : dns_message.Walk)
    (hn : dns_message.DataRule.at_name w.rule = ok false) (he : e.val ≤ bytes.length)
    (h : dns_message.Walk.run w bytes e = ok (.Ok (), w1)) :
    ∃ m, 1 ≤ m ∧ w.at.val + m ≤ e.val ∧ Clean w.rule w.at (octs bytes w.at.val m) w1.rule ∧
      w1.at.val = w.at.val + m ∧ w1.size.val = min (w.size.val + m) Usize.max ∧
      w1.names = w.names ∧ w1.count = w.count := by
  have hle : e.val ≤ bytes.val.length := he
  unfold dns_message.Walk.run at h
  obtain ⟨rl, hrl, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨hae, hi1v⟩ := usz_sub_inv hi1
  obtain ⟨run, hrun, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [lift, ok.injEq] at hrun
  subst hrun
  split at h
  · simp at h
  rename_i hr0
  obtain ⟨i2, hi2, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨dr, hdr, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨last, hlast, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
  have hmv : (core.cmp.impls.OrdUsize.min rl i1).val = min rl.val i1.val :=
    DnsRData.ord_usize_min_val rl i1
  have hm0 : (core.cmp.impls.OrdUsize.min rl i1).val ≠ 0 := fun hh => hr0 (UScalar.eq_of_val_eq hh)
  have hi2v := usz_sub_inv hi2
  have hlastv := usz_add_inv hlast
  have h1v : (1#usize : Usize).val = 1 := rfl
  set m := (core.cmp.impls.OrdUsize.min rl i1).val with hm
  have hlt : last.val < bytes.val.length := by omega
  have hm1 : 1 ≤ m := by omega
  have hme : w.at.val + m ≤ e.val := by have := Nat.min_le_right rl.val i1.val; omega
  have hlastm : last.val = w.at.val + (m - 1) := by omega
  rw [DnsData.get_at bytes last hlt] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨⟨r, dr1⟩, hp, h⟩ := DnsNameRun.bind_ok_inv h
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    dsimp only at h
    obtain ⟨i3, hi3, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [lift, ok.injEq] at hi3
    subst hi3
    obtain ⟨i4, hi4, h⟩ := DnsNameRun.bind_ok_inv h
    have hi4v := usz_add_inv hi4
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hnf : ∀ e, w.rule ≠ .Failed e := by
      intro e he'
      rw [he', run_length_failed, ok.injEq] at hrl
      subst hrl
      apply hm0
      rw [hmv]; simp
    have hrlm : m ≤ rl.val := by rw [hmv]; exact Nat.min_le_left _ _
    have hi2lt : i2.val < rl.val := by omega
    obtain ⟨sk, hsk, hnk, hfk⟩ := inside_state w.rule hnf hn rl hrl i2 hi2lt
    rw [hsk, ok.injEq] at hdr
    subst hdr
    have hc1 := clean_chain w.rule hnf hn rl hrl i2.val w.at (octs bytes w.at.val i2.val) i2 sk
      (octs_length bytes w.at.val i2.val (by omega)) rfl hi2lt (by scalar_tac) hsk
    have hc2 := clean_one sk last (bytes.val[last.val]'hlt) dr1 hfk hnk hp (by scalar_tac)
    have hc := (clean_append (octs bytes w.at.val i2.val) [bytes.val[last.val]'hlt] last
      (by rw [octs_length bytes w.at.val i2.val (by omega)]; omega)).mpr ⟨sk, hc1, hc2⟩
    have hai : w.at.val + i2.val = last.val := by omega
    have hoct : octs bytes w.at.val m = octs bytes w.at.val i2.val ++ [bytes.val[last.val]'hlt] := by
      rw [show m = i2.val + 1 by omega, octs_add bytes w.at.val i2.val 1, octs_one bytes _ (by omega)]
      simp only [hai]
    have hi4m : i4.val = w.at.val + m := by
      rw [hi4v, h1v]; omega
    refine ⟨m, hm1, hme, by rw [hoct]; exact hc, hi4m, ?_, rfl, rfl⟩
    rw [sat_val]

/-! ## `Walk::octets`: runs up to a name field or the end -/

theorem octets_loop_inv (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length) :
    ∀ (w : dns_message.Walk) (fl : Option dns_message.Error),
      Ok (dns_message.Walk.octets_loop w bytes e fl) (fun r =>
        (fl ≠ none → r.2.2.2.2.2 = fl) ∧
        (fl = none → r.2.2.2.2.2 = none → w.at.val ≤ e.val →
          r.1 = w.names ∧ r.2.1 = w.count ∧ w.at.val ≤ r.2.2.2.2.1.val ∧
          r.2.2.2.2.1.val ≤ e.val ∧
          r.2.2.1.val = min (w.size.val + (r.2.2.2.2.1.val - w.at.val)) Usize.max ∧
          Clean w.rule w.at (octs bytes w.at.val (r.2.2.2.2.1.val - w.at.val)) r.2.2.2.1 ∧
          (r.2.2.2.2.1.val = e.val ∨ dns_message.DataRule.at_name r.2.2.2.1 = ok true))) := by
  apply dns_message.Walk.octets_loop.fixpoint_induct bytes e
    (motive := fun f => ∀ w fl, Ok (f w fl) (fun r =>
        (fl ≠ none → r.2.2.2.2.2 = fl) ∧
        (fl = none → r.2.2.2.2.2 = none → w.at.val ≤ e.val →
          r.1 = w.names ∧ r.2.1 = w.count ∧ w.at.val ≤ r.2.2.2.2.1.val ∧
          r.2.2.2.2.1.val ≤ e.val ∧
          r.2.2.1.val = min (w.size.val + (r.2.2.2.2.1.val - w.at.val)) Usize.max ∧
          Clean w.rule w.at (octs bytes w.at.val (r.2.2.2.2.1.val - w.at.val)) r.2.2.2.1 ∧
          (r.2.2.2.2.1.val = e.val ∨ dns_message.DataRule.at_name r.2.2.2.1 = ok true))))
  · exact Ok.admissible2 _
  · intro f ih w fl r h
    have hzero : ∀ (r' : Usize × U8 × Usize × dns_message.DataRule × Usize × Option dns_message.Error),
        r' = (w.names, w.count, w.size, w.rule, w.at, fl) →
        ((w.at.val = e.val ∨ dns_message.DataRule.at_name w.rule = ok true) → w.at.val ≤ e.val →
          (fl ≠ none → r'.2.2.2.2.2 = fl) ∧
          (fl = none → r'.2.2.2.2.2 = none → w.at.val ≤ e.val →
            r'.1 = w.names ∧ r'.2.1 = w.count ∧ w.at.val ≤ r'.2.2.2.2.1.val ∧
            r'.2.2.2.2.1.val ≤ e.val ∧
            r'.2.2.1.val = min (w.size.val + (r'.2.2.2.2.1.val - w.at.val)) Usize.max ∧
            Clean w.rule w.at (octs bytes w.at.val (r'.2.2.2.2.1.val - w.at.val)) r'.2.2.2.1 ∧
            (r'.2.2.2.2.1.val = e.val ∨ dns_message.DataRule.at_name r'.2.2.2.1 = ok true))) := by
      intro r' hr' hstop hle
      subst hr'
      refine ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl, le_refl _, hle, ?_, ?_, hstop⟩⟩
      · simp only [Nat.sub_self, Nat.add_zero]
        exact (Nat.min_eq_left (by scalar_tac)).symm
      · simp only [Nat.sub_self, octs_nil]; exact Clean.nil _ _
    dsimp only at h
    split at h
    · rename_i hlt
      have hltv : w.at.val < e.val := (UScalar.lt_equiv w.at e).mp hlt
      obtain ⟨b, hb, h⟩ := DnsNameRun.bind_ok_inv h
      split at h
      · rename_i hbt
        rw [ok.injEq] at h
        subst hbt
        refine ⟨fun hh => by rw [← h], fun h1 h2 h3 => ?_⟩
        exact ((hzero r h.symm (Or.inr hb) (by omega)).2 h1 h2 h3)
      · rename_i hbf
        have hbfalse : b = false := by simpa using hbf
        subst hbfalse
        split at h
        · rename_i hnone
          have hfl : fl = none := by simpa [core.option.Option.is_none] using hnone
          subst hfl
          obtain ⟨⟨rr, w1⟩, hrun, h⟩ := DnsNameRun.bind_ok_inv h
          cases rr with
          | Ok u =>
            obtain ⟨-, hpost⟩ := ih w1 none r h
            refine ⟨fun hh => absurd rfl hh, fun _ hr3 _ => ?_⟩
            obtain ⟨m, hm1, hme, hc, hat1, hsz1, hnm1, hcnt1⟩ := run_inv w bytes e w1 hb he hrun
            obtain ⟨hn2, hc2, hle2, hlee, hsz2, hcl2, hstop2⟩ := hpost rfl hr3 (by omega)
            refine ⟨hn2.trans hnm1, hc2.trans hcnt1, by omega, hlee, ?_, ?_, hstop2⟩
            · rw [hsz2, hsz1]
              rw [show r.2.2.2.2.1.val - w.at.val = m + (r.2.2.2.2.1.val - w1.at.val) by omega,
                ← Nat.add_assoc, ← min_min]
            · have := clean_append_gen hc (a' := w1.at)
                (ys := octs bytes w1.at.val (r.2.2.2.2.1.val - w1.at.val)) (by
                  rw [octs_length bytes w.at.val m (by have : e.val ≤ bytes.val.length := he; omega)]
                  omega) hcl2
              rw [hat1, ← octs_add] at this
              rw [show r.2.2.2.2.1.val - w.at.val = m + (r.2.2.2.2.1.val - (w.at.val + m)) by omega]
              exact this
          | Err err =>
            obtain ⟨hpost, -⟩ := ih w1 (some err) r h
            have := hpost (by simp)
            exact ⟨fun hh => absurd rfl hh, fun _ hr3 _ => by rw [this] at hr3; simp at hr3⟩
        · rw [ok.injEq] at h
          rename_i hsome
          refine ⟨fun hh => by rw [← h], fun h1 _ _ => ?_⟩
          subst h1
          simp [core.option.Option.is_none] at hsome
    · rename_i hge
      rw [ok.injEq] at h
      have hgev : e.val ≤ w.at.val := by
        rw [UScalar.lt_equiv] at hge; omega
      refine ⟨fun hh => by rw [← h], fun h1 h2 h3 => ?_⟩
      exact (hzero r h.symm (Or.inl (by omega)) h3).2 h1 h2 h3

theorem octets_inv (w w' : dns_message.Walk) (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length)
    (hle : w.at.val ≤ e.val) (h : dns_message.Walk.octets w bytes e = ok (.Ok (), w')) :
    w'.names = w.names ∧ w'.count = w.count ∧ w.at.val ≤ w'.at.val ∧ w'.at.val ≤ e.val ∧
      w'.size.val = min (w.size.val + (w'.at.val - w.at.val)) Usize.max ∧
      Clean w.rule w.at (octs bytes w.at.val (w'.at.val - w.at.val)) w'.rule ∧
      (w'.at.val = e.val ∨ dns_message.DataRule.at_name w'.rule = ok true) := by
  unfold dns_message.Walk.octets at h
  obtain ⟨⟨i, i1, i2, dr, i3, fl⟩, hl, h⟩ := DnsNameRun.bind_ok_inv h
  cases fl with
  | some err =>
    have h' : (ok (core.result.Result.Err err, (⟨i, i1, i2, dr, i3⟩ : dns_message.Walk)) :
      Result _) = ok (.Ok (), w') := h
    simp at h'
  | none =>
    have h' : (ok (core.result.Result.Ok (), (⟨i, i1, i2, dr, i3⟩ : dns_message.Walk)) :
      Result _) = ok (.Ok (), w') := h
    simp only [ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    obtain ⟨-, hpost⟩ := octets_loop_inv bytes e he w none _ hl
    exact hpost rfl rfl hle

/-! ## The other steps of the pass -/

theorem walk_new_inv (record : dns_message.Record) (bytes : Slice U8) (W0 : dns_message.Walk)
    (h : dns_message.Walk.new record bytes = ok (.Ok W0)) :
    record.data.start.val ≤ record.data.end.val ∧ record.data.end.val ≤ bytes.length ∧
      ∃ r0, dns_message.DataRule.new record.kind record.class
          ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ record.data.start =
          ok (.Ok r0) ∧
        W0 = ⟨record.data.end, 0#u8, 0#usize, r0, record.data.start⟩ := by
  unfold dns_message.Walk.new at h
  obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨r, hr, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, ok.injEq] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨v, -, h⟩ := DnsNameRun.bind_ok_inv h
    simp at h
  | some v =>
  have hspan : record.data.start ≤ record.data.end ∧ record.data.end ≤ Slice.length bytes := by
    unfold fictionet_codec.parse.Span.of at ho
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at ho
    by_contra hc
    simp only [hc, ↓reduceIte] at ho
    simp at ho
  have hse : record.data.start.val ≤ record.data.end.val := by
    have := hspan.1; scalar_tac
  have hel : record.data.end.val ≤ bytes.length := by
    exact hspan.2
  refine ⟨hse, hel, ?_⟩
  simp only [core.option.Option.ok_or, ok.injEq] at hr
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  obtain ⟨len, hlen, h⟩ := DnsNameRun.bind_ok_inv h
  have hlenv : len = ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ := by
    unfold fictionet_codec.parse.Span.len at hlen
    rw [ok.injEq] at hlen
    rw [← hlen]
    exact rd_usize_eq (by scalar_tac) (usize_sat_val _ _)
  subst hlenv
  obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨cf1, hcf1, h⟩ := DnsNameRun.bind_ok_inv h
  cases r1 with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok r0 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    exact ⟨r0, hr1, h.symm⟩

theorem done_inv (w : dns_message.Walk) (e : Usize)
    (h : dns_message.Walk.done w e = ok (.Ok ())) :
    w.at = e ∧ dns_message.DataRule.finish w.rule = ok (.Ok ()) := by
  unfold dns_message.Walk.done at h
  by_cases hne : w.at = e
  · refine ⟨hne, ?_⟩
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := DnsNameRun.bind_ok_inv h
    cases r with
    | Ok u => cases u; exact hr
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  · simp [hne] at h

theorem take_name_inv (w : dns_message.Walk) (sz after : Usize) (W2 : dns_message.Walk)
    (h : dns_message.Walk.take_name w sz after = ok W2) :
    W2.names = (if w.count = 0#u8 then w.at else w.names) ∧
      W2.count = core.num.U8.saturating_add w.count 1#u8 ∧
      W2.size = core.num.Usize.saturating_add w.size sz ∧
      dns_message.DataRule.name_taken w.rule after = ok W2.rule ∧ W2.at = after := by
  unfold dns_message.Walk.take_name at h
  obtain ⟨i, hi, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨dr, hdr, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [lift, ok.injEq] at hi1 hi2 h
  subst hi1 hi2 h
  refine ⟨?_, rfl, rfl, hdr, rfl⟩
  show i = _
  by_cases hc : w.count = 0#u8 <;> simp [hc] at hi ⊢ <;> exact hi.symm

theorem octets_stuck (w w' : dns_message.Walk) (bytes : Slice U8) (e : Usize)
    (hgt : ¬ w.at.val ≤ e.val) (h : dns_message.Walk.octets w bytes e = ok (.Ok (), w')) :
    w' = w := by
  unfold dns_message.Walk.octets at h
  rw [dns_message.Walk.octets_loop] at h
  have hn : ¬ w.at < e := by rw [UScalar.lt_equiv]; omega
  simp only [hn, ↓reduceIte] at h
  obtain ⟨t, ht, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [ok.injEq] at ht
  subst ht
  have h' : (ok (core.result.Result.Ok (), (⟨w.names, w.count, w.size, w.rule, w.at⟩ :
      dns_message.Walk)) : Result _) = ok (.Ok (), w') := h
  simp only [ok.injEq, Prod.mk.injEq] at h'
  rw [← h'.2]

/-- Name fields one after another, each measured by `name_size` and taken
by `name_taken`, from `p` to `q`: `k` of them, `tot` octets in all. -/
inductive SizesPath (bytes : Slice U8) (ch : dns_message.Chains) (E : Usize) :
    Nat → dns_message.DataRule → Usize → Usize → dns_message.DataRule → Nat → Prop
  | nil (p : Usize) (r : dns_message.DataRule) : SizesPath bytes ch E 0 r p p r 0
  | cons (k : Nat) (r r1 r' : dns_message.DataRule) (p p1 q sz : Usize) (tot : Nat)
      (hat : dns_message.DataRule.at_name r = ok true)
      (hns : dns_message.name_size bytes ch p E = ok (.Ok (sz, p1)))
      (htk : dns_message.DataRule.name_taken r p1 = ok r1)
      (h : SizesPath bytes ch E k r1 p1 q r' tot) :
      SizesPath bytes ch E (k + 1) r p q r' (sz.val + tot)

theorem branch_err_absurd {α : Type} (err : dns_message.Error) (x : α)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame dns_message.Error) (core.result.Result.Err err) = ok (.Ok x)) : False := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem sat_u8_0_1 : (core.num.U8.saturating_add 0#u8 1#u8).val = 1 := by
  rw [DnsEncWalk.sat_0_1]; rfl

theorem sat_u8_1_1 : (core.num.U8.saturating_add 1#u8 1#u8).val = 2 := by
  rw [DnsEncWalk.sat_1_1]; rfl

/-- **What `rdata_walk` returning a walk says.** -/
theorem rdata_walk_inv (record : dns_message.Record) (bytes : Slice U8) (ch : dns_message.Chains)
    (w : dns_message.Walk) (h : dns_message.rdata_walk record bytes ch = ok (.Ok w)) :
    record.data.start.val ≤ record.data.end.val ∧ record.data.end.val ≤ bytes.length ∧
    ∃ r0, dns_message.DataRule.new record.kind record.class
        ⟨BitVec.ofNat _ (record.data.end.val - record.data.start.val)⟩ record.data.start =
        ok (.Ok r0) ∧
    ∃ (p q : Usize) (k tot : Nat) (r1 r2 r3 : dns_message.DataRule),
      k ≤ 2 ∧ record.data.start.val ≤ p.val ∧ q.val ≤ record.data.end.val ∧
      Clean r0 record.data.start (octs bytes record.data.start.val
        (p.val - record.data.start.val)) r1 ∧
      (p.val = record.data.end.val ∨ dns_message.DataRule.at_name r1 = ok true) ∧
      SizesPath bytes ch record.data.end k r1 p q r2 tot ∧
      (k < 2 → dns_message.DataRule.at_name r2 = ok false) ∧
      Clean r2 q (octs bytes q.val (record.data.end.val - q.val)) r3 ∧
      dns_message.DataRule.finish r3 = ok (.Ok ()) ∧
      w.count.val = k ∧ (k = 0 → w.names = record.data.end) ∧ (k ≠ 0 → w.names = p) ∧
      w.size.val = min ((p.val - record.data.start.val) + tot + (record.data.end.val - q.val))
        Usize.max := by
  unfold dns_message.rdata_walk at h
  obtain ⟨r, hr, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
  cases r with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact (branch_err_absurd err w h).elim
  | Ok W0 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  obtain ⟨hse, hel, r0, hnew, rfl⟩ := walk_new_inv _ _ _ hr
  refine ⟨hse, hel, r0, hnew, ?_⟩
  obtain ⟨⟨rr1, W1⟩, ho1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨cf1, hcf1, h⟩ := DnsNameRun.bind_ok_inv h
  cases rr1 with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    exact (branch_err_absurd err w h).elim
  | Ok u1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
  subst hcf1
  obtain ⟨hn1, hc1, hle1, hle1e, hsz1, hcl1, hst1⟩ :=
    octets_inv _ W1 bytes record.data.end hel hse ho1
  dsimp only at hn1 hc1 hle1 hsz1 hcl1
  obtain ⟨b, hb, h⟩ := DnsNameRun.bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨rr2, W2⟩, ho2, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨cf2, hcf2, h⟩ := DnsNameRun.bind_ok_inv h
    cases rr2 with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
      subst hcf2
      exact (branch_err_absurd err w h).elim
    | Ok u2 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
    subst hcf2
    obtain ⟨hn2, hc2, hle2, hle2e, hsz2, hcl2, hst2⟩ :=
      octets_inv W1 W2 bytes record.data.end hel hle1e ho2
    obtain ⟨rr3, hr3, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨cf3, hcf3, h⟩ := DnsNameRun.bind_ok_inv h
    cases rr3 with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf3
      subst hcf3
      exact (branch_err_absurd err w h).elim
    | Ok u3 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf3
    subst hcf3
    simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    cases u3
    obtain ⟨hat2, hfin⟩ := done_inv _ _ hr3
    have hp : W1.at.val = record.data.end.val := by
      rcases hst1 with h1 | h1
      · exact h1
      · rw [hb] at h1; simp at h1
    refine ⟨W1.at, W1.at, 0, 0, W1.rule, W1.rule, W2.rule, by omega, hle1, le_of_eq hp, hcl1,
      Or.inl hp, SizesPath.nil _ _, fun _ => hb, ?_, hfin, ?_, fun _ => by rw [hn2, hn1], fun h => absurd rfl h, ?_⟩
    · rw [← hat2]; exact hcl2
    · rw [hc2, hc1]; rfl
    · have h0 : (0#usize : Usize).val = 0 := rfl
      rw [hsz2, hsz1, hat2, h0]
      omega
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rr2, hr2, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨cf2, hcf2, h⟩ := DnsNameRun.bind_ok_inv h
    cases rr2 with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
      subst hcf2
      exact (branch_err_absurd err w h).elim
    | Ok val2 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
    subst hcf2
    obtain ⟨sz1, after1⟩ := val2
    obtain ⟨W3, htk3, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨hn3, hc3, hsz3, hnt3, hat3⟩ := take_name_inv _ _ _ _ htk3
    obtain ⟨b1, hb1, h⟩ := DnsNameRun.bind_ok_inv h
    have hc0 : W1.count = 0#u8 := by rw [hc1]
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨rr4, W4⟩, ho4, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨cf4, hcf4, h⟩ := DnsNameRun.bind_ok_inv h
      cases rr4 with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf4
        subst hcf4
        exact (branch_err_absurd err w h).elim
      | Ok u4 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf4
      subst hcf4
      obtain ⟨rr5, hr5, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨cf5, hcf5, h⟩ := DnsNameRun.bind_ok_inv h
      cases rr5 with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf5
        subst hcf5
        exact (branch_err_absurd err w h).elim
      | Ok u5 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf5
      subst hcf5
      simp only [ok.injEq, core.result.Result.Ok.injEq] at h
      subst h
      cases u5
      obtain ⟨hat4, hfin⟩ := done_inv _ _ hr5
      by_cases hle3 : W3.at.val ≤ record.data.end.val
      · obtain ⟨hn4, hc4, hle4, hle4e, hsz4, hcl4, -⟩ :=
          octets_inv W3 W4 bytes record.data.end hel hle3 ho4
        refine ⟨W1.at, W3.at, 1, sz1.val, W1.rule, W3.rule, W4.rule, by omega, hle1, hle3, hcl1,
          hst1, ?_, fun _ => hb1, by rw [← hat4]; exact hcl4, hfin, ?_, fun h => absurd h (by omega),
          fun _ => ?_, ?_⟩
        · have := SizesPath.cons 0 W1.rule W3.rule W3.rule W1.at after1 W3.at sz1 0 hb hr2
            hnt3 (by rw [hat3]; exact SizesPath.nil _ _)
          simpa using this
        · rw [hc4, hc3, hc0, sat_u8_0_1]
        · rw [hn4, hn3, hc0]; rfl
        · have h0 : (0#usize : Usize).val = 0 := rfl
          rw [hsz4, hsz3, sat_val, hsz1, hat4, h0]
          omega
      · have := octets_stuck W3 W4 bytes record.data.end hle3 ho4
        subst this
        rw [hat4] at hle3
        exact absurd (le_refl _) hle3
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨rr4, hr4, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨cf4, hcf4, h⟩ := DnsNameRun.bind_ok_inv h
      cases rr4 with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf4
        subst hcf4
        exact (branch_err_absurd err w h).elim
      | Ok val4 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf4
      subst hcf4
      obtain ⟨sz2, after2⟩ := val4
      obtain ⟨W5, htk5, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨hn5, hc5, hsz5, hnt5, hat5⟩ := take_name_inv _ _ _ _ htk5
      obtain ⟨⟨rr6, W6⟩, ho6, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨cf6, hcf6, h⟩ := DnsNameRun.bind_ok_inv h
      cases rr6 with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf6
        subst hcf6
        exact (branch_err_absurd err w h).elim
      | Ok u6 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf6
      subst hcf6
      obtain ⟨rr7, hr7, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨cf7, hcf7, h⟩ := DnsNameRun.bind_ok_inv h
      cases rr7 with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf7
        subst hcf7
        exact (branch_err_absurd err w h).elim
      | Ok u7 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf7
      subst hcf7
      simp only [ok.injEq, core.result.Result.Ok.injEq] at h
      subst h
      cases u7
      obtain ⟨hat6, hfin⟩ := done_inv _ _ hr7
      have hc31 : W3.count = 1#u8 := by rw [hc3, hc0, DnsEncWalk.sat_0_1]
      by_cases hle5 : W5.at.val ≤ record.data.end.val
      · obtain ⟨hn6, hc6, hle6, hle6e, hsz6, hcl6, -⟩ :=
          octets_inv W5 W6 bytes record.data.end hel hle5 ho6
        refine ⟨W1.at, W5.at, 2, sz1.val + sz2.val, W1.rule, W5.rule, W6.rule, le_refl _, hle1,
          hle5, hcl1, hst1, ?_, fun h => absurd h (by omega), by rw [← hat6]; exact hcl6, hfin, ?_,
          fun h => absurd h (by omega), fun _ => ?_, ?_⟩
        · have h2 := SizesPath.cons 0 W3.rule W5.rule W5.rule W3.at after2 W5.at sz2 0 hb1 hr4
            hnt5 (by rw [hat5]; exact SizesPath.nil _ _)
          have h1 := SizesPath.cons 1 W1.rule W3.rule W5.rule W1.at after1 W5.at sz1 (sz2.val + 0)
            hb hr2 hnt3 (by rw [← hat3]; exact h2)
          simpa using h1
        · rw [hc6, hc5, hc31, sat_u8_1_1]
        · rw [hn6, hn5, hc31, hn3, hc0]; simp
        · have h0 : (0#usize : Usize).val = 0 := rfl
          rw [hsz6, hsz5, sat_val, hsz3, sat_val, hsz1, hat6, h0]
          omega
      · have := octets_stuck W5 W6 bytes record.data.end hle5 ho6
        subst this
        rw [hat6] at hle5
        exact absurd (le_refl _) hle5

end DnsEncBack

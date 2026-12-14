import DnsRData.StageRfc

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)

/-! ## Truncated RDATA / OPT (`msg.length < m.record.data.end`)

When the wire message ends before `m.record.data.end`, `runLoop` from `Stage.Data`
never calls `record_done`: it either fails with `out = some (.Err e), stage = .Done`
or consumes all remaining bytes and stays in `stage = .Data, out = none` (so `end`
reports `Flaw::Cut`), always preserving `opt_seen`, `section`, `have`, and `fixed`. -/

/-- Well-formedness invariant on `TailRule` ensuring `TailRule.byte` never panics. -/
def ValidTail : dns_message.TailRule → Prop
  | .Tsig t => (t.part = .Head → t.have.val ≤ 9) ∧ (t.part = .Mac → t.have.val = 0) ∧
      (t.part = .Trailer → t.have.val ≤ 5)
  | _ => True

/-- Well-formedness invariant on `DataRule` at wire offset `off`. -/
def ValidRule (d : dns_message.DataRule) (off : Nat) : Prop :=
  match d with
  | .Failed _ => False
  | .Opaque => True
  | .Characters _ _ _ => True
  | .Naptr _ _ _ => True
  | .A6 => True
  | .Options head _ _ => head.val ≤ 4
  | .Names sk lf tr sc =>
    (lf ≠ 0#u8 → sc = ⟨.Ok false, mkUsize (off + sk.val), 0#u8, 0#u8, none, 0#usize, sc.compressed⟩) ∧
    ValidTail tr

theorem tailRule_new_valid (tl : dns_message.Tail) (tr : dns_message.TailRule)
    (h : dns_message.TailRule.new tl = ok tr) : ValidTail tr := by
  cases tl <;> simp [dns_message.TailRule.new] at h <;> subst h <;> simp [ValidTail]

theorem dataRule_new_valid (kind cls : U16) (len off : Usize) (rule : dns_message.DataRule)
    (h : dns_message.DataRule.new kind cls len off = ok (.Ok rule)) :
    ValidRule rule off.val := by
  by_cases h41 : kind = 41#u16
  · subst h41; simp [dns_message.DataRule.new] at h; subst h; simp [ValidRule]
  by_cases h13 : kind = 13#u16
  · subst h13
    rw [DnsChars.new_chars 13#u16 cls len off (Or.inr rfl), ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; simp [ValidRule]
  by_cases h16 : kind = 16#u16
  · subst h16
    rw [DnsChars.new_chars 16#u16 cls len off (Or.inl rfl), ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; simp [ValidRule]
  rw [dataRule_new_nonchars kind cls len off h41 h13 h16] at h
  split_ifs at h
  · simp at h
  · simp at h; subst h; simp [ValidRule]
  · simp at h; subst h; simp [ValidRule]
  · obtain ⟨o, -, ho⟩ := DnsNameRun.bind_ok_inv h
    cases o with
    | none => simp at ho; subst ho; simp [ValidRule]
    | some lay =>
      obtain ⟨tr, htr, h1⟩ := DnsNameRun.bind_ok_inv ho
      simp only [lift, bind_ok] at h1
      cases hca : Usize.checked_add off (core.convert.num.FromUsizeU8.from lay.skip) with
      | none =>
        simp [hca, core.option.Option.ok_or, Library.result_branch_err,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h1
      | some v =>
        simp only [hca, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
          dns_message.NameScan.new, ok.injEq, core.result.Result.Ok.injEq] at h1
        subst h1
        have hvv : v.val = off.val + lay.skip.val := by
          have hs := Usize.checked_add_bv_spec off (core.convert.num.FromUsizeU8.from lay.skip)
          rw [hca] at hs
          rw [← core.convert.num.FromUsizeU8.from_val_eq lay.skip]
          exact hs.2.1
        have hvle : off.val + lay.skip.val ≤ Usize.max := by rw [← hvv]; scalar_tac
        have hvmk : v = mkUsize (off.val + lay.skip.val) :=
          UScalar.eq_of_val_eq (by rw [hvv, mkUsize_val _ hvle])
        exact ⟨fun _ => by simp [hvmk], tailRule_new_valid _ _ htr⟩

theorem at_name_names (sk lf : U8) (tr : dns_message.TailRule) (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names sk lf tr sc) = ok (sk == 0#u8 && lf != 0#u8) := by
  simp only [dns_message.DataRule.at_name]
  split
  · have h0 : (0#8#uscalar : U8) = 0#u8 := rfl
    by_cases h : lf != 0#u8 <;> simp [h0, h]
  · rename_i hne
    have h0 : sk ≠ 0#u8 := fun h => hne (by rw [h]; rfl)
    simp [h0]

theorem tailRule_run_length_pos (tr : dns_message.TailRule) :
    ∃ rl : Usize, dns_message.TailRule.run_length tr = ok rl ∧ 1 ≤ rl.val := by
  cases tr with
  | Fixed c =>
    simp only [dns_message.TailRule.run_length]
    by_cases h : c != 0#u8
    · rw [ite_eq_left h]
      refine ⟨UScalar.cast .Usize c, rfl, ?_⟩
      rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at h
      have : c.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
      omega
    · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
  | Rest => exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac⟩
  | Bitmaps b =>
    simp only [dns_message.TailRule.run_length]
    split
    · by_cases h : b.left != 0#u8
      · rw [ite_eq_left h]
        refine ⟨UScalar.cast .Usize b.left, rfl, ?_⟩
        rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at h
        have : b.left.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
      · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
    · exact ⟨1#usize, rfl, by decide⟩
  | SvcParams sp =>
    simp only [dns_message.TailRule.run_length]
    split
    · by_cases h : sp.left != 0#u16
      · rw [ite_eq_left h]
        refine ⟨UScalar.cast .Usize sp.left, rfl, ?_⟩
        rw [UScalar.cast_val_eq]; simp only [bne_iff_ne, ne_eq] at h
        have : sp.left.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
        have hb : sp.left.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        rw [Nat.mod_eq_of_lt hb]; omega
      · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
    · exact ⟨1#usize, rfl, by decide⟩
  | Tsig t =>
    simp only [dns_message.TailRule.run_length]
    cases t.part with
    | Head | Trailer | Done => exact ⟨1#usize, rfl, by decide⟩
    | Mac | Other =>
      by_cases h : t.left != 0#u16
      · rw [ite_eq_left h]
        refine ⟨UScalar.cast .Usize t.left, rfl, ?_⟩
        rw [UScalar.cast_val_eq]; simp only [bne_iff_ne, ne_eq] at h
        have : t.left.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
        have hb : t.left.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        rw [Nat.mod_eq_of_lt hb]; omega
      · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
  | Nxt _ => exact ⟨1#usize, rfl, by decide⟩
  | Caa c =>
    simp only [dns_message.TailRule.run_length]
    split
    · exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac⟩
    · exact ⟨1#usize, rfl, by decide⟩

theorem dataRule_run_length_pos (d : dns_message.DataRule) (off : Nat)
    (hv : ValidRule d off) (hnot : dns_message.DataRule.at_name d = ok false) :
    ∃ rl : Usize, dns_message.DataRule.run_length d = ok rl ∧ 1 ≤ rl.val ∧
      (∀ sk lf tr sc, d = .Names sk lf tr sc → sk ≠ 0#u8 → rl.val = sk.val) := by
  cases d with
  | Failed _ => cases hv
  | Opaque =>
    exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac,
      fun _ _ _ _ h => by cases h⟩
  | Characters left _ _ =>
    simp only [dns_message.DataRule.run_length, lift, bind_ok]
    by_cases h : UScalar.cast .Usize left = 0#usize
    · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide, fun _ _ _ _ h => by cases h⟩
    · rw [ite_eq_right h]
      refine ⟨UScalar.cast .Usize left, rfl, ?_, fun _ _ _ _ h => by cases h⟩
      have : (UScalar.cast .Usize left).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
  | Naptr sk lf _ =>
    simp only [dns_message.DataRule.run_length]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs, bind_ok]
      have hne : UScalar.cast .Usize sk ≠ 0#usize := fun h => by
        have hv1 := congrArg UScalar.val h; rw [u8_to_usize_val] at hv1
        simp only [bne_iff_ne, ne_eq] at hs; exact hs (UScalar.eq_of_val_eq hv1)
      rw [ite_eq_right hne]
      refine ⟨UScalar.cast .Usize sk, rfl, ?_, fun _ _ _ _ h => by cases h⟩
      rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at hs
      have : sk.val ≠ 0 := fun hz => hs (UScalar.eq_of_val_eq hz); omega
    · rw [ite_eq_right hs, bind_ok]
      by_cases h : UScalar.cast .Usize lf = 0#usize
      · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide, fun _ _ _ _ h => by cases h⟩
      · rw [ite_eq_right h]
        refine ⟨UScalar.cast .Usize lf, rfl, ?_, fun _ _ _ _ h => by cases h⟩
        have : (UScalar.cast .Usize lf).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
  | A6 => exact ⟨1#usize, by simp [dns_message.DataRule.run_length], by decide, fun _ _ _ _ h => by cases h⟩
  | Options i _ lf =>
    simp only [dns_message.DataRule.run_length]
    split
    · rw [bind_ok]
      by_cases h : UScalar.cast .Usize lf = 0#usize
      · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide, fun _ _ _ _ h => by cases h⟩
      · rw [ite_eq_right h]
        refine ⟨UScalar.cast .Usize lf, rfl, ?_, fun _ _ _ _ h => by cases h⟩
        have : (UScalar.cast .Usize lf).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
    · rw [bind_ok]; exact ⟨1#usize, by simp, by decide, fun _ _ _ _ h => by cases h⟩
  | Names sk lf tr sc =>
    simp only [dns_message.DataRule.run_length]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs]; simp only [lift, bind_ok]
      have hne : UScalar.cast .Usize sk ≠ 0#usize := fun h => by
        have hv1 := congrArg UScalar.val h; rw [u8_to_usize_val] at hv1
        simp only [bne_iff_ne, ne_eq] at hs; exact hs (UScalar.eq_of_val_eq hv1)
      rw [ite_eq_right hne]
      refine ⟨UScalar.cast .Usize sk, rfl, ?_, ?_⟩
      · rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at hs
        have : sk.val ≠ 0 := fun hz => hs (UScalar.eq_of_val_eq hz); omega
      · intro sk' _ _ _ heq _; cases heq; exact u8_to_usize_val sk
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      have hlf0 : lf = 0#u8 := by
        rw [at_name_names] at hnot
        simp only [hsk0, beq_self_eq_true, Bool.true_and, ok.injEq, bne_eq_false_iff_eq] at hnot
        exact hnot
      rw [ite_eq_right hs, ite_eq_right (by simp [hlf0])]
      obtain ⟨rl, hrl, hpos⟩ := tailRule_run_length_pos tr
      exact ⟨rl, hrl, hpos, fun _ _ _ _ heq hne => by cases heq; exact absurd hsk0 hne⟩

theorem tailRule_skip_valid (tr : dns_message.TailRule) (k : Usize) (hv : ValidTail tr) :
    ∃ tr', dns_message.TailRule.skip tr k = ok tr' ∧ ValidTail tr' := by
  cases tr with
  | Fixed _ | Rest | Bitmaps _ | SvcParams _ | Nxt _ | Caa _ =>
    simp [dns_message.TailRule.skip, lift, ValidTail]
  | Tsig t =>
    exact ⟨.Tsig { t with left := core.num.U16.saturating_sub t.left (UScalar.cast .U16 k) },
      by simp [dns_message.TailRule.skip, lift], hv⟩

theorem dataRule_skip_valid (d : dns_message.DataRule) (off : Nat) (k : Usize)
    (hv : ValidRule d off) (hnot : dns_message.DataRule.at_name d = ok false)
    (hk : ∀ sk lf tr sc, d = .Names sk lf tr sc → sk ≠ 0#u8 → k.val < sk.val) :
    ∃ d', dns_message.DataRule.skip d k = ok d' ∧ ValidRule d' (off + k.val) ∧
      dns_message.DataRule.at_name d' = ok false := by
  cases d with
  | Failed _ => cases hv
  | Opaque => exact ⟨.Opaque, rfl, trivial, rfl⟩
  | Characters l c p =>
    simp [dns_message.DataRule.skip, lift, ValidRule, dns_message.DataRule.at_name]
  | Naptr sk lf st =>
    by_cases hs : sk != 0#u8 <;>
      simp [dns_message.DataRule.skip, hs, lift, ValidRule, dns_message.DataRule.at_name]
  | A6 => exact ⟨.A6, rfl, trivial, rfl⟩
  | Options head len left =>
    exact ⟨.Options head len (core.num.U16.saturating_sub left (UScalar.cast .U16 k)),
      by simp [dns_message.DataRule.skip, lift], hv, rfl⟩
  | Names sk lf tr sc =>
    simp only [dns_message.DataRule.skip]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs]; simp only [lift, bind_ok]
      have hne : sk ≠ 0#u8 := by simp only [bne_iff_ne, ne_eq] at hs; exact hs
      have hklt := hk sk lf tr sc rfl hne
      have hsk256 : sk.val < 256 := by scalar_tac
      have hkv : (UScalar.cast .U8 k).val = k.val := u8_cast_val k (by omega)
      have hsub : (core.num.U8.saturating_sub sk (UScalar.cast .U8 k)).val = sk.val - k.val := by
        rw [DnsName.u8_sat_sub_val, hkv]
      have hsub_ne : core.num.U8.saturating_sub sk (UScalar.cast .U8 k) ≠ 0#u8 := fun h => by
        have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
      refine ⟨_, rfl, ⟨fun hlf => ?_, hv.2⟩, ?_⟩
      · have hsum : off + k.val + (core.num.U8.saturating_sub sk (UScalar.cast .U8 k)).val = off + sk.val := by
          rw [hsub]; omega
        rw [hsum]; exact hv.1 hlf
      · rw [at_name_names]; simp [hsub_ne]
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      have hlf0 : lf = 0#u8 := by
        rw [at_name_names] at hnot
        simp only [hsk0, beq_self_eq_true, Bool.true_and, ok.injEq, bne_eq_false_iff_eq] at hnot
        exact hnot
      rw [ite_eq_right hs, ite_eq_right (by simp [hlf0])]
      obtain ⟨tr', htr', hv'⟩ := tailRule_skip_valid tr k hv.2
      rw [htr', bind_ok]
      exact ⟨_, rfl, ⟨fun h => absurd hlf0 h, hv'⟩, by rw [at_name_names]; simp [hsk0, hlf0]⟩

theorem tailRule_byte_valid (tr : dns_message.TailRule) (b : U8) (hv : ValidTail tr) :
    ∃ r tr', dns_message.TailRule.byte tr b = ok (r, tr') ∧ ValidTail tr' := by
  cases tr with
  | Fixed left =>
    simp only [dns_message.TailRule.byte]
    by_cases h0 : left = 0#u8
    · rw [ite_eq_left h0]; exact ⟨_, _, rfl, trivial⟩
    · rw [ite_eq_right h0]
      have hpos : 1 ≤ left.val := by
        have : left.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq hz); omega
      obtain ⟨l1, hl1, _⟩ := Library.ok_of_spec (U8.sub_spec (x := left) (y := 1#u8) (by simpa using hpos))
      rw [hl1, bind_ok]; exact ⟨_, _, rfl, trivial⟩
  | Rest => exact ⟨_, _, rfl, trivial⟩
  | Bitmaps bm =>
    simp only [dns_message.TailRule.byte, dns_message.Bitmaps.byte]
    split
    · cases bm.previous with
      | none => simp [ValidTail]
      | some before => by_cases h : b ≤ before <;> simp [h, ValidTail]
    · by_cases h0 : b = 0#u8
      · simp [h0, ValidTail]
      · by_cases h32 : b > 32#u8 <;> simp [h0, h32, ValidTail]
    · simp only [lift, bind_ok]
      by_cases hi : core.num.U8.saturating_sub bm.left 1#u8 = 0#u8
      · by_cases hb : b = 0#u8 <;> simp [hi, hb, ValidTail]
      · simp [hi, ValidTail]
  | SvcParams sp =>
    simp only [dns_message.TailRule.byte, dns_message.SvcParams.byte]
    split
    · simp [lift, ValidTail]
    · obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
        (U16.ShiftLeft_IScalar_spec (x := sp.key) (y := 8#i32) (by decide) (by decide))
      simp [hs1, lift, ValidTail]
    · obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
        (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
      simp [hs1, lift, ValidTail]
    · simp only [lift, bind_ok]
      cases sp.previous with
      | none => by_cases h0 : (sp.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [h0, ValidTail]
      | some before =>
        by_cases hle : sp.key ≤ before
        · simp [hle, ValidTail]
        · by_cases h0 : (sp.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [hle, h0, ValidTail]
    · simp only [lift, bind_ok]
      by_cases h0 : core.num.U16.saturating_sub sp.left 1#u16 = 0#u16 <;> simp [h0, ValidTail]
  | Tsig t =>
    simp only [dns_message.TailRule.byte, dns_message.Tsig.byte]
    cases hp : t.part with
    | Head =>
      have h9 := hv.1 hp
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
        (U8.add_spec (x := t.have) (y := 1#u8) (by rw [U8.max_eq]; simp; omega))
      rw [hi, bind_ok]
      by_cases h9e : i = 9#u8
      · rw [ite_eq_left h9e]
        obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
          (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
        simp [lift, hs1, ValidTail, h9e]
      · rw [ite_eq_right h9e]
        by_cases h10 : i = 10#u8
        · rw [ite_eq_left h10]; simp only [lift, bind_ok]
          by_cases hz : (t.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [hz, ValidTail]
        · rw [ite_eq_right h10]
          have hi9 : i.val ≤ 9 := by
            have hne10 : i.val ≠ 10 := fun h => h10 (UScalar.eq_of_val_eq h)
            simp at hiv; omega
          simp [ValidTail, hp, hi9]
    | Mac =>
      have h0 := hv.2.1 hp
      simp only [lift, bind_ok]
      by_cases hz : core.num.U16.saturating_sub t.left 1#u16 = 0#u16 <;> simp [hz, ValidTail, hp, h0]
    | Trailer =>
      have h5 := hv.2.2 hp
      simp only [hp]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
        (U8.add_spec (x := t.have) (y := 1#u8) (by rw [U8.max_eq]; simp; omega))
      rw [hi, bind_ok]
      by_cases h5e : i = 5#u8
      · rw [ite_eq_left h5e]
        obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
          (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
        simp [lift, hs1, ValidTail, h5e]
      · rw [ite_eq_right h5e]
        by_cases h6 : i = 6#u8
        · rw [ite_eq_left h6]; simp only [lift, bind_ok]
          by_cases hz : (t.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [hz, ValidTail]
        · rw [ite_eq_right h6]
          have hi5 : i.val ≤ 5 := by
            have hne6 : i.val ≠ 6 := fun h => h6 (UScalar.eq_of_val_eq h)
            simp at hiv; omega
          simp [ValidTail, hp, hi5]
    | Other =>
      simp only [lift, bind_ok]
      by_cases hz : core.num.U16.saturating_sub t.left 1#u16 = 0#u16 <;> simp [hz, ValidTail, hp]
    | Done => simp [ValidTail, hp]
  | Nxt nxt =>
    simp only [dns_message.TailRule.byte, dns_message.Nxt.byte]
    by_cases h0 : nxt.count = 0#u16 <;> by_cases h3 : nxt.count = 3#u16 <;>
      simp [h0, h3, lift, ValidTail]
  | Caa c =>
    simp only [dns_message.TailRule.byte, dns_message.Caa.byte]
    split
    · simp [ValidTail]
    · by_cases h0 : b = 0#u8 <;> simp [h0, ValidTail]
    · obtain ⟨al, hal⟩ : ∃ al, dns_message.ascii_alphanumeric b = ok al := by
        unfold dns_message.ascii_alphanumeric
        repeat (split_ifs <;> try exact ⟨_, rfl⟩)
      rw [hal, bind_ok]
      cases al with
      | false => simp [ValidTail]
      | true =>
        simp only [lift, bind_ok]
        by_cases h0 : core.num.U8.saturating_sub c.left 1#u8 = 0#u8 <;> simp [h0, ValidTail]
    · simp [ValidTail]

theorem dataRule_plain_byte_valid (d : dns_message.DataRule) (b : U8) (off : Usize)
    (hv : ValidRule d off.val) (hnot : dns_message.DataRule.at_name d = ok false)
    (hmax : off.val + 20 ≤ Usize.max) :
    ∃ r d', dns_message.DataRule.plain_byte d b off = ok (r, d') ∧
      (r = .Ok () → ValidRule d' (off.val + 1)) := by
  cases d with
  | Failed _ => cases hv
  | Opaque => exact ⟨_, _, rfl, fun _ => trivial⟩
  | Characters left count pair =>
    simp only [dns_message.DataRule.plain_byte]
    by_cases hl : left != 0#u8
    · rw [ite_eq_left hl]; simp only [lift, bind_ok]; exact ⟨_, _, rfl, fun _ => trivial⟩
    · rw [ite_eq_right hl]; simp only [lift, bind_ok]
      cases hca : Usize.checked_add count 1#usize with
      | none =>
        simp [core.option.Option.ok_or, Library.result_branch_err,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some v =>
        simp only [core.option.Option.ok_or, Library.result_branch_ok, bind_ok]
        cases pair with
        | false => exact ⟨_, _, rfl, fun _ => trivial⟩
        | true => by_cases hv2 : v > 2#usize <;> simp [hv2, ValidRule]
  | Naptr sk lf st =>
    simp only [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte]
    obtain ⟨sk1, lf1, st1, hstep⟩ : ∃ sk1 lf1 st1,
        (if sk != 0#u8 then do
          let skip2 ← lift (core.num.U8.saturating_sub sk 1#u8); ok (skip2, lf, st)
         else do
          let (i, i1) ← if lf != 0#u8 then do
            let left2 ← lift (core.num.U8.saturating_sub lf 1#u8); ok (left2, st)
            else do let strings2 ← lift (core.num.U8.saturating_add st 1#u8); ok (b, strings2)
          ok (sk, i, i1)) = ok (sk1, lf1, st1) := by
      by_cases hs : sk != 0#u8
      · exact ⟨core.num.U8.saturating_sub sk 1#u8, lf, st, by simp [hs, lift]⟩
      · by_cases hl : lf != 0#u8
        · exact ⟨sk, core.num.U8.saturating_sub lf 1#u8, st, by simp [hs, hl, lift]⟩
        · exact ⟨sk, b, core.num.U8.saturating_add st 1#u8, by simp [hs, hl, lift]⟩
    rw [hstep, bind_ok]
    by_cases h1 : sk1 = 0#u8
    · by_cases h2 : lf1 = 0#u8
      · by_cases h3 : st1 = 3#u8
        · obtain ⟨o1, ho1, ho1v⟩ := DnsData.usize_succ_some off (by omega)
          have homk : o1 = mkUsize (off.val + 1 + (0#u8 : U8).val) :=
            UScalar.eq_of_val_eq (by rw [ho1v, mkUsize_val _ (by simp; omega)]; simp)
          refine ⟨.Ok (), .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, .Allowed⟩, ?_,
            fun _ => ⟨fun _ => by simp [homk], trivial⟩⟩
          simp [h1, h2, h3, lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, dns_message.NameScan.new]
        · exact ⟨.Ok (), .Naptr sk1 lf1 st1, by simp [h1, h2, h3], fun _ => trivial⟩
      · exact ⟨.Ok (), .Naptr sk1 lf1 st1, by simp [h1, h2], fun _ => trivial⟩
    · exact ⟨.Ok (), .Naptr sk1 lf1 st1, by simp [h1], fun _ => trivial⟩
  | A6 =>
    simp only [dns_message.DataRule.plain_byte, dns_message.DataRule.a6_byte]
    by_cases h128 : b > 128#u8
    · rw [ite_eq_left h128]; exact ⟨_, _, rfl, fun h => by cases h⟩
    · rw [ite_eq_right h128]
      have hble : b.val ≤ 128 := by simp only [GT.gt, UScalar.lt_equiv] at h128; simp at h128; omega
      obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (U8.div_spec (x := b) (y := 8#u8) (by decide))
      have hqle : q.val ≤ 16 := by simp at hqv; omega
      obtain ⟨suf, hsuf, hsufv⟩ := Library.ok_of_spec (U8.sub_spec (x := 16#u8) (y := q) (by simp; omega))
      have hsufle : suf.val ≤ 16 := by simp at hsufv; omega
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := 1#usize) (y := UScalar.cast .Usize suf) (by rw [u8_to_usize_val]; simp; omega))
      have hi2v' : i2.val = 1 + suf.val := by rw [u8_to_usize_val] at hi2v; simpa using hi2v
      obtain ⟨nm, hnm, hnmv⟩ := DnsName.usize_add_some off i2 (by omega)
      rw [hq, bind_ok, hsuf, bind_ok]
      simp only [lift, bind_ok, hi2, hnm]
      have hmk : nm = mkUsize (off.val + 1 + suf.val) :=
        UScalar.eq_of_val_eq (by rw [hnmv, hi2v', mkUsize_val _ (by omega)]; omega)
      by_cases hb0 : b = 0#u8 <;>
        (simp only [hb0, ↓reduceIte, bind_ok, dns_message.NameScan.new];
         exact ⟨_, _, rfl, fun _ => ⟨fun _ => by simp [hmk], trivial⟩⟩)
  | Options head len left =>
    simp only [dns_message.DataRule.plain_byte]
    by_cases h4 : head = 4#u8
    · rw [ite_eq_left h4]; simp only [lift, bind_ok]
      by_cases hz : core.num.U16.saturating_sub left 1#u16 = 0#u16
      · rw [ite_eq_left hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule]⟩
      · rw [ite_eq_right hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule, h4]⟩
    · rw [ite_eq_right h4]
      have hlt4 : head.val < 4 := by
        have hne4 : head.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
        have : head.val ≤ 4 := hv; omega
      obtain ⟨len1, hlen1⟩ : ∃ len1,
          (if head = 2#u8 then do
            let i ← lift (core.convert.num.FromU16U8.from b); i <<< 8#i32
           else if head = 3#u8 then do
            let i ← lift (core.convert.num.FromU16U8.from b); ok (len ||| i)
           else ok len) = ok len1 := by
        by_cases h2 : head = 2#u8
        · obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
            (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
          exact ⟨s1, by simp [h2, lift, hs1]⟩
        · by_cases h3 : head = 3#u8
          · exact ⟨len ||| core.convert.num.FromU16U8.from b, by simp [h2, h3, lift]⟩
          · exact ⟨len, by simp [h2, h3, lift]⟩
      obtain ⟨hd1, hhd1, hhd1v⟩ := Library.ok_of_spec
        (U8.add_spec (x := head) (y := 1#u8) (by rw [U8.max_eq]; simp; omega))
      rw [hlen1, bind_ok, hhd1, bind_ok]
      by_cases he4 : hd1 = 4#u8
      · rw [ite_eq_left he4]
        by_cases hz : len1 = 0#u16
        · rw [ite_eq_left hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule]⟩
        · rw [ite_eq_right hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule, he4]⟩
      · rw [ite_eq_right he4]
        exact ⟨_, _, rfl, fun _ => by simp only [ValidRule]; simp at hhd1v; omega⟩
  | Names sk lf tr sc =>
    simp only [dns_message.DataRule.plain_byte]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs]; simp only [lift, bind_ok]
      have hne : sk ≠ 0#u8 := by simp only [bne_iff_ne, ne_eq] at hs; exact hs
      have hpos : 1 ≤ sk.val := by
        have : sk.val ≠ 0 := fun hz => hne (UScalar.eq_of_val_eq hz); omega
      refine ⟨_, _, rfl, fun _ => ⟨fun hlf => ?_, hv.2⟩⟩
      have hsub : (core.num.U8.saturating_sub sk 1#u8).val = sk.val - 1 := by
        rw [DnsName.u8_sat_sub_val]; rfl
      have hsum : off.val + 1 + (core.num.U8.saturating_sub sk 1#u8).val = off.val + sk.val := by
        rw [hsub]; omega
      rw [hsum]; exact hv.1 hlf
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      have hlf0 : lf = 0#u8 := by
        rw [at_name_names] at hnot
        simp only [hsk0, beq_self_eq_true, Bool.true_and, ok.injEq, bne_eq_false_iff_eq] at hnot
        exact hnot
      rw [ite_eq_right hs, ite_eq_right (by simp [hlf0])]
      obtain ⟨r, tr', htb, hv'⟩ := tailRule_byte_valid tr b hv.2
      rw [htb, bind_ok]
      cases r with
      | Ok u =>
        exact ⟨.Ok (), .Names sk lf tr' sc, by simp [Library.result_branch_ok],
          fun _ => ⟨fun h => absurd hlf0 h, hv'⟩⟩
      | Err e =>
        exact ⟨.Err e, .Names sk lf tr' sc,
          by simp [Library.result_branch_err,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from],
          fun h => by cases h⟩

theorem ord_usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.min]
  split_ifs with h
  · have : b.val < a.val := by simpa [UScalar.lt_equiv] using h
    omega
  · have : ¬ (b.val < a.val) := by simpa [UScalar.lt_equiv] using h
    omega

theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have h := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem data_stage_truncated (msg : List U8) (bytes : Slice U8) (m : RM) (taken : Usize)
    (tbl : Dns.Table) (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val)
    (h12 : 12 ≤ m.offset.val)
    (hs : m.stage = .Data) (ho : m.out = none) (hv : ValidRule m.data m.offset.val)
    (hle : m.offset.val ≤ msg.length) (hcut : msg.length < m.record.data.end.val)
    (hmax : m.record.data.end.val + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = msg.drop m.offset.val)
    (htle : taken.val ≤ bytes.val.length) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧
      m'.have = m.have ∧ m'.fixed = m.fixed ∧ 12 ≤ m'.offset.val ∧
      ((∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done) ∨
       (m'.out = none ∧ m'.stage = .Data ∧ t.val = bytes.val.length)) := by
  suffices hgen : ∀ (n : Nat) (m : RM) (taken : Usize) (tbl : Dns.Table),
      msg.length - m.offset.val = n →
      TableRep m.lengths tbl → Prior tbl m.offset.val → 12 ≤ m.offset.val →
      m.stage = .Data → m.out = none → ValidRule m.data m.offset.val →
      m.offset.val ≤ msg.length → msg.length < m.record.data.end.val →
      m.record.data.end.val + 32 ≤ Usize.max →
      bytes.val.drop taken.val = msg.drop m.offset.val → taken.val ≤ bytes.val.length →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧
        m'.have = m.have ∧ m'.fixed = m.fixed ∧ 12 ≤ m'.offset.val ∧
        ((∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done) ∨
         (m'.out = none ∧ m'.stage = .Data ∧ t.val = bytes.val.length)) by
    exact hgen (msg.length - m.offset.val) m taken tbl rfl hrep hprior h12 hs ho hv hle hcut hmax hdrop htle
  have hbl_max : bytes.val.length ≤ Usize.max := by scalar_tac
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m taken tbl hn hrep hprior h12 hs ho hv hle hcut hmax hdrop htle
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
    simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
  have hlen_rem : bytes.val.length - taken.val = n := by
    have := congrArg List.length hdrop; simp at this; omega
  have hget_rem : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      bytes { start := taken } = ok (some (Slice.drop bytes taken)) :=
    DnsData.get_from bytes taken htle
  have hrem_val : (Slice.drop bytes taken).val = msg.drop m.offset.val := by
    simpa [Slice.drop] using hdrop
  have hrem_len : (Slice.drop bytes taken).length = n := by
    simp [Slice.length, hrem_val]; omega
  have hend_val : (core.num.Usize.saturating_sub m.record.data.end m.offset).val =
      m.record.data.end.val - m.offset.val := usize_sat_sub_val _ _
  have hat_ex : ∃ b, dns_message.DataRule.at_name m.data = ok b := by
    cases m.data with
    | Names sk lf tr sc => exact ⟨_, at_name_names sk lf tr sc⟩
    | _ => exact ⟨false, rfl⟩
  -- Empty remainder (`n = 0`): `run_stage` returns `(0, m)` and `run_loop` stops!
  by_cases hn0 : n = 0
  · have hrem_nil : (Slice.drop bytes taken).val = [] := by
      rw [← List.length_eq_zero_iff]; exact hrem_len.trans hn0
    have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
        (Slice.drop bytes taken) 0#usize = ok none := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hrem_nil]
    obtain ⟨part0, htake0, hpart0_val⟩ := DnsData.get_to (Slice.drop bytes taken) 0#usize (by simp)
    have hpart0_nil : part0.val = [] := by rw [hpart0_val]; simp
    have hrm0 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (0#usize, m) := by
      unfold dns_message.ReadMessage.run_data
      obtain ⟨b, hb⟩ := hat_ex
      simp only [lift, bind_ok, hb]
      cases b with
      | true =>
        cases hd : m.data with
        | Failed _ | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Options _ _ _ =>
          simp [hd, dns_message.DataRule.at_name] at hb
        | Names sk lf tr sc =>
          rw [hd, at_name_names, ok.injEq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
          obtain ⟨rfl, hlf0⟩ := hb
          have hsc : sc.result = .Ok false := by rw [hd] at hv; rw [hv.1 hlf0]
          have hmin0 : core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken))
              (core.num.Usize.saturating_sub m.record.data.end m.offset) = 0#usize := by
            apply UScalar.eq_of_val_eq
            simp [core.cmp.impls.OrdUsize.min, Slice.len_val, hrem_len, hlen_rem, hn0]
          have hnr0 : dns_message.NameScan.run sc part0 m.offset m.lengths m.labels =
              ok (0#usize, sc, m.lengths, m.labels) := by
            rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]
            have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
                part0 0#usize = ok none := by
              simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hpart0_nil]
            cases sc; simp_all
          have hdn0 : (dns_message.DataRule.Names 0#u8 lf tr sc).run_name part0 m.offset m.lengths m.labels =
              ok (0#usize, .Names 0#u8 lf tr sc, m.lengths, m.labels) := by
            unfold dns_message.DataRule.run_name
            simp [hnr0, hsc]
          have hsat0 : core.num.Usize.saturating_add m.offset 0#usize = m.offset := by
            apply UScalar.eq_of_val_eq
            rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; omega
          have hneE : m.offset ≠ m.record.data.end := fun h => by
            have := congrArg UScalar.val h; omega
          simp [hd, lift, hmin0, htake0, hdn0, hsat0, hneE, dns_message.ReadMessage.settle]
          cases m; simp at hd; subst hd; rfl
      | false =>
        obtain ⟨rl, hrl, -, -⟩ := dataRule_run_length_pos m.data m.offset.val hv hb
        have hmin0 : core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min
            (Slice.len (Slice.drop bytes taken)) rl)
            (core.num.Usize.saturating_sub m.record.data.end m.offset) = 0#usize := by
          apply UScalar.eq_of_val_eq
          rw [ord_usize_min_val, ord_usize_min_val, Slice.len_val, hrem_len, hn0]
          simp
        have hcs0 : Usize.checked_sub 0#usize 1#usize = none := by
          have hsub := Usize.checked_sub_bv_spec 0#usize 1#usize
          split at hsub
          · simp at hsub
          · assumption
        simp [lift, hrl, hmin0, htake0, hcs0]
    refine ⟨taken, m, ?_, rfl, rfl, rfl, rfl, h12, Or.inr ⟨ho, hs, by omega⟩⟩
    conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    have hsat : core.num.Usize.saturating_add taken 0#usize = taken := by
      apply UScalar.eq_of_val_eq
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp
      omega
    simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrm0, hget0, lift, hsat]
    rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    simp
  -- Non-empty remainder (`n > 0`):
  have hn_pos : 0 < n := by omega
  obtain ⟨b, hb⟩ := hat_ex
  cases b with
  | true =>
    cases hd : m.data with
    | Failed _ | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Options _ _ _ =>
      simp [hd, dns_message.DataRule.at_name] at hb
    | Names sk lf tr sc =>
      rw [hd, at_name_names, ok.injEq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
      obtain ⟨rfl, hlf0⟩ := hb
      rw [hd] at hv
      have hsc_eq : sc = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, sc.compressed⟩ := by
        have h1 := hv.1 hlf0
        have hmk : mkUsize (m.offset.val + (0#u8 : U8).val) = m.offset :=
          UScalar.eq_of_val_eq (by rw [mkUsize_val _ (by simp; omega)]; simp)
        rw [hmk] at h1; exact h1
      have hmin : (core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken))
          (core.num.Usize.saturating_sub m.record.data.end m.offset)).val = n := by
        rw [ord_usize_min_val, Slice.len_val, hrem_len, hend_val]; omega
      obtain ⟨part, hget_part, hpart_take⟩ := DnsData.get_to (Slice.drop bytes taken)
        (core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken))
          (core.num.Usize.saturating_sub m.record.data.end m.offset)) (by rw [hmin, Slice.drop]; simp; omega)
      have hpart_val : part.val = (msg.drop m.offset.val).take (msg.length - m.offset.val) := by
        rw [hpart_take, hrem_val, hmin, hn]
      obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg m.offset msg.length sc.compressed
        tbl m.lengths m.labels hrep hprior (le_refl _) (by omega)
      have hmax_part : m.offset.val + part.val.length ≤ Usize.max := by
        rw [hpart_val]; simp; omega
      obtain ⟨t, hnr, hst_off, htle_part, hopen_all⟩ := DnsNameRun.run_fold _ part m.offset
        m.lengths m.labels hmax_part st (by rw [hpart_val]; exact hfold)
      have hnr' : dns_message.NameScan.run sc part m.offset m.lengths m.labels =
          ok (t, st.1, st.2.1, st.2.2.1) := by
        rw [hsc_eq]; exact hnr
      have ht_le_n : t.val ≤ n := by rw [hpart_val] at htle_part; simp at htle_part; omega
      have ho_val : (core.num.Usize.saturating_add m.offset t).val = m.offset.val + t.val := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
      have hneE : core.num.Usize.saturating_add m.offset t ≠ m.record.data.end := fun h => by
        have := congrArg UScalar.val h; rw [ho_val] at this; omega
      have ht_pos : 0 < t.val := by
        have hlt_off : m.offset.val < st.2.2.2.val :=
          (nameScan_fold_props part.val _ st hmax_part (by rw [hpart_val]; exact hfold)).2.2 rfl
            (by intro hnil; have := congrArg List.length hnil; rw [hpart_val] at this; simp at this; omega)
        omega
      have ht_val_nz : t.val ≠ 0 := by omega
      have ht_ne0 : t != 0#usize := by
        simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at ht_pos; simp at ht_pos
      have ht1_val : (core.num.Usize.saturating_add taken t).val = taken.val + t.val := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
      have hcomp_st : st.1.compressed = sc.compressed :=
        (nameScan_fold_props part.val _ st hmax_part (by rw [hpart_val]; exact hfold)).1
      have hat_m : dns_message.DataRule.at_name m.data = ok true := by
        rw [hd, at_name_names]; simp [hlf0]
      rcases hres : st.1.result with (_ | _) | err
      · -- Still open (`Ok false`): consumed ALL `n` bytes (`t.val = n`), next iteration stops at empty!
        have ht_eq_n : t.val = n := by
          have := hopen_all hres; rw [hpart_val] at this; simp at this; omega
        let m1 : RM := { m with
          lengths := st.2.1,
          offset := core.num.Usize.saturating_add m.offset t,
          labels := st.2.2.1,
          data := .Names 0#u8 lf tr st.1 }
        have hdn1 : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
            ok (t, .Names 0#u8 lf tr st.1, st.2.1, st.2.2.1) := by
          rw [hd]; unfold dns_message.DataRule.run_name; simp [hnr', hres]
        have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (t, m1) := by
          simp [dns_message.ReadMessage.run_data, lift, hat_m, hget_part, hdn1, hneE,
            dns_message.ReadMessage.settle, m1]
        let tk1 := core.num.Usize.saturating_add taken t
        have htk1_end : tk1.val = bytes.val.length := by rw [ht1_val, ht_eq_n]; omega
        have hget_rem1 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            bytes { start := tk1 } = ok (some (Slice.drop bytes tk1)) :=
          DnsData.get_from bytes tk1 (by omega)
        have hrem1_nil : (Slice.drop bytes tk1).val = [] := by
          simp [Slice.drop, htk1_end]
        have hget0_1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
            (Slice.drop bytes tk1) 0#usize = ok none := by
          simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hrem1_nil]
        obtain ⟨part0_1, htake0_1, hpart0_1_val⟩ := DnsData.get_to (Slice.drop bytes tk1) 0#usize (by simp)
        have hpart0_1_nil : part0_1.val = [] := by rw [hpart0_1_val]; simp
        have hmin0_1 : core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes tk1))
            (core.num.Usize.saturating_sub m1.record.data.end m1.offset) = 0#usize := by
          apply UScalar.eq_of_val_eq
          rw [ord_usize_min_val, Slice.len_val, Slice.length, hrem1_nil]
          simp
        have hnr0_1 : dns_message.NameScan.run st.1 part0_1 m1.offset m1.lengths m1.labels =
            ok (0#usize, st.1, m1.lengths, m1.labels) := by
          rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]
          have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
              part0_1 0#usize = ok none := by
            simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hpart0_1_nil]
          cases hst1 : st.1
          simp only [hst1] at hres
          simp [hres, hg0]
        have hsat0_1 : core.num.Usize.saturating_add m1.offset 0#usize = m1.offset := by
          apply UScalar.eq_of_val_eq
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp [m1, ho_val]; omega
        have hneE1 : m1.offset ≠ m1.record.data.end := hneE
        have hdn0_1 : dns_message.DataRule.run_name m1.data part0_1 m1.offset m1.lengths m1.labels =
            ok (0#usize, .Names 0#u8 lf tr st.1, m1.lengths, m1.labels) := by
          change dns_message.DataRule.run_name (.Names 0#u8 lf tr st.1) part0_1 m1.offset m1.lengths m1.labels = _
          unfold dns_message.DataRule.run_name; simp [hnr0_1, hres]
        have hrd0_1 : dns_message.ReadMessage.run_data m1 (Slice.drop bytes tk1) = ok (0#usize, m1) := by
          have hat1 : dns_message.DataRule.at_name m1.data = ok true := by
            simp only [m1]; rw [at_name_names]; simp [hlf0]
          simp [dns_message.ReadMessage.run_data, lift, hat1, hmin0_1, htake0_1, hdn0_1, hsat0_1, hneE1,
            dns_message.ReadMessage.settle]
          rfl
        have hsat_tk1 : core.num.Usize.saturating_add tk1 0#usize = tk1 := by
          apply UScalar.eq_of_val_eq
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp [htk1_end, hbl_max]
        have hfull1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m1 = ok false := by
          simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, m1, hs, ho]
        refine ⟨tk1, m1, ?_, rfl, rfl, rfl, rfl, by simp [m1, ho_val]; omega, Or.inr ⟨ho, hs, htk1_end⟩⟩
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, ht_ne0, ht_val_nz, lift]
        change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop m1 bytes tk1 true = ok (tk1, m1)
        conv_lhs => rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull1, hget_rem1, dns_message.ReadMessage.run_stage, show m1.stage = .Data from hs,
          hrd0_1, hget0_1, lift, hsat_tk1]
        rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp
      · -- Name completed (`Ok true`): decodeName succeeded, update `tbl` and recurse on `n - t < n`!
        revert hout
        cases hdn : Dns.decodeName wire(msg) (DnsName.tblRead sc.compressed tbl) msg.length m.offset.val with
        | error _ => intro h; exact absurd hres h
        | ok rdn =>
          obtain ⟨_, e, tbl'⟩ := rdn
          rintro ⟨-, he_eq, hrep'⟩
          let o1 := core.num.Usize.saturating_add m.offset t
          have ho1e : o1.val = e := by rw [ho_val, ← hst_off, he_eq]
          let lf1 := core.num.U8.saturating_sub lf 1#u8
          let m1 : RM := { m with
            lengths := st.2.1,
            offset := o1,
            labels := st.2.2.1,
            data := .Names 0#u8 lf1 tr ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, sc.compressed⟩ }
          have hdn1 : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
              ok (t, .Names 0#u8 lf1 tr ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, sc.compressed⟩,
                  st.2.1, st.2.2.1) := by
            rw [hd]; unfold dns_message.DataRule.run_name
            simp [hnr', hres, dns_message.DataRule.name_taken, hcomp_st, dns_message.NameScan.new, o1, lf1, lift]
          have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (t, m1) := by
            simp [dns_message.ReadMessage.run_data, lift, hat_m, hget_part, hdn1, hneE,
              dns_message.ReadMessage.settle, m1, o1, lf1]
          let tk1 := core.num.Usize.saturating_add taken t
          have hstep : runLoop m bytes taken true = runLoop m1 bytes tk1 true := by
            conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
            simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, ht_ne0, ht_val_nz, lift, runLoop, tk1]
          have hprior' : Prior (tbl' ++ DnsName.extra sc.compressed tbl) o1.val := by
            rw [ho1e]
            intro p hp
            simp only [List.mem_append] at hp
            rcases hp with hp | hp
            · exact (decodeName_bounds wire(msg) (DnsName.tblRead sc.compressed tbl) msg.length
                m.offset.val h12 (fun q hq => by
                  cases hc : sc.compressed <;> simp [DnsName.tblRead, hc] at hq
                  exact hprior q hq) _ _ _ hdn).2.2 p hp
            · cases hc : sc.compressed <;> simp [DnsName.extra, hc] at hp
              have := hprior p hp
              have := (decodeName_bounds wire(msg) (DnsName.tblRead sc.compressed tbl) msg.length
                m.offset.val h12 (fun q hq => by
                  cases hc2 : sc.compressed <;> simp [DnsName.tblRead, hc2] at hq
                  exact hprior q hq) _ _ _ hdn).1
              omega
          have hv1 : ValidRule m1.data m1.offset.val := by
            refine ⟨fun _ => ?_, hv.2⟩
            have hmk : mkUsize o1.val = o1 := UScalar.eq_of_val_eq (mkUsize_val _ (by omega))
            simp [m1, hmk]
          have hdrop1 : bytes.val.drop tk1.val = msg.drop m1.offset.val := by
            rw [ht1_val, ← List.drop_drop, hdrop, List.drop_drop, ho_val]
          obtain ⟨tf, mf, hloop, hopt, hsec, hhv, hfx, hoff12, hout1⟩ :=
            ih (msg.length - m1.offset.val) (by simp only [m1, ho_val]; omega) m1 tk1
              (tbl' ++ DnsName.extra sc.compressed tbl) rfl hrep' hprior' (by simp only [m1, ho_val]; omega)
              hs ho hv1 (by simp only [m1, ho_val]; omega) hcut hmax hdrop1 (by rw [ht1_val]; omega)
          exact ⟨tf, mf, by rw [hstep, hloop], hopt, hsec, hhv, hfx, hoff12, hout1⟩
      · -- Name failed (`Err err`): settles to `Stage.Done, out = some (.Err err)`!
        let m1 : RM := { m with
          lengths := st.2.1,
          offset := core.num.Usize.saturating_add m.offset t,
          stage := .Done,
          labels := st.2.2.1,
          data := .Failed err,
          out := some (.Err err) }
        have hdn1 : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
            ok (t, .Failed err, st.2.1, st.2.2.1) := by
          rw [hd]; unfold dns_message.DataRule.run_name; simp [hnr', hres]
        have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (t, m1) := by
          simp [dns_message.ReadMessage.run_data, lift, hat_m, hget_part, hdn1,
            dns_message.ReadMessage.settle, m1]
        refine ⟨core.num.Usize.saturating_add taken t, m1, ?_, rfl, rfl, rfl, rfl,
          by simp [m1, ho_val]; omega, Or.inl ⟨err, rfl, rfl⟩⟩
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, ht_ne0, ht_val_nz, lift]
        exact DnsData.loop_out m1 bytes _ (.Err err) rfl
  | false =>
    obtain ⟨rl, hrl, hrl_pos, hrl_names⟩ := dataRule_run_length_pos m.data m.offset.val hv hb
    let count := core.cmp.impls.OrdUsize.min
      (core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken)) rl)
      (core.num.Usize.saturating_sub m.record.data.end m.offset)
    have hcnt_val : count.val = min n rl.val := by
      simp only [count]; rw [ord_usize_min_val, ord_usize_min_val, Slice.len_val, hrem_len, hend_val]; omega
    have hcnt_pos : 1 ≤ count.val := by omega
    have hcnt_val_nz : count.val ≠ 0 := by omega
    have hcnt_le_n : count.val ≤ n := by omega
    have hcnt_ne0 : count != 0#usize := by
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hcnt_pos; simp at hcnt_pos
    obtain ⟨part, hget_part, hpart_take⟩ := DnsData.get_to (Slice.drop bytes taken) count
      (by simp [Slice.drop]; omega)
    obtain ⟨sk, hsk, hskv⟩ := DnsData.usize_sub_some count 1#usize (by simp; omega)
    have hskv' : sk.val = count.val - 1 := by simpa using hskv
    have hsk_lt : sk.val < part.val.length := by
      rw [hpart_take]; simp [hrem_len]; omega
    let last := part.val[sk.val]'hsk_lt
    have hget_last : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
        part sk = ok (some last) := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hsk_lt, last]
    let i3 := core.num.Usize.saturating_add m.offset sk
    have hi3v : i3.val = m.offset.val + sk.val := by
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
    obtain ⟨dr, hdr, hvd, hnot_dr⟩ := dataRule_skip_valid m.data m.offset.val sk hv hb
      (fun sk' lf' tr' sc' heq hne => by have := hrl_names sk' lf' tr' sc' heq hne; omega)
    obtain ⟨r, dr', hpb, hvd'⟩ := dataRule_plain_byte_valid dr last i3 (by rw [hi3v]; exact hvd)
      hnot_dr (by omega)
    have hnotf_dr : ∀ e, dr ≠ .Failed e := by
      cases dr with
      | Failed _ => cases hvd
      | _ => intro _ h; cases h
    have hadv := data_byte_of_plain dr dr' last i3 m.lengths m.labels hnotf_dr hnot_dr r hpb
    obtain ⟨o1, ho1, ho1v⟩ := DnsData.usize_succ_some i3 (by omega)
    have ho1_eq : o1.val = m.offset.val + count.val := by omega
    have ho1_neE : o1 ≠ m.record.data.end := fun h => by
      have := congrArg UScalar.val h; omega
    have hbyte_step : ∃ m1,
        dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
          { m with offset := i3, data := dr } last = ok m1 ∧
        m1.opt_seen = m.opt_seen ∧ m1.section = m.section ∧
        m1.have = m.have ∧ m1.fixed = m.fixed ∧ 12 ≤ m1.offset.val ∧
        ((∃ err, m1.out = some (.Err err) ∧ m1.stage = .Done) ∨
         (m1 = { m with offset := o1, data := dr' } ∧ ValidRule dr' o1.val)) := by
      cases r with
      | Err err =>
        have hrb : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
            { m with offset := i3, data := dr } last =
            ok { m with offset := o1, stage := .Done, data := .Failed err, out := some (.Err err) } := by
          simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
            dns_message.ReadMessage.advance_byte, hs, ho,
            dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full,
            lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, hadv,
            dns_message.ReadMessage.settle]
        exact ⟨_, hrb, rfl, rfl, rfl, rfl, by simp [ho1_eq]; omega, Or.inl ⟨err, rfl, rfl⟩⟩
      | Ok _ =>
        have hvd'' := hvd' rfl
        have hnotf : ∀ e, dr' ≠ .Failed e := fun e h => by rw [h] at hvd''; exact hvd''
        have hrb : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
            { m with offset := i3, data := dr } last =
            ok { m with offset := o1, data := dr' } := by
          unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
            dns_message.ReadMessage.advance_byte
          simp only [hs, ho, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full,
            core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, ho1,
            core.option.Option.ok_or, Library.result_branch_ok, hadv]
          cases dr' with
          | Failed e => exact absurd rfl (hnotf e)
          | _ => simp [ho1_neE, dns_message.ReadMessage.settle, hs, ho]
        exact ⟨_, hrb, rfl, rfl, rfl, rfl, by simp [ho1_eq]; omega, Or.inr ⟨rfl, by rw [ho1v]; exact hvd''⟩⟩
    obtain ⟨m1, hm1, hopt1, hsec1, hhv1, hfx1, hoff12_1, hcase1⟩ := hbyte_step
    have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (count, m1) := by
      unfold dns_message.ReadMessage.run_data
      simp only [lift, bind_ok, hb, Bool.false_eq_true, ↓reduceIte, hrl, hget_part, hsk,
        hget_last, hdr, hm1, count, i3, last]
    let tk1 := core.num.Usize.saturating_add taken count
    have htk1v : tk1.val = taken.val + count.val := by
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
    rcases hcase1 with ⟨err, hout1, hst1⟩ | ⟨rfl, hvd1⟩
    · refine ⟨tk1, m1, ?_, hopt1, hsec1, hhv1, hfx1, hoff12_1, Or.inl ⟨err, hout1, hst1⟩⟩
      conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, hcnt_ne0, hcnt_val_nz, lift]
      exact DnsData.loop_out m1 bytes tk1 (.Err err) hout1
    · have hstep : runLoop m bytes taken true = runLoop { m with offset := o1, data := dr' } bytes tk1 true := by
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, hcnt_ne0, hcnt_val_nz, lift, runLoop, tk1]
      have hdrop1 : bytes.val.drop tk1.val = msg.drop o1.val := by
        rw [htk1v, ← List.drop_drop, hdrop, List.drop_drop, ho1_eq]
      obtain ⟨tf, mf, hloop, hopt, hsec, hhv, hfx, hoff12, hout1⟩ :=
        ih (msg.length - o1.val) (by omega) { m with offset := o1, data := dr' } tk1 tbl
          rfl hrep (fun e he => by simp only; have := hprior e he; omega) (by simp only; omega)
          hs ho hvd1 (by simp only; omega) hcut hmax hdrop1 (by omega)
      exact ⟨tf, mf, by rw [hstep, hloop], hopt, hsec, hhv, hfx, hoff12, hout1⟩

end DnsRData

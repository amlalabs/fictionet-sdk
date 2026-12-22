import FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
import Library
import TcpSegmentRfc.Constants
import FictionetLayerTcp.Groups.output_Conn_options
import FictionetLayerTcp.Groups.output_Conn_outgoing

/-! # `Conn::options`, the one place proofs read it

`options` builds the outgoing TCP option summary for `(self, flags, has_text)`:
- starting from `segment.Summary.absent`, it includes Timestamps when `stamps`
  is negotiated on or on a bare SYN offering timestamps (`syn_timestamp_offer`),
  reading `tx_tsval` and echoing `0` on bare SYN or `ts_recent` otherwise;
- on any SYN segment (`flags &&& arrive.SYN != 0`), it sets `mss` to
  `receive_mss`, `window_scale` when bare SYN or `scaling` is on, and
  `sack_permitted` to `.Yes` when bare SYN or `sack` is on (else `.No`);
- otherwise, when `ACK` is set and early runs exist, it queries
  `sack_blocks_cap` and fills SACK blocks with `fill_sack` when `cap > 0`.

`options_effect` states all outcomes as `OptionsRun`, using `OptionsBase` for
the shared timestamp choice. This is the only file that unfolds
`output.Conn.options`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Empty TCP option summary matching `segment.Summary.absent`. -/
def optionsAbsent : fictionet_proto_tcp.segment.Summary :=
  {
    mss := none,
    window_scale := none,
    timestamps := none,
    sack_permitted := .No,
    sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
    sack_len := 0#u8
  }

/-- Whether negotiated timestamps are enabled on `self`. -/
def optionsStampsOn (self : conn.Conn B E) : Bool :=
  match self.incarnation.agreed.stamps with
  | .Off => false
  | .On => true

/-- Whether negotiated window scaling is enabled on `self`. -/
def optionsScalingOn (self : conn.Conn B E) : Bool :=
  match self.incarnation.agreed.scaling with
  | .Off => false
  | .On => true

/-- Whether negotiated SACK is enabled on `self`. -/
def optionsSackOn (self : conn.Conn B E) : Bool :=
  match self.incarnation.agreed.sack with
  | .Off => false
  | .On => true

/-- Whether `flags` has `SYN` set and `ACK` clear. -/
def optionsSynOnly (flags : U8) : Bool :=
  ((flags &&& arrive.SYN) != 0#u8) && decide ((flags &&& arrive.ACK) = 0#u8)

/-- Timestamp echo value placed in outgoing options when timestamps are included. -/
def optionsTsEcho (self : conn.Conn B E) (flags : U8) : U32 :=
  if optionsSynOnly flags then 0#u32 else self.incarnation.ts_recent

/-- Window-scale option chosen on a SYN segment. -/
def optionsSynWindowScale (self : conn.Conn B E) (flags : U8) : Option U8 :=
  if optionsSynOnly flags || optionsScalingOn self then
    some self.incarnation.agreed.receive_shift
  else none

/-- SACK-Permitted option chosen on a SYN segment. -/
def optionsSynSackPermitted (self : conn.Conn B E) (flags : U8) :
    fictionet_proto_tcp.segment.Permitted :=
  if optionsSynOnly flags || optionsSackOn self then .Yes else .No

/-- Whether an established segment should try to attach SACK blocks. -/
def optionsTrySack (self : conn.Conn B E) (flags : U8) : Bool :=
  ((flags &&& arrive.ACK) != 0#u8) && decide (self.early.len > 0#usize)

/-- Base TCP option summary with optional Timestamps chosen for `self` and `flags`. -/
inductive OptionsBase (self : conn.Conn B E) (flags : U8) :
    fictionet_proto_tcp.segment.Summary → Prop
  /-- Timestamps are omitted (`stamps` is off and either not a bare SYN or offer is false). -/
  | no_timestamps {offer : Bool}
      (offer_ok : conn.Conn.syn_timestamp_offer iR iM eR eM self = ok offer)
      (no_ts : (optionsStampsOn self || (optionsSynOnly flags && offer)) = false) :
      OptionsBase self flags optionsAbsent
  /-- Timestamps are included (`stamps` is on or a bare SYN offers timestamps). -/
  | with_timestamps {offer : Bool} {tsval : U32}
      (offer_ok : conn.Conn.syn_timestamp_offer iR iM eR eM self = ok offer)
      (has_ts : (optionsStampsOn self || (optionsSynOnly flags && offer)) = true)
      (tsval_ok : conn.Conn.tx_tsval iR iM eR eM self = ok tsval) :
      OptionsBase self flags
        { optionsAbsent with timestamps := some { value := tsval, echo := optionsTsEcho self flags } }

/-- `OptionsBase` is deterministic. -/
theorem OptionsBase.det {self : conn.Conn B E} {flags : U8}
    {r1 r2 : fictionet_proto_tcp.segment.Summary}
    (h1 : OptionsBase iR iM eR eM self flags r1)
    (h2 : OptionsBase iR iM eR eM self flags r2) : r1 = r2 := by
  match h1, h2 with
  | .no_timestamps .., .no_timestamps .. => rfl
  | .no_timestamps (offer_ok := ho1) (no_ts := hn) ..,
    .with_timestamps (offer_ok := ho2) (has_ts := hy) ..
  | .with_timestamps (offer_ok := ho2) (has_ts := hy) ..,
    .no_timestamps (offer_ok := ho1) (no_ts := hn) .. =>
    rw [ho1, Result.ok.injEq] at ho2
    subst ho2
    rw [hn] at hy
    cases hy
  | .with_timestamps (tsval_ok := ht1) ..,
    .with_timestamps (tsval_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2
    subst ht2
    rfl

/-- What a run of `output.Conn.options` answers. -/
inductive OptionsRun (self : conn.Conn B E) (flags : U8) (has_text : Bool) :
    fictionet_proto_tcp.segment.Summary → Prop
  /-- A SYN (or SYN-ACK) segment: adds MSS, optional window scale, and SACK-Permitted. -/
  | syn {base : fictionet_proto_tcp.segment.Summary}
      (is_syn : ((flags &&& arrive.SYN) != 0#u8) = true)
      (base_run : OptionsBase iR iM eR eM self flags base) :
      OptionsRun self flags has_text
        {
          base
            with
            mss := some (UScalar.cast .U16 self.incarnation.agreed.receive_mss),
            window_scale := optionsSynWindowScale self flags,
            sack_permitted := optionsSynSackPermitted self flags
        }
  /-- Non-SYN segment without ACK or with no early runs: returns the base summary. -/
  | no_sack {base : fictionet_proto_tcp.segment.Summary}
      (not_syn : ((flags &&& arrive.SYN) != 0#u8) = false)
      (base_run : OptionsBase iR iM eR eM self flags base)
      (no_sack : optionsTrySack self flags = false) :
      OptionsRun self flags has_text base
  /-- Non-SYN ACK with early runs where zero SACK blocks fit: returns the base summary. -/
  | sack_zero_cap {base : fictionet_proto_tcp.segment.Summary} {cap : Usize}
      (not_syn : ((flags &&& arrive.SYN) != 0#u8) = false)
      (base_run : OptionsBase iR iM eR eM self flags base)
      (try_sack : optionsTrySack self flags = true)
      (cap_ok : output.Conn.sack_blocks_cap iR iM eR eM self has_text = ok cap)
      (zero_cap : ¬ (cap > 0#usize)) :
      OptionsRun self flags has_text base
  /-- Non-SYN ACK with early runs and positive SACK cap: fills SACK blocks via `fill_sack`. -/
  | sack_filled {base out : fictionet_proto_tcp.segment.Summary} {cap : Usize}
      (not_syn : ((flags &&& arrive.SYN) != 0#u8) = false)
      (base_run : OptionsBase iR iM eR eM self flags base)
      (try_sack : optionsTrySack self flags = true)
      (cap_ok : output.Conn.sack_blocks_cap iR iM eR eM self has_text = ok cap)
      (pos_cap : cap > 0#usize)
      (fill_ok : output.Conn.fill_sack iR iM eR eM self base cap = ok out) :
      OptionsRun self flags has_text out

/-- `OptionsRun` is deterministic. -/
theorem OptionsRun.det {self : conn.Conn B E} {flags : U8} {has_text : Bool}
    {r1 r2 : fictionet_proto_tcp.segment.Summary}
    (h1 : OptionsRun iR iM eR eM self flags has_text r1)
    (h2 : OptionsRun iR iM eR eM self flags has_text r2) : r1 = r2 := by
  match h1, h2 with
  | .syn (base_run := hb1) .., .syn (base_run := hb2) .. =>
    have hb := OptionsBase.det iR iM eR eM hb1 hb2
    subst hb
    rfl
  | .syn (is_syn := hy) .., .no_sack (not_syn := hn) ..
  | .no_sack (not_syn := hn) .., .syn (is_syn := hy) ..
  | .syn (is_syn := hy) .., .sack_zero_cap (not_syn := hn) ..
  | .sack_zero_cap (not_syn := hn) .., .syn (is_syn := hy) ..
  | .syn (is_syn := hy) .., .sack_filled (not_syn := hn) ..
  | .sack_filled (not_syn := hn) .., .syn (is_syn := hy) .. =>
    rw [hy] at hn
    cases hn
  | .no_sack (base_run := hb1) .., .no_sack (base_run := hb2) ..
  | .no_sack (base_run := hb1) .., .sack_zero_cap (base_run := hb2) ..
  | .sack_zero_cap (base_run := hb1) .., .no_sack (base_run := hb2) ..
  | .sack_zero_cap (base_run := hb1) .., .sack_zero_cap (base_run := hb2) .. =>
    exact OptionsBase.det iR iM eR eM hb1 hb2
  | .no_sack (no_sack := hno) .., .sack_filled (try_sack := htry) ..
  | .sack_filled (try_sack := htry) .., .no_sack (no_sack := hno) .. =>
    rw [hno] at htry
    cases htry
  | .sack_zero_cap (cap_ok := hc1) (zero_cap := hz) ..,
    .sack_filled (cap_ok := hc2) (pos_cap := hp) ..
  | .sack_filled (cap_ok := hc2) (pos_cap := hp) ..,
    .sack_zero_cap (cap_ok := hc1) (zero_cap := hz) .. =>
    rw [hc1, Result.ok.injEq] at hc2
    subst hc2
    exact absurd hp hz
  | .sack_filled (base_run := hb1) (cap_ok := hc1) (fill_ok := hf1) ..,
    .sack_filled (base_run := hb2) (cap_ok := hc2) (fill_ok := hf2) .. =>
    have hb := OptionsBase.det iR iM eR eM hb1 hb2
    subst hb
    rw [hc1, Result.ok.injEq] at hc2
    subst hc2
    rw [hf1, Result.ok.injEq] at hf2
    exact hf2

private theorem summary_absent_eq :
    fictionet_proto_tcp.segment.Summary.absent = ok optionsAbsent := by
  unfold optionsAbsent; rewrite [fictionet_proto_tcp.segment.Summary.absent_eq]
  rfl

private theorem with_stamps_eq (self : conn.Conn B E) {st : conn.Stamps}
    (h : self.incarnation.agreed.stamps = st) :
    { self with incarnation := { self.incarnation with
        agreed := { self.incarnation.agreed with stamps := st } } } = self := by
  rw [← h]

private theorem ts_echo_eq (self : conn.Conn B E) (flags : U8) :
    (if ((flags &&& arrive.SYN) != 0#u8) && decide ((flags &&& arrive.ACK) = 0#u8)
      then ok 0#u32 else ok self.incarnation.ts_recent) =
      ok (optionsTsEcho self flags) := by
  unfold optionsTsEcho optionsSynOnly
  cases ((flags &&& arrive.SYN) != 0#u8) && decide ((flags &&& arrive.ACK) = 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]

private theorem optionsBase_window_scale {self : conn.Conn B E} {flags : U8}
    {base : fictionet_proto_tcp.segment.Summary}
    (run : OptionsBase iR iM eR eM self flags base) :
    base.window_scale = none := by
  cases run <;> rfl

private theorem optionsBase_to_run {self : conn.Conn B E} {flags : U8} {offer : Bool}
    {base : fictionet_proto_tcp.segment.Summary}
    (hoffer : conn.Conn.syn_timestamp_offer iR iM eR eM self = ok offer)
    (h : (if optionsStampsOn self || (optionsSynOnly flags && offer)
      then do
        let tsval ← conn.Conn.tx_tsval iR iM eR eM self
        ok { optionsAbsent with timestamps := some { value := tsval, echo := optionsTsEcho self flags } }
      else ok optionsAbsent) = ok base) :
    OptionsBase iR iM eR eM self flags base := by
  cases hcond : optionsStampsOn self || (optionsSynOnly flags && offer) with
  | false =>
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .no_timestamps hoffer hcond
  | true =>
    simp only [hcond, ↓reduceIte] at h
    obtain ⟨tsval, htsval, h1⟩ := Library.bind_ok_inv h
    rw [Result.ok.injEq] at h1
    subst h1
    exact .with_timestamps hoffer hcond htsval

private theorem optionsBase_of_run {self : conn.Conn B E} {flags : U8}
    {base : fictionet_proto_tcp.segment.Summary}
    (run : OptionsBase iR iM eR eM self flags base) :
    ∃ offer,
      conn.Conn.syn_timestamp_offer iR iM eR eM self = ok offer ∧
      (if optionsStampsOn self || (optionsSynOnly flags && offer)
        then do
          let tsval ← conn.Conn.tx_tsval iR iM eR eM self
          ok { optionsAbsent with timestamps := some { value := tsval, echo := optionsTsEcho self flags } }
        else ok optionsAbsent) = ok base := by
  match run with
  | .no_timestamps (offer := offer) (offer_ok := hoffer) (no_ts := hno) =>
    refine ⟨offer, hoffer, ?_⟩
    simp only [hno, Bool.false_eq_true, ↓reduceIte]
  | .with_timestamps (offer := offer) (tsval := tsval)
      (offer_ok := hoffer) (has_ts := hhas) (tsval_ok := htsval) =>
    refine ⟨offer, hoffer, ?_⟩
    simp only [hhas, ↓reduceIte, htsval, bind_ok]

private theorem options_unfold (self : conn.Conn B E) (flags : U8) (has_text : Bool) :
    output.Conn.options iR iM eR eM self flags has_text =
      (do
        let offer ← conn.Conn.syn_timestamp_offer iR iM eR eM self
        let base ←
          if optionsStampsOn self || (optionsSynOnly flags && offer) then do
            let tsval ← conn.Conn.tx_tsval iR iM eR eM self
            ok { optionsAbsent with timestamps := some { value := tsval, echo := optionsTsEcho self flags } }
          else ok optionsAbsent
        if (flags &&& arrive.SYN) != 0#u8 then
          ok
            {
              base
                with
                mss := some (UScalar.cast .U16 self.incarnation.agreed.receive_mss),
                window_scale :=
                  if optionsSynOnly flags || optionsScalingOn self
                  then some self.incarnation.agreed.receive_shift
                  else base.window_scale,
                sack_permitted := optionsSynSackPermitted self flags
            }
        else if optionsTrySack self flags then
          let cap ← output.Conn.sack_blocks_cap iR iM eR eM self has_text
          if cap > 0#usize then
            output.Conn.fill_sack iR iM eR eM self base cap
          else ok base
        else ok base) := by
  unfold output.Conn.options
  rw [summary_absent_eq, bind_ok]
  cases hst : self.incarnation.agreed.stamps
  all_goals
    simp only [bind_ok, uncurry_apply_pair, lift]
    rw [with_stamps_eq self hst]
    congr 1
    funext offer
    congr 1
    · cases hcond : optionsStampsOn self || (optionsSynOnly flags && offer) with
      | false =>
        simp only [optionsStampsOn, hst, optionsSynOnly] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [optionsStampsOn, hst, optionsSynOnly] at hcond
        simp only [hcond, ↓reduceIte]
        congr 1
        funext tsval
        rw [ts_echo_eq, bind_ok]
    · funext base
      by_cases hsyn : ((flags &&& arrive.SYN) != 0#u8) = true
      · simp only [hsyn, ↓reduceIte]
        cases hsc : self.incarnation.agreed.scaling <;>
          cases hsk : self.incarnation.agreed.sack
        all_goals
          simp only [hsyn, hsc, hsk, optionsScalingOn, optionsSackOn, optionsSynSackPermitted,
            optionsSynOnly, bind_ok]
          by_cases hack : (flags &&& arrive.ACK) = 0#u8
          · simp only [decide_eq_true hack, Bool.true_and, Bool.true_or, ↓reduceIte, bind_ok]
          · simp only [decide_eq_false hack, Bool.true_and, Bool.false_or, Bool.false_eq_true,
              ↓reduceIte, bind_ok]
      · simp only [hsyn]
        rfl

theorem options_to_run {self : conn.Conn B E} {flags : U8} {has_text : Bool}
    {out : fictionet_proto_tcp.segment.Summary}
    (h : output.Conn.options iR iM eR eM self flags has_text = ok out) :
    OptionsRun iR iM eR eM self flags has_text out := by
  rw [options_unfold] at h
  obtain ⟨offer, hoffer, h1⟩ := Library.bind_ok_inv h
  obtain ⟨base, hbase, h2⟩ := Library.bind_ok_inv h1
  have hbaseRun := optionsBase_to_run iR iM eR eM hoffer hbase
  split at h2
  · rename_i hsyn
    rw [optionsBase_window_scale iR iM eR eM hbaseRun, Result.ok.injEq] at h2
    subst h2
    exact .syn hsyn hbaseRun
  · rename_i hnot
    have hnsyn : ((flags &&& arrive.SYN) != 0#u8) = false := by
      cases hflag : (flags &&& arrive.SYN) != 0#u8
      · rfl
      · exact absurd hflag hnot
    cases htry : optionsTrySack self flags with
    | false =>
      simp only [htry, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
      subst h2
      exact .no_sack hnsyn hbaseRun htry
    | true =>
      simp only [htry, ↓reduceIte] at h2
      obtain ⟨cap, hcap, h3⟩ := Library.bind_ok_inv h2
      by_cases hpos : cap > 0#usize
      · simp only [hpos, ↓reduceIte] at h3
        exact .sack_filled hnsyn hbaseRun htry hcap hpos h3
      · simp only [hpos, ↓reduceIte, Result.ok.injEq] at h3
        subst h3
        exact .sack_zero_cap hnsyn hbaseRun htry hcap hpos

theorem options_of_run {self : conn.Conn B E} {flags : U8} {has_text : Bool}
    {out : fictionet_proto_tcp.segment.Summary}
    (run : OptionsRun iR iM eR eM self flags has_text out) :
    output.Conn.options iR iM eR eM self flags has_text = ok out := by
  rw [options_unfold]
  match run with
  | .syn (is_syn := hsyn) (base_run := hbase) =>
    obtain ⟨offer, hoffer, hbaseEq⟩ := optionsBase_of_run iR iM eR eM hbase
    rw [hoffer, bind_ok, hbaseEq, bind_ok]
    simp only [hsyn, ↓reduceIte, optionsBase_window_scale iR iM eR eM hbase, optionsSynWindowScale]
  | .no_sack (not_syn := hnsyn) (base_run := hbase) (no_sack := hno) =>
    obtain ⟨offer, hoffer, hbaseEq⟩ := optionsBase_of_run iR iM eR eM hbase
    rw [hoffer, bind_ok, hbaseEq, bind_ok]
    simp only [hnsyn, hno, Bool.false_eq_true, ↓reduceIte]
  | .sack_zero_cap (not_syn := hnsyn) (base_run := hbase)
      (try_sack := htry) (cap_ok := hcap) (zero_cap := hzero) =>
    obtain ⟨offer, hoffer, hbaseEq⟩ := optionsBase_of_run iR iM eR eM hbase
    rw [hoffer, bind_ok, hbaseEq, bind_ok]
    simp only [hnsyn, htry, Bool.false_eq_true, ↓reduceIte, hcap, bind_ok, hzero]
  | .sack_filled (not_syn := hnsyn) (base_run := hbase)
      (try_sack := htry) (cap_ok := hcap) (pos_cap := hpos) (fill_ok := hfill) =>
    obtain ⟨offer, hoffer, hbaseEq⟩ := optionsBase_of_run iR iM eR eM hbase
    rw [hoffer, bind_ok, hbaseEq, bind_ok]
    simp only [hnsyn, htry, Bool.false_eq_true, ↓reduceIte, hcap, bind_ok, hpos, hfill]

/-- The effect lemma of `Conn::options`, the only proof that unfolds it. -/
theorem options_effect (self : conn.Conn B E) (flags : U8) (has_text : Bool)
    (out : fictionet_proto_tcp.segment.Summary) :
    output.Conn.options iR iM eR eM self flags has_text = ok out ↔
      OptionsRun iR iM eR eM self flags has_text out :=
  ⟨options_to_run iR iM eR eM, options_of_run iR iM eR eM⟩

end TcpEffect

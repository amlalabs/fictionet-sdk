import MptcpEngineSpec
import FictionetEngineMptcp.Groups.ingress_ignore_segment_loop
import Aeneas.Std.Scalar.Ops.Div
import Aeneas.Std.Scalar.Ops.Rem

open Aeneas Aeneas.Std Result
open MptcpSpec MptcpEngine.Interface fictionet_engine_mptcp fictionet_proto_tcp

namespace MptcpRustProofs.Ingress

private def IgnoreOption (ctx : SegFlags) (raw : Bytes) : Prop :=
  ∃ e, decode ctx raw = .error e ∧ ¬ CapableErrorReaction ctx e .ignoreOption

private theorem ignore_reaction (ctx : SegFlags) (e : DecodeError) :
    (¬ CapableErrorReaction ctx e .ignoreOption) ↔
      ctx.syn = true ∧ e = .capableExtensibility 0 := by
  cases e <;> simp [CapableErrorReaction]

private theorem capable_no_extensibility (ctx : SegFlags) (version : Nat) (rest : Bytes)
    (syn : ctx.syn = true) :
    decodeCapable ctx version rest = .error (.capableExtensibility 0) ↔
      version = 0 ∧ (rest[0]?.any fun flags => bit flags 6) = true := by
  cases rest with
  | nil => simp [decodeCapable]
  | cons flags body =>
    simp only [decodeCapable, syn, true_or, not_true_eq_false, ↓reduceIte,
      List.getElem?_cons_zero, Option.any_some]
    constructor
    · intro h
      split at h
      · cases h
      split at h
      · rename_i enabled
        cases h
        exact ⟨rfl, enabled⟩
      · split_ifs at h <;> cases h
    · rintro ⟨rfl, b⟩
      simp [b]

private theorem join_no_extensibility (ctx : SegFlags) (lo : Nat) (rest : Bytes) :
    decodeJoin ctx lo rest ≠ .error (.capableExtensibility 0) := by
  cases rest <;> simp only [decodeJoin] <;> split_ifs <;> (intro h; cases h)

private theorem dss_no_extensibility (rest : Bytes) :
    decodeDss rest ≠ .error (.capableExtensibility 0) := by
  cases rest <;> simp only [decodeDss]
  · intro h; cases h
  · split_ifs <;> (intro h; cases h)

private theorem add_addr_no_extensibility (lo : Nat) (rest : Bytes) :
    decodeAddAddr lo rest ≠ .error (.capableExtensibility 0) := by
  cases rest <;> simp only [decodeAddAddr]
  · intro h; cases h
  · split_ifs <;> (intro h; cases h)

private theorem body_no_extensibility (rest : Bytes) (make : UInt64 → MptcpOption)
    (err : DecodeError) (different : err ≠ .capableExtensibility 0) :
    (match rest with
    | _ :: value => if value.length = 8 then .ok (make (u64 value)) else .error err
    | [] => .error err : Except DecodeError MptcpOption) ≠ .error (.capableExtensibility 0) := by
  cases rest with
  | nil => simpa using different
  | cons _ value => by_cases length : value.length = 8 <;> simp [length, different]

private theorem raw_extensibility_iff (ctx : SegFlags) (syn : ctx.syn = true) (raw : Bytes) :
    decode ctx raw = .error (.capableExtensibility 0) ↔ ∃ len flags tail,
      raw = 30 :: len :: 0 :: flags :: tail ∧ len.toNat = raw.length ∧
      raw.length ≤ 40 ∧ bit flags 6 = true := by
  constructor
  · intro parsed
    rcases raw with _ | ⟨kind, _ | ⟨len, _ | ⟨tag, rest⟩⟩⟩
    · cases parsed
    · cases parsed
    · cases parsed
    · have kindOK : kind.toNat = mptcpKind := by
        by_contra mismatch
        simp [decode, mismatch] at parsed
      have lengthOK : len.toNat = (kind :: len :: tag :: rest).length := by
        by_contra mismatch
        simp only [decode, ite_eq_right (not_not_intro kindOK), ite_eq_left mismatch] at parsed
        cases parsed
      have fits : ¬ 40 < (kind :: len :: tag :: rest).length := by
        intro overflow
        simp only [decode, ite_eq_right (not_not_intro kindOK), ite_eq_right (not_not_intro lengthOK),
          ite_eq_left overflow] at parsed
        cases parsed
      simp only [decode, ite_eq_right (not_not_intro kindOK), ite_eq_right (not_not_intro lengthOK),
        ite_eq_right fits] at parsed
      by_cases subtype : tag.toNat / 16 = stCapable
      · rw [ite_eq_left subtype] at parsed
        obtain ⟨version, b⟩ := (capable_no_extensibility _ _ _ syn).1 parsed
        have k : kind = 30 := UInt8.toNat_inj.mp kindOK
        have t : tag = 0 := by
          apply UInt8.toNat_inj.mp
          change tag.toNat = 0
          unfold stCapable at subtype
          omega
        cases rest with
        | nil => simp at b
        | cons flags tail => exact ⟨len, flags, tail, by rw [k, t], lengthOK, Nat.le_of_not_gt fits, b⟩
      · rw [ite_eq_right subtype] at parsed
        split_ifs at parsed
        all_goals first
          | exact False.elim (join_no_extensibility _ _ _ parsed)
          | exact False.elim (dss_no_extensibility _ parsed)
          | exact False.elim (add_addr_no_extensibility _ _ parsed)
          | exact False.elim (body_no_extensibility rest .fail .failBadLength (by decide) parsed)
          | exact False.elim (body_no_extensibility rest .fastClose .fastCloseBadLength (by decide) parsed)
          | cases parsed
          | rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> cases parsed
  · rintro ⟨len, flags, tail, rfl, lenOK, limit, b⟩
    have fits := Nat.not_lt_of_ge limit
    have kindOK : (30 : UInt8).toNat = mptcpKind := rfl
    have subtype : (0 : UInt8).toNat / 16 = stCapable := rfl
    simp only [decode, ite_eq_right (not_not_intro kindOK), ite_eq_right (not_not_intro lenOK),
      ite_eq_right fits, ite_eq_left subtype]
    exact (capable_no_extensibility ctx 0 (flags :: tail) syn).2 ⟨rfl, b⟩

private theorem ignore_raw_iff (ctx : SegFlags) (raw : Bytes) :
    IgnoreOption ctx raw ↔ ctx.syn = true ∧ ∃ len flags tail,
      raw = 30 :: len :: 0 :: flags :: tail ∧ len.toNat = raw.length ∧
      raw.length ≤ 40 ∧ bit flags 6 = true := by
  constructor
  · rintro ⟨err, parsed, reaction⟩
    obtain ⟨syn, rfl⟩ := (ignore_reaction _ _).1 reaction
    exact ⟨syn, (raw_extensibility_iff _ syn _).1 parsed⟩
  · rintro ⟨syn, prefixBytes⟩
    exact ⟨_, (raw_extensibility_iff _ syn _).2 prefixBytes,
      (ignore_reaction _ _).2 ⟨syn, rfl⟩⟩

private def octet (byte : U8) : UInt8 := ⟨byte.bv⟩

/-- The view of the codec's unknown TCP option, using the original input
bytes for its span, and retaining the Kind and Length for MPTCP decoding. -/
def optionView (wire : Slice U8) : tcp.TcpOption → Option Bytes
  | .Other kind span =>
    if kind = 30#u8 ∧ span.start ≤ span.end ∧ span.end ≤ wire.length then
      optionBytes (.unknown 30 ((wire.val.slice span.start.val span.end.val).map octet))
    else none
  | _ => none

private def RejectBody (bytes : List U8) : Prop :=
  bytes.length ≤ 38 ∧ bytes[0]? = some 0#u8 ∧
    (bytes[1]?.any fun flags => bit (octet flags) 6) = true

private theorem from_body_iff (ctx : SegFlags) (syn : ctx.syn = true) (body : List U8) :
    (∃ raw, optionBytes (.unknown 30 (body.map octet)) = some raw ∧ IgnoreOption ctx raw) ↔
      RejectBody body := by
  change (∃ raw, some (30 :: UInt8.ofNat ((body.map octet).length + 2) :: body.map octet) =
    some raw ∧ IgnoreOption ctx raw) ↔ RejectBody body
  simp only [Option.some.injEq, exists_eq_left', ignore_raw_iff, syn, true_and]
  cases body with
  | nil => simp [RejectBody]
  | cons tag rest =>
    cases rest with
    | nil => simp [RejectBody]
    | cons flags tail =>
      let len := (tag :: flags :: tail).length
      have tagZero : octet tag = 0 ↔ tag = 0#u8 := by
        constructor
        · intro equal
          apply UScalar.eq_of_val_eq
          exact congrArg UInt8.toNat equal
        · rintro rfl
          rfl
      have lengthOK (small : len + 2 ≤ 40) : (UInt8.ofNat (len + 2)).toNat = len + 2 := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      constructor
      · rintro ⟨size, f, rest, eq, _, fits, b⟩
        simp only [List.map_cons, List.cons.injEq, true_and] at eq
        rcases eq with ⟨_, tagEq, rfl, _⟩
        rw [tagZero] at tagEq
        refine ⟨?_, by simp [tagEq], b⟩
        simp only [List.length_cons, List.length_map] at fits ⊢
        omega
      · rintro ⟨fits, zero, b⟩
        have bounded : len + 2 ≤ 40 := by dsimp [len] at *; omega
        have tagEq : octet tag = 0 := tagZero.2 (Option.some.inj zero)
        refine ⟨UInt8.ofNat ((List.map octet (tag :: flags :: tail)).length + 2), octet flags, tail.map octet, ?_, ?_, ?_, b⟩
        · simp [tagEq]
        · simpa only [len, List.length_map, List.length_cons] using lengthOK bounded
        · simpa only [len, List.length_map, List.length_cons] using bounded

private theorem option_spec (ctx : SegFlags) (syn : ctx.syn = true)
    (wire : Slice U8) (option : tcp.TcpOption) :
    ingress.ignore_option option wire ⦃ out =>
      out = true ↔ ∃ raw, optionView wire option = some raw ∧ IgnoreOption ctx raw ⦄ := by
  cases option <;> simp only [ingress.ignore_option, optionView]
  all_goals try (simp; done)
  rename_i kind span
  have kindValue : fictionet_proto_mptcp.mptcp.KIND = 30#u8 := by rw [fictionet_proto_mptcp.mptcp.KIND]
  have maxLength : fictionet_proto_mptcp.mptcp.MAX_LEN = 40#usize := by rw [fictionet_proto_mptcp.mptcp.MAX_LEN]
  rw [kindValue, maxLength]
  by_cases isMptcp : kind = 30#u8
  · simp only [isMptcp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    unfold fictionet_codec.parse.Span.of
    change (do
      let o ← core.slice.index.SliceIndexRangeUsizeSlice.get
        ⟨span.start, span.end⟩ wire
      _) ⦃ _ => _ ⦄
    unfold core.slice.index.SliceIndexRangeUsizeSlice.get
    dsimp only
    by_cases inBounds : span.start ≤ span.end ∧ span.end ≤ wire.length
    · simp only [inBounds, and_self, ↓reduceIte, bind_ok, from_body_iff ctx syn]
      set body := Slice.from (wire.val.slice span.start.val span.end.val) (by scalar_tac)
      have bodyView : body.val = wire.val.slice span.start.val span.end.val := Slice.from_val _ _
      rw [← bodyView]
      step as ⟨limit, value⟩
      have limitVal : limit.val = 38 := by scalar_tac
      split
      · rename_i fail
        have outside : body.val.length < 2 ∨ 38 < body.val.length := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at fail
          rcases fail with h | h
          · left; scalar_tac
          · right; scalar_tac
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff, RejectBody]
        rintro ⟨fits, _, flags⟩
        have bound : 1 < body.val.length := by
          by_contra! h
          rw [List.getElem?_eq_none h] at flags
          cases flags
        omega
      · rename_i passed
        have len : 2 ≤ body.val.length := by scalar_tac
        have fits : body.val.length ≤ 38 := by scalar_tac
        step as ⟨tag, tagVal⟩
        step as ⟨flags, flagsVal⟩
        step as ⟨high, highVal⟩
        step as ⟨b, bVal⟩
        simp only [RejectBody, fits, true_and, Bool.and_eq_true, decide_eq_true_eq,
          List.getElem?_eq_getElem (show 0 < body.val.length by omega),
          List.getElem?_eq_getElem (show 1 < body.val.length by omega),
          Option.some.injEq, Option.any_some, ← tagVal, ← flagsVal]
        apply and_congr_right
        intro _
        have bEq : b.val = (octet flags).toNat / 2 ^ 6 % 2 := by rw [bVal, highVal]; rfl
        simp only [bit, beq_iff_eq]
        constructor
        · intro equal
          rw [← bEq, equal]
          rfl
        · intro equal
          apply UScalar.eq_of_val_eq
          rw [bEq, equal]
          rfl
    · have bad : ¬ (span.start.val ≤ span.end.val ∧ span.end.val ≤ wire.val.length) := inBounds
      simp [bad]
  · simp [isMptcp, WP.spec_ok]

private theorem loop_spec (ctx : SegFlags) (syn : ctx.syn = true)
    (options : Slice tcp.TcpOption) (wire : Slice U8) (index : Usize) :
    ingress.ignore_segment_loop options wire index ⦃ out =>
      out = true ↔ SegmentIgnored ctx ((options.val.drop index.val).filterMap (optionView wire)) ⦄ := by
  generalize hk : options.val.length - index.val = k
  induction k using Nat.strong_induction_on generalizing index with
  | _ k ih =>
    rw [ingress.ignore_segment_loop]
    split
    · have inside : index.val < options.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons inside]
      step as ⟨option, optionAt⟩
      step with option_spec ctx syn wire option as ⟨ignored, spec⟩
      have splitIgnored :
          SegmentIgnored ctx ((options.val[index.val] :: options.val.drop (index.val + 1)).filterMap
            (optionView wire)) ↔
            (∃ raw, optionView wire option = some raw ∧ IgnoreOption ctx raw) ∨
            SegmentIgnored ctx ((options.val.drop (index.val + 1)).filterMap (optionView wire)) := by
        rw [← optionAt]
        cases h : optionView wire option <;> simp [h, SegmentIgnored, IgnoreOption]
      rw [splitIgnored, ← spec]
      split
      · simp_all [WP.spec_ok]
      · rename_i h
        simp only [h]
        step as ⟨next, nextIndex⟩
        have nextVal : next.val = index.val + 1 := by scalar_tac
        have decreases : options.val.length - next.val < k := by omega
        exact WP.spec_mono (ih _ decreases next rfl) (by simp [nextVal])
    · have outside : options.val.length ≤ index.val := by scalar_tac
      simp [List.drop_eq_nil_of_le outside, SegmentIgnored, WP.spec_ok]

/-- The translated prefilter terminates and implements both decisions of
`SegmentIgnored` on the TCP codec's ordered option spans. -/
theorem ignore_segment_spec (ctx : SegFlags) (options : Slice tcp.TcpOption) (wire : Slice U8) :
    ingress.ignore_segment ctx.syn options wire ⦃ out =>
      out = true ↔ SegmentIgnored ctx (options.val.filterMap (optionView wire)) ⦄ := by
  unfold ingress.ignore_segment
  cases syn : ctx.syn
  · change (ok false : Result Bool) ⦃ out => out = true ↔ _ ⦄
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨raw, _, err, parsed, rejected⟩
    exact Bool.noConfusion (syn.symm.trans ((ignore_reaction ctx err).1 rejected).1)
  · simpa using loop_spec ctx syn options wire 0#usize

/-- For a TCP arrival whose options are read from the same codec spans, the
translated prefilter holds exactly on the spec's whole-event ignore branch. -/
theorem ignore_event_spec (event : TcpSpec.Event) (seg : TcpSpec.Segment)
    (arrival : arrivalOf event = some seg) (options : Slice tcp.TcpOption) (wire : Slice U8)
    (view : rawOptions seg = options.val.filterMap (optionView wire)) :
    ingress.ignore_segment seg.syn options wire ⦃ out => out = true ↔ EventIgnored event ⦄ := by
  have ignored : EventIgnored event ↔ SegmentIgnored (tcpFlags seg) (rawOptions seg) := by
    simp [EventIgnored, arrival]
  rw [ignored, view]
  exact ignore_segment_spec (tcpFlags seg) options wire

#print axioms ignore_segment_spec
#print axioms ignore_event_spec

end MptcpRustProofs.Ingress

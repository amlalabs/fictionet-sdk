module

public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseBytewise
public import PrefixIntProofs.Effect.Constants
public import PrefixIntProofs.Effect.Integer.Init
public import PrefixIntProofs.Effect.Integer.Step
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Octets
public import PrefixIntProofs.Lemmas.PrefixSize
public import PrefixIntProofs.Lemmas.Mask
public import PrefixIntProofs.Lemmas.IntegerState

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int
open CodecInputProofs
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## The reader's states -/

/-- The limits a reader built with `with_limits _ mv mo` applies. -/
def lim (mv : U64) (mo : Usize) : Limits := ⟨mv.val, mo.val⟩

/-- A decided reader's output means what the decoder rule requires for any
input that begins with `done`. -/
def Decided (N : PrefixSize) (L : Limits)
    (out : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error))
    (done : List UInt8) : Prop :=
  (∃ v : U64, out = some (.Ok (.Last v)) ∧ Represents N done v.val ∧ Within L done v.val) ∨
  (out = some (.Err .Overflow) ∧ Doomed N L done)

/-- After the prefix octet and some continuation octets, all with the flag
set: the reader holds the partial value and the octet count, both within
the limits. -/
structure RestState (N : PrefixSize) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) where
  first : UInt8
  cont : List UInt8
  eq : done = first :: cont
  firstFull : prefixBits N first = N.maxPrefix
  contFlags : ∀ x ∈ cont, contFlag x = true
  octetsEq : s.octets.val = cont.length + 1
  octetsLt : s.octets.val < mo.val
  valueEq : s.value.val = N.maxPrefix + contValue cont
  valueLe : s.value.val ≤ mv.val
  shiftEq : s.shift.val = min (7 * cont.length) 70

def RestInv (N : PrefixSize) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  Nonempty (RestState N mv mo s done)

def Phased (N : PrefixSize) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  match s.phase with
  | .Prefix => done = [] ∧ s.out = none ∧ 1 ≤ mo.val
  | .Rest => s.out = none ∧ RestInv N mv mo s done
  | .Done => Decided N (lim mv mo) s.out done

/-- The reader `s`, having taken the octets `done`, for prefix size `N`
(its `prefix` field is `p`) and limits `mv` and `mo`. -/
def Inv (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  s.prefix = p ∧ s.max_value = mv ∧ s.max_octets = mo ∧ Phased N mv mo s done

theorem full_eq (s : prefix_int.Integer) : BI.full s = ok (fullF s) :=
  full_effect s

theorem full_eq' (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full s = ok (fullF s) :=
  full_effect s

theorem next_out (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next s =
      ok (s.out, { s with out := none }) :=
  next_effect s

/-! ## One octet -/

theorem from_val (x : U8) : (core.convert.num.FromU64U8.from x).val = x.val :=
  core.convert.num.FromU64U8.from_val_eq x

theorem low7 (b : U8) : (b &&& 127#u8).val = contBits (oct b) := by
  rw [UScalar.val_and, contBits_oct]
  have := Nat.and_two_pow_sub_one_eq_mod b.val 7
  simpa using this

theorem high_bit (b : U8) : (b &&& 128#u8 = 0#u8) ↔ contFlag (oct b) = false := by
  have hb := b.hmax
  have hb' : b.val < 256 := by scalar_tac
  rw [contFlag_oct, UScalar.eq_equiv, UScalar.val_and]
  have h128 : (128#u8).val = 128 := rfl
  have h0 : (0#u8).val = 0 := rfl
  rw [h128, h0, and128 _ hb']
  simp

/-- The prefix octet. -/
theorem first_step (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (b : U8) (hp : p.val = N.n) (hpre : s.prefix = p) (hmv : s.max_value = mv)
    (hmo : s.max_octets = mo) (hmo1 : 1 ≤ mo.val) (hout : s.out = none) :
    ∃ t, prefix_int.Integer.first s b = ok t ∧ Inv N p mv mo t [oct b] := by
  obtain ⟨m, q, hm⟩ := mask_spec p
  have hqq : q = p := hm.preserves (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hlow : (b &&& m).val = prefixBits N (oct b) := by
    rw [UScalar.val_and, hm.valEq, hqq, hp, Nat.and_two_pow_sub_one_eq_mod, prefixBits_oct]
  have hmx : m.val = N.maxPrefix := by rw [hm.valEq, hqq, hp]; rfl
  have hm' : prefix_int.mask s.prefix = ok m := by rw [hpre]; exact hm.call
  obtain ⟨t, ht⟩ := first_effect (s := s) (b := b) hm'
  refine ⟨t, ht.call, ?_⟩
  refine ⟨ht.prefixEq.trans hpre, ht.maxValueEq.trans hmv, ht.maxOctetsEq.trans hmo, ?_⟩
  cases ht.step with
  | valueTooLarge h1 hphase htout =>
    unfold Phased; rw [hphase, htout]
    refine Or.inr ⟨rfl, doomed_first_value ?_⟩
    rw [hmv, hlow] at h1
    exact h1
  | fitsPrefix hle hlt hphase htout =>
    unfold Phased; rw [hphase, htout]
    rw [hmv, hlow] at hle
    rw [hlow, hmx] at hlt
    have hi := from_val (b &&& m)
    refine Or.inl ⟨_, rfl, ?_, ?_⟩
    · rw [hi, hlow]; exact Represents.inPrefix (oct b) hlt
    · rw [hi, hlow]; exact ⟨hle, by show [oct b].length ≤ mo.val; simpa using hmo1⟩
  | octetsTooSmall _ hge h2 hphase htout =>
    unfold Phased; rw [hphase, htout]
    rw [hlow, hmx] at hge
    have hlt : prefixBits N (oct b) < 2 ^ N.n := by
      rw [prefixBits_oct]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hb : prefixBits N (oct b) = N.maxPrefix := by
      unfold PrefixSize.maxPrefix at hge ⊢; omega
    rw [hmo] at h2
    exact Or.inr ⟨rfl, doomed_first_len hb h2⟩
  | needRest hle hge h2 hphase htout hoct hval hsh =>
    unfold Phased; rw [hphase, htout]
    rw [hmv, hlow] at hle
    rw [hlow, hmx] at hge
    rw [hmo] at h2
    have hlt : prefixBits N (oct b) < 2 ^ N.n := by
      rw [prefixBits_oct]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hb : prefixBits N (oct b) = N.maxPrefix := by
      unfold PrefixSize.maxPrefix at hge ⊢; omega
    refine ⟨hout, ⟨{
      first := oct b
      cont := []
      eq := rfl
      firstFull := hb
      contFlags := by simp
      octetsEq := hoct
      octetsLt := by omega
      valueEq := by rw [hval, hlow, hb]; simp [contValue]
      valueLe := by rw [hval, hlow]; exact hle
      shiftEq := hsh
    }⟩⟩

/-- A continuation octet. -/
theorem group_step (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (b : U8) (done : List UInt8) (hpre : s.prefix = p) (hmv : s.max_value = mv)
    (hmo : s.max_octets = mo) (hout : s.out = none) (hphase : s.phase = .Rest)
    (hr : RestInv N mv mo s done) :
    ∃ t, prefix_int.Integer.group s b = ok t ∧ Inv N p mv mo t (done ++ [oct b]) := by
  obtain ⟨rs⟩ := hr
  have hdoneEq := rs.eq
  have hsat : (core.num.Usize.saturating_add s.octets 1#usize).val = rs.cont.length + 2 := by
    rw [usize_sat_add_val]
    have := mo.hmax
    have h1 : (1#usize).val = 1 := rfl
    have := rs.octetsEq
    have := rs.octetsLt
    rw [h1]
    scalar_tac
  have hd : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = contBits (oct b) := by
    rw [from_val, low7]
  have hd128 : contBits (oct b) < 128 := by rw [contBits_oct]; omega
  have hfull : N.maxPrefix + contValue (rs.cont ++ [oct b]) =
      s.value.val + (core.convert.num.FromU64U8.from (b &&& 127#u8)).val * 128 ^ rs.cont.length := by
    rw [contValue_append, rs.valueEq, hd]
    simp only [contValue, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm (contBits (oct b))]
    omega
  have hmvmax : mv.val ≤ 2 ^ 64 - 1 := by have := mv.hmax; scalar_tac
  obtain ⟨o, ho⟩ := added_effect
    { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
    (core.convert.num.FromU64U8.from (b &&& 127#u8)) rs.cont.length (by rw [hd]; exact hd128) rs.shiftEq
  obtain ⟨t, ht⟩ := group_effect ho.call
  have hdone : done ++ [oct b] = rs.first :: (rs.cont ++ [oct b]) := by
    simp only [hdoneEq, List.cons_append]
  rw [hdone]
  refine ⟨t, ht.call, ?_⟩
  refine ⟨ht.prefixEq.trans hpre, ht.maxValueEq.trans hmv, ht.maxOctetsEq.trans hmo, ?_⟩
  cases ht.step with
  | addOverflow honone htphase htout =>
    unfold Phased; rw [htphase, htout]
    have hov := ho.overflow honone
    dsimp only at hov
    refine Or.inr ⟨rfl, doomed_rest_value rs.firstFull rs.contFlags ?_⟩
    show mv.val < _
    omega
  | valueOverflow w hosome hgt htphase htout =>
    unfold Phased; rw [htphase, htout]
    have hw := ho.addedVal w hosome
    dsimp only at hw
    rw [hmv] at hgt
    refine Or.inr ⟨rfl, doomed_rest_value rs.firstFull rs.contFlags ?_⟩
    show mv.val < _
    omega
  | finished w hosome hle hbit htphase htout =>
    unfold Phased; rw [htphase, htout]
    have hw := ho.addedVal w hosome
    dsimp only at hw
    rw [hmv] at hle
    have hf : contFlag (oct b) = false := (high_bit b).mp hbit
    have hrep := Represents.extended (N := N) rs.first (rs.cont ++ [oct b]) rs.firstFull
      ((isContList_snoc rs.cont (oct b)).mpr ⟨rs.contFlags, hf⟩)
    rw [hfull, ← hw] at hrep
    have hwith : Within (lim mv mo) (rs.first :: (rs.cont ++ [oct b])) w.val := by
      refine ⟨hle, ?_⟩
      show (rs.first :: (rs.cont ++ [oct b])).length ≤ mo.val
      simp only [List.length_cons, List.length_append, List.length_nil]
      have := rs.octetsEq
      have := rs.octetsLt
      omega
    exact Or.inl ⟨w, rfl, hrep, hwith⟩
  | octetsOverflow w hosome _ hbit hmoLe htphase htout =>
    unfold Phased; rw [htphase, htout]
    have hf : contFlag (oct b) = true := by
      have := (high_bit b).not.mp hbit
      simpa using this
    rw [hmo, hsat] at hmoLe
    exact Or.inr ⟨rfl, doomed_rest_len rs.firstFull rs.contFlags hf hmoLe⟩
  | more w hosome hle hbit hmoLt htphase htout htoct htval htsh =>
    unfold Phased; rw [htphase, hphase, htout]
    have hw := ho.addedVal w hosome
    dsimp only at hw
    rw [hmv] at hle
    rw [hmo, hsat] at hmoLt
    have hf : contFlag (oct b) = true := by
      have := (high_bit b).not.mp hbit
      simpa using this
    have hcs' : ∀ x ∈ rs.cont ++ [oct b], contFlag x = true := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact rs.contFlags x hx
      · rw [List.mem_singleton.mp hx]; exact hf
    refine ⟨hout, ⟨{
      first := rs.first
      cont := rs.cont ++ [oct b]
      eq := rfl
      firstFull := rs.firstFull
      contFlags := hcs'
      octetsEq := by rw [htoct, hsat]; simp
      octetsLt := by rw [htoct, hsat]; exact hmoLt
      valueEq := by rw [htval, hw, hfull]
      valueLe := by rw [htval]; exact hle
      shiftEq := by
        rw [htsh, rs.shiftEq]
        simp only [List.length_append, List.length_singleton]
        split <;> omega
    }⟩⟩

/-! ## The reader over a whole input -/

theorem with_limits_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧ Inv N p mv mo s0 [] := by
  obtain ⟨q, hq⟩ := prefix_size_effect p
  have hqq : q = p := hq.preserves (by have := N.one_le; omega) (by have := N.le_eight; omega)
  obtain ⟨s0, hs0⟩ := with_limits_effect hq.call mv mo
  refine ⟨s0, hs0.call, ?_⟩
  refine ⟨hs0.prefixEq.trans hqq, hs0.maxValueEq, hs0.maxOctetsEq, ?_⟩
  by_cases h0 : mo.val = 0
  · unfold Phased
    rw [hs0.phaseEq]
    simp only [h0, ↓reduceIte]
    exact Or.inr ⟨by rw [hs0.outEq]; simp [h0], doomed_empty N _ h0⟩
  · unfold Phased
    rw [hs0.phaseEq]
    simp only [h0, ↓reduceIte]
    exact ⟨trivial, by rw [hs0.outEq]; simp [h0], by omega⟩

theorem byte_step (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s : prefix_int.Integer) (done : List UInt8) (b : U8) (hs : Inv N p mv mo s done)
    (hf : fullF s = false) : Inv N p mv mo (byteF s b) (done ++ [oct b]) := by
  obtain ⟨hpre, hmv, hmo, hph⟩ := hs
  unfold Phased at hph
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, hout, hmo1⟩ := hph
    obtain ⟨t, ht, hinv⟩ := first_step N p mv mo s b hp hpre hmv hmo hmo1 hout
    have hbt : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
      rw [byte_effect_prefix hphase b]; exact ht
    rw [show byteF s b = t from byteMeaning_of_eq BI s t b hbt]
    simpa using hinv
  | Rest =>
    rw [hphase] at hph
    obtain ⟨hout, hr⟩ := hph
    obtain ⟨t, ht, hinv⟩ := group_step N p mv mo s b done hpre hmv hmo hout hphase hr
    have hbt : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
      rw [byte_effect_rest hphase b]; exact ht
    rw [show byteF s b = t from byteMeaning_of_eq BI s t b hbt]
    exact hinv
  | Done =>
    simp [fullF, hphase] at hf

theorem feed_inv (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize) :
    ∀ (l : List U8) (s : prefix_int.Integer) (done : List UInt8), Inv N p mv mo s done →
      ∃ used, l = used ++ (feed fullF byteF s l).2 ∧
        Inv N p mv mo (feed fullF byteF s l).1 (done ++ used.map oct) ∧
        (fullF (feed fullF byteF s l).1 = false → (feed fullF byteF s l).2 = []) := by
  intro l
  induction l with
  | nil =>
    intro s done hs
    exact ⟨[], by simp [feed], by simpa [feed] using hs, by simp [feed]⟩
  | cons b l ih =>
    intro s done hs
    by_cases hf : fullF s = true
    · refine ⟨[], by simp [feed, hf], by simpa [feed, hf] using hs, fun h => ?_⟩
      simp [feed, hf] at h
    · have hf' : fullF s = false := by simpa using hf
      obtain ⟨used, h1, h2, h3⟩ := ih (byteF s b) (done ++ [oct b]) (byte_step N p hp mv mo s done b hs hf')
      refine ⟨b :: used, ?_, ?_, ?_⟩
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte, List.cons_append]
        rw [← h1]
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte, List.map_cons]
        simpa using h2
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
        exact h3

/-- What the reader's output says, in the spec's terms: no output yet is a
request for more octets, the integer is a value with the octets it used,
and the overflow error is the decoding error. -/
def outcome (o : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error))
    (used : Nat) : Option Outcome :=
  match o with
  | none => some .needMore
  | some (.Ok (.Last v)) => some (.value v.val used)
  | some (.Err .Overflow) => some .decodingError
  | _ => none

theorem must_of_inv (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (used rest : List UInt8) (hs : Inv N p mv mo s used) (hopen : fullF s = false → rest = []) :
    ∃ out, outcome s.out used.length = some out ∧ DecoderMust N (lim mv mo) (used ++ rest) out := by
  obtain ⟨_, _, _, hph⟩ := hs
  unfold Phased at hph
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, hout, hmo1⟩ := hph
    have hr : rest = [] := hopen (by simp [fullF, hphase])
    subst hr
    refine ⟨.needMore, by simp [outcome, hout], ?_⟩
    exact must_of_open (no_rep_nil N) (open_nil hmo1)
  | Rest =>
    rw [hphase] at hph
    obtain ⟨hout, ⟨rs⟩⟩ := hph
    have hr : rest = [] := hopen (by simp [fullF, hphase])
    subst hr
    refine ⟨.needMore, by simp [outcome, hout], ?_⟩
    rw [List.append_nil, rs.eq]
    refine must_of_open (no_rep_rest rs.firstFull rs.contFlags) (open_rest rs.firstFull rs.contFlags ?_ ?_)
    · show _ ≤ mv.val; have := rs.valueEq; have := rs.valueLe; omega
    · show _ ≤ mo.val; have := rs.octetsEq; have := rs.octetsLt; omega
  | Done =>
    rw [hphase] at hph
    rcases hph with ⟨v, hout, hr, hw⟩ | ⟨hout, hd⟩
    · exact ⟨_, by simp [outcome, hout], must_of_good hr hw⟩
    · exact ⟨_, by simp [outcome, hout], must_of_doomed hd⟩

/-- Named outcome of feeding `input` to a valid reader `s0` and taking `next`. -/
structure DecodeFromOutcome (N : PrefixSize) (mv : U64) (mo : Usize)
    (s0 : prefix_int.Integer) (input : List U8)
    (o : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error))
    (s2 : prefix_int.Integer) (out : Outcome) : Prop where
  suffix : (feed fullF byteF s0 input).2 <:+ input
  next : prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next
    (feed fullF byteF s0 input).1 = ok (o, s2)
  outcomeEq : outcome o (input.length - (feed fullF byteF s0 input).2.length) = some out
  must : DecoderMust N (lim mv mo) (input.map oct) out

theorem decode_from_effect (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s0 : prefix_int.Integer) (hinv : Inv N p mv mo s0 []) (input : List U8) :
    ∃ o s2 out, DecodeFromOutcome N mv mo s0 input o s2 out := by
  obtain ⟨used, hsplit, hinv1, hopen⟩ := feed_inv N p hp mv mo input s0 [] hinv
  have hlen : input.length - (feed fullF byteF s0 input).2.length = (used.map oct).length := by
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    simp only [List.length_map]
    omega
  have hmap : input.map oct = used.map oct ++ (feed fullF byteF s0 input).2.map oct := by
    rw [← List.map_append, ← hsplit]
  obtain ⟨out, hout, hmust⟩ := must_of_inv N p mv mo _ (used.map oct)
    ((feed fullF byteF s0 input).2.map oct) (by simpa using hinv1)
    (fun hf => by rw [hopen hf]; rfl)
  rw [← hmap] at hmust
  rw [← hlen] at hout
  exact ⟨(feed fullF byteF s0 input).1.out, { (feed fullF byteF s0 input).1 with out := none }, out, {
    suffix := ⟨used, hsplit.symm⟩
    next := next_effect _
    outcomeEq := hout
    must := hmust
  }⟩

theorem decode_from (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s0 : prefix_int.Integer) (hinv : Inv N p mv mo s0 []) (input : List U8) :
    (feed fullF byteF s0 input).2 <:+ input ∧
      ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next
          (feed fullF byteF s0 input).1 = ok (o, s2) ∧
        ∃ out, outcome o (input.length - (feed fullF byteF s0 input).2.length) = some out ∧
          DecoderMust N (lim mv mo) (input.map oct) out := by
  obtain ⟨o, s2, out, h⟩ := decode_from_effect N p hp mv mo s0 hinv input
  refine ⟨h.suffix, ?_⟩
  exists o, s2
  refine ⟨h.next, ?_⟩
  exact ⟨out, h.outcomeEq, h.must⟩

/-! ## Main theorems: the reader -/

/-- RFC 7541 Section 5.1 and Section 7.4, the decoder rule. -/
theorem decode_refines (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (input : List U8) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
      (feed fullF byteF s0 input).2 <:+ input ∧
      ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next
          (feed fullF byteF s0 input).1 = ok (o, s2) ∧
        ∃ out, outcome o (input.length - (feed fullF byteF s0 input).2.length) = some out ∧
          DecoderMust N (lim mv mo) (input.map oct) out := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  exact ⟨s0, h0, decode_from N p hp mv mo s0 hinv input⟩

/-- However the input arrives in pieces, feeding them in order leaves the
reader exactly where `decode_refines` puts it (codec's `feed_any_cut`). -/
theorem decode_any_cut (s0 : prefix_int.Integer) (pieces : List (List U8)) :
    feedPieces fullF byteF s0 pieces = feed fullF byteF s0 pieces.flatten :=
  feed_any_cut fullF byteF s0 pieces

/-- Named witness from `feed_refines` on `Integer`'s `feed`. -/
structure FeedWitness {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (held : fictionet_core.piece.Piece B → List U8)
    (valid : fictionet_core.piece.Piece B → Prop) (s0 : prefix_int.Integer)
    (i : fictionet_core.piece.Piece B) where
  did : Bool
  s1 : prefix_int.Integer
  i1 : fictionet_core.piece.Piece B
  call : fictionet_codec.parse.Feed.Blanket.feed BI asRef s0 i = ok (did, s1, i1)
  validOut : valid i1
  feedEq : feed fullF byteF s0 (held i) = (s1, held i1)

theorem feed_witness {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (held : fictionet_core.piece.Piece B → List U8)
    (valid : fictionet_core.piece.Piece B → Prop) (hI : Fifo asRef held valid)
    (s0 : prefix_int.Integer) (i : fictionet_core.piece.Piece B) (hi : valid i) :
    Nonempty (FeedWitness asRef held valid s0 i) := by
  rcases feed_refines BI asRef fullF byteF held valid integer_lawful hI s0 i hi with
    ⟨did, s1, i1, hpost⟩
  exact ⟨{ did := did
           s1 := s1
           i1 := i1
           call := hpost.1
           validOut := hpost.2.1
           feedEq := hpost.2.2 }⟩

/-- The same through the translated `feed` over any piece that holds its
octets in order, whatever buffer it cuts them from. -/
theorem step_refines {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (held : fictionet_core.piece.Piece B → List U8)
    (valid : fictionet_core.piece.Piece B → Prop) (hI : Fifo asRef held valid)
    (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (i : fictionet_core.piece.Piece B) (hi : valid i) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
      ∃ did s1 i1, fictionet_codec.parse.Feed.Blanket.feed BI asRef s0 i =
          ok (did, s1, i1) ∧ valid i1 ∧ held i1 <:+ held i ∧
        ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next s1 =
            ok (o, s2) ∧
          ∃ out, outcome o ((held i).length - (held i1).length) = some out ∧
            DecoderMust N (lim mv mo) ((held i).map oct) out := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  obtain ⟨pw⟩ := feed_witness asRef held valid hI s0 i hi
  obtain ⟨hsuf, rest⟩ := decode_from N p hp mv mo s0 hinv (held i)
  rw [pw.feedEq] at hsuf rest
  exists s0
  refine ⟨h0, ?_⟩
  exists pw.did, pw.s1, pw.i1
  exact ⟨pw.call, pw.validOut, hsuf, rest⟩

end PrefixIntRefines

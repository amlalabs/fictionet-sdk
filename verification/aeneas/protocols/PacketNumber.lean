import QuicRules

open Aeneas Aeneas.Std Result fictionet_protocols
open quic

namespace PacketNumberProofs

/-- Big endian accumulation in the packet number's machine word.
RFC 9000 section 17.1. -/
def advance (s : ReadPacketNumber) (byte : U8) : ReadPacketNumber :=
  {s with
    value := (⟨s.value.bv <<< 8⟩ : U32) ||| core.convert.num.FromU32U8.from byte
    «have» := core.num.U8.saturating_add s.have 1#u8}

def found (s : ReadPacketNumber) : Option quic.PacketNumber :=
  if s.have = s.len then some ⟨s.value, s.len⟩ else none

/-- Every byte transition is total, updates the big endian accumulator,
and produces a value exactly on reaching the selected width. -/
theorem byte_refines (s : ReadPacketNumber) (b : U8) :
    ReadPacketNumber.byte s b = ok (.Ok (found (advance s b)), advance s b) := by
  obtain ⟨up, hup, _, hbv⟩ := Feed.ok_of_spec
    (U32.ShiftLeft_IScalar_spec s.value 8#i32 (by simp) (by simp))
  have he : up = (⟨s.value.bv <<< 8⟩ : U32) := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    simpa using hbv
  simp only [ReadPacketNumber.byte, hup, he, lift, bind_ok, advance, found]
  split <;> rename_i h <;> simp only [h, ite_true, ite_false]

/-- The byte list model stops at the first completed packet number. -/
def read : List U8 → ReadPacketNumber → Nat × Option quic.PacketNumber × ReadPacketNumber
  | [], s => (0, none, s)
  | b :: rest, s =>
    let next := advance s b
    match found next with
    | some value => (1, some value, next)
    | none =>
      let (n, value, last) := read rest next
      (n + 1, value, last)

def continueRead (rest : List U8)
    (r : Nat × Option quic.PacketNumber × ReadPacketNumber) :
    Nat × Option quic.PacketNumber × ReadPacketNumber :=
  match r.2.1 with
  | some _ => r
  | none =>
    let (n, value, last) := read rest r.2.2
    (r.1 + n, value, last)

/-- Cutting a byte sequence preserves the packet number, final state and
consumed count. This is a model of the actual loop by loop_refines below. -/
theorem read_append (left right : List U8) (s : ReadPacketNumber) :
    read (left ++ right) s = continueRead right (read left s) := by
  induction left generalizing s with
  | nil => simp [read, continueRead]
  | cons b rest ih =>
    simp only [List.cons_append, read]
    cases hf : found (advance s b) with
    | some value => simp [continueRead]
    | none =>
      rw [ih]
      rcases hr : read rest (advance s b) with ⟨n, value, last⟩
      cases value <;> simp [continueRead, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def queued (value : Option quic.PacketNumber) (s : ReadPacketNumber) : ReadPacketNumber :=
  match value with
  | none => s
  | some v => {s with «have» := s.len, out := some (.Ok (.Last v))}

private theorem loop_unfold {I : Type} (source : fictionet_core.Source I U8)
    (input : I) (s : ReadPacketNumber) (did : Bool) :
    ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop source input s did = (do
      let r ← ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body source input s did
      match r with
      | .cont (input1, s1, did1) =>
        ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop source input1 s1 did1
      | .done x => ok x) := by
  conv_lhs => unfold ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop; rw [loop]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨input1, s1, did1⟩ | x <;>
    simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop]

/-- The translated loop implements the byte list model for any finite FIFO
source. In particular, it leaves every byte after the number unread. -/
theorem loop_refines {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (wire : List U8) (input : I) (hi : bytes input = wire)
    (s : ReadPacketNumber) (did : Bool) :
    ∃ input1,
      ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop source input s did =
        ok (queued (read wire s).2.1 (read wire s).2.2, input1, did || !wire.isEmpty) ∧
      bytes input1 = wire.drop (read wire s).1 := by
  induction wire generalizing input s did with
  | nil =>
    obtain ⟨item, rest, hn, hp⟩ := law input
    rw [hi] at hp
    obtain ⟨rfl, hr⟩ := hp
    refine ⟨rest, ?_, by simpa [read] using hr⟩
    rw [loop_unfold]
    simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body, hn, read, queued]
  | cons b rest ih =>
    obtain ⟨item, tail, hn, hp⟩ := law input
    rw [hi] at hp
    obtain ⟨rfl, ht⟩ := hp
    rw [loop_unfold]
    cases hf : found (advance s b) with
    | none =>
      obtain ⟨input1, hl, hr⟩ := ih tail ht (advance s b) true
      refine ⟨input1, ?_, ?_⟩
      · simpa [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body,
          hn, byte_refines, hf, read] using hl
      · simpa [read, hf, Nat.add_comm] using hr
    | some value =>
      refine ⟨tail, ?_, ?_⟩
      · simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step_loop.body,
          hn, byte_refines, hf, read, queued]
      · simpa [read, hf] using ht

/-- A completed packet number blocks further input and keeps its output. -/
theorem completed {I : Type} (source : fictionet_core.Source I U8)
    (s : ReadPacketNumber) (now : fictionet_core.Time) (input : I)
    (h : s.have = s.len) :
    ReadPacketNumber.Insts.Fictionet_coreSMU8.step source s now input =
      ok (none, s, input) := by
  simp [ReadPacketNumber.Insts.Fictionet_coreSMU8.step, h]

/-- Every step returns on every finite FIFO source. For an unfinished
number it implements read, including its unchanged suffix. -/
theorem step_refines {I : Type} (source : fictionet_core.Source I U8)
    (bytes : I → List U8) (law : QuicVarint.SourceLaw source bytes)
    (s : ReadPacketNumber) (now : fictionet_core.Time) (input : I)
    (h : s.have ≠ s.len) :
    ∃ input1,
      ReadPacketNumber.Insts.Fictionet_coreSMU8.step source s now input =
        ok ((if (bytes input).isEmpty then none else some now),
          queued (read (bytes input) s).2.1 (read (bytes input) s).2.2, input1) ∧
      bytes input1 = (bytes input).drop (read (bytes input) s).1 := by
  obtain ⟨input1, hl, hr⟩ := loop_refines source bytes law (bytes input) input rfl s false
  refine ⟨input1, ?_, hr⟩
  simp only [ReadPacketNumber.Insts.Fictionet_coreSMU8.step, h, ite_false, hl, bind_ok]
  cases (bytes input).isEmpty <;> rfl

/-- A valid packet number consumes at most its remaining width, hence at
most four bytes. RFC 9000 section 17.1. -/
theorem read_bound (wire : List U8) (s : ReadPacketNumber)
    (hwidth : s.len.val ≤ 4) (hopen : s.have.val < s.len.val) :
    (read wire s).1 ≤ s.len.val - s.have.val ∧ (read wire s).1 ≤ wire.length := by
  induction wire generalizing s with
  | nil => simp [read]
  | cons b rest ih =>
    have hv : (advance s b).have.val = s.have.val + 1 := by
      simp only [advance, Feed.u8_sat_add_val]
      have : (1#u8).val = 1 := by simp
      omega
    have hl : (advance s b).len = s.len := rfl
    cases hf : found (advance s b) with
    | some value => simp [read, hf]; omega
    | none =>
      have hn : (advance s b).have ≠ (advance s b).len := by
        intro he
        simp [found, he] at hf
      have hnval : (advance s b).have.val ≠ (advance s b).len.val := by
        intro he
        exact hn (Feed.u8_eq he)
      rw [hl] at hnval
      obtain ⟨hb, hi⟩ := ih (advance s b) (by simpa only [hl] using hwidth)
        (by rw [hl, hv]; omega)
      rw [hl, hv] at hb
      simp only [read, hf, List.length_cons]
      constructor <;> omega

end PacketNumberProofs

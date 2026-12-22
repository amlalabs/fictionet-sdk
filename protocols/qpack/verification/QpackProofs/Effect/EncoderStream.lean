module

public import QpackProofs.Effect.Relation
public import QpackProofs.Effect.Lines
public import QpackProofs.Effect.Body
import all FictionetProtoQpack.Groups.decoder_Decoder_apply
import all FictionetProtoQpack.Groups.decoder_Decoder_apply_read
import all FictionetProtoQpack.Groups.decoder_Decoder_encoder_stream_loop
import all FictionetProtoQpack.Groups.decoder_Decoder_insert
import all FictionetProtoQpack.Groups.decoder_Decoder_read
import all FictionetProtoQpack.Groups.decoder_Decoder_set_capacity

@[expose] public section

set_option autoImplicit false

/-! # The encoder stream (RFC 9204 sections 3.2.2, 3.2.3, 4.3)

`set_capacity_spec`, `insert_spec` and `apply_spec`: one encoder instruction
changes the decoder exactly as `Qpack.applyEncoderInstr` changes the spec's
table, or fails exactly when it does. `encoder_stream_spec`: the translated
`encoder_stream` is `Qpack.processEncoderStream`, the octets of a partial
instruction left for later. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

/-- The decoder with a new table. -/
def withTable (st : Qpack.DecoderState) (t : Qpack.DynTable) : Qpack.DecoderState :=
  { st with table := t }

/-- Outcome predicate for `decoder.Decoder.set_capacity`. -/
def SetCapacityOutcome (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (c : U64)
    (d' : decoder.Decoder O R S H) : core.result.Result Unit decoder.EncoderStreamError → Prop
  | .Ok () => c.val ≤ st.maxTableCapacity ∧ DecoderHolds d' (withTable st (st.table.setCapacity c.val))
  | .Err _ => st.maxTableCapacity < c.val ∧ d' = d

/-- Named result of `decoder.Decoder.set_capacity`. -/
structure SetCapacityOut (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (c : U64) where
  res : core.result.Result Unit decoder.EncoderStreamError
  d' : decoder.Decoder O R S H
  eq : decoder.Decoder.set_capacity so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d c = ok (res, d')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  outcome : SetCapacityOutcome d st c d' res

theorem set_capacity_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (c : U64) : Nonempty (SetCapacityOut d st c) := by
  have hmaxc : (UScalar.cast .U64 d.max_capacity).val = d.max_capacity.val := by
    simp only [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := usize_lt d.max_capacity
    simp only [UScalarTy.numBits]; omega
  by_cases hgt : c > UScalar.cast .U64 d.max_capacity
  · have := (UScalar.lt_equiv _ _).mp hgt
    rw [hmaxc, hd.max] at this
    exact ⟨{
      res := .Err (), d' := d
      eq := by simp only [decoder.Decoder.set_capacity, lift, bind_ok, hgt, ↓reduceIte]
      limits := rfl, excess := rfl, outcome := ⟨this, rfl⟩
    }⟩
  · have hle : c.val ≤ d.max_capacity.val := by
      have : ¬ (UScalar.cast .U64 d.max_capacity).val < c.val :=
        fun x => hgt ((UScalar.lt_equiv _ _).mpr x)
      omega
    have hcv : (UScalar.cast .Usize c).val = c.val := by
      simp only [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := d.max_capacity.hmax
      scalar_tac
    obtain ⟨t', ht, htv, htl⟩ := ok_of_spec (HpackRefines.table_evict_to_spec hd.table
      (UScalar.cast .Usize c))
    rw [hcv] at htv
    rw [← setCapacity_ring] at htv
    have hcap : (st.table.setCapacity c.val).capacity = c.val := by rw [setCapacity_eq]
    have hcount : (st.table.setCapacity c.val).insertCount = st.table.insertCount := by
      rw [setCapacity_eq]
    exact ⟨{
      res := .Ok (), d' := { d with table := t', capacity := UScalar.cast .Usize c }
      eq := by simp only [decoder.Decoder.set_capacity, lift, bind_ok, hgt, ↓reduceIte, ht]
      limits := rfl, excess := rfl
      outcome := ⟨by rw [← hd.max]; exact hle, {
        table := htv
        room := by rw [htl]; exact hd.room
        scratch := hd.scratch
        max := hd.max
        capacity := by simp only [withTable]; rw [hcap, hcv]
        capacity_le := by simp only [withTable]; rw [hcap, ← hd.max]; exact hle
        size_le := by simp only [withTable]; rw [hcap]; exact size_setCapacity _ _
        inserted := by simp only [withTable]; rw [hcount]; exact hd.inserted
        inserted_lt := by simp only [withTable]; rw [hcount]; exact hd.inserted_lt
        live := by
          simp only [withTable]; rw [hcount]
          exact (length_setCapacity _ _).trans hd.live
        blocked := hd.blocked
        held := hd.held
        rows := hd.rows
        limits := hd.limits
        held_room := hd.held_room
        held_bounds := hd.held_bounds }⟩
    }⟩


/-- Outcome predicate for `decoder.Decoder.insert`. -/
def InsertOutcome (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (e : Qpack.Entry)
    (d' : decoder.Decoder O R S H) : core.result.Result Unit decoder.EncoderStreamError → Prop
  | .Ok () => e.size ≤ st.table.capacity ∧ DecoderHolds d' (withTable st (st.table.insert e))
  | .Err _ => st.table.capacity < e.size ∧ d' = d

/-- Named result of `decoder.Decoder.insert`. -/
structure InsertOut (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (bytes : Slice U8) (pair : decoder.Pair) (e : Qpack.Entry) where
  res : core.result.Result Unit decoder.EncoderStreamError
  d' : decoder.Decoder O R S H
  eq : decoder.Decoder.insert so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes pair = ok (res, d')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  outcome : InsertOutcome d st e d' res

/-- Section 3.2.2: inserting the entry `pair` names. -/
theorem insert_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (bytes : Slice U8) (pair : decoder.Pair) (e : Qpack.Entry)
    (hn : PieceHolds bytes.val d.table pair.name e.name)
    (hv : PieceHolds bytes.val d.table pair.value e.value)
    (hlt : st.table.insertCount + 1 < insertedMax) :
    Nonempty (InsertOut d st bytes pair e) := by
  obtain ⟨n, hn1, hn2⟩ := piece_length_spec hn
  obtain ⟨v, hv1, hv2⟩ := piece_length_spec hv
  have overhead : decoder.OVERHEAD.val = 32 := overhead_val
  have hcap := hd.capacity
  have hsize : e.size = n.val + v.val + 32 := by simp [Qpack.Entry.size, hn2, hv2]
  by_cases h1 : d.capacity < decoder.OVERHEAD
  · have := (UScalar.lt_equiv _ _).mp h1
    exact ⟨{
      res := .Err (), d' := d
      eq := by simp only [decoder.Decoder.insert, hn1, hv1, bind_ok, h1, ↓reduceIte]
      limits := rfl, excess := rfl, outcome := ⟨by omega, rfl⟩
    }⟩
  · have h1' : 32 ≤ d.capacity.val := by
      have : ¬ d.capacity.val < 32 := fun x => h1 ((UScalar.lt_equiv _ _).mpr (by omega))
      omega
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := d.capacity) (y := decoder.OVERHEAD)
      (by scalar_tac))
    by_cases h2 : n > i
    · have := (UScalar.lt_equiv _ _).mp h2
      exact ⟨{
        res := .Err (), d' := d
        eq := by simp only [decoder.Decoder.insert, hn1, hv1, bind_ok, h1, ↓reduceIte, hi, h2]
        limits := rfl, excess := rfl, outcome := ⟨by omega, rfl⟩
      }⟩
    · have h2' : n.val ≤ i.val := by
        have : ¬ i.val < n.val := fun x => h2 ((UScalar.lt_equiv _ _).mpr x)
        omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.sub_spec (x := i) (y := n) (by scalar_tac))
      by_cases h3 : v > i1
      · have := (UScalar.lt_equiv _ _).mp h3
        exact ⟨{
          res := .Err (), d' := d
          eq := by simp only [decoder.Decoder.insert, hn1, hv1, bind_ok, h1, ↓reduceIte, hi, h2, hi1, h3]
          limits := rfl, excess := rfl, outcome := ⟨by omega, rfl⟩
        }⟩
      · have h3' : v.val ≤ i1.val := by
          have : ¬ i1.val < v.val := fun x => h3 ((UScalar.lt_equiv _ _).mpr x)
          omega
        have fits : e.size ≤ st.table.capacity := by omega
        have hmax : d.capacity.val ≤ d.max_capacity.val := by
          rw [hcap, hd.max]; exact hd.capacity_le
        have hscr : (ss.view d.scratch).length = d.max_capacity.val := hd.scratch
        obtain ⟨mback, hmo, hmback⟩ := ss.as_mut d.scratch
        obtain ⟨⟨s, back⟩, hs, hrest_s⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := n }
            (ss.view d.scratch) (by show n.val ≤ (ss.view d.scratch).length; omega))
        have hsl := hrest_s.2.1
        have hback := hrest_s.2.2
        obtain ⟨s1, hs1, hs1v⟩ := fill_spec pair.name bytes d.table s e.name hn (by
          rw [hsl]; exact hn2)
        have hlen1 : (back s1).length = (ss.view d.scratch).length := by
          show (back s1).val.length = (ss.view d.scratch).val.length
          rw [hback s1]; simp
        have hview1 : ss.view (mback (back s1)) = back s1 := hmback _ hlen1
        obtain ⟨mback1, hmo1, hmback1⟩ := ss.as_mut (mback (back s1))
        rw [hview1] at hmo1 hmback1
        obtain ⟨nv, hnv, hnvv⟩ := ok_of_spec (Usize.add_spec (x := n) (y := v) (by scalar_tac))
        obtain ⟨⟨s2, back1⟩, hs2, hrest_s2⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
            { start := n, «end» := nv } (back s1)
            (by scalar_tac) (by show nv.val ≤ (back s1).length; rw [hlen1]; omega))
        have hs2l := hrest_s2.2.1
        have hback1 := hrest_s2.2.2
        obtain ⟨s3, hs3, hs3v⟩ := fill_spec pair.value bytes d.table s2 e.value hv (by
          rw [hs2l]; show nv.val - n.val = e.value.length; omega)
        have hs1l : s1.val.length = n.val := by
          have := congrArg List.length hs1v; simp [octs] at this; omega
        have hs3l : s3.val.length = v.val := by
          have := congrArg List.length hs3v; simp [octs] at this; omega
        have hscrl : n.val + v.val ≤ (ss.view d.scratch).val.length := by
          have : (ss.view d.scratch).val.length = d.max_capacity.val := hscr; omega
        have hlen3 : (back1 s3).length = (back s1).length := by
          show (back1 s3).val.length = (back s1).val.length
          rw [hback1]; simp
        have hview3 : ss.view (mback1 (back1 s3)) = back1 s3 := hmback1 _ hlen3
        have hsrc : (back1 s3).val = s1.val ++ s3.val ++
            (ss.view d.scratch).val.drop (n.val + v.val) := by
          rw [hback1, Slice.setSlice!_val]
          have hb1 : (back s1).val = (ss.view d.scratch).val.setSlice! 0 s1.val := hback s1
          rw [hb1]
          have := write_two (ss.view d.scratch).val s1.val s3.val 0 (by rw [hs1l, hs3l]; omega)
          simp only [Nat.zero_add, List.take_zero, List.nil_append, hs1l] at this
          rw [this, hs3l]
        have hroom := hd.room
        have h0 : (0#usize).val = 0 := rfl
        obtain ⟨t', ht, htv, htl⟩ := ok_of_spec (HpackRefines.table_insert_spec hd.table
          d.capacity (by rw [hroom]; exact hmax) (back1 s3) 0#usize n v
          (by
            show (0#usize).val + n.val + v.val ≤ (back1 s3).val.length
            rw [h0, hsrc]; simp; omega))
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := d.inserted) (y := 1#u64)
          (by rw [hd.inserted]; simp only [insertedMax] at hlt; scalar_tac))
        have hentry : (⟨HpackRefines.octs (((back1 s3).val.drop (0#usize).val).take n.val),
            HpackRefines.octs (((back1 s3).val.drop ((0#usize).val + n.val)).take v.val)⟩ :
            Hpack.Field) = entryField e := by
          rw [h0, hsrc]
          simp only [List.drop_zero, Nat.zero_add, List.append_assoc]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
            List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
            List.nil_append, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
          · show (⟨octs s1.val, octs s3.val⟩ : Hpack.Field) = _
            rw [hs1v, hs3v]; rfl
        rw [hentry, hcap, ← insert_ring _ _ fits] at htv
        have hc2 : (st.table.insert e).capacity = st.table.capacity := by rw [insert_eq _ _]
        have hi2 : (st.table.insert e).insertCount = st.table.insertCount + 1 := by
          rw [insert_eq _ _]
        exact ⟨{
          res := .Ok (), d' := { d with table := t', scratch := mback1 (back1 s3), inserted := i3 }
          eq := by
            simp only [decoder.Decoder.insert, hn1, hv1, bind_ok, h1, ↓reduceIte, hi, h2, hi1, h3,
              hmo, uncurry_apply_pair, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs, hs1,
              hmo1, hnv, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs2, hs3, ss.as_ref,
              hview3, ht, hi3]
          limits := rfl, excess := rfl
          outcome := ⟨fits, {
            table := htv
            room := by rw [htl]; exact hroom
            scratch := by
              show (ss.view (mback1 (back1 s3))).val.length = _
              rw [hview3, hsrc]; simp; have : (ss.view d.scratch).val.length = d.max_capacity.val := hscr; omega
            max := hd.max
            capacity := by simp only [withTable]; rw [hc2]; exact hcap
            capacity_le := by simp only [withTable]; rw [hc2]; exact hd.capacity_le
            size_le := by simp only [withTable]; rw [hc2]; exact size_insert _ _ fits
            inserted := by simp only [withTable]; rw [hi2, hi3v, hd.inserted]; rfl
            inserted_lt := by simp only [withTable]; rw [hi2]; exact hlt
            live := by
              simp only [withTable]; rw [hi2]
              have := length_insert st.table e; have := hd.live; omega
            blocked := hd.blocked
            held := hd.held
            rows := hd.rows
            limits := hd.limits
            held_room := hd.held_room
            held_bounds := hd.held_bounds }⟩
        }⟩


theorem ring_get (t : Qpack.DynTable) (r : Nat) (e : Hpack.Field) (h : (ringOf t)[r]? = some e) :
    ∃ e0, t.getRel r = some e0 ∧ e = entryField e0 := by
  unfold Qpack.DynTable.getRel
  simp only [ringOf, List.getElem?_map] at h
  cases h0 : t.entries[r]? with
  | none => rw [h0] at h; cases h
  | some e0 => rw [h0] at h; cases h; exact ⟨e0, rfl, rfl⟩

theorem ring_none (t : Qpack.DynTable) (r : Nat) (h : (ringOf t).length ≤ r) : t.getRel r = none := by
  unfold Qpack.DynTable.getRel
  apply List.getElem?_eq_none
  rw [length_ring] at h; exact h

/-- Outcome predicate for `decoder.Decoder.apply_read`. -/
def ApplyReadOutcome (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (spec : Qpack.EncoderInstr) (d' : decoder.Decoder O R S H) :
    core.result.Result Unit decoder.EncoderStreamError → Prop
  | .Ok () => ∃ t', Qpack.applyEncoderInstr st.maxTableCapacity st.table spec = some t' ∧
      DecoderHolds d' (withTable st t')
  | .Err _ => Qpack.applyEncoderInstr st.maxTableCapacity st.table spec = none ∧ d' = d

/-- Named result of `decoder.Decoder.apply_read`. -/
structure ApplyReadOut (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (bytes : Slice U8) (instr : decoder.Instruction) (spec : Qpack.EncoderInstr) where
  res : core.result.Result Unit decoder.EncoderStreamError
  d' : decoder.Decoder O R S H
  eq : decoder.Decoder.apply_read so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes instr = ok (res, d')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  outcome : ApplyReadOutcome d st spec d' res

/-- Sections 3.2.2, 3.2.3 and 4.3: one encoder instruction. Only an
instruction that inserts needs room in the insert count: Set Dynamic Table
Capacity inserts nothing (section 4.3.1). -/
theorem apply_read_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (bytes : Slice U8) (instr : decoder.Instruction) (spec : Qpack.EncoderInstr)
    (hi : InstrHolds bytes.val instr spec)
    (hlt : (∀ c, spec ≠ .setCapacity c) → st.table.insertCount + 1 < insertedMax) :
    Nonempty (ApplyReadOut d st bytes instr spec) := by
  · have hsome : ∀ (r : core.result.Result Unit decoder.EncoderStreamError) (d' : decoder.Decoder O R S H)
        (e : Qpack.Entry), Qpack.insertedEntry st.table spec = some e →
        (match r with
         | .Ok () => e.size ≤ st.table.capacity ∧ DecoderHolds d' (withTable st (st.table.insert e))
         | .Err _ => st.table.capacity < e.size ∧ d' = d) →
        (match r with
         | .Ok () => ∃ t', Qpack.applyEncoderInstr st.maxTableCapacity st.table spec = some t' ∧
             DecoderHolds d' (withTable st t')
         | .Err _ => Qpack.applyEncoderInstr st.maxTableCapacity st.table spec = none ∧ d' = d) := by
      intro r d' e hent hv
      have hnotcap : ∀ c, spec ≠ .setCapacity c := by
        intro c hc; rw [hc] at hent; simp [Qpack.insertedEntry] at hent
      have happ : Qpack.applyEncoderInstr st.maxTableCapacity st.table spec =
          if e.size ≤ st.table.capacity then some (st.table.insert e) else none := by
        simp only [Qpack.applyEncoderInstr]
        cases spec with
        | setCapacity c => exact absurd rfl (hnotcap c)
        | _ => simp only [hent]
      cases r with
      | Ok u => obtain ⟨hf, hh⟩ := hv; exact ⟨_, by rw [happ, ite_eq_left hf], hh⟩
      | Err x => obtain ⟨_, rfl⟩ := hv; exact ⟨by rw [happ, ite_eq_right (by omega)], rfl⟩
    cases instr with
    | SetCapacity c =>
      simp only [InstrHolds] at hi; subst hi
      obtain ⟨sc⟩ := set_capacity_spec d st hd c
      refine ⟨{
        res := sc.res, d' := sc.d',
        eq := by unfold decoder.Decoder.apply_read; exact sc.eq
        limits := sc.limits, excess := sc.excess, outcome := ?_ }⟩
      have hv := sc.outcome
      cases hrr : sc.res with
      | Ok u =>
        rw [hrr] at hv
        obtain ⟨hle, hh⟩ := hv
        exact ⟨_, by simp only [Qpack.applyEncoderInstr, ↓reduceIte, hle], hh⟩
      | Err x =>
        rw [hrr] at hv
        obtain ⟨hgt, hd'⟩ := hv
        refine ⟨?_, hd'⟩
        simp only [Qpack.applyEncoderInstr]
        rw [ite_eq_right (by omega)]
    | InsertNameRef nm value =>
      obtain ⟨v, hvt, rfl⟩ := hi
      cases nm with
      | Static i =>
        obtain ⟨r, hr, hrv⟩ := static_pair_spec i
        cases r with
        | none =>
          exact ⟨{
            res := .Err (), d' := d
            eq := by simp only [decoder.Decoder.apply_read, hr, bind_ok]; rfl
            limits := rfl, excess := rfl
            outcome := ⟨by simp [Qpack.applyEncoderInstr, Qpack.insertedEntry, insRefOf, hrv], rfl⟩
          }⟩
        | some pr =>
          obtain ⟨e0, he, ⟨hsh⟩⟩ := hrv
          obtain ⟨ins⟩ := insert_spec d st hd bytes
            (decoder.Pair.mk pr.name (.Wire value))
            ⟨e0.name, v⟩ (by rw [hsh.eq]; exact ⟨hsh.nameBound, hsh.nameEq⟩) hvt (hlt fun _ h => nomatch h)
          exact ⟨{
            res := ins.res, d' := ins.d'
            eq := by simp only [decoder.Decoder.apply_read, hr, bind_ok]; exact ins.eq
            limits := ins.limits, excess := ins.excess
            outcome := hsome ins.res ins.d' _ (by simp [Qpack.insertedEntry, insRefOf, he]) ins.outcome
          }⟩
      | Dynamic rel =>
        obtain ⟨r, hr, hrv⟩ := ring_pair_spec bytes.val d.table (ringOf st.table) hd.table rel
        cases r with
        | none =>
          exact ⟨{
            res := .Err (), d' := d
            eq := by simp only [decoder.Decoder.apply_read, hr, bind_ok]; rfl
            limits := rfl, excess := rfl
            outcome := ⟨by simp [Qpack.applyEncoderInstr, Qpack.insertedEntry, insRefOf, ring_none _ _ hrv], rfl⟩
          }⟩
        | some pr =>
          obtain ⟨e, he, hn, _⟩ := hrv
          obtain ⟨e0, hg, rfl⟩ := ring_get _ _ _ he
          obtain ⟨ins⟩ := insert_spec d st hd bytes
            (decoder.Pair.mk pr.name (.Wire value))
            ⟨e0.name, v⟩ hn hvt (hlt fun _ h => nomatch h)
          exact ⟨{
            res := ins.res, d' := ins.d'
            eq := by simp only [decoder.Decoder.apply_read, hr, bind_ok]; exact ins.eq
            limits := ins.limits, excess := ins.excess
            outcome := hsome ins.res ins.d' _ (by simp [Qpack.insertedEntry, insRefOf, hg]) ins.outcome
          }⟩
    | InsertLiteral nm value =>
      obtain ⟨lp⟩ := hi
      obtain ⟨ins⟩ := insert_spec d st hd bytes
        (decoder.Pair.mk (.Wire nm) (.Wire value))
        ⟨lp.nameBytes, lp.value⟩ lp.nameHolds lp.valueHolds
        (hlt fun c hc => by rw [lp.specEq] at hc; cases hc)
      exact ⟨{
        res := ins.res, d' := ins.d'
        eq := by unfold decoder.Decoder.apply_read; exact ins.eq
        limits := ins.limits, excess := ins.excess
        outcome := hsome ins.res ins.d' _
          (congrArg (Qpack.insertedEntry st.table) lp.specEq) ins.outcome
      }⟩
    | Duplicate rel =>
      simp only [InstrHolds] at hi; subst hi
      obtain ⟨r, hr, hrv⟩ := ring_pair_spec bytes.val d.table (ringOf st.table) hd.table rel
      cases r with
      | none =>
        exact ⟨{
          res := .Err (), d' := d
          eq := by simp only [decoder.Decoder.apply_read, hr, bind_ok]
          limits := rfl, excess := rfl
          outcome := ⟨by simp [Qpack.applyEncoderInstr, Qpack.insertedEntry, ring_none _ _ hrv], rfl⟩
        }⟩
      | some pr =>
        obtain ⟨e, he, hn, hv0⟩ := hrv
        obtain ⟨e0, hg, rfl⟩ := ring_get _ _ _ he
        obtain ⟨ins⟩ := insert_spec d st hd bytes pr e0 hn hv0 (hlt fun _ h => nomatch h)
        exact ⟨{
          res := ins.res, d' := ins.d'
          eq := by simp only [decoder.Decoder.apply_read, hr, bind_ok]; exact ins.eq
          limits := ins.limits, excess := ins.excess
          outcome := hsome ins.res ins.d' _ (by simp [Qpack.insertedEntry, hg]) ins.outcome
        }⟩

/-- What `read` gives with an instruction: its strings name the octets it
was read from. Only `read` makes a `ParsedInstruction`. -/
def ParsedHolds (p : decoder.ParsedInstruction) (spec : Qpack.EncoderInstr) : Prop :=
  InstrHolds p.bytes.val p.instruction spec

/-- Section 4.3: `read` is `Qpack.parseEncoderInstr` under the decoder's own
limits, on the octets from `here`. -/
theorem read_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (bytes : Slice U8) (hb : 2 * bytes.val.length ≤ Usize.max) (here : Usize) :
    ∃ r, decoder.Decoder.read so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes here = ok r ∧
      match r with
      | .Ok (p, next) => ∃ spec, Qpack.parseEncoderInstr (limitsOf d.limits)
            (octs (bytes.val.drop here.val)) = .ok (spec, octs (bytes.val.drop next.val)) ∧
          ParsedHolds p spec ∧ p.bytes = bytes ∧ here.val < next.val ∧ next.val ≤ bytes.val.length
      | .Err f => Qpack.parseEncoderInstr (limitsOf d.limits) (octs (bytes.val.drop here.val)) =
          .error (failOf f) := by
  unfold decoder.Decoder.read
  by_cases hge : here ≥ Slice.len bytes
  · simp only [hge, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hle : bytes.val.length ≤ here.val := by scalar_tac
    simp [octs, List.drop_eq_nil_of_le hle, Qpack.parseEncoderInstr, failOf]
  · simp only [hge, ↓reduceIte]
    have hat : here.val < bytes.val.length := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := read_instruction_spec d.limits hd.limits bytes hb here hat
    simp only [hr, bind_ok]
    cases r with
    | Ok q =>
      obtain ⟨i, next⟩ := q
      obtain ⟨iok⟩ := hrv
      refine ⟨_, rfl, ?_⟩
      exists iok.spec
      refine ⟨iok.parses, iok.holds, rfl, ?_⟩
      exact ⟨iok.lt, iok.le⟩
    | Err f => exact ⟨_, rfl, hrv⟩

/-- Sections 3.2.2, 3.2.3 and 4.3: one instruction `read` gave. On an error
the decoder is unchanged. -/
theorem apply_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (p : decoder.ParsedInstruction) (spec : Qpack.EncoderInstr) (hp : ParsedHolds p spec)
    (hlt : (∀ c, spec ≠ .setCapacity c) → st.table.insertCount + 1 < insertedMax) :
    ∃ r d', decoder.Decoder.apply so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d p = ok (r, d') ∧ (d'.limits = d.limits ∧ d'.excess = d.excess) ∧
      match r with
      | .Ok () => ∃ t', Qpack.applyEncoderInstr st.maxTableCapacity st.table spec = some t' ∧
          DecoderHolds d' (withTable st t')
      | .Err _ => Qpack.applyEncoderInstr st.maxTableCapacity st.table spec = none ∧ d' = d := by
  unfold decoder.Decoder.apply
  obtain ⟨ar⟩ := apply_read_spec d st hd p.bytes p.instruction spec hp hlt
  exists ar.res, ar.d'
  exact ⟨ar.eq, ⟨ar.limits, ar.excess⟩, ar.outcome⟩


theorem process_go_cons (lim : Qpack.Limits) (M : Nat) (fuel : Nat) (t t' : Qpack.DynTable)
    (done : List Qpack.EncoderInstr) (bytes rest : Qpack.Bytes) (i : Qpack.EncoderInstr)
    (hb : bytes ≠ []) (hp : Qpack.parseEncoderInstr lim bytes = .ok (i, rest))
    (ha : Qpack.applyEncoderInstr M t i = some t') :
    Qpack.processEncoderStream.go lim M (fuel + 1) t done bytes =
      Qpack.processEncoderStream.go lim M fuel t' (i :: done) rest := by
  have he : bytes.isEmpty = false := by cases bytes <;> simp_all
  rw [Qpack.processEncoderStream.go]
  simp only [he, Bool.false_eq_true, ↓reduceIte, hp, ha]



/-- An instruction adds at most one entry. -/
theorem apply_count {M : Nat} {t t' : Qpack.DynTable} {i : Qpack.EncoderInstr}
    (h : Qpack.applyEncoderInstr M t i = some t') : t'.insertCount ≤ t.insertCount + 1 := by
  simp only [Qpack.applyEncoderInstr] at h
  split at h
  · split at h
    · cases h; rw [setCapacity_eq]; exact Nat.le_succ _
    · cases h
  · split at h
    · cases h
    · split at h
      · cases h; rw [insert_eq _ _]
      · cases h

theorem encoder_stream_loop_spec (st0 : Qpack.DecoderState) (L : decoder.Limits) (X : decoder.Excess)
    (bytes : Slice U8) (hb : 2 * bytes.val.length ≤ Usize.max) :
    ∀ (k : Nat) (d : decoder.Decoder O R S H) (t : Qpack.DynTable) (here : Usize)
      (done : List Qpack.EncoderInstr),
      DecoderHolds d (withTable st0 t) → d.limits = L → d.excess = X → here.val ≤ bytes.val.length →
      bytes.val.length - here.val = k → t.insertCount + k < insertedMax →
      (∃ fuel, (octs (bytes.val.drop here.val)).length < fuel ∧
        Qpack.processEncoderStream (limitsOf L) st0.maxTableCapacity st0.table (octs bytes.val) =
          Qpack.processEncoderStream.go (limitsOf L) st0.maxTableCapacity fuel t done
            (octs (bytes.val.drop here.val))) →
      ∃ r d', decoder.Decoder.encoder_stream_loop so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes here = ok (r, d') ∧ d'.limits = L ∧
        d'.excess = X ∧
        match r with
        | .Ok n => ∃ t' applied, Qpack.processEncoderStream (limitsOf L) st0.maxTableCapacity
              st0.table (octs bytes.val) = .ok t' applied (octs (bytes.val.drop n.val)) ∧
            DecoderHolds d' (withTable st0 t')
        | .Err _ => Qpack.processEncoderStream (limitsOf L) st0.maxTableCapacity st0.table
            (octs bytes.val) = .error Qpack.encoderStreamError := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro d t here done hd hL hX hle hk hcount hgo
  obtain ⟨fuel, hfuel, hproc⟩ := hgo
  rw [decoder.Decoder.encoder_stream_loop]
  by_cases hlt : here < Slice.len bytes
  · simp only [hlt, ↓reduceIte]
    have hlt' : here.val < bytes.val.length := by
      have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
    have hne : octs (bytes.val.drop here.val) ≠ [] := by simp [octs]; omega
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
      have : 0 < (octs (bytes.val.drop here.val)).length := List.length_pos_of_ne_nil hne
      omega⟩
    have hempty : (octs (bytes.val.drop here.val)).isEmpty = false := by
      cases h : octs (bytes.val.drop here.val) with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    rw [hL]
    obtain ⟨r, hr, hrv⟩ := read_instruction_spec L (hL ▸ hd.limits) bytes hb here hlt'
    simp only [hr, bind_ok]
    cases r with
    | Ok q =>
      obtain ⟨instr, next⟩ := q
      obtain ⟨iok⟩ := hrv
      have hparse := iok.parses
      have hi := iok.holds
      have hnext := iok.lt
      have hnle := iok.le
      let spec := iok.spec
      obtain ⟨ar⟩ := apply_read_spec d (withTable st0 t) hd bytes instr spec hi
        (fun _ => by simp only [withTable]; omega)
      simp only [uncurry_apply_pair, ar.eq, bind_ok]
      have hav := ar.outcome
      simp only [withTable] at hav
      cases hrr : ar.res with
      | Ok u =>
        rw [hrr] at hav
        obtain ⟨t', happ, hd1⟩ := hav
        have hgo := process_go_cons (limitsOf L) st0.maxTableCapacity f t t' done _ _ spec hne
          hparse happ
        have hc := apply_count happ
        dsimp only at hc
        exact ih (bytes.val.length - next.val) (by omega) ar.d' t' next
          (spec :: done) hd1 (by rw [ar.limits, hL]) (by rw [ar.excess, hX]) hnle rfl (by omega)
          ⟨f, by simp only [octs, List.length_map, List.length_drop] at hfuel ⊢; omega, by rw [hproc, hgo]⟩
      | Err x =>
        rw [hrr] at hav
        simp only [ApplyReadOutcome, spec] at hav
        refine ⟨.Err x, ar.d', rfl, ?_⟩
        refine ⟨by rw [ar.limits, hL], by rw [ar.excess, hX], ?_⟩
        rw [hproc, Qpack.processEncoderStream.go]
        simp only [hempty, Bool.false_eq_true, ↓reduceIte, hparse, hav.1]
    | Err fl =>
      simp only [InstrResult] at hrv
      cases fl with
      | Truncated =>
        exists .Ok here, d
        refine ⟨rfl, hL, hX, ?_⟩
        exists t, done.reverse
        refine ⟨?_, hd⟩
        rw [hproc, Qpack.processEncoderStream.go]
        simp only [hempty, Bool.false_eq_true, ↓reduceIte, hrv, failOf]
      | OverLimit =>
        exists .Err (), d
        refine ⟨rfl, hL, hX, ?_⟩
        rw [hproc, Qpack.processEncoderStream.go]
        simp only [hempty, Bool.false_eq_true, ↓reduceIte, hrv, failOf]
      | BadHuffman =>
        exists .Err (), d
        refine ⟨rfl, hL, hX, ?_⟩
        rw [hproc, Qpack.processEncoderStream.go]
        simp only [hempty, Bool.false_eq_true, ↓reduceIte, hrv, failOf]
  · simp only [hlt, ↓reduceIte]
    have heq : here.val = bytes.val.length := by
      have : ¬ here.val < bytes.val.length := fun x => hlt ((UScalar.lt_equiv _ _).mpr (by
        simpa using x))
      omega
    have hnil : octs (bytes.val.drop here.val) = [] := by simp [octs, heq]
    rw [hnil] at hproc hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    exists .Ok here, d
    refine ⟨rfl, hL, hX, ?_⟩
    exists t, done.reverse
    refine ⟨?_, hd⟩
    rw [hproc, hnil, Qpack.processEncoderStream.go]
    simp

/-- Sections 3.2, 4.3 and 7.4: the peer's encoder stream. -/
theorem encoder_stream_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (bytes : Slice U8) (hb : 2 * bytes.val.length ≤ Usize.max)
    (hcount : st.table.insertCount + bytes.val.length < insertedMax) :
    ∃ r d', decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes = ok (r, d') ∧ d'.limits = d.limits ∧
      d'.excess = d.excess ∧
      match r with
      | .Ok n => ∃ t applied, Qpack.processEncoderStream (limsOf d) st.maxTableCapacity st.table
            (octs bytes.val) = .ok t applied (octs (bytes.val.drop n.val)) ∧
          DecoderHolds d' (withTable st t)
      | .Err _ => Qpack.processEncoderStream (limsOf d) st.maxTableCapacity st.table (octs bytes.val) =
          .error Qpack.encoderStreamError := by
  have hst : withTable st st.table = st := rfl
  have := encoder_stream_loop_spec st d.limits d.excess bytes hb bytes.val.length d st.table 0#usize []
    (by rw [hst]; exact hd) rfl rfl (by simp) (by simp) (by simpa using hcount)
    ⟨bytes.val.length + 1, by simp [octs], by simp [Qpack.processEncoderStream, octs]⟩
  exact this

end QpackRefines

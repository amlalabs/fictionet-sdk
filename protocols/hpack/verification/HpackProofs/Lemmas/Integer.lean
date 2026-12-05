module

public import HpackProofs.Effect.Integer
public import HpackReference

@[expose] public section

set_option autoImplicit false

/-! # Reading an integer from the block

`decoder::read_integer` drives a prefix-int reader over the block from a
position until the reader is full or the block ends. `read_integer_spec`:
what it returns is what `Hpack.Reference.readInt` reads from the octets at
that position, under the reader's limits. The integer itself is the
prefix-int proof's (`PrefixIntRefines.decode_from`, against
`PrefixInt.DecoderMust`). -/

open Aeneas Aeneas.Std Result
open Library CodecInputProofs
open fictionet_proto_hpack
open PrefixIntRefines

namespace HpackRefines

/-- The octets a translated byte list holds. -/
def octs (l : List U8) : List UInt8 := l.map oct

/-- `readInt` from the prefix-int outcome, read through `outcome`. -/
theorem readInt_of_outcome (L : Hpack.Limits) (u : Hpack.IntUse) (N : PrefixInt.PrefixSize)
    (input : List UInt8) (o : PrefixInt.Outcome)
    (must : PrefixInt.DecoderMust N (Hpack.Reference.bound L u) input o) :
    Hpack.Reference.readInt L u N.n input =
      match o with
      | .value v k => some (v, input.drop k)
      | _ => none :=
  Hpack.Reference.readInt_eq_outcome L u N input o must

/-- Named unpack of `PrefixIntRefines.decode_from`. -/
private structure DecodeFromOut (N : PrefixInt.PrefixSize) (vmax : U64) (omax : Usize)
    (s0 : fictionet_proto_prefix_int.prefix_int.Integer) (bytes : List U8) where
  o : Option (core.result.Result (fictionet_codec.parse.Fed U64)
    fictionet_proto_prefix_int.prefix_int.Error)
  s2 : fictionet_proto_prefix_int.prefix_int.Integer
  next_eq : fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next
    (feed fullF byteF s0 bytes).1 = ok (o, s2)
  out : PrefixInt.Outcome
  outcome_eq : outcome o (bytes.length - (feed fullF byteF s0 bytes).2.length) = some out
  must : PrefixInt.DecoderMust N (lim vmax omax) (bytes.map oct) out

private theorem decode_from_out (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n)
    (vmax : U64) (omax : Usize)
    (s0 : fictionet_proto_prefix_int.prefix_int.Integer) (hinv : PrefixIntRefines.Inv N p vmax omax s0 [])
    (bytes : List U8) : Nonempty (DecodeFromOut N vmax omax s0 bytes) := by
  have h := decode_from N p hp vmax omax s0 hinv bytes
  repeat (first | casesm* _ ∧ _ | casesm* ∃ _, _)
  exact ⟨{
    o := _
    s2 := _
    next_eq := by assumption
    out := _
    outcome_eq := by assumption
    must := by assumption
  }⟩

/-- What `read_integer` returns, against `readInt`: the integer at `at`
and the position after it, or the decoding error exactly when `readInt`
reads none. `L` and `u` are any limits whose bounds for `u` are the
reader's. -/
theorem read_integer_spec (L : Hpack.Limits) (u : Hpack.IntUse) (block : Slice U8) (here : Usize)
    (p : U8) (N : PrefixInt.PrefixSize) (hp : p.val = N.n) (bound : decoder.Bound)
    (hv : bound.value_max.val = L.maxValue u) (ho : bound.octets_max.val = L.maxOctets u)
    (hat : here.val ≤ block.val.length) :
    ∃ r, decoder.read_integer block here p bound = ok r ∧
      match r with
      | .Ok (v, next) =>
        Hpack.Reference.readInt L u N.n (octs (block.val.drop here.val)) =
          some (v.val, octs (block.val.drop next.val)) ∧
        here.val < next.val ∧ next.val ≤ block.val.length
      | .Err e =>
        e = .Compression ∧ Hpack.Reference.readInt L u N.n (octs (block.val.drop here.val)) = none := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp bound.value_max bound.octets_max
  obtain ⟨rl⟩ := read_integer_loop_feed block _ s0 here hat rfl
  obtain ⟨df⟩ := decode_from_out N p hp bound.value_max bound.octets_max
    s0 hinv (block.val.drop here.val)
  have hb : lim bound.value_max bound.octets_max = Hpack.Reference.bound L u := by
    simp only [lim, Hpack.Reference.bound, hv, ho]
  have hmust := df.must
  rw [hb] at hmust
  have read_eq (out' : PrefixInt.Outcome) (heq : out' = df.out) :
      Hpack.Reference.readInt L u N.n (List.map oct (block.val.drop here.val)) =
        match out' with
        | .value v k => some (v, (List.map oct (block.val.drop here.val)).drop k)
        | .needMore => none
        | .decodingError => none := by
    have h' : PrefixInt.DecoderMust N (Hpack.Reference.bound L u)
        (List.map oct (block.val.drop here.val)) out' := heq ▸ hmust
    have hr := readInt_of_outcome L u N _ out' h'
    cases out' <;> simpa using hr
  have used : (block.val.drop here.val).length -
      (feed fullF byteF s0 (block.val.drop here.val)).2.length = rl.pos'.val - here.val := by
    rw [← rl.rest_eq]
    simp only [List.length_drop]
    have := rl.pos_le; have := rl.pos'_le; omega
  have hout := df.outcome_eq
  rw [used] at hout
  rw [read_integer_after block here p bound s0 _ rl.pos' h0 rl.loop_eq, df.next_eq]
  simp only [bind_ok]
  unfold outcome at hout
  cases hdo : df.o with
  | none =>
    rw [hdo] at hout
    simp only [Option.some.injEq] at hout
    have read := read_eq .needMore hout
    refine ⟨.Err .Compression, rfl, rfl, ?_⟩
    simpa [octs] using read
  | some r =>
    rw [hdo] at hout
    cases r with
    | Err e =>
      cases e with
      | Overflow =>
        simp only [Option.some.injEq] at hout
        have read := read_eq .decodingError hout
        refine ⟨.Err .Compression, rfl, rfl, ?_⟩
        simpa [octs] using read
      | _ => simp at hout
    | Ok f =>
      cases f with
      | More v => simp at hout
      | Last v =>
        simp only [Option.some.injEq] at hout
        have read := read_eq (.value v.val (rl.pos'.val - here.val)) hout
        simp only at read
        have after : ((block.val.drop here.val).map oct).drop (rl.pos'.val - here.val) =
            octs (block.val.drop rl.pos'.val) := by
          simp only [octs, ← List.map_drop, List.drop_drop]
          congr 2
          have := rl.pos_le; omega
        rw [after] at read
        exists .Ok (v, rl.pos')
        refine ⟨rfl, read, ?_, rl.pos'_le⟩
        have shorter := Hpack.Reference.readInt_consumes L u N read
        simp only [octs, List.length_map, List.length_drop] at shorter
        omega

end HpackRefines

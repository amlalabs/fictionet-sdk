module

public import HttpsigProofs.Lemmas.SignatureBuffer
public import HttpsigProofs.Lemmas.SignatureChain
public import SignatureBase

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

def signatureLineSeparator : Slice U8 := Array.to_slice (Array.make 2#usize [58#u8, 32#u8])

def signatureLineFeed : Slice U8 := Array.to_slice (Array.make 1#usize [10#u8])

def signatureParamsPrefix : Slice U8 :=
  Array.to_slice (Array.make 21#usize
    [34#u8, 64#u8, 115#u8, 105#u8, 103#u8, 110#u8, 97#u8, 116#u8, 117#u8, 114#u8,
      101#u8, 45#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 115#u8, 34#u8, 58#u8, 32#u8])

/-- Serialization contract for a particular Signature-Input node. -/
def SignatureNodeWrites (input : Slice U8) (nodes : Slice sf.Node)
    (index : Usize) (wire : List U8) : Prop :=
  ∀ out : Slice U8, wire.length ≤ out.val.length →
    ∃ written encoded, sf.serialize.write_node input nodes index out = .ok (.Ok written, encoded) ∧
      written.val = wire.length ∧ OutputAt out encoded 0 wire

structure SignatureScratchCapacity where
  bytes : Nat
  nodes : Nat

def SignatureScratchCapacity.fits (required : SignatureScratchCapacity) (scratch : signature.Scratch) : Prop :=
  required.bytes ≤ scratch.bytes.val.length ∧ required.nodes ≤ scratch.nodes.val.length

/-- The component operation writes its resolved value into caller storage. -/
def SignatureValueWrites (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (capacity : SignatureScratchCapacity) (wire : List U8) : Prop :=
  ∀ (scratch : signature.Scratch) (out : Slice U8), capacity.fits scratch → wire.length ≤ out.val.length →
    ∃ written after back encoded,
      signature.value.write_component input component context scratch out =
        .ok (.Ok written, after, back, encoded) ∧
      written.val = wire.length ∧ OutputAt out encoded 0 wire ∧ capacity.fits after

/-- The ordered writes of the identifiers and values, linked by the actual
    Signature-Input arena nodes. -/
inductive SignatureLineWrites (input : Slice U8) (nodes : Slice sf.Node)
    (context : signature.Context) (capacity : SignatureScratchCapacity) : Usize → List (List U8 × List U8) → Prop where
  | done : SignatureLineWrites input nodes context capacity sf.NONE []
  | line (index : Usize) (node : sf.Node) (component : signature.Component)
      (identifier value : List U8) (lines : List (List U8 × List U8))
      (live : index ≠ sf.NONE)
      (read : Slice.index_usize nodes index = .ok node)
      (decode : signature.parse_component input nodes index = .ok (.Ok component))
      (idWrite : SignatureNodeWrites input nodes index identifier)
      (resolved : SignatureValueWrites input component context capacity value)
      (rest : SignatureLineWrites input nodes context capacity node.next lines) :
    SignatureLineWrites input nodes context capacity index ((identifier, value) :: lines)

def signatureWire (parameters : List U8) : List (List U8 × List U8) → List U8
  | [] => signatureParamsPrefix.val ++ parameters
  | (identifier, value) :: lines =>
    identifier ++ (signatureLineSeparator.val ++ (value ++
      (signatureLineFeed.val ++ signatureWire parameters lines)))

private theorem open_suffix (out : Slice U8) (pos : Usize) (valid : pos.val ≤ out.val.length) :
    ∃ suffix back,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨pos⟩ out = .ok (suffix, back) ∧
      suffix.val = out.val.drop pos.val ∧
      ∀ after : Slice U8, (back after).val = out.val.setSlice! pos.val after.val := by
  obtain ⟨⟨suffix, back⟩, run, contents, _, restore⟩ := returns
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨pos⟩ out (by simpa using valid))
  exact ⟨suffix, back, run, contents, restore⟩

private theorem advance (out : Slice U8) (pos written : Usize)
    (room : pos.val + written.val ≤ out.val.length) :
    ∃ stop, (pos + written) = Result.ok stop ∧ stop.val = pos.val + written.val :=
  returns (Usize.add_spec (x := pos) (y := written) (room.trans (Slice.length_ineq out)))

private theorem write_node_suffix (input : Slice U8) (nodes : Slice sf.Node) (index : Usize)
    (wire : List U8) (writes : SignatureNodeWrites input nodes index wire)
    (out : Slice U8) (pos : Usize) (room : pos.val + wire.length ≤ out.val.length) :
    ∃ suffix back written after stop,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨pos⟩ out = .ok (suffix, back) ∧
      sf.serialize.write_node input nodes index suffix = .ok (.Ok written, after) ∧
      (pos + written) = Result.ok stop ∧ stop.val = pos.val + wire.length ∧
      OutputAt out (back after) pos.val wire := by
  obtain ⟨suffix, back, opened, contents, restore⟩ := open_suffix out pos (by omega)
  have fits : wire.length ≤ suffix.val.length := by rw [contents, List.length_drop]; omega
  obtain ⟨written, after, run, count, buffer⟩ := writes suffix fits
  obtain ⟨stop, add, stopVal⟩ := advance out pos written (by omega)
  exact ⟨suffix, back, written, after, stop, opened, run, add, by omega,
    signature_suffix_output out suffix after pos back wire contents restore room buffer⟩

private theorem write_value_suffix (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (capacity : SignatureScratchCapacity) (wire : List U8)
    (writes : SignatureValueWrites input component context capacity wire)
    (scratch : signature.Scratch) (out : Slice U8) (pos : Usize) (supplied : capacity.fits scratch)
    (room : pos.val + wire.length ≤ out.val.length) :
    ∃ suffix back written scratchAfter scratchBack after stop,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut ⟨pos⟩ out = .ok (suffix, back) ∧
      signature.value.write_component input component context scratch suffix =
        .ok (.Ok written, scratchAfter, scratchBack, after) ∧
      (pos + written) = Result.ok stop ∧ stop.val = pos.val + wire.length ∧
      OutputAt out (back after) pos.val wire ∧ capacity.fits scratchAfter := by
  obtain ⟨suffix, back, opened, contents, restore⟩ := open_suffix out pos (by omega)
  have fits : wire.length ≤ suffix.val.length := by rw [contents, List.length_drop]; omega
  obtain ⟨written, scratchAfter, scratchBack, after, run, count, buffer, retained⟩ := writes scratch suffix supplied fits
  obtain ⟨stop, add, stopVal⟩ := advance out pos written (by omega)
  exact ⟨suffix, back, written, scratchAfter, scratchBack, after, stop, opened, run, add, by omega,
    signature_suffix_output out suffix after pos back wire contents restore room buffer, retained⟩

private theorem base_loop_refines (input : Slice U8) (nodes : Slice sf.Node) (selected : Usize)
    (context : signature.Context) (capacity : SignatureScratchCapacity) (parameters : List U8)
    (metadata : SignatureNodeWrites input nodes selected parameters)
    (index : Usize) (lines : List (List U8 × List U8))
    (chain : SignatureLineWrites input nodes context capacity index lines) :
    ∀ (scratch : signature.Scratch) (back : signature.Scratch → Slice U8 × Slice sf.Node)
      (out : Slice U8) (pos : Usize), capacity.fits scratch → pos.val + (signatureWire parameters lines).length ≤ out.val.length →
      ∃ written after final restore,
        signature.write_base_loop back input nodes selected context.bytes context.fields context.message
          scratch out pos index = .ok (.Ok written, after, final, restore) ∧
        written.val = pos.val + (signatureWire parameters lines).length ∧
        OutputAt out final pos.val (signatureWire parameters lines) := by
  induction chain with
  | done =>
    intro scratch back out pos supplied room
    simp only [signatureWire, List.length_append] at room
    obtain ⟨mid, paramsStart, prefixRun, prefixPos, prefixLayout⟩ :=
      signature_append_refines out signatureParamsPrefix pos (by omega)
    obtain ⟨_, put, _, data, stop, openParams, writeParams, next, size, layout⟩ :=
      write_node_suffix input nodes selected parameters metadata mid paramsStart (by rw [prefixLayout.1]; omega)
    have position : stop.val = pos.val + (signatureWire parameters []).length := by
      simp only [signatureWire, List.length_append]
      omega
    refine ⟨stop, scratch, put data, back, ?_, position, ?_⟩
    · exact write_base_loop_done back input nodes selected context.bytes context.fields context.message
        scratch out mid _ data put pos paramsStart _ stop prefixRun openParams writeParams next
    · exact outputAt_append prefixLayout (prefixPos ▸ layout)
  | line index node component identifier value lines live read decode idWrite resolved rest ih =>
    intro scratch back out pos supplied room
    simp only [signatureWire, List.length_append] at room
    obtain ⟨_, putId, _, writtenId, afterId, openId, writeId, advanceId, idPos, idLayout⟩ :=
      write_node_suffix input nodes index identifier idWrite out pos (by omega)
    let mid := putId writtenId
    obtain ⟨separated, afterSep, appendSep, sepPos, sepLayout⟩ :=
      signature_append_refines mid signatureLineSeparator afterId (by rw [idLayout.1]; omega)
    obtain ⟨_, putValue, _, scratchAfter, scratchBack, writtenValue, afterValue, openValue,
      writeValue, advanceValue, valuePos, valueLayout, retained⟩ :=
      write_value_suffix input component context capacity value resolved scratch separated afterSep supplied
        (by rw [sepLayout.1, idLayout.1]; omega)
    let withValue := putValue writtenValue
    obtain ⟨lineOut, afterLine, appendNewline, linePos, newlineLayout⟩ :=
      signature_append_refines withValue signatureLineFeed afterValue
        (by rw [valueLayout.1, sepLayout.1, idLayout.1]; omega)
    obtain ⟨written, after, final, restore, run, count, tailLayout⟩ :=
      ih scratchAfter (fun s => back (scratchBack s)) lineOut afterLine retained
        (by rw [newlineLayout.1, valueLayout.1, sepLayout.1, idLayout.1]; omega)
    refine ⟨written, after, final, restore, ?_, ?_, ?_⟩
    · rw [write_base_loop_step back input nodes selected context scratch scratchAfter scratchBack
        out _ writtenId separated _ writtenValue lineOut putId putValue
        pos index afterId afterSep afterValue afterLine _ _ node component
        live decode openId writeId advanceId appendSep openValue writeValue advanceValue appendNewline read]
      exact run
    · simp only [signatureWire, List.length_append]
      omega
    · have pastId : OutputAt mid final (pos.val + identifier.length)
          (signatureLineSeparator.val ++ (value ++ (signatureLineFeed.val ++ signatureWire parameters lines))) := by
        rw [← idPos]
        apply outputAt_append sepLayout
        rw [← sepPos]
        apply outputAt_append valueLayout
        rw [← valuePos]
        apply outputAt_append newlineLayout
        rwa [← linePos]
      simpa only [signatureWire] using outputAt_append idLayout pastId

/-- The translated writer produces the exact ordered identifier and value
    lines, followed by the signature-parameters line. The premises state the
    individual identifier, metadata and value write contracts. -/
theorem signature_input_write_refines (input : signature.SignatureInput)
    (selected : sf.Node) (read : Slice.index_usize input.nodes input.index = .ok selected)
    (context : signature.Context) (capacity : SignatureScratchCapacity) (parameters : List U8) (lines : List (List U8 × List U8))
    (metadata : SignatureNodeWrites input.input input.nodes input.index parameters)
    (chain : SignatureLineWrites input.input input.nodes context capacity selected.children lines)
    (scratchBytes : Slice U8) (scratchNodes : Slice sf.Node) (out : Slice U8)
    (supplied : capacity.fits ⟨scratchBytes, scratchNodes⟩)
    (room : (signatureWire parameters lines).length ≤ out.val.length) :
    ∃ written bytes nodes final,
      signature.SignatureInput.write_base input context scratchBytes scratchNodes out =
        .ok (.Ok written, bytes, nodes, final) ∧
      written.val = (signatureWire parameters lines).length ∧
      OutputAt out final 0 (signatureWire parameters lines) := by
  obtain ⟨written, scratch, final, back, run, position, layout⟩ :=
    base_loop_refines input.input input.nodes input.index context capacity parameters metadata selected.children
      lines chain ⟨scratchBytes, scratchNodes⟩ (fun s => (s.bytes, s.nodes)) out 0#usize supplied (by simpa)
  refine ⟨written, (back scratch).1, (back scratch).2, final, ?_, by simpa using position, by simpa using layout⟩
  exact signature_input_write_base_of_loop input selected context scratchBytes scratchNodes out final
    written scratch back read run

end HttpsigInterface

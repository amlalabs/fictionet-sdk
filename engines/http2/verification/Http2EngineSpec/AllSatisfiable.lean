import Http2EngineSpec.Satisfiable
import Http2EngineSpec.HpackSatisfiable
import Http2EngineSpec.HuffmanSatisfiable
import Http2EngineSpec.PrefixIntSatisfiable
import Http2EngineSpec.DeliverySatisfiable

/-! The engine and every protocol codec obligation, instantiated together.
All models use the original spec relations; none imports a Rust translation.
The integer obligations hold for arbitrary bounds, including the full Rust
value range. -/

namespace Http2Spec.Interface.Satisfiable

structure AllObligations : Prop where
  engine : Obligations model
  frames : Http2.Interface.Obligations frameCodec
  representations : Hpack.Interface.Obligations HpackWitness.codec
  huffman : ∀ octetBound, Fictionet.Spec.Huffman.Interface.Obligations
    Fictionet.Spec.Huffman.Satisfiable.codec octetBound
  integers : ∀ valueBound octetBound,
    PrefixInt.Interface.Obligations PrefixInt.Interface.Satisfiable.reader
      PrefixInt.Interface.rfcWriter valueBound octetBound
  retirement : ∀ cfg s id, model.Reachable cfg s → retirable s.view id = true →
    (model.step s (.retire id)).1 = true ∧
    (model.step s (.retire id)).2.view =
      { s.view with
        engine := Put s.view.engine id {}
        content := fun other => if other = id then [] else s.view.content other }
  deliveryAndRetirement : Runs.RetirementRun
  terminalRetirement : Runs.TerminalRetirementRun
  bufferedDelivery : Runs.ClosedBodyRetirementRun

theorem all_obligations : AllObligations where
  engine := model_obligations
  frames := frameCodec_obligations
  representations := HpackWitness.codec_obligations
  huffman := Fictionet.Spec.Huffman.Satisfiable.codec_obligations
  integers := PrefixInt.Interface.Satisfiable.obligations
  retirement := model_obligations.retire
  deliveryAndRetirement := Runs.retires_delivered_stream
  terminalRetirement := Runs.terminal_block_retires
  bufferedDelivery := Runs.completed_content_survives_close

namespace Runs

/-- A SETTINGS timeout writes GOAWAY, then closes the transport. Draining
the close indication leaves no further output (RFC 9113 sections 5.4.1 and 6.8). -/
theorem client_closes_transport :
    let failed := (model.step client1 .settingsTimeout).2
    model.poll (drainWire failed) =
      .octets (Http2.encode (.goaway 0 .settingsTimeout [])) ∧
    model.poll (drainWire (drainWire failed)) = .close ∧
    model.poll (drainWire (drainWire (drainWire failed))) = .idle := by
  decide +kernel

end Runs

#print axioms all_obligations
#print axioms Runs.client_closes_transport

end Http2Spec.Interface.Satisfiable

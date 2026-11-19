import TcpEngineRefines.Sources
import Stack

/-! # The parts of `Machines.Refines` that read the engine or pull an output

Round 3A of the TCP completion plan (step 4). Each theorem is one field of
core's `Machines.Refines (layer W) (machine W start) (RelOver W)`, stated
for the translated trait instance of `Tcp` (lib.rs) and the machine
`machine W start` (`TcpSpec.shell` over the Rust items), with no premise
but the relation:

- `holds_up`, `holds_down` (`HoldsRefines`): the translated `holds` answers
  whether the machine's outlet holds an item (RFC 9293 section 3.9.1.3 for
  the application's results, section 3.9.2 for the requests to IP);
- `up`, `down` (`SourceRefines`): a translated pull is the machine's give of
  its queue's head, from `up_rel` and `down_rel` (Sources.lean); `ready`
  and `skip` are core's defaults, which show nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The translated `holds` toward the application answers whether the
machine holds a result for it. -/
theorem holds_up (W : World B S) (start : TcpSpec.Shell) :
    Machines.HoldsRefines
      (Tcp.Insts.Fictionet_coreHoldsUpNotice SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).up (RelOver W) := by
  intro s a rel
  obtain ⟨xs, held, queue⟩ := rel.outlets.user
  refine ⟨!decide (xs = []), ?_, ?_⟩
  · show Tcp.Insts.Fictionet_coreHoldsUpNotice.holds W.asRef W.asMut W.clone W.services s = _
    unfold Tcp.Insts.Fictionet_coreHoldsUpNotice.holds
    rw [QueueProofs.is_empty_spec s.user xs held]
    simp only [bind_ok]; cases decide (xs = []) <;> rfl
  · show (!decide (xs = [])) = true ↔ a.1.engine.userQueue ≠ []
    rw [queue]
    cases xs <;> simp

/-- The translated `holds` toward IP answers whether the machine holds a
request for IP. -/
theorem holds_down (W : World B S) (start : TcpSpec.Shell) :
    Machines.HoldsRefines
      (Tcp.Insts.Fictionet_coreHoldsDownIpOutput SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).down (RelOver W) := by
  intro s a rel
  obtain ⟨xs, held, queue⟩ := rel.outlets.ip
  refine ⟨!decide (xs = []), ?_, ?_⟩
  · show Tcp.Insts.Fictionet_coreHoldsDownIpOutput.holds W.asRef W.asMut W.clone W.services s = _
    unfold Tcp.Insts.Fictionet_coreHoldsDownIpOutput.holds
    rw [QueueProofs.is_empty_spec s.ip xs held]
    simp only [bind_ok]; cases decide (xs = []) <;> rfl
  · show (!decide (xs = [])) = true ↔ a.1.engine.ipQueue ≠ []
    rw [queue]
    cases xs <;> simp

/-- A translated pull of the application's results is the machine's give
of its queue's head, and keeps `RelOver`. -/
theorem up (W : World B S) (start : TcpSpec.Shell) :
    Machines.SourceRefines
      (Tcp.Insts.Fictionet_coreSourceUpNotice SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).up (RelOver W) := by
  refine ⟨?_, Machines.ready_default rfl rfl⟩
  intro s a rel
  obtain ⟨o, s', next, -, a', give, rel'⟩ := up_rel W s a.1 rel
  exact ⟨o, s', (a', { a.2 with up := a.2.up ++ o.toList }), next, ⟨give, rfl⟩, rel'⟩

/-- A translated pull of the requests for IP is the machine's give of its
queue's head, and keeps `RelOver`. -/
theorem down (W : World B S) (start : TcpSpec.Shell) :
    Machines.SourceRefines
      (Tcp.Insts.Fictionet_coreSourceDownIpOutput SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).down (RelOver W) := by
  refine ⟨?_, Machines.ready_default rfl rfl⟩
  intro s a rel
  obtain ⟨o, s', next, -, a', give, rel'⟩ := down_rel W s a.1 rel
  exact ⟨o, s', (a', { a.2 with down := a.2.down ++ o.toList }), next, ⟨give, rfl⟩, rel'⟩

#print axioms holds_up
#print axioms holds_down
#print axioms up
#print axioms down

end TcpEngineRefines
